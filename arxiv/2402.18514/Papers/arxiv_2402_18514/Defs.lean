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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Primal-Dual Frank-Wolfe Definitions, Oracles, and Perturbed Projections

Foundational definitions, geometric constraint sets, closed-form linear minimization and
maximization oracles, Hilbert metric projections, and potential-function quantities in Lean with
standard axioms for the primal-dual Frank-Wolfe linear programming algorithms FWLP and FWLP-P of
Hough and Vavasis (`arXiv:2402.18514v1`).

## Main declarations

- `Papers.arxiv_2402_18514.real_inner_eq_dotProduct`,
  `Papers.arxiv_2402_18514.ofLp_toEuclideanLin`,
  `Papers.arxiv_2402_18514.toEuclideanLin_apply_coord`,
  `Papers.arxiv_2402_18514.inner_toEuclideanLin_right`,
  `Papers.arxiv_2402_18514.inner_toEuclideanLin_left`,
  `Papers.arxiv_2402_18514.l2_opNorm_transpose`,
  `Papers.arxiv_2402_18514.norm_toEuclideanLin_le`,
  `Papers.arxiv_2402_18514.norm_toEuclideanLin_transpose_le`,
  `Papers.arxiv_2402_18514.l1Norm_toLp_ofLp`, `Papers.arxiv_2402_18514.abs_le_linfNorm_ofLp`,
  `Papers.arxiv_2402_18514.linfNorm_ofLp_le_iff`,
  `Papers.arxiv_2402_18514.abs_inner_le_l1Norm_mul_linfNorm`,
  `Papers.arxiv_2402_18514.inner_le_l1Norm_mul_linfNorm`.
- `Papers.arxiv_2402_18514.primalSimplex`, `Papers.arxiv_2402_18514.dualBox`,
  `Papers.arxiv_2402_18514.saddleLagrangian`,
  `Papers.arxiv_2402_18514.saddleLagrangian_eq_dual`,
  `Papers.arxiv_2402_18514.saddleLagrangian_saddle_ineq_of_optimal`,
  `Papers.arxiv_2402_18514.dualInfeasibility`,
  `Papers.arxiv_2402_18514.dualInfeasibility_eq_zero_iff_isDualFeasible`.
- `Papers.arxiv_2402_18514.realSign`, `Papers.arxiv_2402_18514.signVec`,
  `Papers.arxiv_2402_18514.fwlpMinIndex`, `Papers.arxiv_2402_18514.fwlpPrimalAtom`,
  `Papers.arxiv_2402_18514.isMinOn_fwlpPrimalAtom`, `Papers.arxiv_2402_18514.fwlpDualAtom`,
  `Papers.arxiv_2402_18514.isMaxOn_fwlpDualAtom`, `Papers.arxiv_2402_18514.fwlpStep`,
  `Papers.arxiv_2402_18514.fwlpInitFrom`, `Papers.arxiv_2402_18514.fwlpState`.
- `Papers.arxiv_2402_18514.projPrimalSimplex`, `Papers.arxiv_2402_18514.projDualBox`,
  `Papers.arxiv_2402_18514.projDualBox_apply`, `Papers.arxiv_2402_18514.fwlppPrimalSubObj`,
  `Papers.arxiv_2402_18514.fwlppDualSubObj`,
  `Papers.arxiv_2402_18514.isMinOn_fwlppPrimalSubObj_iff_eq_projPrimalSimplex`,
  `Papers.arxiv_2402_18514.isMaxOn_fwlppDualSubObj_iff_eq_projDualBox`,
  `Papers.arxiv_2402_18514.fwlppState`, `Papers.arxiv_2402_18514.fwlppX`,
  `Papers.arxiv_2402_18514.fwlppY`, `Papers.arxiv_2402_18514.fwlppR`,
  `Papers.arxiv_2402_18514.fwlppS`.
- `Papers.arxiv_2402_18514.fwlppDelta`, `Papers.arxiv_2402_18514.fwlppEps`,
  `Papers.arxiv_2402_18514.fwlppPotential`, `Papers.arxiv_2402_18514.fwlppConstD`,
  `Papers.arxiv_2402_18514.fwlppConstDBar`, `Papers.arxiv_2402_18514.fwlppConstF`.

## Source correspondence

Anchored to `fwlp.tex` (`arXiv:2402.18514v1`):
- `\eqref{eq:fwlp_saddle}` and `\eqref{eq:DeltaGamma}`: `primalSimplex`, `dualBox`,
  `saddleLagrangian`, `saddleLagrangian_eq_dual`, `saddleLagrangian_saddle_ineq_of_optimal`.
- `\eqref{eq:ldef}`: `dualInfeasibility`, `dualInfeasibility_nonneg`, `le_dualInfeasibility`,
  `dualInfeasibility_eq_max_sup'`, `dualInfeasibility_eq_zero_iff_isDualFeasible`.
- `\label{alg:fwlp}`, `\eqref{eq:fwlp-rk1}`–`\eqref{eq:fwlp-yk1}`, and
  `\eqref{eqn:fwlp-x1}`–`\eqref{eqn:fwlp-y1}`: `realSign`, `signVec`, `fwlpMinIndex`,
  `fwlpPrimalAtom`, `isMinOn_fwlpPrimalAtom`, `fwlpDualAtom`, `isMaxOn_fwlpDualAtom`, `fwlpStep`,
  `fwlpInitFrom`, `fwlpState`.
- `\label{alg:fwlp-p}`, `\eqref{eq:rkproj}`–`\eqref{eq:skproj}`, `\eqref{eq:rk1}`–`\eqref{eq:yk1}`,
  and closed-form box projection (lines 1061–1066): `projPrimalSimplex`, `projDualBox`,
  `projDualBox_apply`, `fwlppPrimalSubObj`, `fwlppDualSubObj`,
  `isMinOn_fwlppPrimalSubObj_iff_eq_projPrimalSimplex`,
  `isMaxOn_fwlppDualSubObj_iff_eq_projDualBox`, `fwlppState`, `fwlppX`, `fwlppY`, `fwlppR`,
  `fwlppS`.
- `\eqref{eq:deltak1}`, `\eqref{eq:epsk1}`, `\eqref{eq:udef}`, `\eqref{eq:Ddefn}`, and potential
  decay constants: `fwlppDelta`, `fwlppEps`, `fwlppPotential`, `fwlppConstD`, `fwlppConstDBar`,
  `fwlppConstF`.

## Formalization Notes

None in the definitions and oracle equivalences formalized in this module.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_18514

/-! ### Euclidean, Matrix-Operator, $\ell_1$, and $\ell_\infty$ Bridges -/

section EuclideanBridges

/-- The real inner product on `EuclideanSpace ℝ (Fin n)` agrees with `dotProduct` on `ofLp`. -/
theorem real_inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Underlying coordinate function of `Matrix.toEuclideanLin A x` is `A *ᵥ x.ofLp`. -/
@[simp] theorem ofLp_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (Matrix.toEuclideanLin A x).ofLp = A *ᵥ x.ofLp := rfl

/-- Coordinatewise evaluation of `Matrix.toEuclideanLin A x` agrees with `(A *ᵥ x.ofLp) i`. -/
theorem toEuclideanLin_apply_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    Matrix.toEuclideanLin A x i = (A *ᵥ x.ofLp) i := rfl

/-- Adjoint identity `⟪y, A x⟫ = ⟪Aᵀ y, x⟫` for `Matrix.toEuclideanLin` over `ℝ`. -/
@[simp] theorem inner_toEuclideanLin_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪y, Matrix.toEuclideanLin A x⟫ = ⟪Matrix.toEuclideanLin Aᵀ y, x⟫ := by
  rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct, ofLp_toEuclideanLin, ofLp_toEuclideanLin,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Left-hand adjoint identity `⟪A x, y⟫ = ⟪x, Aᵀ y⟫` for `Matrix.toEuclideanLin` over `ℝ`. -/
theorem inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin A x, y⟫ = ⟪x, Matrix.toEuclideanLin Aᵀ y⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_right, real_inner_comm]

/-- Over `ℝ`, the Euclidean $\ell_2$ operator norm of `Aᵀ` equals that of `A`. -/
@[simp] theorem l2_opNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

/-- Euclidean $\ell_2$ operator-norm bound `‖A x‖ ≤ ‖A‖ * ‖x‖` for `Matrix.toEuclideanLin`. -/
theorem norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec A x

/-- Euclidean $\ell_2$ operator-norm bound `‖Aᵀ y‖ ≤ ‖A‖ * ‖y‖` for `Matrix.toEuclideanLin Aᵀ`. -/
theorem norm_toEuclideanLin_transpose_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ‖Matrix.toEuclideanLin Aᵀ y‖ ≤ ‖A‖ * ‖y‖ :=
  (norm_toEuclideanLin_le Aᵀ y).trans_eq (by rw [l2_opNorm_transpose])

/-- The $\ell_1$ norm `‖WithLp.toLp 1 v.ofLp‖` equals `∑ j, |v j|`. -/
@[simp] theorem l1Norm_toLp_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 1 v.ofLp‖ = ∑ j, |v j| := by
  simpa [Real.norm_eq_abs] using PiLp.norm_eq_sum (p := 1) one_pos (WithLp.toLp 1 v.ofLp)

/-- Every coordinate magnitude `|y i|` is bounded above by the $\ell_\infty$ norm `‖y.ofLp‖`. -/
theorem abs_le_linfNorm_ofLp {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |y i| ≤ ‖y.ofLp‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.ofLp i

/-- For `0 ≤ η`, the $\ell_\infty$ norm `‖y.ofLp‖` is at most `η` iff `|y i| ≤ η` for all `i`. -/
theorem linfNorm_ofLp_le_iff {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) :
    ‖y.ofLp‖ ≤ η ↔ ∀ i, |y i| ≤ η := by
  simpa only [Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg (x := y.ofLp) hη

/-- Hölder $(\ell_1, \ell_\infty)$ bound `|⟪u, v⟫| ≤ ‖WithLp.toLp 1 u.ofLp‖ * ‖v.ofLp‖`. -/
theorem abs_inner_le_l1Norm_mul_linfNorm {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    |⟪u, v⟫| ≤ ‖WithLp.toLp 1 u.ofLp‖ * ‖v.ofLp‖ := by
  rw [real_inner_eq_dotProduct, dotProduct, l1Norm_toLp_ofLp, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_linfNorm_ofLp v i) (abs_nonneg _)

/-- Signed $(\ell_1, \ell_\infty)$ bound `⟪u, v⟫ ≤ ‖WithLp.toLp 1 u.ofLp‖ * ‖v.ofLp‖`. -/
theorem inner_le_l1Norm_mul_linfNorm {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, v⟫ ≤ ‖WithLp.toLp 1 u.ofLp‖ * ‖v.ofLp‖ :=
  (le_abs_self _).trans (abs_inner_le_l1Norm_mul_linfNorm u v)

end EuclideanBridges

/-! ### Constraint Sets, Modified Saddle Lagrangian, and Dual Infeasibility -/

section SaddleAndConstraintSets

/-- Truncated primal simplex `Δ = {x ∈ ℝⁿ : x ≥ 0, ∑ j, x j ≤ ξ}` for primal subproblems. -/
def primalSimplex (n : ℕ) (ξ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ ξ}

lemma primalSimplex_def (n : ℕ) (ξ : ℝ) :
    primalSimplex n ξ = {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ ξ} := rfl

@[simp, grind =] lemma mem_primalSimplex_iff {n : ℕ} {ξ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ primalSimplex n ξ ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ ξ := Iff.rfl

/-- For `0 ≤ ξ`, the zero vector belongs to `primalSimplex n ξ`. -/
theorem zero_mem_primalSimplex (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ primalSimplex n ξ := by simp [hξ]

/-- For `0 ≤ ξ`, `EuclideanSpace.single j ξ` belongs to `primalSimplex n ξ`. -/
theorem single_mem_primalSimplex {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) (j : Fin n) :
    EuclideanSpace.single j ξ ∈ primalSimplex n ξ := by
  refine ⟨fun k ↦ ?_, by simp⟩
  rw [PiLp.ofLp_single, Pi.single_apply]; split_ifs <;> linarith

/-- For `0 ≤ ξ`, `primalSimplex n ξ` is nonempty. -/
theorem primalSimplex_nonempty (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) : (primalSimplex n ξ).Nonempty :=
  ⟨0, zero_mem_primalSimplex n hξ⟩

/-- Convexity of `primalSimplex n ξ`. -/
theorem convex_primalSimplex (n : ℕ) (ξ : ℝ) : Convex ℝ (primalSimplex n ξ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  calc ∑ j, (a • x + b • y) j
      = a * ∑ j, x j + b * ∑ j, y j := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * ξ + b * ξ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = (a + b) * ξ := (add_mul a b ξ).symm
    _ = ξ := by rw [hab, one_mul]

/-- Closedness of `primalSimplex n ξ`. -/
theorem isClosed_primalSimplex (n : ℕ) (ξ : ℝ) : IsClosed (primalSimplex n ξ) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ j, 0 ≤ x j} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun j : Fin n ↦
      isClosed_le (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j, x j) := by fun_prop
  exact h1.inter (isClosed_le hsum continuous_const)

/-- Any point `r ∈ primalSimplex n ξ` satisfies `‖WithLp.toLp 1 r.ofLp‖ ≤ ξ`. -/
theorem l1Norm_le_of_mem_primalSimplex {n : ℕ} {ξ : ℝ} {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ primalSimplex n ξ) : ‖WithLp.toLp 1 r.ofLp‖ ≤ ξ := by
  rw [l1Norm_toLp_ofLp, Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hr.1 j)]; exact hr.2

/-- For `0 ≤ ξ` and `r ∈ primalSimplex n ξ`, `‖r‖ ^ 2 ≤ ξ ^ 2`. -/
theorem norm_sq_le_of_mem_primalSimplex {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ primalSimplex n ξ) : ‖r‖ ^ 2 ≤ ξ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have coord_le : ∀ j : Fin n, r j ≤ ξ := fun j ↦
    (Finset.single_le_sum (fun k _ ↦ hr.1 k) (Finset.mem_univ j)).trans hr.2
  calc ∑ j, ‖r j‖ ^ 2
      = ∑ j, r j * r j := Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    _ ≤ ∑ j, r j * ξ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (coord_le j) (hr.1 j)
    _ = (∑ j, r j) * ξ := (Finset.sum_mul _ _ _).symm
    _ ≤ ξ * ξ := mul_le_mul_of_nonneg_right hr.2 hξ
    _ = ξ ^ 2 := (sq ξ).symm

/-- For `0 ≤ ξ` and `r ∈ primalSimplex n ξ`, `‖r‖ ≤ ξ`. -/
theorem norm_le_of_mem_primalSimplex {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ primalSimplex n ξ) : ‖r‖ ≤ ξ :=
  (abs_le_of_sq_le_sq' (norm_sq_le_of_mem_primalSimplex hξ hr) hξ).2

/-- Compactness of `primalSimplex n ξ`. -/
theorem isCompact_primalSimplex (n : ℕ) (ξ : ℝ) : IsCompact (primalSimplex n ξ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_primalSimplex n ξ) <|
    isBounded_iff_forall_norm_le.mpr ⟨max ξ 0, fun _ hr ↦
      norm_le_of_mem_primalSimplex (le_max_right ξ 0) ⟨hr.1, hr.2.trans (le_max_left ξ 0)⟩⟩

/-- Completeness of `primalSimplex n ξ`. -/
theorem isComplete_primalSimplex (n : ℕ) (ξ : ℝ) : IsComplete (primalSimplex n ξ) :=
  (isClosed_primalSimplex n ξ).isComplete

/-- Dual box constraint set `Γ = [-η, η]ᵐ` for dual subproblems. -/
def dualBox (m : ℕ) (η : ℝ) : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i, |y i| ≤ η}

lemma dualBox_def (m : ℕ) (η : ℝ) : dualBox m η = {y | ∀ i, |y i| ≤ η} := rfl

@[simp, grind =] lemma mem_dualBox_iff {m : ℕ} {η : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ dualBox m η ↔ ∀ i, |y i| ≤ η := Iff.rfl

/-- Membership in `dualBox m η` is equivalent to `-η ≤ y i ∧ y i ≤ η` for every coordinate `i`. -/
theorem mem_dualBox_iff_Icc {m : ℕ} {η : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ dualBox m η ↔ ∀ i, -η ≤ y i ∧ y i ≤ η := forall_congr' fun _ ↦ abs_le

/-- For `0 ≤ η`, membership in `dualBox m η` is equivalent to `‖y.ofLp‖ ≤ η`. -/
theorem mem_dualBox_iff_linfNorm_le {m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {y : EuclideanSpace ℝ (Fin m)} : y ∈ dualBox m η ↔ ‖y.ofLp‖ ≤ η :=
  (linfNorm_ofLp_le_iff y hη).symm

/-- For `0 ≤ η`, the zero vector belongs to `dualBox m η`. -/
theorem zero_mem_dualBox (m : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ dualBox m η := by simp [hη]

/-- For `0 ≤ η`, `dualBox m η` is nonempty. -/
theorem dualBox_nonempty (m : ℕ) {η : ℝ} (hη : 0 ≤ η) : (dualBox m η).Nonempty :=
  ⟨0, zero_mem_dualBox m hη⟩

/-- Convexity of `dualBox m η`. -/
theorem convex_dualBox (m : ℕ) (η : ℝ) : Convex ℝ (dualBox m η) := by
  intro x hx y hy a b ha hb hab i
  calc |(a • x + b • y) i|
      ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * η + b * η :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * η := (add_mul a b η).symm
    _ = η := by rw [hab, one_mul]

/-- Closedness of `dualBox m η`. -/
theorem isClosed_dualBox (m : ℕ) (η : ℝ) : IsClosed (dualBox m η) := by
  rw [dualBox_def, Set.ofPred_forall]
  exact isClosed_iInter fun i : Fin m ↦
    isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin m) ↦ η)

/-- For `0 ≤ η` and `s ∈ dualBox m η`, `‖s‖ ^ 2 ≤ (m : ℝ) * η ^ 2`. -/
theorem norm_sq_le_of_mem_dualBox {m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {s : EuclideanSpace ℝ (Fin m)} (hs : s ∈ dualBox m η) : ‖s‖ ^ 2 ≤ (m : ℝ) * η ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin m, ‖s i‖ ^ 2
      ≤ ∑ _i : Fin m, η ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq.mpr ((hs i).trans_eq (abs_of_nonneg hη).symm)
    _ = (m : ℝ) * η ^ 2 := by simp

/-- For `0 ≤ η` and `s ∈ dualBox m η`, `‖s‖ ≤ Real.sqrt m * η`. -/
theorem norm_le_of_mem_dualBox {m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {s : EuclideanSpace ℝ (Fin m)} (hs : s ∈ dualBox m η) : ‖s‖ ≤ Real.sqrt m * η := by
  have hsq := Real.sqrt_le_sqrt (norm_sq_le_of_mem_dualBox hη hs)
  rwa [Real.sqrt_sq (norm_nonneg s), Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hη] at hsq

/-- Compactness of `dualBox m η`. -/
theorem isCompact_dualBox (m : ℕ) (η : ℝ) : IsCompact (dualBox m η) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_dualBox m η) <|
    isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt m * max η 0, fun _ hs ↦
      norm_le_of_mem_dualBox (le_max_right η 0) fun i ↦ (hs i).trans (le_max_left η 0)⟩

/-- Completeness of `dualBox m η`. -/
theorem isComplete_dualBox (m : ℕ) (η : ℝ) : IsComplete (dualBox m η) :=
  (isClosed_dualBox m η).isComplete

/-- Modified linear programming saddle-point Lagrangian `𝓛(x, y) = ⟪c, x⟫ + ⟪y, b - A x⟫`. -/
noncomputable def saddleLagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪c, x⟫ + ⟪y, b - Matrix.toEuclideanLin A x⟫

lemma saddleLagrangian_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    saddleLagrangian A b c x y = ⟪c, x⟫ + ⟪y, b - Matrix.toEuclideanLin A x⟫ := rfl

/-- Dual-slack rearrangement `saddleLagrangian A b c x y = ⟪c - Aᵀ y, x⟫ + ⟪b, y⟫`. -/
theorem saddleLagrangian_eq_dual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    saddleLagrangian A b c x y = ⟪c - Matrix.toEuclideanLin Aᵀ y, x⟫ + ⟪b, y⟫ := by
  rw [saddleLagrangian_def, inner_sub_right, inner_toEuclideanLin_right, inner_sub_left,
    real_inner_comm y b]; ring

/-- At any primal feasible vector `x`, `saddleLagrangian A b c x y = ⟪c, x⟫`. -/
theorem saddleLagrangian_eq_of_isPrimalFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c x : EuclideanSpace ℝ (Fin n)}
    (hx : LinearProgramming.IsPrimalFeasible A b.ofLp x.ofLp) (y : EuclideanSpace ℝ (Fin m)) :
    saddleLagrangian A b c x y = ⟪c, x⟫ := by
  have hAx : Matrix.toEuclideanLin A x = b := by ext i; exact congrFun hx.mulVec_eq i
  simp [saddleLagrangian_def, hAx]

/-- Any primal-dual optimal LP pair `(xStar, yStar)` satisfies the saddle-point inequalities
`𝓛(xStar, y) ≤ 𝓛(xStar, yStar) ≤ 𝓛(x, yStar)` on `primalSimplex n ξ × dualBox m η`. -/
theorem saddleLagrangian_saddle_ineq_of_optimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c xStar : EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)} (ξ η : ℝ)
    (hxOpt : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyOpt : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp) :
    (∀ y ∈ dualBox m η,
        saddleLagrangian A b c xStar y ≤ saddleLagrangian A b c xStar yStar) ∧
      (∀ x ∈ primalSimplex n ξ,
        saddleLagrangian A b c xStar yStar ≤ saddleLagrangian A b c x yStar) := by
  obtain ⟨y', hy', hEq'⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxOpt
  have hgap : ⟪c, xStar⟫ = ⟪b, yStar⟫ := by
    rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct]
    exact le_antisymm (hEq'.symm.trans_le (hyOpt.dotProduct_le hy'))
      (LinearProgramming.weak_duality hxOpt.isPrimalFeasible hyOpt.isDualFeasible)
  refine ⟨fun y _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [saddleLagrangian_eq_of_isPrimalFeasible hxOpt.isPrimalFeasible y,
      saddleLagrangian_eq_of_isPrimalFeasible hxOpt.isPrimalFeasible yStar]
  · rw [saddleLagrangian_eq_of_isPrimalFeasible hxOpt.isPrimalFeasible yStar, hgap,
      saddleLagrangian_eq_dual]
    have hnonneg : 0 ≤ ⟪c - Matrix.toEuclideanLin Aᵀ yStar, x⟫ := by
      rw [real_inner_eq_dotProduct, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hyOpt.isDualFeasible.le j))
        (hx.1 j)
    linarith

/-- If `(xStar, yStar)` is a primal-dual optimal LP pair in `primalSimplex n ξ × dualBox m η`,
it attains the saddle-point maximum over `dualBox m η` and minimum over `primalSimplex n ξ`. -/
theorem isGreatest_and_isLeast_saddleLagrangian_of_optimal {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)} {ξ η : ℝ}
    (hxOpt : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyOpt : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hxMem : xStar ∈ primalSimplex n ξ) (hyMem : yStar ∈ dualBox m η) :
    IsGreatest ((fun y ↦ saddleLagrangian A b c xStar y) '' dualBox m η)
        (saddleLagrangian A b c xStar yStar) ∧
      IsLeast ((fun x ↦ saddleLagrangian A b c x yStar) '' primalSimplex n ξ)
        (saddleLagrangian A b c xStar yStar) := by
  obtain ⟨hmax, hmin⟩ := saddleLagrangian_saddle_ineq_of_optimal ξ η hxOpt hyOpt
  exact ⟨⟨⟨yStar, hyMem, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩,
    ⟨⟨xStar, hxMem, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩⟩

/-- Dual infeasibility measure `l = max(0, max_j (Aᵀ y - c)_j)` of a dual vector `y`. -/
noncomputable def dualInfeasibility {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Finset.univ.fold max 0 (fun j ↦ (Matrix.toEuclideanLin Aᵀ y - c) j)

lemma dualInfeasibility_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    dualInfeasibility A c y =
      Finset.univ.fold max 0 (fun j ↦ (Matrix.toEuclideanLin Aᵀ y - c) j) := rfl

lemma dualInfeasibility_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {t : ℝ} :
    dualInfeasibility A c y ≤ t ↔ 0 ≤ t ∧ ∀ j, (Matrix.toEuclideanLin Aᵀ y - c) j ≤ t := by
  simpa [dualInfeasibility_def] using
    (Finset.fold_max_le (s := Finset.univ) (b := (0 : ℝ))
      (f := fun j ↦ (Matrix.toEuclideanLin Aᵀ y - c) j) t)

/-- The dual infeasibility `dualInfeasibility A c y` is always nonnegative. -/
theorem dualInfeasibility_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ dualInfeasibility A c y := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

/-- Every dual constraint violation `(Aᵀ y - c) j` is at most `dualInfeasibility A c y`. -/
theorem le_dualInfeasibility {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (Matrix.toEuclideanLin Aᵀ y - c) j ≤ dualInfeasibility A c y :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)

/-- Shifted dual feasibility `(Aᵀ *ᵥ y.ofLp) j ≤ c j + dualInfeasibility A c y` for every `j`. -/
theorem mulVec_transpose_le_add_dualInfeasibility {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (Aᵀ *ᵥ y.ofLp) j ≤ c j + dualInfeasibility A c y := by
  have h := le_dualInfeasibility A c y j
  change (Aᵀ *ᵥ y.ofLp) j - c j ≤ dualInfeasibility A c y at h; linarith

/-- For `[NeZero n]`, `dualInfeasibility A c y` equals
`max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (Aᵀ y - c) j))`. -/
theorem dualInfeasibility_eq_max_sup' {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    dualInfeasibility A c y =
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (Matrix.toEuclideanLin Aᵀ y - c) j)) :=
  le_antisymm
    (dualInfeasibility_le_iff.mpr ⟨le_max_left _ _, fun j ↦
      (Finset.le_sup' (fun k ↦ (Matrix.toEuclideanLin Aᵀ y - c) k) (Finset.mem_univ j)).trans
        (le_max_right _ _)⟩)
    (max_le (dualInfeasibility_nonneg A c y)
      (Finset.sup'_le _ _ fun j _ ↦ le_dualInfeasibility A c y j))

/-- `dualInfeasibility A c y = 0` if and only if `y` is dual feasible for `(A, c)`. -/
theorem dualInfeasibility_eq_zero_iff_isDualFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    dualInfeasibility A c y = 0 ↔ LinearProgramming.IsDualFeasible A c.ofLp y.ofLp := by
  rw [le_antisymm_iff, and_iff_left (dualInfeasibility_nonneg A c y), dualInfeasibility_le_iff,
    and_iff_right le_rfl, LinearProgramming.isDualFeasible_iff]
  exact forall_congr' fun j ↦ sub_nonpos

end SaddleAndConstraintSets

/-! ### Unperturbed FWLP Algorithm and Closed-Form Frank-Wolfe Oracles -/

section FWLP

/-- Three-valued real sign function (`1` on `(0, ∞)`, `-1` on `(-∞, 0)`, `0` at `0`). -/
noncomputable def realSign (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

lemma realSign_def (t : ℝ) : realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := rfl

@[simp] lemma realSign_zero : realSign 0 = 0 := by simp [realSign]

private lemma abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rw [realSign_def]; split_ifs <;> norm_num

private lemma realSign_mul_self (t : ℝ) : realSign t * t = |t| := by
  rw [realSign_def]; split_ifs with hpos hneg
  · rw [one_mul, abs_of_pos hpos]
  · rw [neg_one_mul, abs_of_neg hneg]
  · simp [le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)]

/-- Coordinatewise sign vector on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def signVec {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ realSign (u i))

lemma signVec_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    signVec u = WithLp.toLp 2 (fun i ↦ realSign (u i)) := rfl

@[simp, grind =] lemma signVec_apply {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    signVec u i = realSign (u i) := rfl

/-- Pairing `signVec u` with `u` yields the $\ell_1$ norm `‖WithLp.toLp 1 u.ofLp‖`. -/
theorem inner_signVec_self {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ⟪signVec u, u⟫ = ‖WithLp.toLp 1 u.ofLp‖ := by
  rw [real_inner_eq_dotProduct, dotProduct, l1Norm_toLp_ofLp]
  exact Finset.sum_congr rfl fun i _ ↦ realSign_mul_self (u i)

/-- For `0 ≤ η`, scaling `signVec u` by `η` produces a vector in `dualBox m η`. -/
theorem smul_signVec_mem_dualBox {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (u : EuclideanSpace ℝ (Fin m)) :
    η • signVec u ∈ dualBox m η := fun i ↦ by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hη, signVec_apply]
  exact mul_le_of_le_one_right hη (abs_realSign_le_one (u i))

/-- Coordinate index attaining the minimum entry of `g : EuclideanSpace ℝ (Fin n)` for `[NeZero n]`.
-/
noncomputable def fwlpMinIndex {n : ℕ} [NeZero n] (g : EuclideanSpace ℝ (Fin n)) : Fin n :=
  (Finset.exists_min_image Finset.univ (fun t ↦ g t) Finset.univ_nonempty).choose

lemma fwlpMinIndex_def {n : ℕ} [NeZero n] (g : EuclideanSpace ℝ (Fin n)) :
    fwlpMinIndex g =
      (Finset.exists_min_image Finset.univ (fun t ↦ g t) Finset.univ_nonempty).choose := rfl

/-- `g (fwlpMinIndex g)` minimizes `g t` over all `t : Fin n`. -/
theorem fwlpMinIndex_le {n : ℕ} [NeZero n] (g : EuclideanSpace ℝ (Fin n)) (t : Fin n) :
    g (fwlpMinIndex g) ≤ g t :=
  (Finset.exists_min_image Finset.univ (fun s ↦ g s) Finset.univ_nonempty).choose_spec.2
    t (Finset.mem_univ t)

/-- Closed-form primal Frank-Wolfe vertex oracle over `primalSimplex n ξ`. -/
noncomputable def fwlpPrimalAtom {n : ℕ} [NeZero n] (ξ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if 0 ≤ g (fwlpMinIndex g) then 0 else EuclideanSpace.single (fwlpMinIndex g) ξ

lemma fwlpPrimalAtom_def {n : ℕ} [NeZero n] (ξ : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    fwlpPrimalAtom ξ g =
      if 0 ≤ g (fwlpMinIndex g) then 0 else EuclideanSpace.single (fwlpMinIndex g) ξ := rfl

/-- For `0 ≤ ξ`, `fwlpPrimalAtom ξ g` belongs to `primalSimplex n ξ`. -/
theorem fwlpPrimalAtom_mem {n : ℕ} [NeZero n] {ξ : ℝ} (hξ : 0 ≤ ξ)
    (g : EuclideanSpace ℝ (Fin n)) : fwlpPrimalAtom ξ g ∈ primalSimplex n ξ := by
  rw [fwlpPrimalAtom_def]; split_ifs
  · exact zero_mem_primalSimplex n hξ
  · exact single_mem_primalSimplex hξ (fwlpMinIndex g)

/-- Exact optimal value `⟪g, fwlpPrimalAtom ξ g⟫ = min 0 (ξ * g (fwlpMinIndex g))` for `0 ≤ ξ`. -/
theorem inner_fwlpPrimalAtom_eq_min {n : ℕ} [NeZero n] {ξ : ℝ} (hξ : 0 ≤ ξ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ⟪g, fwlpPrimalAtom ξ g⟫ = min 0 (ξ * g (fwlpMinIndex g)) := by
  rw [fwlpPrimalAtom_def]; split_ifs with hg
  · rw [inner_zero_right, eq_comm, min_eq_left (mul_nonneg hξ hg)]
  · have hg' : g (fwlpMinIndex g) < 0 := not_le.mp hg
    have hsingle : ⟪g, EuclideanSpace.single (fwlpMinIndex g) ξ⟫ = ξ * g (fwlpMinIndex g) := by
      simp [real_inner_eq_dotProduct, dotProduct, mul_comm]
    rw [hsingle, eq_comm, min_eq_right (mul_nonpos_of_nonneg_of_nonpos hξ hg'.le)]

/-- Closed-form primal Frank-Wolfe oracle theorem: for `0 ≤ ξ`, `fwlpPrimalAtom ξ g` minimizes the
linear objective `r ↦ ⟪g, r⟫` over `primalSimplex n ξ`. -/
theorem isMinOn_fwlpPrimalAtom {n : ℕ} [NeZero n] {ξ : ℝ} (hξ : 0 ≤ ξ)
    (g : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun r ↦ ⟪g, r⟫) (primalSimplex n ξ) (fwlpPrimalAtom ξ g) := by
  intro r hr
  change ⟪g, fwlpPrimalAtom ξ g⟫ ≤ ⟪g, r⟫
  rw [inner_fwlpPrimalAtom_eq_min hξ g, real_inner_eq_dotProduct, dotProduct]
  have hsum_le : g (fwlpMinIndex g) * ∑ j, r j ≤ ∑ j, g j * r j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (fwlpMinIndex_le g j) (hr.1 j)
  rcases le_or_gt 0 (g (fwlpMinIndex g)) with hg | hg
  · exact (min_le_left _ _).trans
      ((mul_nonneg hg (Finset.sum_nonneg fun j _ ↦ hr.1 j)).trans hsum_le)
  · refine (min_le_right _ _).trans (le_trans ?_ hsum_le)
    rw [mul_comm ξ]; exact mul_le_mul_of_nonpos_left hr.2 hg.le

/-- Closed-form dual Frank-Wolfe vertex oracle `η • signVec u` over `dualBox m η`. -/
noncomputable def fwlpDualAtom {m : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := η • signVec u

lemma fwlpDualAtom_def {m : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    fwlpDualAtom η u = η • signVec u := rfl

/-- For `0 ≤ η`, `fwlpDualAtom η u` belongs to `dualBox m η`. -/
theorem fwlpDualAtom_mem {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (u : EuclideanSpace ℝ (Fin m)) :
    fwlpDualAtom η u ∈ dualBox m η := smul_signVec_mem_dualBox hη u

/-- Exact dual oracle value `⟪u, fwlpDualAtom η u⟫ = η * ‖WithLp.toLp 1 u.ofLp‖`. -/
theorem inner_fwlpDualAtom {m : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪u, fwlpDualAtom η u⟫ = η * ‖WithLp.toLp 1 u.ofLp‖ := by
  rw [fwlpDualAtom_def, real_inner_smul_right, real_inner_comm, inner_signVec_self]

/-- Closed-form dual Frank-Wolfe oracle theorem: for `0 ≤ η`, `fwlpDualAtom η u` maximizes the
linear objective `s ↦ ⟪u, s⟫` over `dualBox m η`. -/
theorem isMaxOn_fwlpDualAtom {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (u : EuclideanSpace ℝ (Fin m)) :
    IsMaxOn (fun s ↦ ⟪u, s⟫) (dualBox m η) (fwlpDualAtom η u) := by
  intro s hs
  change ⟪u, s⟫ ≤ ⟪u, fwlpDualAtom η u⟫
  rw [inner_fwlpDualAtom]
  have hlinf : ‖s.ofLp‖ ≤ η := (mem_dualBox_iff_linfNorm_le hη).mp hs
  calc ⟪u, s⟫
      ≤ ‖WithLp.toLp 1 u.ofLp‖ * ‖s.ofLp‖ := inner_le_l1Norm_mul_linfNorm u s
    _ ≤ ‖WithLp.toLp 1 u.ofLp‖ * η := mul_le_mul_of_nonneg_left hlinf (norm_nonneg _)
    _ = η * ‖WithLp.toLp 1 u.ofLp‖ := mul_comm _ _

section FWLPSeq

variable {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ η : ℝ)

/-- One iteration of the unperturbed FWLP algorithm at step index `k : ℕ`. -/
noncomputable def fwlpStep (k : ℕ)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let rNext := fwlpPrimalAtom ξ (c - Matrix.toEuclideanLin Aᵀ st.2)
  let xNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.1 + (1 / ((k : ℝ) + 1)) • rNext
  let sNext := fwlpDualAtom η (b - Matrix.toEuclideanLin A xNext)
  let yNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.2 + (1 / ((k : ℝ) + 1)) • sNext
  (xNext, yNext)

lemma fwlpStep_def (k : ℕ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    fwlpStep A b c ξ η k st =
      let rNext := fwlpPrimalAtom ξ (c - Matrix.toEuclideanLin Aᵀ st.2)
      let xNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.1 + (1 / ((k : ℝ) + 1)) • rNext
      let sNext := fwlpDualAtom η (b - Matrix.toEuclideanLin A xNext)
      let yNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.2 + (1 / ((k : ℝ) + 1)) • sNext
      (xNext, yNext) := rfl

/-- Explicit primal branch formula for `fwlpStep` matching the closed-form pseudocode update. -/
theorem fwlpStep_fst_eq_ite (k : ℕ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (fwlpStep A b c ξ η k st).1 =
      let i := fwlpMinIndex (c - Matrix.toEuclideanLin Aᵀ st.2)
      if 0 ≤ (c - Matrix.toEuclideanLin Aᵀ st.2) i then
        ((k : ℝ) / ((k : ℝ) + 1)) • st.1
      else
        ((k : ℝ) / ((k : ℝ) + 1)) • st.1 +
          (ξ / ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ) := by
  dsimp only [fwlpStep, fwlpPrimalAtom]; split_ifs
  · simp
  · congr 1; ext j; simp [div_eq_mul_inv, mul_comm]

/-- Explicit dual sign-step formula for `fwlpStep`. -/
theorem fwlpStep_snd_eq (k : ℕ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (fwlpStep A b c ξ η k st).2 =
      ((k : ℝ) / ((k : ℝ) + 1)) • st.2 +
        (η / ((k : ℝ) + 1)) • signVec (b - Matrix.toEuclideanLin A (fwlpStep A b c ξ η k st).1) :=
  by dsimp only [fwlpStep, fwlpDualAtom]; rw [smul_smul, one_div_mul_eq_div]

/-- Initial `k = 0` FWLP step producing `(x₁, y₁) = (r₁, s₁)` from starting vectors `(x₀, y₀)`. -/
noncomputable def fwlpInitFrom (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := fwlpStep A b c ξ η 0 (x₀, y₀)

lemma fwlpInitFrom_def (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) :
    fwlpInitFrom A b c ξ η x₀ y₀ = fwlpStep A b c ξ η 0 (x₀, y₀) := rfl

@[simp] lemma fwlpInitFrom_eq_atoms (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    fwlpInitFrom A b c ξ η x₀ y₀ =
      let r₁ := fwlpPrimalAtom ξ (c - Matrix.toEuclideanLin Aᵀ y₀)
      (r₁, fwlpDualAtom η (b - Matrix.toEuclideanLin A r₁)) := by simp [fwlpInitFrom, fwlpStep]

/-- Canonical `1`-indexed FWLP iterate sequence starting from `(x₁, y₁)` at `k = 1`. -/
noncomputable def fwlpState (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0 => (x₁, y₁)
  | 1 => (x₁, y₁)
  | k + 2 => fwlpStep A b c ξ η (k + 1) (fwlpState x₁ y₁ (k + 1))

@[simp] lemma fwlpState_one (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    fwlpState A b c ξ η x₁ y₁ 1 = (x₁, y₁) := rfl

end FWLPSeq

/-- For `0 ≤ ξ` and `0 ≤ η`, `fwlpInitFrom` maps any starting pair into
`primalSimplex n ξ × dualBox m η`. -/
theorem fwlpInitFrom_mem {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) {ξ η : ℝ} (hξ : 0 ≤ ξ)
    (hη : 0 ≤ η) (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) :
    (fwlpInitFrom A b c ξ η x₀ y₀).1 ∈ primalSimplex n ξ ∧
      (fwlpInitFrom A b c ξ η x₀ y₀).2 ∈ dualBox m η := by
  rw [fwlpInitFrom_eq_atoms]; exact ⟨fwlpPrimalAtom_mem hξ _, fwlpDualAtom_mem hη _⟩

/-- For `1 ≤ k`, `fwlpState` advances by `fwlpStep` at step `k`. -/
theorem fwlpState_succ_eq {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)} {k : ℕ} (hk : 1 ≤ k) :
    fwlpState A b c ξ η x₁ y₁ (k + 1) = fwlpStep A b c ξ η k (fwlpState A b c ξ η x₁ y₁ k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private lemma step_weights_nonneg (k : ℕ) :
    0 ≤ (k : ℝ) / ((k : ℝ) + 1) ∧ 0 ≤ 1 / ((k : ℝ) + 1) ∧
      (k : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 1 :=
  ⟨by positivity, by positivity, by rw [← add_div, div_self (by positivity)]⟩

/-- Nonnegativity invariant for primal FWLP iterates for all `1 ≤ k`. -/
theorem fwlpState_fst_nonneg {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} (hξ : 0 ≤ ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : ∀ j, 0 ≤ x₁ j)
    {y₁ : EuclideanSpace ℝ (Fin m)} {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    0 ≤ (fwlpState A b c ξ η x₁ y₁ k).1 j := by
  induction k, hk using Nat.le_induction with
  | base => exact hx₁ j
  | succ k hk ih =>
    rw [fwlpState_succ_eq hk]; obtain ⟨hw1, hw2, -⟩ := step_weights_nonneg k
    have hr := (fwlpPrimalAtom_mem hξ
      (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ k).2)).1 j
    dsimp only [fwlpStep]; exact add_nonneg (mul_nonneg hw1 ih) (mul_nonneg hw2 hr)

/-- Primal-simplex invariance for FWLP iterates when `x₁ ∈ primalSimplex n ξ` and `0 ≤ ξ`. -/
theorem fwlpState_fst_mem_primalSimplex {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} (hξ : 0 ≤ ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ primalSimplex n ξ)
    {y₁ : EuclideanSpace ℝ (Fin m)} {k : ℕ} (hk : 1 ≤ k) :
    (fwlpState A b c ξ η x₁ y₁ k).1 ∈ primalSimplex n ξ := by
  induction k, hk using Nat.le_induction with
  | base => exact hx₁
  | succ k hk ih =>
    rw [fwlpState_succ_eq hk]; obtain ⟨hw1, hw2, hwsum⟩ := step_weights_nonneg k
    exact convex_primalSimplex n ξ ih (fwlpPrimalAtom_mem hξ _) hw1 hw2 hwsum

/-- Dual-box invariance for FWLP iterates when `y₁ ∈ dualBox m η` and `0 ≤ η`. -/
theorem fwlpState_snd_mem_dualBox {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} (hη : 0 ≤ η)
    {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}
    (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    (fwlpState A b c ξ η x₁ y₁ k).2 ∈ dualBox m η := by
  induction k, hk using Nat.le_induction with
  | base => exact hy₁
  | succ k hk ih =>
    rw [fwlpState_succ_eq hk]; obtain ⟨hw1, hw2, hwsum⟩ := step_weights_nonneg k
    exact convex_dualBox m η ih (fwlpDualAtom_mem hη _) hw1 hw2 hwsum

end FWLP

/-! ### Perturbed FWLP-P Projections and Regularized Subproblems -/

section FWLPPProjections

/-- Euclidean metric projection onto `primalSimplex n ξ` for `0 ≤ ξ`. -/
noncomputable def projPrimalSimplex {n : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection (primalSimplex n ξ) (primalSimplex_nonempty n hξ)
    (isComplete_primalSimplex n ξ) (convex_primalSimplex n ξ) z

lemma projPrimalSimplex_def {n : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ) (z : EuclideanSpace ℝ (Fin n)) :
    projPrimalSimplex ξ hξ z =
      GameTheory.hilbertProjection (primalSimplex n ξ) (primalSimplex_nonempty n hξ)
        (isComplete_primalSimplex n ξ) (convex_primalSimplex n ξ) z := rfl

/-- Every projected point `projPrimalSimplex ξ hξ z` belongs to `primalSimplex n ξ`. -/
theorem projPrimalSimplex_mem {n : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ) (z : EuclideanSpace ℝ (Fin n)) :
    projPrimalSimplex ξ hξ z ∈ primalSimplex n ξ := GameTheory.hilbertProjection_mem _ _ _ _ z

/-- Obtuse-angle variational inequality for `projPrimalSimplex`. -/
theorem inner_sub_projPrimalSimplex_le_zero {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    (z : EuclideanSpace ℝ (Fin n)) {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ primalSimplex n ξ) :
    ⟪z - projPrimalSimplex ξ hξ z, r - projPrimalSimplex ξ hξ z⟫ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero _ _ _ z hr

/-- Variational characterization of `projPrimalSimplex`. -/
theorem eq_projPrimalSimplex_iff {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {z p : EuclideanSpace ℝ (Fin n)} :
    p = projPrimalSimplex ξ hξ z ↔
      p ∈ primalSimplex n ξ ∧ ∀ r ∈ primalSimplex n ξ, ⟪z - p, r - p⟫ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff _ _ _

/-- `projPrimalSimplex ξ hξ` is `1`-Lipschitz continuous. -/
theorem lipschitzWith_one_projPrimalSimplex {n : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ) :
    LipschitzWith 1 (projPrimalSimplex (n := n) ξ hξ) :=
  GameTheory.lipschitzWith_one_hilbertProjection (primalSimplex n ξ)
    (primalSimplex_nonempty n hξ) (isComplete_primalSimplex n ξ) (convex_primalSimplex n ξ)

/-- Non-expansiveness bound `‖projPrimalSimplex z₁ - projPrimalSimplex z₂‖ ≤ ‖z₁ - z₂‖`. -/
theorem norm_projPrimalSimplex_sub_le {n : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    ‖projPrimalSimplex ξ hξ z₁ - projPrimalSimplex ξ hξ z₂‖ ≤ ‖z₁ - z₂‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_projPrimalSimplex ξ hξ).dist_le_mul z₁ z₂

/-- Euclidean metric projection onto `dualBox m η` for `0 ≤ η`. -/
noncomputable def projDualBox {m : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  GameTheory.hilbertProjection (dualBox m η) (dualBox_nonempty m hη)
    (isComplete_dualBox m η) (convex_dualBox m η) z

lemma projDualBox_def {m : ℕ} (η : ℝ) (hη : 0 ≤ η) (z : EuclideanSpace ℝ (Fin m)) :
    projDualBox η hη z =
      GameTheory.hilbertProjection (dualBox m η) (dualBox_nonempty m hη)
        (isComplete_dualBox m η) (convex_dualBox m η) z := rfl

/-- Every projected point `projDualBox η hη z` belongs to `dualBox m η`. -/
theorem projDualBox_mem {m : ℕ} (η : ℝ) (hη : 0 ≤ η) (z : EuclideanSpace ℝ (Fin m)) :
    projDualBox η hη z ∈ dualBox m η := GameTheory.hilbertProjection_mem _ _ _ _ z

/-- Obtuse-angle variational inequality for `projDualBox`. -/
theorem inner_sub_projDualBox_le_zero {m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (z : EuclideanSpace ℝ (Fin m)) {s : EuclideanSpace ℝ (Fin m)} (hs : s ∈ dualBox m η) :
    ⟪z - projDualBox η hη z, s - projDualBox η hη z⟫ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero _ _ _ z hs

/-- Variational characterization of `projDualBox`. -/
theorem eq_projDualBox_iff {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {z p : EuclideanSpace ℝ (Fin m)} :
    p = projDualBox η hη z ↔ p ∈ dualBox m η ∧ ∀ s ∈ dualBox m η, ⟪z - p, s - p⟫ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff _ _ _

/-- `projDualBox η hη` is `1`-Lipschitz continuous. -/
theorem lipschitzWith_one_projDualBox {m : ℕ} (η : ℝ) (hη : 0 ≤ η) :
    LipschitzWith 1 (projDualBox (m := m) η hη) :=
  GameTheory.lipschitzWith_one_hilbertProjection (dualBox m η)
    (dualBox_nonempty m hη) (isComplete_dualBox m η) (convex_dualBox m η)

/-- Non-expansiveness bound `‖projDualBox z₁ - projDualBox z₂‖ ≤ ‖z₁ - z₂‖`. -/
theorem norm_projDualBox_sub_le {m : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (z₁ z₂ : EuclideanSpace ℝ (Fin m)) :
    ‖projDualBox η hη z₁ - projDualBox η hη z₂‖ ≤ ‖z₁ - z₂‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_projDualBox η hη).dist_le_mul z₁ z₂

/-- Closed-form coordinatewise formula for Euclidean projection onto `[-η, η]ᵐ`:
`projDualBox η hη z i = max (-η) (min η (z i))`. -/
@[simp, grind =] theorem projDualBox_apply {m : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    projDualBox η hη z i = max (-η) (min η (z i)) := by
  let p : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ max (-η) (min η (z j)))
  suffices hp : p = projDualBox η hη z by rw [← hp]
  rw [eq_projDualBox_iff hη]
  refine ⟨fun j ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    fun s hs ↦ ?_⟩
  rw [real_inner_eq_dotProduct, dotProduct]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp (hs j)
  change (z j - max (-η) (min η (z j))) * (s j - max (-η) (min η (z j))) ≤ 0
  rcases lt_or_ge (z j) (-η) with hlt | hge
  · rw [min_eq_right (by linarith), max_eq_left hlt.le]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rcases le_or_gt (z j) η with hle | hgt
    · rw [min_eq_right hle, max_eq_right hge, sub_self, zero_mul]
    · rw [min_eq_left hgt.le, max_eq_right (by linarith)]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- Regularized primal subproblem objective `⟪c - Aᵀ y, r⟫ + ‖r‖ ^ 2 / (2 * √k)` of FWLP-P. -/
noncomputable def fwlppPrimalSubObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪c - Matrix.toEuclideanLin Aᵀ y, r⟫ + ‖r‖ ^ 2 / (2 * Real.sqrt k)

lemma fwlppPrimalSubObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (r : EuclideanSpace ℝ (Fin n)) :
    fwlppPrimalSubObj A c y k r =
      ⟪c - Matrix.toEuclideanLin Aᵀ y, r⟫ + ‖r‖ ^ 2 / (2 * Real.sqrt k) := rfl

/-- Regularized dual subproblem objective `⟪b - A x, s⟫ - ‖s‖ ^ 2 / (2 * √k)` of FWLP-P. -/
noncomputable def fwlppDualSubObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪b - Matrix.toEuclideanLin A x, s⟫ - ‖s‖ ^ 2 / (2 * Real.sqrt k)

lemma fwlppDualSubObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin m)) :
    fwlppDualSubObj A b x k s =
      ⟪b - Matrix.toEuclideanLin A x, s⟫ - ‖s‖ ^ 2 / (2 * Real.sqrt k) := rfl

private lemma fwlppPrimalSubObj_sub_proj_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    {ξ : ℝ} (hξ : 0 ≤ ξ) {k : ℕ} (hk : 1 ≤ k) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ primalSimplex n ξ) :
    ‖r - projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ y - c))‖ ^ 2 /
        (2 * Real.sqrt k) ≤
      fwlppPrimalSubObj A c y k r -
        fwlppPrimalSubObj A c y k
          (projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ y - c))) := by
  set α := Real.sqrt k
  have hα : 0 < α := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  set g := c - Matrix.toEuclideanLin Aᵀ y
  set z := α • (Matrix.toEuclideanLin Aᵀ y - c)
  set p := projPrimalSimplex ξ hξ z
  have hvi : ⟪z - p, r - p⟫ ≤ 0 := inner_sub_projPrimalSimplex_le_zero hξ z hr
  have hz : z = -α • g := by dsimp only [z, g]; rw [neg_smul, ← smul_neg, neg_sub]
  have hnorm : ‖r‖ ^ 2 - ‖p‖ ^ 2 = ‖r - p‖ ^ 2 + 2 * ⟪p, r - p⟫ := by
    nth_rw 1 [(sub_add_cancel r p).symm]; rw [norm_add_sq_real, real_inner_comm]; ring
  have hzp : ⟪z - p, r - p⟫ = -α * ⟪g, r - p⟫ - ⟪p, r - p⟫ := by
    rw [hz, inner_sub_left, real_inner_smul_left]
  have hdiff : fwlppPrimalSubObj A c y k r - fwlppPrimalSubObj A c y k p =
      (‖r - p‖ ^ 2 - 2 * ⟪z - p, r - p⟫) / (2 * α) := by
    change (⟪g, r⟫ + ‖r‖ ^ 2 / (2 * α)) - (⟪g, p⟫ + ‖p‖ ^ 2 / (2 * α)) = _
    have hinner : ⟪g, r⟫ - ⟪g, p⟫ = ⟪g, r - p⟫ := (inner_sub_right g r p).symm
    have h2α : (2 * α) ≠ 0 := by positivity
    field_simp [h2α]; nlinarith
  rw [hdiff]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Direct optimality bound for the projected primal subproblem solution for `1 ≤ k`. -/
theorem fwlppPrimalSubObj_projPrimalSimplex_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    {ξ : ℝ} (hξ : 0 ≤ ξ) {k : ℕ} (hk : 1 ≤ k) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ primalSimplex n ξ) :
    fwlppPrimalSubObj A c y k
        (projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ y - c))) ≤
      fwlppPrimalSubObj A c y k r := by
  have h := fwlppPrimalSubObj_sub_proj_ge A c y hξ hk hr
  have h0 : 0 ≤ ‖r - projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ y - c))‖ ^ 2 /
      (2 * Real.sqrt k) := by positivity
  linarith

/-- Exact projection characterization of the regularized primal subproblem for `1 ≤ k`. -/
theorem isMinOn_fwlppPrimalSubObj_iff_eq_projPrimalSimplex {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {ξ : ℝ} (hξ : 0 ≤ ξ) {k : ℕ} (hk : 1 ≤ k)
    {r : EuclideanSpace ℝ (Fin n)} :
    (r ∈ primalSimplex n ξ ∧ IsMinOn (fwlppPrimalSubObj A c y k) (primalSimplex n ξ) r) ↔
      r = projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ y - c)) := by
  set p := projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ y - c))
  refine ⟨fun ⟨hr, hmin⟩ ↦ ?_, ?_⟩
  · have hle : fwlppPrimalSubObj A c y k r ≤ fwlppPrimalSubObj A c y k p :=
      hmin (projPrimalSimplex_mem ξ hξ _)
    have hge := fwlppPrimalSubObj_sub_proj_ge A c y hξ hk hr
    have hpos : 0 < 2 * Real.sqrt k :=
      mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)))
    have hdiv_le : ‖r - p‖ ^ 2 / (2 * Real.sqrt k) ≤ 0 := by linarith
    have hm := mul_le_mul_of_nonneg_right hdiv_le hpos.le
    rw [div_mul_cancel₀ _ hpos.ne', zero_mul] at hm
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (r - p)]))
  · rintro rfl
    exact ⟨projPrimalSimplex_mem ξ hξ _,
      fun r' hr' ↦ fwlppPrimalSubObj_projPrimalSimplex_le A c y hξ hk hr'⟩

private lemma fwlppDualSubObj_proj_sub_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 ≤ η) {k : ℕ} (hk : 1 ≤ k) {s : EuclideanSpace ℝ (Fin m)}
    (hs : s ∈ dualBox m η) :
    ‖s - projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A x))‖ ^ 2 /
        (2 * Real.sqrt k) ≤
      fwlppDualSubObj A b x k
          (projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A x))) -
        fwlppDualSubObj A b x k s := by
  set α := Real.sqrt k
  have hα : 0 < α := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  set u := b - Matrix.toEuclideanLin A x
  set z := α • u
  set q := projDualBox η hη z
  have hvi : ⟪z - q, s - q⟫ ≤ 0 := inner_sub_projDualBox_le_zero hη z hs
  have hnorm : ‖s‖ ^ 2 - ‖q‖ ^ 2 = ‖s - q‖ ^ 2 + 2 * ⟪q, s - q⟫ := by
    nth_rw 1 [(sub_add_cancel s q).symm]; rw [norm_add_sq_real, real_inner_comm]; ring
  have hzq : ⟪z - q, s - q⟫ = α * ⟪u, s - q⟫ - ⟪q, s - q⟫ := by
    dsimp only [z]; rw [inner_sub_left, real_inner_smul_left]
  have hdiff : fwlppDualSubObj A b x k q - fwlppDualSubObj A b x k s =
      (‖s - q‖ ^ 2 - 2 * ⟪z - q, s - q⟫) / (2 * α) := by
    change (⟪u, q⟫ - ‖q‖ ^ 2 / (2 * α)) - (⟪u, s⟫ - ‖s‖ ^ 2 / (2 * α)) = _
    have hinner : ⟪u, q⟫ - ⟪u, s⟫ = -⟪u, s - q⟫ := by rw [inner_sub_right]; ring
    have h2α : (2 * α) ≠ 0 := by positivity
    field_simp [h2α]; nlinarith
  rw [hdiff]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Direct optimality bound for the projected dual subproblem solution for `1 ≤ k`. -/
theorem le_fwlppDualSubObj_projDualBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 ≤ η) {k : ℕ} (hk : 1 ≤ k) {s : EuclideanSpace ℝ (Fin m)}
    (hs : s ∈ dualBox m η) :
    fwlppDualSubObj A b x k s ≤
      fwlppDualSubObj A b x k
        (projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A x))) := by
  have h := fwlppDualSubObj_proj_sub_ge A b x hη hk hs
  have h0 : 0 ≤ ‖s - projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A x))‖ ^ 2 /
      (2 * Real.sqrt k) := by positivity
  linarith

/-- Exact projection characterization of the regularized dual subproblem for `1 ≤ k`. -/
theorem isMaxOn_fwlppDualSubObj_iff_eq_projDualBox {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 ≤ η) {k : ℕ} (hk : 1 ≤ k)
    {s : EuclideanSpace ℝ (Fin m)} :
    (s ∈ dualBox m η ∧ IsMaxOn (fwlppDualSubObj A b x k) (dualBox m η) s) ↔
      s = projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A x)) := by
  set q := projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A x))
  refine ⟨fun ⟨hs, hmax⟩ ↦ ?_, ?_⟩
  · have hge : fwlppDualSubObj A b x k q ≤ fwlppDualSubObj A b x k s :=
      hmax (projDualBox_mem η hη _)
    have hle := fwlppDualSubObj_proj_sub_ge A b x hη hk hs
    have hpos : 0 < 2 * Real.sqrt k :=
      mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)))
    have hdiv_le : ‖s - q‖ ^ 2 / (2 * Real.sqrt k) ≤ 0 := by linarith
    have hm := mul_le_mul_of_nonneg_right hdiv_le hpos.le
    rw [div_mul_cancel₀ _ hpos.ne', zero_mul] at hm
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (s - q)]))
  · rintro rfl
    exact ⟨projDualBox_mem η hη _,
      fun s' hs' ↦ le_fwlppDualSubObj_projDualBox A b x hη hk hs'⟩

end FWLPPProjections

/-! ### Perturbed FWLP-P Iterates, Potential Function, and Convergence Constants -/

section FWLPPIteratesAndPotential

section IteratesDefs

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)

/-- One iteration of the perturbed FWLP-P algorithm at step index `k : ℕ`. -/
noncomputable def fwlppStep (k : ℕ)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let rNext := projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ st.2 - c))
  let xNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.1 + (1 / ((k : ℝ) + 1)) • rNext
  let sNext := projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A xNext))
  let yNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.2 + (1 / ((k : ℝ) + 1)) • sNext
  (xNext, yNext)

lemma fwlppStep_def (k : ℕ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    fwlppStep A b c ξ hξ η hη k st =
      let rNext := projPrimalSimplex ξ hξ (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ st.2 - c))
      let xNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.1 + (1 / ((k : ℝ) + 1)) • rNext
      let sNext := projDualBox η hη (Real.sqrt k • (b - Matrix.toEuclideanLin A xNext))
      let yNext := ((k : ℝ) / ((k : ℝ) + 1)) • st.2 + (1 / ((k : ℝ) + 1)) • sNext
      (xNext, yNext) := rfl

variable (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))

/-- Canonical `1`-indexed FWLP-P state sequence starting from `(x₁, y₁)` at `k = 1`. -/
noncomputable def fwlppState : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0 => (x₁, y₁)
  | 1 => (x₁, y₁)
  | k + 2 => fwlppStep A b c ξ hξ η hη (k + 1) (fwlppState (k + 1))

/-- Primal iterate sequence `x_k` of FWLP-P. -/
noncomputable def fwlppX (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (fwlppState A b c ξ hξ η hη x₁ y₁ k).1

lemma fwlppX_def (k : ℕ) :
    fwlppX A b c ξ hξ η hη x₁ y₁ k = (fwlppState A b c ξ hξ η hη x₁ y₁ k).1 := rfl

/-- Dual iterate sequence `y_k` of FWLP-P. -/
noncomputable def fwlppY (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (fwlppState A b c ξ hξ η hη x₁ y₁ k).2

lemma fwlppY_def (k : ℕ) :
    fwlppY A b c ξ hξ η hη x₁ y₁ k = (fwlppState A b c ξ hξ η hη x₁ y₁ k).2 := rfl

/-- Primal projected subproblem sequence `r_k` of FWLP-P. -/
noncomputable def fwlppR : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₁
  | k + 1 =>
      projPrimalSimplex ξ hξ
        (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k) - c))

/-- Dual projected subproblem sequence `s_k` of FWLP-P. -/
noncomputable def fwlppS : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => y₁
  | k + 1 =>
      projDualBox η hη
        (Real.sqrt k • (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1))))

@[simp] lemma fwlppState_one : fwlppState A b c ξ hξ η hη x₁ y₁ 1 = (x₁, y₁) := rfl
@[simp] lemma fwlppX_one : fwlppX A b c ξ hξ η hη x₁ y₁ 1 = x₁ := rfl
@[simp] lemma fwlppY_one : fwlppY A b c ξ hξ η hη x₁ y₁ 1 = y₁ := rfl

lemma fwlppR_succ_eq (k : ℕ) :
    fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1) =
      projPrimalSimplex ξ hξ
        (Real.sqrt k • (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k) - c)) := rfl

lemma fwlppS_succ_eq (k : ℕ) :
    fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1) =
      projDualBox η hη
        (Real.sqrt k • (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1)))) :=
  rfl

/-- Primal perturbation residual sequence `δ` of FWLP-P. -/
noncomputable def fwlppDelta : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ +
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) + 1)) -
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ -
        ((k : ℝ) / (2 * ((k : ℝ) + 1) * Real.sqrt k)) *
          ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2

lemma fwlppDelta_def (k : ℕ) :
    fwlppDelta A b c ξ hξ η hη x₁ y₁ (k + 1) =
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ +
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 2)‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) + 1)) -
      ⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1))⟫ -
        ((k : ℝ) / (2 * ((k : ℝ) + 1) * Real.sqrt k)) *
          ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 := rfl

/-- Dual perturbation residual sequence `ε` of FWLP-P. -/
noncomputable def fwlppEps : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      ((k : ℝ) / ((k : ℝ) + 1)) *
        (-⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
            b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ +
          (Real.sqrt ((k : ℝ) + 1) / (2 * (k : ℝ))) *
            ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 +
          ⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
            b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
          ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k))

lemma fwlppEps_def (k : ℕ) :
    fwlppEps A b c ξ hξ η hη x₁ y₁ (k + 1) =
      ((k : ℝ) / ((k : ℝ) + 1)) *
        (-⟪fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1),
            b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ +
          (Real.sqrt ((k : ℝ) + 1) / (2 * (k : ℝ))) *
            ‖fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 +
          ⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
            b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
          ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k)) := rfl

/-- Primal-dual potential sequence `U_k` of FWLP-P. -/
noncomputable def fwlppPotential (k : ℕ) : ℝ :=
  -⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
      c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ -
    ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) +
  ⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
      b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
    ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k) +
  ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫

lemma fwlppPotential_def (k : ℕ) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ k =
      -⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) +
      ⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
          b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k) +
      ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ := rfl

end IteratesDefs

section IteratesInvariants

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c : EuclideanSpace ℝ (Fin n)} {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
  {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}

/-- Primal convex-combination update `x_{k+1} = (k / (k + 1)) • x_k + (1 / (k + 1)) • r_{k+1}` for
`1 ≤ k`. -/
theorem fwlppX_succ_eq {k : ℕ} (hk : 1 ≤ k) :
    fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1) =
      ((k : ℝ) / ((k : ℝ) + 1)) • fwlppX A b c ξ hξ η hη x₁ y₁ k +
        (1 / ((k : ℝ) + 1)) • fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Dual convex-combination update `y_{k+1} = (k / (k + 1)) • y_k + (1 / (k + 1)) • s_{k+1}` for
`1 ≤ k`. -/
theorem fwlppY_succ_eq {k : ℕ} (hk : 1 ≤ k) :
    fwlppY A b c ξ hξ η hη x₁ y₁ (k + 1) =
      ((k : ℝ) / ((k : ℝ) + 1)) • fwlppY A b c ξ hξ η hη x₁ y₁ k +
        (1 / ((k : ℝ) + 1)) • fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Shifted-index projection formula `s_k = projDualBox η hη (√(k - 1) • (b - A x_k))` for `2 ≤ k`.
-/
theorem fwlppS_eq {k : ℕ} (hk : 2 ≤ k) :
    fwlppS A b c ξ hξ η hη x₁ y₁ k =
      projDualBox η hη
        (Real.sqrt ((k : ℝ) - 1) •
          (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hk)
  rw [fwlppS_succ_eq]; push_cast; rw [add_sub_cancel_right]

/-- Every `fwlppR ... k` with `1 ≤ k` belongs to `primalSimplex n ξ`. -/
theorem fwlppR_mem {k : ℕ} (hk : 1 ≤ k) :
    fwlppR A b c ξ hξ η hη x₁ y₁ k ∈ primalSimplex n ξ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact projPrimalSimplex_mem ξ hξ _

/-- Every `fwlppS ... k` with `1 ≤ k` belongs to `dualBox m η`. -/
theorem fwlppS_mem {k : ℕ} (hk : 1 ≤ k) :
    fwlppS A b c ξ hξ η hη x₁ y₁ k ∈ dualBox m η := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact projDualBox_mem η hη _

/-- Nonnegativity invariant for `fwlppX`: if `x₁ ≥ 0`, then `fwlppX ... k ≥ 0` for all `1 ≤ k`. -/
theorem fwlppX_nonneg (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    0 ≤ fwlppX A b c ξ hξ η hη x₁ y₁ k j := by
  induction k, hk using Nat.le_induction with
  | base => exact hx₁ j
  | succ k hk ih =>
    rw [fwlppX_succ_eq hk]; obtain ⟨hw1, hw2, -⟩ := step_weights_nonneg k
    have hr := (fwlppR_mem (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
      (x₁ := x₁) (y₁ := y₁) (Nat.le_add_left 1 k)).1 j
    exact add_nonneg (mul_nonneg hw1 ih) (mul_nonneg hw2 hr)

/-- Primal-simplex invariance for `fwlppX`: if `x₁ ∈ primalSimplex n ξ`, then
`fwlppX ... k ∈ primalSimplex n ξ` for all `1 ≤ k`. -/
theorem fwlppX_mem_primalSimplex (hx₁ : x₁ ∈ primalSimplex n ξ) {k : ℕ} (hk : 1 ≤ k) :
    fwlppX A b c ξ hξ η hη x₁ y₁ k ∈ primalSimplex n ξ := by
  induction k, hk using Nat.le_induction with
  | base => exact hx₁
  | succ k hk ih =>
    rw [fwlppX_succ_eq hk]; obtain ⟨hw1, hw2, hwsum⟩ := step_weights_nonneg k
    exact convex_primalSimplex n ξ ih (fwlppR_mem (Nat.le_add_left 1 k)) hw1 hw2 hwsum

/-- Dual-box invariance for `fwlppY`: if `y₁ ∈ dualBox m η`, then `fwlppY ... k ∈ dualBox m η` for
all `1 ≤ k`. -/
theorem fwlppY_mem_dualBox (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    fwlppY A b c ξ hξ η hη x₁ y₁ k ∈ dualBox m η := by
  induction k, hk using Nat.le_induction with
  | base => exact hy₁
  | succ k hk ih =>
    rw [fwlppY_succ_eq hk]; obtain ⟨hw1, hw2, hwsum⟩ := step_weights_nonneg k
    exact convex_dualBox m η ih (fwlppS_mem (Nat.le_add_left 1 k)) hw1 hw2 hwsum

/-- Euclidean norm bound `‖fwlppY ... k‖ ≤ √m * η` whenever `y₁ ∈ dualBox m η` and `1 ≤ k`. -/
theorem norm_fwlppY_le (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    ‖fwlppY A b c ξ hξ η hη x₁ y₁ k‖ ≤ Real.sqrt m * η :=
  norm_le_of_mem_dualBox hη (fwlppY_mem_dualBox hy₁ hk)

end IteratesInvariants

/-- Primal perturbation constant `D = 2 ‖A‖ √m η (3 ‖A‖ √m η + ‖c‖) + ξ² / 4`. -/
noncomputable def fwlppConstD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ξ η : ℝ) : ℝ :=
  2 * ‖A‖ * Real.sqrt m * η * (3 * ‖A‖ * Real.sqrt m * η + ‖c‖) + ξ ^ 2 / 4

lemma fwlppConstD_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ξ η : ℝ) :
    fwlppConstD A c ξ η =
      2 * ‖A‖ * Real.sqrt m * η * (3 * ‖A‖ * Real.sqrt m * η + ‖c‖) + ξ ^ 2 / 4 := rfl

/-- For `0 ≤ η`, `fwlppConstD A c ξ η` is nonnegative. -/
theorem fwlppConstD_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ fwlppConstD A c ξ η := by rw [fwlppConstD_def]; positivity

/-- Combined primal-dual perturbation constant `D̄ = D + m η² / 6`. -/
noncomputable def fwlppConstDBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ξ η : ℝ) : ℝ := fwlppConstD A c ξ η + (m : ℝ) * η ^ 2 / 6

lemma fwlppConstDBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ξ η : ℝ) :
    fwlppConstDBar A c ξ η = fwlppConstD A c ξ η + (m : ℝ) * η ^ 2 / 6 := rfl

/-- For `0 ≤ η`, `fwlppConstDBar A c ξ η` is nonnegative. -/
theorem fwlppConstDBar_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ fwlppConstDBar A c ξ η := add_nonneg (fwlppConstD_nonneg A c ξ hη) (by positivity)

/-- Overall potential decay constant `F = max (√2 U₂) (6 D̄)` of FWLP-P. -/
noncomputable def fwlppConstF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  max (Real.sqrt 2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ 2) (6 * fwlppConstDBar A c ξ η)

lemma fwlppConstF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    fwlppConstF A b c ξ hξ η hη x₁ y₁ =
      max (Real.sqrt 2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ 2) (6 * fwlppConstDBar A c ξ η) :=
  rfl

/-- The potential decay constant `fwlppConstF` is nonnegative whenever `0 ≤ η`. -/
theorem fwlppConstF_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ fwlppConstF A b c ξ hξ η hη x₁ y₁ :=
  (mul_nonneg (by norm_num) (fwlppConstDBar_nonneg A c ξ hη)).trans (le_max_right _ _)

end FWLPPIteratesAndPotential

end Papers.arxiv_2402_18514
