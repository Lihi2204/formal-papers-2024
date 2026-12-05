module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.SparseRegression

/-!
# Standardized Designs and LASSO Optimality Conditions (`arXiv:2402.10936v1`)

Formalizes the standardized design predicate, LASSO quadratic program splitting, exact KKT
optimality characterization, and the Erratum 1 discrepancy witness from Section 3.2
(`\label{sec_LAR}`, lines 243–251) of J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías,
*Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging* (`arXiv:2402.10936v1`,
`aa_R_manuscript_clean.tex`):

1. **Standardized designs**: `IsStandardizedDesign` (zero-sum, unit-$\ell_2$-norm columns),
   `isStandardizedDesign_def`, `isStandardizedDesign_iff`, and column-sum / unit-norm projections.
2. **LASSO objectives and QP splitting**: `lassoSqObj`, `lassoLiteralObj`,
   `lassoQpObj`, exact scaling bridge `lassoSqObj_eq_mul_lassoObjective` to
   `Matrix.lassoObjective` / `Matrix.IsLassoMinimizer`, and exact equivalence between unconstrained
   minimization of `lassoSqObj` and nonnegative convex QP minimization of `lassoQpObj`.
3. **Exact KKT characterization**: `isMinOn_lassoSqObj_iff_kkt` characterizing global minimizers
   of `lassoSqObj Ψ y η` for $\eta \ge 0$ via dual feasibility and active-coordinate sign
   alignment.
4. **Full-rank standardized Erratum 1 counterexample**: `not_isMinOn_lassoLiteralObj_eq_lassoSqObj`
   on an explicit $4 \times 1$ full-column-rank standardized design matrix, separating the literal
   unsquared Euclidean-norm objective `lassoLiteralObj` from the convex quadratic program
   `lassoSqObj`.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* `IsStandardizedDesign`, `isStandardizedDesign_def`, `isStandardizedDesign_iff`,
  `IsStandardizedDesign.sum_col_eq_zero`, `IsStandardizedDesign.sum_sq_col_eq_one`.
* `lassoSqObj`, `lassoSqObj_def`, `lassoSqObj_apply`, `lassoLiteralObj`, `lassoLiteralObj_def`,
  `lassoLiteralObj_apply`, `lassoQpObj`, `lassoQpObj_def`, `lassoQpObj_apply`,
  `lassoSqObj_eq_mul_lassoObjective`, `isMinOn_lassoSqObj_iff_isLassoMinimizer`,
  `lassoQpObj_posPart_negPart`, `lassoSqObj_le_lassoQpObj`,
  `isMinOn_lassoSqObj_iff_isMinOn_lassoQpObj`, `isMinOn_lassoSqObj_of_isMinOn_lassoQpObj`,
  `isMinOn_lassoSqObj_iff_kkt`.
* `not_isMinOn_lassoLiteralObj_eq_lassoSqObj`.

## Source correspondence

From `aa_R_manuscript_clean.tex`, Section 3.2 (`\label{sec_LAR}`,
lines 243–251):
* Eq., convex QP splitting, and KKT optimality: `IsStandardizedDesign`,
  `lassoLiteralObj`, `lassoSqObj`, `lassoQpObj`, `isMinOn_lassoSqObj_iff_isLassoMinimizer`,
  `isMinOn_lassoSqObj_iff_isMinOn_lassoQpObj`, `isMinOn_lassoSqObj_iff_kkt`,
  `not_isMinOn_lassoLiteralObj_eq_lassoSqObj`.

## Formalization Notes

Statement discrepancy in Section 3.2:
1. Eq. (`\label{lasso}`, line 248) writes the unsquared Euclidean norm
   $\|\Psi \beta - \mathcal{M}\|_2 + \eta \|\beta\|_1$ (`lassoLiteralObj`) rather than the squared
   $\ell_2$ loss (`lassoSqObj`) needed for a convex quadratic program; on a full-column-rank
   $4 \times 1$ standardized design, the two objectives have disjoint unique minimizers
   (`not_isMinOn_lassoLiteralObj_eq_lassoSqObj`).
-/

@[expose] public section

open Set PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2402_10936

private lemma dotProduct_mulVec_eq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (v : κ → ℝ) : r ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ r) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 1. Standardized Design, LASSO Objectives, QP Splitting, and KKT Conditions -/

section StandardizedAndLasso

variable {k P : ℕ}

/-- Standardized design matrix: every column has zero sum and unit $\ell_2$ norm squared. -/
def IsStandardizedDesign (Ψ : Matrix (Fin k) (Fin P) ℝ) : Prop :=
  (∀ j, ∑ i, Ψ i j = 0) ∧ (∀ j, ∑ i, Ψ i j ^ 2 = 1)

/-- Definitional formula for `IsStandardizedDesign`. -/
lemma isStandardizedDesign_def (Ψ : Matrix (Fin k) (Fin P) ℝ) :
    IsStandardizedDesign Ψ = ((∀ j, ∑ i, Ψ i j = 0) ∧ (∀ j, ∑ i, Ψ i j ^ 2 = 1)) := rfl

/-- Characterization of `IsStandardizedDesign`. -/
@[simp, grind =]
lemma isStandardizedDesign_iff (Ψ : Matrix (Fin k) (Fin P) ℝ) :
    IsStandardizedDesign Ψ ↔ (∀ j, ∑ i, Ψ i j = 0) ∧ (∀ j, ∑ i, Ψ i j ^ 2 = 1) := Iff.rfl

/-- Every column of a standardized design matrix sums to zero. -/
theorem IsStandardizedDesign.sum_col_eq_zero {Ψ : Matrix (Fin k) (Fin P) ℝ}
    (hΨ : IsStandardizedDesign Ψ) (j : Fin P) : ∑ i : Fin k, Ψ i j = 0 :=
  hΨ.1 j

/-- Every column of a standardized design matrix has unit squared Euclidean norm. -/
theorem IsStandardizedDesign.sum_sq_col_eq_one {Ψ : Matrix (Fin k) (Fin P) ℝ}
    (hΨ : IsStandardizedDesign Ψ) (j : Fin P) : ∑ i : Fin k, Ψ i j ^ 2 = 1 :=
  hΨ.2 j

section LassoCore

variable (Ψ : Matrix (Fin k) (Fin P) ℝ) (y : Fin k → ℝ) (η : ℝ)

/-- Squared-error LASSO objective $\sum_i (y_i - (\Psi \beta)_i)^2 + \eta \|\beta\|_1$. -/
noncomputable def lassoSqObj (β : Fin P → ℝ) : ℝ :=
  (∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) + η * Matrix.vecL1Norm β

/-- Definitional formula for `lassoSqObj`. -/
lemma lassoSqObj_def (β : Fin P → ℝ) :
    lassoSqObj Ψ y η β = (∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) + η * Matrix.vecL1Norm β := rfl

/-- Pointwise evaluation of `lassoSqObj`. -/
@[simp, grind =]
lemma lassoSqObj_apply (β : Fin P → ℝ) :
    lassoSqObj Ψ y η β = (∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) + η * Matrix.vecL1Norm β := rfl

/-- Literal unsquared residual-norm objective
$\|\Psi \beta - y\|_2 + \eta \|\beta\|_1$. -/
noncomputable def lassoLiteralObj (β : Fin P → ℝ) : ℝ :=
  Real.sqrt (∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) + η * Matrix.vecL1Norm β

/-- Definitional formula for `lassoLiteralObj`. -/
lemma lassoLiteralObj_def (β : Fin P → ℝ) : lassoLiteralObj Ψ y η β =
    Real.sqrt (∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) + η * Matrix.vecL1Norm β := rfl

/-- Pointwise evaluation of `lassoLiteralObj`. -/
@[simp, grind =]
lemma lassoLiteralObj_apply (β : Fin P → ℝ) : lassoLiteralObj Ψ y η β =
    Real.sqrt (∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) + η * Matrix.vecL1Norm β := rfl

/-- Split-variable QP objective $\sum_i (y_i - (\Psi (\beta^+ - \beta^-))_i)^2 +
\eta \sum_j (\beta^+_j + \beta^-_j)$. -/
def lassoQpObj (βPos βNeg : Fin P → ℝ) : ℝ :=
  (∑ i, (y i - (Ψ *ᵥ (βPos - βNeg)) i) ^ 2) + η * ∑ j, (βPos j + βNeg j)

/-- Definitional formula for `lassoQpObj`. -/
lemma lassoQpObj_def (βPos βNeg : Fin P → ℝ) : lassoQpObj Ψ y η βPos βNeg =
    (∑ i, (y i - (Ψ *ᵥ (βPos - βNeg)) i) ^ 2) + η * ∑ j, (βPos j + βNeg j) := rfl

/-- Pointwise evaluation of `lassoQpObj`. -/
@[simp, grind =]
lemma lassoQpObj_apply (βPos βNeg : Fin P → ℝ) : lassoQpObj Ψ y η βPos βNeg =
    (∑ i, (y i - (Ψ *ᵥ (βPos - βNeg)) i) ^ 2) + η * ∑ j, (βPos j + βNeg j) := rfl

/-- Exact scaling bridge between `lassoSqObj` and `Matrix.lassoObjective` for $k > 0$. -/
theorem lassoSqObj_eq_mul_lassoObjective (hk : 0 < k) (β : Fin P → ℝ) :
    lassoSqObj Ψ y η β = (2 * (k : ℝ)) * Matrix.lassoObjective Ψ y (η / (2 * (k : ℝ))) β := by
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  rw [lassoSqObj_def, Matrix.lassoObjective_def, Fintype.card_fin]
  field_simp [hk_ne]

/-- Minimization of `lassoSqObj` is equivalent to `Matrix.IsLassoMinimizer` at $\eta / (2k)$. -/
theorem isMinOn_lassoSqObj_iff_isLassoMinimizer (hk : 0 < k) (β : Fin P → ℝ) :
    IsMinOn (lassoSqObj Ψ y η) Set.univ β ↔ Matrix.IsLassoMinimizer Ψ y (η / (2 * (k : ℝ))) β := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  rw [Matrix.isLassoMinimizer_def]
  refine ⟨fun hmin β' ↦ le_of_mul_le_mul_left ?_ hk_pos, fun hmin β' _ ↦ ?_⟩
  · have hle : lassoSqObj Ψ y η β ≤ lassoSqObj Ψ y η β' := hmin (Set.mem_univ β')
    rwa [lassoSqObj_eq_mul_lassoObjective Ψ y η hk,
      lassoSqObj_eq_mul_lassoObjective Ψ y η hk] at hle
  · change lassoSqObj Ψ y η β ≤ lassoSqObj Ψ y η β'
    rw [lassoSqObj_eq_mul_lassoObjective Ψ y η hk, lassoSqObj_eq_mul_lassoObjective Ψ y η hk]
    exact mul_le_mul_of_nonneg_left (hmin β') hk_pos.le

/-- Evaluating `lassoQpObj` at $(\max(\beta, 0), \max(-\beta, 0))$ recovers `lassoSqObj`. -/
theorem lassoQpObj_posPart_negPart (β : Fin P → ℝ) :
    lassoQpObj Ψ y η (fun j ↦ max (β j) 0) (fun j ↦ max (-β j) 0) = lassoSqObj Ψ y η β := by
  have hsub : (fun j ↦ max (β j) 0) - (fun j ↦ max (-β j) 0) = β := funext fun j ↦ by
    rcases le_total 0 (β j) with hj | hj <;>
      [rw [Pi.sub_apply, max_eq_left hj, max_eq_right (by linarith), sub_zero];
       rw [Pi.sub_apply, max_eq_right hj, max_eq_left (by linarith), zero_sub, neg_neg]]
  have hsum : (∑ j, (max (β j) 0 + max (-β j) 0)) = Matrix.vecL1Norm β := by
    rw [Matrix.vecL1Norm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_total 0 (β j) with hj | hj <;>
      [rw [max_eq_left hj, max_eq_right (by linarith), abs_of_nonneg hj, add_zero];
       rw [max_eq_right hj, max_eq_left (by linarith), abs_of_nonpos hj, zero_add]]
  rw [lassoQpObj_def, lassoSqObj_def, hsub, hsum]

/-- For nonnegative $\beta^+, \beta^-$ and $\eta \ge 0$, `lassoSqObj` never exceeds `lassoQpObj`.
-/
theorem lassoSqObj_le_lassoQpObj {η : ℝ} (hη : 0 ≤ η) {βPos βNeg : Fin P → ℝ}
    (hPos : ∀ j, 0 ≤ βPos j) (hNeg : ∀ j, 0 ≤ βNeg j) :
    lassoSqObj Ψ y η (βPos - βNeg) ≤ lassoQpObj Ψ y η βPos βNeg := by
  rw [lassoSqObj_def, lassoQpObj_def, Matrix.vecL1Norm_def]
  gcongr with j
  have h1 := abs_sub (βPos j) (βNeg j)
  rwa [abs_of_nonneg (hPos j), abs_of_nonneg (hNeg j)] at h1

private lemma lassoSqObj_le_of_qp_min {u v : Fin P → ℝ}
    (hmin : IsMinOn (fun p : (Fin P → ℝ) × (Fin P → ℝ) ↦ lassoQpObj Ψ y η p.1 p.2)
      {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} (u, v)) (β' : Fin P → ℝ) :
    lassoQpObj Ψ y η u v ≤ lassoSqObj Ψ y η β' := by
  have hle := hmin (⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _⟩ :
    (fun j ↦ max (β' j) 0, fun j ↦ max (-β' j) 0) ∈
      {p : (Fin P → ℝ) × (Fin P → ℝ) | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)})
  change lassoQpObj Ψ y η u v ≤ lassoQpObj Ψ y η _ _ at hle
  rwa [lassoQpObj_posPart_negPart] at hle

/-- Equivalence between unconstrained minimization of `lassoSqObj` and nonnegative minimization of
`lassoQpObj`. -/
theorem isMinOn_lassoSqObj_iff_isMinOn_lassoQpObj {η : ℝ} (hη : 0 ≤ η) (β : Fin P → ℝ) :
    IsMinOn (lassoSqObj Ψ y η) Set.univ β ↔
      IsMinOn (fun p : (Fin P → ℝ) × (Fin P → ℝ) ↦ lassoQpObj Ψ y η p.1 p.2)
        {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)}
        (fun j ↦ max (β j) 0, fun j ↦ max (-β j) 0) := by
  refine ⟨fun hmin p hp ↦ ?_, fun hmin β' _ ↦ ?_⟩
  · have hle := hmin (Set.mem_univ (p.1 - p.2))
    rw [← lassoQpObj_posPart_negPart Ψ y η β] at hle
    exact hle.trans (lassoSqObj_le_lassoQpObj Ψ y hη hp.1 hp.2)
  · have hle := lassoSqObj_le_of_qp_min Ψ y η hmin β'
    rwa [lassoQpObj_posPart_negPart] at hle

/-- Any nonnegative minimizer $(\beta^+, \beta^-)$ of `lassoQpObj` projects to a minimizer
$\beta^+ - \beta^-$ of `lassoSqObj`. -/
theorem isMinOn_lassoSqObj_of_isMinOn_lassoQpObj {η : ℝ} (hη : 0 ≤ η) {βPos βNeg : Fin P → ℝ}
    (hPos : ∀ j, 0 ≤ βPos j) (hNeg : ∀ j, 0 ≤ βNeg j)
    (hMin : IsMinOn (fun p : (Fin P → ℝ) × (Fin P → ℝ) ↦ lassoQpObj Ψ y η p.1 p.2)
      {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} (βPos, βNeg)) :
    IsMinOn (lassoSqObj Ψ y η) Set.univ (βPos - βNeg) := fun β' _ ↦
  (lassoSqObj_le_lassoQpObj Ψ y hη hPos hNeg).trans (lassoSqObj_le_of_qp_min Ψ y η hMin β')

private lemma lassoSqObj_add_eq (β δ : Fin P → ℝ) :
    lassoSqObj Ψ y η (β + δ) - lassoSqObj Ψ y η β = (∑ i, (Ψ *ᵥ δ) i ^ 2) +
      ∑ j, (η * (|β j + δ j| - |β j|) - 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j * δ j) := by
  have hsq : ∑ i, (y i - (Ψ *ᵥ (β + δ)) i) ^ 2 - ∑ i, (y i - (Ψ *ᵥ β) i) ^ 2 =
      (∑ i, (Ψ *ᵥ δ) i ^ 2) - 2 * ((y - Ψ *ᵥ β) ⬝ᵥ (Ψ *ᵥ δ)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [show ∀ i, (y i - (Ψ *ᵥ (β + δ)) i) ^ 2 -
      (y i - (Ψ *ᵥ β) i) ^ 2 = (Ψ *ᵥ δ) i ^ 2 - 2 * ((y - Ψ *ᵥ β) i * (Ψ *ᵥ δ) i) from
      fun i ↦ by simp only [Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [lassoSqObj_def, lassoSqObj_def, Matrix.vecL1Norm_def, Matrix.vecL1Norm_def,
    show (∑ i, (y i - (Ψ *ᵥ (β + δ)) i) ^ 2) + η * ∑ j, |(β + δ) j| -
      ((∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) + η * ∑ j, |β j|) =
      (∑ i, (y i - (Ψ *ᵥ (β + δ)) i) ^ 2 - ∑ i, (y i - (Ψ *ᵥ β) i) ^ 2) +
        η * ∑ j, (|β j + δ j| - |β j|) by simp only [Pi.add_apply, Finset.sum_sub_distrib]; ring,
    hsq, dotProduct_mulVec_eq_transpose, show 2 * ((Ψᵀ *ᵥ (y - Ψ *ᵥ β)) ⬝ᵥ δ) =
      ∑ j, 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j * δ j by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end LassoCore

private lemma abs_le_of_quad_ball {a b c r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (h : ∀ t : ℝ, |t| ≤ r → 0 ≤ a * t ^ 2 + b * |t| - c * t) : |c| ≤ b := by
  by_contra hlt
  set eps := min r ((|c| - b) / (2 * (a + 1)))
  have heps : 0 < eps := lt_min hr (div_pos (by linarith) (by linarith))
  let sgn : ℝ := if 0 ≤ c then 1 else -1
  have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hquad := h (eps * sgn) (by
    rw [abs_mul, hsgn, mul_one, abs_of_pos heps]; exact min_le_left _ _)
  rw [show (eps * sgn) ^ 2 = eps ^ 2 by dsimp [sgn]; split_ifs <;> ring,
    show |eps * sgn| = eps by rw [abs_mul, hsgn, mul_one, abs_of_pos heps],
    show c * (eps * sgn) = eps * |c| by dsimp [sgn]; split_ifs with h0 <;>
      [rw [abs_of_nonneg h0]; rw [abs_of_neg (not_le.mp h0)]] <;> ring] at hquad
  have ha_eps : a * eps ≤ (|c| - b) / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) ha).trans
    (by rw [mul_div_assoc', div_le_div_iff₀ (by linarith) zero_lt_two]; nlinarith)
  nlinarith

private lemma eq_zero_of_quad_ball {a c r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (h : ∀ t : ℝ, |t| ≤ r → 0 ≤ a * t ^ 2 - c * t) : c = 0 :=
  abs_nonpos_iff.mp (abs_le_of_quad_ball (b := 0) ha hr fun t ht ↦ by
    rw [zero_mul, add_zero]; exact h t ht)

/-- **Exact KKT characterization of LASSO minimizers**: for $\eta \ge 0$, $\beta$ globally
minimizes `lassoSqObj Ψ y η` iff $|(\Psi^\top (y - \Psi \beta))_j| \le \eta / 2$ everywhere
and $(\Psi^\top (y - \Psi \beta))_j = (\eta / 2) \, \mathrm{sgn}(\beta_j)$ on active coordinates.
-/
theorem isMinOn_lassoSqObj_iff_kkt (Ψ : Matrix (Fin k) (Fin P) ℝ) (y : Fin k → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (β : Fin P → ℝ) :
    IsMinOn (lassoSqObj Ψ y η) Set.univ β ↔
      (∀ j, |(Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j| ≤ η / 2) ∧
        (∀ j, β j ≠ 0 → (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j = (η / 2) * (if 0 < β j then 1 else -1)) := by
  classical
  constructor
  · intro hmin
    have hcoord : ∀ j (t : ℝ), 0 ≤ (∑ i, Ψ i j ^ 2) * t ^ 2 +
        (η * (|β j + t| - |β j|) - 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j * t) := fun j t ↦ by
      have hdiff := sub_nonneg.mpr (hmin (Set.mem_univ (β + t • Pi.single j 1)))
      have hmv : (∑ i, (Ψ *ᵥ (t • Pi.single j (1 : ℝ))) i ^ 2) = (∑ i, Ψ i j ^ 2) * t ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (Ψ *ᵥ (t • Pi.single j (1 : ℝ))) i = t * Ψ i j by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]]
        ring
      have hsum : (∑ m, (η * (|β m + (t • Pi.single j (1 : ℝ)) m| - |β m|) -
          2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) m * (t • Pi.single j (1 : ℝ)) m)) =
          η * (|β j + t| - |β j|) - 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j * t :=
        (Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
          (fun hmj ↦ absurd (Finset.mem_univ j) hmj)).trans (by simp)
      rwa [lassoSqObj_add_eq, hmv, hsum] at hdiff
    have ha_nn : ∀ j, 0 ≤ ∑ i, Ψ i j ^ 2 := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hact : ∀ j, β j ≠ 0 →
        (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j = (η / 2) * (if 0 < β j then 1 else -1) := fun j hne ↦ by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have h0 := eq_zero_of_quad_ball (ha_nn j) (neg_pos.mpr hneg)
          (c := η + 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j) fun t ht ↦ by
            have ht' := hcoord j t
            rw [abs_of_nonpos (by linarith [(abs_le.mp ht).2]), abs_of_neg hneg] at ht'
            linarith
        split_ifs <;> linarith
      · have h0 := eq_zero_of_quad_ball (ha_nn j) hpos
          (c := 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j - η) fun t ht ↦ by
            have ht' := hcoord j t
            rw [abs_of_nonneg (by linarith [(abs_le.mp ht).1]), abs_of_pos hpos] at ht'
            linarith
        split_ifs with hp <;> [linarith; exact absurd hpos hp]
    refine ⟨fun j ↦ ?_, hact⟩
    by_cases hj : β j = 0
    · have habs := abs_le_of_quad_ball (ha_nn j) zero_lt_one (b := η)
        (c := 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j) fun t _ ↦ by
          have ht' := hcoord j t
          rw [hj, zero_add, abs_zero, sub_zero] at ht'
          linarith
      rw [abs_mul, abs_of_pos zero_lt_two] at habs
      linarith
    · rw [hact j hj, abs_mul, abs_of_nonneg (by linarith)]
      split_ifs <;> norm_num
  · rintro ⟨hdual, hact⟩ β' _
    change lassoSqObj Ψ y η β ≤ lassoSqObj Ψ y η β'
    rw [← sub_nonneg, show β' = β + (β' - β) by abel, lassoSqObj_add_eq]
    refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
    by_cases hj : β j = 0
    · simp only [Pi.sub_apply, hj, zero_add, sub_zero, abs_zero]
      have h1 : 2 * (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j * β' j ≤ 2 * |(Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j| * |β' j| := by
        have := le_abs_self ((Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j * β' j)
        rw [abs_mul] at this
        linarith
      linarith [mul_le_mul_of_nonneg_right (show 2 * |(Ψᵀ *ᵥ (y - Ψ *ᵥ β)) j| ≤ η by
        linarith [hdual j]) (abs_nonneg (β' j))]
    · have hg := hact j hj
      rw [Pi.sub_apply, add_sub_cancel]
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · rw [show (if 0 < β j then (1 : ℝ) else -1) = -1 by split_ifs <;> [linarith; rfl]] at hg
        rw [hg, abs_of_neg hneg]
        nlinarith [neg_le_abs (β' j)]
      · rw [show (if 0 < β j then (1 : ℝ) else -1) = 1 by split_ifs <;> [rfl; linarith]] at hg
        rw [hg, abs_of_pos hpos]
        nlinarith [le_abs_self (β' j)]

end StandardizedAndLasso

/-! ### 2. Standardized Full-Rank Discrepancy Counterexample -/

section DiscrepancyCounterexample

/-- **Standardized full-rank discrepancy counterexample**: on the $4 \times 1$ full-column-rank
standardized design $\Psi = (1/2, 1/2, -1/2, -1/2)^\top$, response $y = (1, 1, -1, -1)^\top$, and
$\eta = 1/2$, `![2]` is the unique global minimizer of the unsquared objective `lassoLiteralObj`
(zero shrinkage), whereas `![7 / 4]` is the unique global minimizer of the convex quadratic
program `lassoSqObj`. -/
theorem not_isMinOn_lassoLiteralObj_eq_lassoSqObj :
    let Ψ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ ![1 / 2, 1 / 2, -1 / 2, -1 / 2] i
    let y : Fin 4 → ℝ := ![1, 1, -1, -1]
    IsStandardizedDesign Ψ ∧
      Function.Injective Ψ.mulVec ∧
      (∀ β : Fin 1 → ℝ, IsMinOn (lassoLiteralObj Ψ y (1 / 2)) Set.univ β ↔ β = ![2]) ∧
      (∀ β : Fin 1 → ℝ, IsMinOn (lassoSqObj Ψ y (1 / 2)) Set.univ β ↔ β = ![7 / 4]) ∧
      IsMinOn (lassoLiteralObj Ψ y (1 / 2)) Set.univ ![2] ∧
      ¬ IsMinOn (lassoSqObj Ψ y (1 / 2)) Set.univ ![2] ∧
      IsMinOn (lassoSqObj Ψ y (1 / 2)) Set.univ ![7 / 4] ∧
      ¬ IsMinOn (lassoLiteralObj Ψ y (1 / 2)) Set.univ ![7 / 4] := by
  intro Ψ y
  have hstd : IsStandardizedDesign Ψ := by
    rw [isStandardizedDesign_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> simp [Ψ, Fin.sum_univ_four] <;> norm_num
  have hinj : Function.Injective Ψ.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Ψ] at h0
    ext j
    fin_cases j
    dsimp
    linarith
  have hsum_sq : ∀ v : Fin 1 → ℝ, ∑ i : Fin 4, (y i - (Ψ *ᵥ v) i) ^ 2 = (2 - v 0) ^ 2 := by
    intro v
    simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, y, Ψ]
    ring
  have heval : ∀ v : Fin 1 → ℝ, lassoLiteralObj Ψ y (1 / 2) v = |2 - v 0| + 1 / 2 * |v 0| := by
    intro v
    rw [lassoLiteralObj_apply, hsum_sq v, Real.sqrt_sq_eq_abs, Matrix.vecL1Norm_def,
      Fin.sum_univ_one]
  have hlit : ∀ β : Fin 1 → ℝ, IsMinOn (lassoLiteralObj Ψ y (1 / 2)) Set.univ β ↔ β = ![2] := by
    intro β
    constructor
    · intro hmin
      have hle : lassoLiteralObj Ψ y (1 / 2) β ≤ lassoLiteralObj Ψ y (1 / 2) ![2] :=
        hmin (Set.mem_univ _)
      rw [heval β, heval ![2]] at hle
      norm_num at hle
      have htri : (2 : ℝ) ≤ |2 - β 0| + |β 0| := by simpa using abs_add_le (2 - β 0) (β 0)
      have habs : |2 - β 0| = 0 := by linarith [abs_nonneg (2 - β 0)]
      ext i
      fin_cases i
      exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm
    · rintro rfl β' _
      change lassoLiteralObj Ψ y (1 / 2) ![2] ≤ lassoLiteralObj Ψ y (1 / 2) β'
      rw [heval ![2], heval β']
      norm_num
      have htri : (2 : ℝ) ≤ |2 - β' 0| + |β' 0| := by simpa using abs_add_le (2 - β' 0) (β' 0)
      linarith [abs_nonneg (2 - β' 0)]
  have hcorr : ∀ β : Fin 1 → ℝ, (Ψᵀ *ᵥ (y - Ψ *ᵥ β)) 0 = 2 - β 0 := by
    intro β
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_one,
      Matrix.transpose_apply, Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, y, Ψ]
    ring
  have hsq : ∀ β : Fin 1 → ℝ, IsMinOn (lassoSqObj Ψ y (1 / 2)) Set.univ β ↔ β = ![7 / 4] := by
    intro β
    rw [isMinOn_lassoSqObj_iff_kkt Ψ y (by norm_num)]
    constructor
    · rintro ⟨hdual, hact⟩
      by_cases h0 : β 0 = 0
      · have hd := hdual 0
        rw [hcorr β, h0, sub_zero] at hd
        norm_num at hd
      · have ha := hact 0 h0
        rw [hcorr β] at ha
        split_ifs at ha
        · ext i; fin_cases i; change β 0 = 7 / 4; linarith
        · exfalso; linarith
    · rintro rfl
      refine ⟨fun j ↦ ?_, fun j _ ↦ ?_⟩ <;>
        fin_cases j <;> dsimp <;> rw [hcorr ![7 / 4]] <;> norm_num
  refine ⟨hstd, hinj, hlit, hsq, (hlit ![2]).mpr rfl, ?_, (hsq ![7 / 4]).mpr rfl, ?_⟩ <;>
    [rw [hsq]; rw [hlit]] <;> intro h <;> have h0 := congrFun h 0 <;> norm_num at h0

end DiscrepancyCounterexample

end Papers.arxiv_2402_10936
