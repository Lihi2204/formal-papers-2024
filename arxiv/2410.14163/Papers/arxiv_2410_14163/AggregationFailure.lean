module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S Dey, Dahye Han, Yang Wang,
   "Aggregation of Bilinear Bipartite Equality Constraints and its Application to Structural
   Model Updating Problem", arXiv:2410.14163, https://arxiv.org/abs/2410.14163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14163.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Failure of Infinite Aggregation Closure for Bilinear Bipartite Sets

Explicit $(1, 2)$ counterexample demonstrating that even the full aggregation closure over all
weights $\lambda \in \mathbb{R}^2$ can strictly contain the convex hull of a two-constraint
bilinear bipartite feasible set, together with the lifted existence result for all dimensions
$n_1 \ge 1$, $n_2 \ge 1$ with $n_1 + n_2 \ge 3$. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_14163.failQ₁` (`failQ₁_def`), `failQ₂` (`failQ₂_def`), `failA`
  (`failA_def`), `failB₁` (`failB₁_def`), `failB₂` (`failB₂_def`), `failC₁` (`failC₁_def`),
  `failC₂` (`failC₂_def`): data of the $(1, 2)$ bilinear bipartite counterexample.
- `Papers.arxiv_2410_14163.failPoint` (`failPoint_def`): the separating point
  $(7/10, 7/8, 1/6)$.
- `Papers.arxiv_2410_14163.fail_bbSet_nonempty` and `fail_constraintsIndependent`: verification
  of the standing feasibility and linear-independence assumptions.
- `Papers.arxiv_2410_14163.failPoint_hyperplane_gt_five`,
  `fail_bbSet_hyperplane_lt_five`, and `failPoint_not_mem_convexHull`: separating hyperplane proof
  that `failPoint` lies outside the convex hull of the feasible set.
- `Papers.arxiv_2410_14163.failPoint_mem_convexHull_aggSet`: six-case piecewise convex
  combination showing `failPoint` belongs to $\mathrm{conv}(S_\lambda)$ for every
  $\lambda \in \mathbb{R}^2$.
- `Papers.arxiv_2410_14163.fail_convexHull_ssubset_aggClosure_univ` and
  `Papers.arxiv_2410_14163.exists_aggClosure_strict_superset`: strict inclusion of the convex
  hull inside the full aggregation closure in $(1, 2)$ and in all positive dimensions with
  $n_1 + n_2 \ge 3$.

## Source correspondence

- `aggregation_submit.tex` (`arXiv:2410.14163v1`):
  - `theorem:agg_no_work` (`fail_convexHull_ssubset_aggClosure_univ`,
    `exists_aggClosure_strict_superset`)
  - `sec:agg_no_work_proof` (separating hyperplane and six-case convex combination certification)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_14163

public section

/-! ### Concrete $(1, 2)$ aggregation-failure instance -/

/-- First bilinear matrix $Q_1$ for the $(1, 2)$ aggregation-failure instance, corresponding to
$-2 x y_1 + 9 x y_2 + y_1 - 5 y_2 = 0$. -/
def failQ₁ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then -2 else 9

theorem failQ₁_def :
    failQ₁ = Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (-2 : ℝ) else 9) := by
  rfl

@[simp]
theorem failQ₁_apply (i : Fin 1) (j : Fin 2) :
    failQ₁ i j = if j = 0 then (-2 : ℝ) else 9 := by
  rfl

/-- Second bilinear matrix $Q_2$ for the $(1, 2)$ aggregation-failure instance, corresponding to
$5 x y_1 + 3 y_1 + 3 y_2 - 6 = 0$. -/
def failQ₂ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 5 else 0

theorem failQ₂_def :
    failQ₂ = Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (5 : ℝ) else 0) := by
  rfl

@[simp]
theorem failQ₂_apply (i : Fin 1) (j : Fin 2) :
    failQ₂ i j = if j = 0 then (5 : ℝ) else 0 := by
  rfl

/-- Shared linear $x$-coefficient vector $a = 0$ for the $(1, 2)$ aggregation-failure instance. -/
def failA : Fin 1 → ℝ := 0

theorem failA_def : failA = (0 : Fin 1 → ℝ) := by
  rfl

@[simp]
theorem failA_apply (i : Fin 1) : failA i = 0 := by
  rfl

/-- First linear $y$-coefficient vector $b_1 = (1, -5)$ for the $(1, 2)$ instance. -/
def failB₁ : Fin 2 → ℝ := ![1, -5]

theorem failB₁_def : failB₁ = (![1, -5] : Fin 2 → ℝ) := by
  rfl

@[simp]
theorem failB₁_zero : failB₁ 0 = 1 := by
  rfl

@[simp]
theorem failB₁_one : failB₁ 1 = -5 := by
  rfl

/-- Second linear $y$-coefficient vector $b_2 = (3, 3)$ for the $(1, 2)$ instance. -/
def failB₂ : Fin 2 → ℝ := ![3, 3]

theorem failB₂_def : failB₂ = (![3, 3] : Fin 2 → ℝ) := by
  rfl

@[simp]
theorem failB₂_zero : failB₂ 0 = 3 := by
  rfl

@[simp]
theorem failB₂_one : failB₂ 1 = 3 := by
  rfl

/-- Constant term $c_1 = 0$ of the first constraint in the $(1, 2)$ instance. -/
def failC₁ : ℝ := 0

theorem failC₁_def : failC₁ = (0 : ℝ) := by
  rfl

/-- Constant term $c_2 = -6$ of the second constraint in the $(1, 2)$ instance. -/
def failC₂ : ℝ := -6

theorem failC₂_def : failC₂ = (-6 : ℝ) := by
  rfl

/-- Separating target point $\hat p = (7/10, 7/8, 1/6) \in [0, 1] \times [0, 1]^2$. -/
noncomputable def failPoint : (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
  (fun _ ↦ 7 / 10, ![7 / 8, 1 / 6])

theorem failPoint_def :
    failPoint = (fun (_ : Fin 1) ↦ (7 / 10 : ℝ), (![7 / 8, 1 / 6] : Fin 2 → ℝ)) := by
  rfl

@[simp]
theorem failPoint_fst (i : Fin 1) : failPoint.1 i = 7 / 10 := by
  rfl

@[simp]
theorem failPoint_snd_zero : failPoint.2 0 = 7 / 8 := by
  rfl

@[simp]
theorem failPoint_snd_one : failPoint.2 1 = 1 / 6 := by
  rfl

/-- Explicit polynomial evaluation of the first constraint on $(x, y_1, y_2)$. -/
theorem fail_bbEval₁ (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    bbEval failQ₁ failA failB₁ failC₁ p =
      -2 * p.1 0 * p.2 0 + 9 * p.1 0 * p.2 1 + p.2 0 - 5 * p.2 1 := by
  simp only [bbEval_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
    failQ₁_apply, failA_apply, failB₁_zero, failB₁_one, failC₁_def, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  ring

/-- Explicit polynomial evaluation of the second constraint on $(x, y_1, y_2)$. -/
theorem fail_bbEval₂ (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    bbEval failQ₂ failA failB₂ failC₂ p =
      5 * p.1 0 * p.2 0 + 3 * p.2 0 + 3 * p.2 1 - 6 := by
  simp only [bbEval_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
    failQ₂_apply, failA_apply, failB₂_zero, failB₂_one, failC₂_def, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  ring

/-- Explicit coordinate characterization of membership in the $(1, 2)$ feasible set. -/
theorem mem_fail_bbSet_iff {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ bbSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ ↔
      (p.1 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      -2 * p.1 0 * p.2 0 + 9 * p.1 0 * p.2 1 + p.2 0 - 5 * p.2 1 = 0 ∧
      5 * p.1 0 * p.2 0 + 3 * p.2 0 + 3 * p.2 1 - 6 = 0 := by
  simp only [mem_bbSet_iff, mem_unitBox_iff, fail_bbEval₁, fail_bbEval₂, Fin.forall_fin_one,
    Fin.forall_fin_two]

/-- Explicit coordinate characterization of membership in the aggregated set $S_\lambda$. -/
theorem mem_fail_aggSet_iff {lam : ℝ × ℝ} {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ lam ↔
      (p.1 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      lam.1 * (-2 * p.1 0 * p.2 0 + 9 * p.1 0 * p.2 1 + p.2 0 - 5 * p.2 1) +
        lam.2 * (5 * p.1 0 * p.2 0 + 3 * p.2 0 + 3 * p.2 1 - 6) = 0 := by
  simp only [mem_aggSet_iff, mem_unitBox_iff, fail_bbEval₁, fail_bbEval₂, Fin.forall_fin_one,
    Fin.forall_fin_two]

/-! ### Standing feasibility and linear-independence assumptions -/

/-- The feasible set of the $(1, 2)$ aggregation-failure instance is nonempty, witnessed by
$(1, 24/35, 6/35)$. -/
theorem fail_bbSet_nonempty :
    (bbSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂).Nonempty := by
  refine ⟨(fun _ ↦ 1, ![24 / 35, 6 / 35]), ?_⟩
  rw [mem_fail_bbSet_iff]
  norm_num

/-- The two bilinear bipartite constraints of the $(1, 2)$ aggregation-failure instance are
linearly independent. -/
theorem fail_constraintsIndependent :
    ConstraintsIndependent failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ := by
  refine constraintsIndependent_of_linear fun lam₁ lam₂ h ↦ ?_
  have h0 := h (fun _ ↦ 0, ![0, 0])
  have h1 := h (fun _ ↦ 0, ![1, 0])
  simp only [fail_bbEval₁, fail_bbEval₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  constructor <;> linarith

/-! ### Separating hyperplane between `failPoint` and `bbSet` -/

/-- The separating linear functional $-2 x + 10 y_1 - 10 y_2$ strictly exceeds $5$ at
`failPoint`. -/
theorem failPoint_hyperplane_gt_five :
    -2 * failPoint.1 0 + 10 * failPoint.2 0 - 10 * failPoint.2 1 > 5 := by
  simp only [failPoint_fst, failPoint_snd_zero, failPoint_snd_one]
  norm_num

/-- Every point in the $(1, 2)$ feasible set satisfies $-2 x + 10 y_1 - 10 y_2 < 5$. -/
theorem fail_bbSet_hyperplane_lt_five :
    ∀ p ∈ bbSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂,
      -2 * p.1 0 + 10 * p.2 0 - 10 * p.2 1 < 5 := by
  intro p hp
  rw [mem_fail_bbSet_iff] at hp
  rcases hp with ⟨⟨⟨hx0, _⟩, ⟨_, hy11⟩, _⟩, heq1, heq2⟩
  set x : ℝ := p.1 0
  set y₁ : ℝ := p.2 0
  set y₂ : ℝ := p.2 1
  set D : ℝ := 45 * x ^ 2 + 8 * x - 18
  have hDy1 : D * y₁ = 54 * x - 30 := by
    have hcomb :
        3 * (-2 * x * y₁ + 9 * x * y₂ + y₁ - 5 * y₂) -
          (9 * x - 5) * (5 * x * y₁ + 3 * y₁ + 3 * y₂ - 6) = 0 := by
      rw [heq1, heq2]
      ring
    linarith [show 3 * (-2 * x * y₁ + 9 * x * y₂ + y₁ - 5 * y₂) -
        (9 * x - 5) * (5 * x * y₁ + 3 * y₁ + 3 * y₂ - 6) =
        -(D * y₁) + (54 * x - 30) by simp only [D]; ring]
  have hDy2 : D * y₂ = 12 * x - 6 := by
    have hcomb :
        (5 * x + 3) * (-2 * x * y₁ + 9 * x * y₂ + y₁ - 5 * y₂) +
          (2 * x - 1) * (5 * x * y₁ + 3 * y₁ + 3 * y₂ - 6) = 0 := by
      rw [heq1, heq2]
      ring
    linarith [show (5 * x + 3) * (-2 * x * y₁ + 9 * x * y₂ + y₁ - 5 * y₂) +
        (2 * x - 1) * (5 * x * y₁ + 3 * y₁ + 3 * y₂ - 6) =
        D * y₂ - (12 * x - 6) by simp only [D]; ring]
  have hD_pos : 0 < D := by
    rcases lt_trichotomy D 0 with hDlt | hDeq | hDgt
    · have hprod : (y₁ - 1) * D < 0 := by
        have hid : (y₁ - 1) * D = -(45 * (x - 23 / 45) ^ 2 + 11 / 45) := by
          have : (y₁ - 1) * D = D * y₁ - D := by ring
          rw [this, hDy1]
          simp only [D]
          ring
        rw [hid]
        nlinarith [sq_nonneg (x - 23 / 45)]
      nlinarith
    · exfalso
      have hx : x = 5 / 9 := by
        rw [hDeq, zero_mul] at hDy1
        linarith
      have hDval : 45 * x ^ 2 + 8 * x - 18 = 0 := hDeq
      rw [hx] at hDval
      norm_num at hDval
    · exact hDgt
  have hnum_pos : 0 < (5 - (-2 * x + 10 * y₁ - 10 * y₂)) * D := by
    have hid :
        (5 - (-2 * x + 10 * y₁ - 10 * y₂)) * D =
          90 * x * (x - 2 / 3) ^ 2 + (19 * x - 12) ^ 2 + 6 := by
      have : (5 - (-2 * x + 10 * y₁ - 10 * y₂)) * D =
          (5 + 2 * x) * D - 10 * (D * y₁) + 10 * (D * y₂) := by ring
      rw [this, hDy1, hDy2]
      simp only [D]
      ring
    rw [hid]
    have h1 : 0 ≤ 90 * x * (x - 2 / 3) ^ 2 := by positivity
    have h2 : 0 ≤ (19 * x - 12) ^ 2 := sq_nonneg _
    linarith
  nlinarith

/-- The target point `failPoint` does not lie in the convex hull of the $(1, 2)$ feasible set. -/
theorem failPoint_not_mem_convexHull :
    failPoint ∉ convexHull ℝ (bbSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂) := by
  intro hmem
  let H : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    {p | -2 * p.1 0 + 10 * p.2 0 - 10 * p.2 1 < 5}
  have hH_conv : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
    have hlin :
        -2 * (a * p.1 0 + b * q.1 0) + 10 * (a * p.2 0 + b * q.2 0) -
          10 * (a * p.2 1 + b * q.2 1) =
          a * (-2 * p.1 0 + 10 * p.2 0 - 10 * p.2 1) +
            b * (-2 * q.1 0 + 10 * q.2 0 - 10 * q.2 1) := by
      ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith
  have hsub : convexHull ℝ (bbSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂) ⊆ H :=
    convexHull_min fail_bbSet_hyperplane_lt_five hH_conv
  have hlt : -2 * failPoint.1 0 + 10 * failPoint.2 0 - 10 * failPoint.2 1 < 5 := hsub hmem
  linarith [failPoint_hyperplane_gt_five]

/-! ### Universal membership of `failPoint` in $\mathrm{conv}(S_\lambda)$ -/

/-- Helper constructor for points in `(Fin 1 → ℝ) × (Fin 2 → ℝ)`. -/
private def mkPt (x y₁ y₂ : ℝ) : (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
  (fun _ ↦ x, ![y₁, y₂])

private theorem mkPt_mem_aggSet {lam : ℝ × ℝ} {x y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy10 : 0 ≤ y₁) (hy11 : y₁ ≤ 1)
    (hy20 : 0 ≤ y₂) (hy21 : y₂ ≤ 1)
    (heq : lam.1 * (-2 * x * y₁ + 9 * x * y₂ + y₁ - 5 * y₂) +
      lam.2 * (5 * x * y₁ + 3 * y₁ + 3 * y₂ - 6) = 0) :
    mkPt x y₁ y₂ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ lam := by
  rw [mem_fail_aggSet_iff]
  exact ⟨⟨⟨hx0, hx1⟩, ⟨hy10, hy11⟩, ⟨hy20, hy21⟩⟩, heq⟩

private theorem mkPt_comb2_eq_failPoint {w₁ w₂ x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂ : ℝ}
    (hx : w₁ * x₁ + w₂ * x₂ = 7 / 10)
    (hy1 : w₁ * y₁₁ + w₂ * y₂₁ = 7 / 8)
    (hy2 : w₁ * y₁₂ + w₂ * y₂₂ = 1 / 6) :
    w₁ • mkPt x₁ y₁₁ y₁₂ + w₂ • mkPt x₂ y₂₁ y₂₂ = failPoint := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i
    simpa [mkPt, failPoint_fst] using hx
  · fin_cases j
    · simpa [mkPt, failPoint_snd_zero] using hy1
    · simpa [mkPt, failPoint_snd_one] using hy2

private theorem mkPt_comb3_eq_failPoint {w₁ w₂ w₃ x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂ x₃ y₃₁ y₃₂ : ℝ}
    (hx : w₁ * x₁ + w₂ * x₂ + w₃ * x₃ = 7 / 10)
    (hy1 : w₁ * y₁₁ + w₂ * y₂₁ + w₃ * y₃₁ = 7 / 8)
    (hy2 : w₁ * y₁₂ + w₂ * y₂₂ + w₃ * y₃₂ = 1 / 6) :
    w₁ • mkPt x₁ y₁₁ y₁₂ + w₂ • mkPt x₂ y₂₁ y₂₂ + w₃ • mkPt x₃ y₃₁ y₃₂ = failPoint := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i
    simpa [mkPt, failPoint_fst] using hx
  · fin_cases j
    · simpa [mkPt, failPoint_snd_zero] using hy1
    · simpa [mkPt, failPoint_snd_one] using hy2

private theorem mkPt_comb4_eq_failPoint
    {w₁ w₂ w₃ w₄ x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂ x₃ y₃₁ y₃₂ x₄ y₄₁ y₄₂ : ℝ}
    (hx : w₁ * x₁ + w₂ * x₂ + w₃ * x₃ + w₄ * x₄ = 7 / 10)
    (hy1 : w₁ * y₁₁ + w₂ * y₂₁ + w₃ * y₃₁ + w₄ * y₄₁ = 7 / 8)
    (hy2 : w₁ * y₁₂ + w₂ * y₂₂ + w₃ * y₃₂ + w₄ * y₄₂ = 1 / 6) :
    w₁ • mkPt x₁ y₁₁ y₁₂ + w₂ • mkPt x₂ y₂₁ y₂₂ + w₃ • mkPt x₃ y₃₁ y₃₂ +
      w₄ • mkPt x₄ y₄₁ y₄₂ = failPoint := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i
    simpa [mkPt, failPoint_fst] using hx
  · fin_cases j
    · simpa [mkPt, failPoint_snd_zero] using hy1
    · simpa [mkPt, failPoint_snd_one] using hy2

/-- Case 1: $\lambda = (0, 1)$. -/
private theorem failPoint_mem_case1 :
    failPoint ∈ convexHull ℝ
      (aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (0, 1)) := by
  have hp1 : mkPt 1 (1 / 2) (2 / 3) ∈
      aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (0, 1) :=
    mkPt_mem_aggSet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hp2 : mkPt (3 / 5) 1 0 ∈
      aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (0, 1) :=
    mkPt_mem_aggSet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hcomb : (1 / 4 : ℝ) • mkPt 1 (1 / 2) (2 / 3) + (3 / 4 : ℝ) • mkPt (3 / 5) 1 0 =
      failPoint :=
    mkPt_comb2_eq_failPoint (by norm_num) (by norm_num) (by norm_num)
  rw [← hcomb]
  exact mem_convexHull_two hp1 hp2 (by norm_num) (by norm_num) (by norm_num)

/-- Case 2: $\lambda = (1, \theta)$ with $\theta \le -5/3$. -/
private theorem failPoint_mem_case2 {θ : ℝ} (hθ : θ ≤ -5 / 3) :
    failPoint ∈ convexHull ℝ
      (aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ)) := by
  have h3t1 : 3 * θ + 1 < 0 := by linarith
  have h8t1 : 8 * θ - 1 < 0 := by linarith
  have h5t2 : 5 * θ - 2 < 0 := by linarith
  have h47 : 1 + 47 * θ < 0 := by linarith
  have h12 : 0 < 1 - 2 * θ := by linarith
  set p₁ := mkPt 0 ((3 * θ + 5) / (3 * θ + 1)) 1
  set p₂ := mkPt 1 (6 * θ / (8 * θ - 1)) 0
  set p₃ := mkPt 1 ((3 * θ - 4) / (8 * θ - 1)) 1
  set p₄ := mkPt ((3 * θ - 1) / (5 * θ - 2)) 1 0
  set w₁ := 47 * (1 + 3 * θ) / (120 * (1 + 47 * θ))
  set w₂ := (122 + 1343 * θ - 1645 * θ ^ 2) / (120 * (1 + 47 * θ) * (1 - 2 * θ))
  set w₃ := (799 * θ - 27) / (120 * (1 + 47 * θ))
  set w₄ := -11 * (1 - 141 * θ) * (2 - 5 * θ) / (120 * (1 + 47 * θ) * (1 - 2 * θ))
  have hp1 : p₁ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet le_rfl zero_le_one ?_ ?_ zero_le_one le_rfl ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h3t1)
    · rw [div_le_one_of_neg h3t1]; linarith
    · field_simp (discharger := linarith); ring
  have hp2 : p₂ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet zero_le_one le_rfl ?_ ?_ le_rfl zero_le_one ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h8t1)
    · rw [div_le_one_of_neg h8t1]; linarith
    · field_simp (discharger := linarith); ring
  have hp3 : p₃ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet zero_le_one le_rfl ?_ ?_ zero_le_one le_rfl ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h8t1)
    · rw [div_le_one_of_neg h8t1]; linarith
    · field_simp (discharger := linarith); ring
  have hp4 : p₄ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl le_rfl zero_le_one ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h5t2)
    · rw [div_le_one_of_neg h5t2]; linarith
    · field_simp (discharger := linarith); ring
  have hw1 : 0 ≤ w₁ := div_nonneg_of_nonpos (by linarith) (by linarith)
  have hw2 : 0 ≤ w₂ := by
    refine div_nonneg_of_nonpos ?_ (by nlinarith)
    nlinarith
  have hw3 : 0 ≤ w₃ := div_nonneg_of_nonpos (by linarith) (by linarith)
  have hw4 : 0 ≤ w₄ := div_nonneg_of_nonpos (by nlinarith) (by nlinarith)
  have hsum : w₁ + w₂ + w₃ + w₄ = 1 := by
    simp only [w₁, w₂, w₃, w₄]
    field_simp (discharger := first | positivity | linarith)
    ring
  have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ + w₄ • p₄ = failPoint := by
    refine mkPt_comb4_eq_failPoint ?_ ?_ ?_
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      ring
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      ring
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      ring
  rw [← hcomb]
  exact mem_convexHull_four hp1 hp2 hp3 hp4 hw1 hw2 hw3 hw4 hsum

/-- Case 3: $\lambda = (1, \theta)$ with $-5/3 \le \theta \le -3/5$. -/
private theorem failPoint_mem_case3 {θ : ℝ} (hlo : -5 / 3 ≤ θ) (hhi : θ ≤ -3 / 5) :
    failPoint ∈ convexHull ℝ
      (aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ)) := by
  have h8t1 : 8 * θ - 1 < 0 := by linarith
  have h5t2 : 5 * θ - 2 < 0 := by linarith
  have h3t4 : 3 * θ - 4 < 0 := by linarith
  have h5t11 : 5 * θ - 11 < 0 := by linarith
  have h2t1 : 2 * θ - 1 < 0 := by linarith
  set p₁ := mkPt ((3 * θ + 5) / 9) 0 1
  set p₂ := mkPt 1 (6 * θ / (8 * θ - 1)) 0
  set p₃ := mkPt 1 ((3 * θ - 4) / (8 * θ - 1)) 1
  set p₄ := mkPt ((3 * θ - 1) / (5 * θ - 2)) 1 0
  set w₁ := 141 / (40 * (3 * θ - 4) * (5 * θ - 11))
  set w₂ := (402 - 595 * θ + 100 * θ ^ 2) / (120 * (2 * θ - 1) * (5 * θ - 11))
  set w₃ := (457 - 1060 * θ + 300 * θ ^ 2) / (120 * (3 * θ - 4) * (5 * θ - 11))
  set w₄ := (5 * θ - 2) * (180 * θ - 349) / (120 * (2 * θ - 1) * (5 * θ - 11))
  have hp1 : p₁ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet (by linarith) (by linarith) le_rfl zero_le_one zero_le_one le_rfl ?_
    ring
  have hp2 : p₂ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet zero_le_one le_rfl ?_ ?_ le_rfl zero_le_one ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h8t1)
    · rw [div_le_one_of_neg h8t1]; linarith
    · field_simp (discharger := linarith); ring
  have hp3 : p₃ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet zero_le_one le_rfl ?_ ?_ zero_le_one le_rfl ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h8t1)
    · rw [div_le_one_of_neg h8t1]; linarith
    · field_simp (discharger := linarith); ring
  have hp4 : p₄ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl le_rfl zero_le_one ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h5t2)
    · rw [div_le_one_of_neg h5t2]; linarith
    · field_simp (discharger := linarith); ring
  have hw1 : 0 ≤ w₁ := div_nonneg (by norm_num) (by nlinarith)
  have hw2 : 0 ≤ w₂ := div_nonneg (by nlinarith) (by nlinarith)
  have hw3 : 0 ≤ w₃ := div_nonneg (by nlinarith) (by nlinarith)
  have hw4 : 0 ≤ w₄ := div_nonneg (by nlinarith) (by nlinarith)
  have hsum : w₁ + w₂ + w₃ + w₄ = 1 := by
    simp only [w₁, w₂, w₃, w₄]
    field_simp (discharger := first | positivity | linarith)
    ring
  have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ + w₄ • p₄ = failPoint := by
    refine mkPt_comb4_eq_failPoint ?_ ?_ ?_
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      ring
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      ring
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      ring
  rw [← hcomb]
  exact mem_convexHull_four hp1 hp2 hp3 hp4 hw1 hw2 hw3 hw4 hsum

/-- Case 4: $\lambda = (1, \theta)$ with $-3/5 \le \theta \le -211/665$. -/
private theorem failPoint_mem_case4 {θ : ℝ} (hlo : -3 / 5 ≤ θ) (hhi : θ ≤ -211 / 665) :
    failPoint ∈ convexHull ℝ
      (aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ)) := by
  have h8t1 : 8 * θ - 1 < 0 := by linarith
  have h5t7 : 0 < 5 * θ + 7 := by linarith
  have h5t2 : 5 * θ - 2 < 0 := by linarith
  have h2t1 : -1 + 2 * θ < 0 := by linarith
  have hθ2_le : θ ^ 2 ≤ 9 / 25 := by nlinarith
  have hθ3_ge : -(27 / 125 : ℝ) ≤ θ ^ 3 := by
    have : θ ^ 3 - (-(27 / 125)) = (θ + 3 / 5) * ((θ - 3 / 10) ^ 2 + 27 / 100) := by ring
    nlinarith [sq_nonneg (θ - 3 / 10)]
  set D : ℝ := 65 - 556 * θ - 160 * θ ^ 2 + 75 * θ ^ 3
  have hD : 0 < D := by simp only [D]; nlinarith
  set p₁ := mkPt ((3 * θ + 5) / 9) 0 1
  set p₂ := mkPt 1 (6 * θ / (8 * θ - 1)) 0
  set p₃ := mkPt (4 / (5 * θ + 7)) 1 1
  set p₄ := mkPt ((3 * θ - 1) / (5 * θ - 2)) 1 0
  set w₁ := -3 * (211 + 665 * θ) / (40 * D)
  set w₂ := (-1 + 8 * θ) * (958 - 785 * θ - 800 * θ ^ 2 + 375 * θ ^ 3) /
    (40 * (-1 + 2 * θ) * D)
  set w₃ := (7 + 5 * θ) * (457 - 1060 * θ + 300 * θ ^ 2) / (120 * D)
  set w₄ := (-2 + 5 * θ) * (1813 - 17094 * θ - 3355 * θ ^ 2 + 1200 * θ ^ 3) /
    (120 * (-1 + 2 * θ) * D)
  have hp1 : p₁ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet (by linarith) (by linarith) le_rfl zero_le_one zero_le_one le_rfl ?_
    ring
  have hp2 : p₂ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet zero_le_one le_rfl ?_ ?_ le_rfl zero_le_one ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h8t1)
    · rw [div_le_one_of_neg h8t1]; linarith
    · field_simp (discharger := linarith); ring
  have hp3 : p₃ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl zero_le_one le_rfl ?_
    · exact div_nonneg (by norm_num) (le_of_lt h5t7)
    · rw [div_le_one h5t7]; linarith
    · field_simp [ne_of_gt h5t7]; ring
  have hp4 : p₄ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl le_rfl zero_le_one ?_
    · exact div_nonneg_of_nonpos (by linarith) (le_of_lt h5t2)
    · rw [div_le_one_of_neg h5t2]; linarith
    · field_simp (discharger := linarith); ring
  have hw1 : 0 ≤ w₁ := div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ w₂ := by
    have hpoly : 0 ≤ 958 - 785 * θ - 800 * θ ^ 2 + 375 * θ ^ 3 := by nlinarith
    exact div_nonneg_of_nonpos (by nlinarith) (by nlinarith)
  have hw3 : 0 ≤ w₃ := div_nonneg (by nlinarith [sq_nonneg θ]) (by linarith)
  have hw4 : 0 ≤ w₄ := by
    have hpoly : 0 ≤ 1813 - 17094 * θ - 3355 * θ ^ 2 + 1200 * θ ^ 3 := by nlinarith
    exact div_nonneg_of_nonpos (by nlinarith) (by nlinarith)
  have hsum : w₁ + w₂ + w₃ + w₄ = 1 := by
    simp only [w₁, w₂, w₃, w₄]
    field_simp (discharger := first | positivity | linarith)
    simp only [D]
    ring
  have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ + w₄ • p₄ = failPoint := by
    refine mkPt_comb4_eq_failPoint ?_ ?_ ?_
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      simp only [D]
      ring
    · simp only [w₁, w₂, w₃, w₄]
      field_simp (discharger := first | positivity | linarith)
      simp only [D]
      ring
    · simp only [w₁, w₂, w₃, w₄]
      field_simp [ne_of_gt hD]
      simp only [D]
      ring
  rw [← hcomb]
  exact mem_convexHull_four hp1 hp2 hp3 hp4 hw1 hw2 hw3 hw4 hsum

/-- Case 5: $\lambda = (1, \theta)$ with either $-211/665 \le \theta \le 1/3$ or
$\theta \ge 1/3$ and $844 + 863\theta - 2055\theta^2 \le 0$. -/
private theorem failPoint_mem_case5 {θ : ℝ}
    (hθ : (-211 / 665 ≤ θ ∧ θ ≤ 1 / 3) ∨
      (1 / 3 ≤ θ ∧ 844 + 863 * θ - 2055 * θ ^ 2 ≤ 0)) :
    failPoint ∈ convexHull ℝ
      (aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ)) := by
  have h5t7 : 0 < 5 * θ + 7 := by rcases hθ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have h35 : 0 < 3 + 5 * θ := by rcases hθ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have h211 : 0 ≤ 211 + 665 * θ := by rcases hθ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  set D : ℝ := 1249 + 728 * θ - 3405 * θ ^ 2
  set Q : ℝ := 844 + 863 * θ - 2055 * θ ^ 2
  set N : ℝ := -(-1 + 2 * θ) * (211 + 665 * θ)
  have hsigns :
      ((-1 + 2 * θ < 0 ∧ -2 + 5 * θ < 0 ∧ 0 < D ∧ 0 ≤ Q ∧ Q ≤ D ∧ 0 ≤ N ∧ N ≤ D) ∨
       (0 < -1 + 2 * θ ∧ 0 < -2 + 5 * θ ∧ D < 0 ∧ Q ≤ 0 ∧ D ≤ Q ∧ N ≤ 0 ∧ D ≤ N)) := by
    rcases hθ with ⟨hlo, hhi⟩ | ⟨hlo, hQ⟩
    · left
      refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [D]; nlinarith
      · simp only [Q]; nlinarith
      · simp only [D, Q]; nlinarith
      · simp only [N]; nlinarith
      · simp only [D, N]; nlinarith
    · have hgt : 4 / 5 < θ := by
        by_contra hle
        push Not at hle
        have hpos : 0 < 844 + 863 * θ - 2055 * θ ^ 2 := by nlinarith
        linarith
      right
      refine ⟨by linarith, by linarith, ?_, hQ, ?_, ?_, ?_⟩
      · simp only [D]; nlinarith
      · simp only [D, Q]; nlinarith
      · simp only [N]; nlinarith
      · simp only [D, N]; nlinarith
  have hD_ne : D ≠ 0 := by rcases hsigns with h | h <;> linarith
  have h2t1_ne : -1 + 2 * θ ≠ 0 := by rcases hsigns with h | h <;> linarith
  have h5t2_ne : 5 * θ - 2 ≠ 0 := by rcases hsigns with h | h <;> linarith
  set p₁ := mkPt (4 / (5 * θ + 7)) 1 1
  set p₂ := mkPt 1 (Q / D) (N / D)
  set p₃ := mkPt ((3 * θ - 1) / (5 * θ - 2)) 1 0
  set w₁ := 47 * (7 + 5 * θ) / (1080 * (3 + 5 * θ))
  set w₂ := (-D) / (1080 * (-1 + 2 * θ) * (3 + 5 * θ))
  set w₃ := 277 * (-2 + 5 * θ) / (1080 * (-1 + 2 * θ))
  have hp1 : p₁ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl zero_le_one le_rfl ?_
    · exact div_nonneg (by norm_num) (le_of_lt h5t7)
    · rw [div_le_one h5t7]
      rcases hθ with ⟨hlo, _⟩ | ⟨hlo, _⟩ <;> linarith
    · field_simp [ne_of_gt h5t7]; ring
  have hp2 : p₂ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet zero_le_one le_rfl ?_ ?_ ?_ ?_ ?_
    · rcases hsigns with h | h
      · exact div_nonneg h.2.2.2.1 (le_of_lt h.2.2.1)
      · exact div_nonneg_of_nonpos h.2.2.2.1 (le_of_lt h.2.2.1)
    · rcases hsigns with h | h
      · rw [div_le_one h.2.2.1]; exact h.2.2.2.2.1
      · rw [div_le_one_of_neg h.2.2.1]; exact h.2.2.2.2.1
    · rcases hsigns with h | h
      · exact div_nonneg h.2.2.2.2.2.1 (le_of_lt h.2.2.1)
      · exact div_nonneg_of_nonpos h.2.2.2.2.2.1 (le_of_lt h.2.2.1)
    · rcases hsigns with h | h
      · rw [div_le_one h.2.2.1]; exact h.2.2.2.2.2.2
      · rw [div_le_one_of_neg h.2.2.1]; exact h.2.2.2.2.2.2
    · field_simp [hD_ne]
      simp only [D, Q, N]
      ring
  have hp3 : p₃ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl le_rfl zero_le_one ?_
    · rcases hsigns with h | h
      · exact div_nonneg_of_nonpos (by rcases hθ with ⟨_, hhi⟩ | ⟨_, _⟩ <;> linarith)
          (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    · rcases hsigns with h | h
      · rw [div_le_one_of_neg (by linarith)]; linarith
      · rw [div_le_one (by linarith)]; linarith
    · field_simp (discharger := grind); ring
  have hw1 : 0 ≤ w₁ := div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ w₂ := by
    rcases hsigns with h | h
    · exact div_nonneg_of_nonpos (by linarith) (by nlinarith)
    · exact div_nonneg (by linarith) (by nlinarith)
  have hw3 : 0 ≤ w₃ := by
    rcases hsigns with h | h
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
  have hsum : w₁ + w₂ + w₃ = 1 := by
    simp only [w₁, w₂, w₃]
    field_simp (discharger := first | positivity | grind)
    simp only [D]
    ring
  have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = failPoint := by
    refine mkPt_comb3_eq_failPoint ?_ ?_ ?_
    · simp only [w₁, w₂, w₃]
      field_simp (discharger := first | positivity | grind)
      simp only [D]
      ring
    · simp only [w₁, w₂, w₃]
      field_simp (discharger := first | positivity | grind)
      simp only [Q]
      ring
    · simp only [w₁, w₂, w₃]
      field_simp (discharger := first | positivity | grind)
      simp only [N]
      ring
  rw [← hcomb]
  exact mem_convexHull_three hp1 hp2 hp3 hw1 hw2 hw3 hsum

/-- Case 6: $\lambda = (1, \theta)$ with $\theta \ge 1/3$ and
$844 + 863\theta - 2055\theta^2 \ge 0$. -/
private theorem failPoint_mem_case6 {θ : ℝ} (hlo : 1 / 3 ≤ θ)
    (hQ : 0 ≤ 844 + 863 * θ - 2055 * θ ^ 2) :
    failPoint ∈ convexHull ℝ
      (aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ)) := by
  have h5t7 : 0 < 5 * θ + 7 := by linarith
  have h3t4 : 0 < 3 * θ + 4 := by linarith
  have h68 : 0 < 68 + 69 * θ := by linarith
  have h21 : 0 < 21 + 115 * θ := by linarith
  set D : ℝ := 712 + 6629 * θ + 5685 * θ ^ 2
  have hD : 0 < D := by simp only [D]; nlinarith
  set p₁ := mkPt (4 / (5 * θ + 7)) 1 1
  set p₂ := mkPt 1 0 (6 * θ / (3 * θ + 4))
  set p₃ := mkPt (2 * (976 + 1137 * θ) / (45 * (68 + 69 * θ))) 1
    ((844 + 863 * θ - 2055 * θ ^ 2) / (27 * (4 + 3 * θ) * (21 + 115 * θ)))
  set w₁ := (7 + 5 * θ) * (-412 + 1635 * θ) / (16 * D)
  set w₂ : ℝ := 1 / 8
  set w₃ := 9 * (68 + 69 * θ) * (21 + 115 * θ) / (16 * D)
  have hp1 : p₁ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl zero_le_one le_rfl ?_
    · exact div_nonneg (by norm_num) (le_of_lt h5t7)
    · rw [div_le_one h5t7]; linarith
    · field_simp [ne_of_gt h5t7]; ring
  have hp2 : p₂ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    refine mkPt_mem_aggSet zero_le_one le_rfl le_rfl zero_le_one ?_ ?_ ?_
    · exact div_nonneg (by linarith) (le_of_lt h3t4)
    · rw [div_le_one h3t4]
      have hlt1 : θ < 1 := by nlinarith
      linarith
    · field_simp [ne_of_gt h3t4]; ring
  have hp3 : p₃ ∈ aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
    have hden3 : 0 < 27 * (4 + 3 * θ) * (21 + 115 * θ) := by nlinarith
    refine mkPt_mem_aggSet ?_ ?_ zero_le_one le_rfl ?_ ?_ ?_
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
    · exact div_nonneg hQ (le_of_lt hden3)
    · rw [div_le_one hden3]; nlinarith
    · field_simp [ne_of_gt h68, ne_of_gt h3t4, ne_of_gt h21]
      ring
  have hw1 : 0 ≤ w₁ := div_nonneg (by nlinarith) (by linarith)
  have hw2 : 0 ≤ w₂ := by norm_num [w₂]
  have hw3 : 0 ≤ w₃ := div_nonneg (by nlinarith) (by linarith)
  have hsum : w₁ + w₂ + w₃ = 1 := by
    simp only [w₁, w₂, w₃]
    field_simp [ne_of_gt hD]
    simp only [D]
    ring
  have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = failPoint := by
    refine mkPt_comb3_eq_failPoint ?_ ?_ ?_
    · simp only [w₁, w₂, w₃]
      field_simp [ne_of_gt hD, ne_of_gt h5t7, ne_of_gt h68]
      simp only [D]
      ring
    · simp only [w₁, w₂, w₃]
      field_simp [ne_of_gt hD]
      simp only [D]
      ring
    · simp only [w₁, w₂, w₃]
      field_simp [ne_of_gt hD, ne_of_gt h3t4, ne_of_gt h21]
      simp only [D]
      ring
  rw [← hcomb]
  exact mem_convexHull_three hp1 hp2 hp3 hw1 hw2 hw3 hsum

/-- The separating point `failPoint` belongs to $\mathrm{conv}(S_\lambda)$ for every aggregation
weight vector $\lambda \in \mathbb{R}^2$. -/
theorem failPoint_mem_convexHull_aggSet (lam : ℝ × ℝ) :
    failPoint ∈ convexHull ℝ
      (aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ lam) := by
  by_cases h1 : lam.1 = 0
  · by_cases h2 : lam.2 = 0
    · have hlam : lam = (0, 0) := Prod.ext h1 h2
      rw [hlam, aggSet_zero_zero]
      refine subset_convexHull ℝ _ ?_
      rw [mem_unitBox_iff, Fin.forall_fin_one, Fin.forall_fin_two]
      simp only [failPoint_fst, failPoint_snd_zero, failPoint_snd_one, Set.mem_Icc]
      norm_num
    · have hscale :
          aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ lam =
            aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (0, 1) := by
        have h := aggSet_smul_eq failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ h2 (0, 1)
        have hpair : (lam.2 * 0, lam.2 * 1) = lam := Prod.ext (by simp [h1]) (mul_one _)
        rw [hpair] at h
        exact h
      rw [hscale]
      exact failPoint_mem_case1
  · set θ : ℝ := lam.2 / lam.1
    have hscale :
        aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ lam =
          aggSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ (1, θ) := by
      have h := aggSet_smul_eq failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ h1 (1, θ)
      have hpair : (lam.1 * 1, lam.1 * θ) = lam := Prod.ext (mul_one _) (mul_div_cancel₀ _ h1)
      rw [hpair] at h
      exact h
    rw [hscale]
    by_cases hc2 : θ ≤ -5 / 3
    · exact failPoint_mem_case2 hc2
    · by_cases hc3 : θ ≤ -3 / 5
      · exact failPoint_mem_case3 (le_of_not_ge hc2) hc3
      · by_cases hc4 : θ ≤ -211 / 665
        · exact failPoint_mem_case4 (le_of_not_ge hc3) hc4
        · by_cases hc5a : θ ≤ 1 / 3
          · exact failPoint_mem_case5 (Or.inl ⟨le_of_not_ge hc4, hc5a⟩)
          · by_cases hc5b : 844 + 863 * θ - 2055 * θ ^ 2 ≤ 0
            · exact failPoint_mem_case5 (Or.inr ⟨le_of_not_ge hc5a, hc5b⟩)
            · exact failPoint_mem_case6 (le_of_not_ge hc5a) (le_of_not_ge hc5b)

/-! ### Main aggregation-failure theorems -/

/-- For the $(1, 2)$ counterexample, the convex hull of the feasible set is a strict subset of
the aggregation closure over all $\lambda \in \mathbb{R}^2$. -/
theorem fail_convexHull_ssubset_aggClosure_univ :
    convexHull ℝ (bbSet failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂) ⊂
      aggClosure failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ Set.univ := by
  refine ⟨convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ _, ?_⟩
  intro hsub
  have hmem : failPoint ∈
      aggClosure failQ₁ failQ₂ failA failA failB₁ failB₂ failC₁ failC₂ Set.univ := by
    rw [mem_aggClosure_iff]
    intro lam _
    exact failPoint_mem_convexHull_aggSet lam
  exact failPoint_not_mem_convexHull (hsub hmem)

/-- In every positive dimension pair $(n_1, n_2)$ with $n_1 + n_2 \ge 3$, there exists a feasible,
linearly independent bilinear bipartite instance whose convex hull is strictly contained in its
aggregation closure over all $\lambda \in \mathbb{R}^2$. -/
theorem exists_aggClosure_strict_superset {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn : 3 ≤ n₁ + n₂) :
    ∃ (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
      (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ),
      (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂).Nonempty ∧
      ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ ∧
      convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊂
        aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ Set.univ :=
  lift_one_two_agg_failure hn₁ hn₂ hn fail_bbSet_nonempty fail_constraintsIndependent
    fail_convexHull_ssubset_aggClosure_univ

end

end Papers.arxiv_2410_14163
