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

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_14163.HyperbolaGeometry

/-!
# Illustrative Two-Variable Aggregation Example

Worked two-variable ($n_1 = n_2 = 1$) example $(x + 1/2)y = 1/2$, $(x - 1)(y + 3/2) = -1$ over
$[0, 1]^2$, demonstrating that intersecting the convex hulls of the two individual constraints
strictly overestimates $\mathrm{conv}(S) = \{(1/2, 1/2)\}$, whereas adding the third aggregation
weight $\lambda = (1, -1)$ recovers the exact convex hull, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_14163.exOneQ₁`, `Papers.arxiv_2410_14163.exOneQ₁_def`,
  `Papers.arxiv_2410_14163.exOneQ₁_apply`, `Papers.arxiv_2410_14163.exOneQ₂`,
  `Papers.arxiv_2410_14163.exOneQ₂_def`, `Papers.arxiv_2410_14163.exOneQ₂_apply`,
  `Papers.arxiv_2410_14163.exOneA₁`, `Papers.arxiv_2410_14163.exOneA₁_def`,
  `Papers.arxiv_2410_14163.exOneA₁_apply`, `Papers.arxiv_2410_14163.exOneA₂`,
  `Papers.arxiv_2410_14163.exOneA₂_def`, `Papers.arxiv_2410_14163.exOneA₂_apply`,
  `Papers.arxiv_2410_14163.exOneB₁`, `Papers.arxiv_2410_14163.exOneB₁_def`,
  `Papers.arxiv_2410_14163.exOneB₁_apply`, `Papers.arxiv_2410_14163.exOneB₂`,
  `Papers.arxiv_2410_14163.exOneB₂_def`, `Papers.arxiv_2410_14163.exOneB₂_apply`,
  `Papers.arxiv_2410_14163.exOneC₁`, `Papers.arxiv_2410_14163.exOneC₁_def`,
  `Papers.arxiv_2410_14163.exOneC₂`, `Papers.arxiv_2410_14163.exOneC₂_def`:
  bilinear matrices, linear coefficient vectors, and constant terms of the two-variable example.
- `Papers.arxiv_2410_14163.exOne_bbSet_eq_singleton`,
  `Papers.arxiv_2410_14163.exOne_nonempty`,
  `Papers.arxiv_2410_14163.exOne_constraintsIndependent`,
  `Papers.arxiv_2410_14163.exOne_convexHull_eq_singleton`:
  the feasible set is the singleton $\{(1/2, 1/2)\}$, nonempty, with linearly independent
  constraints.
- `Papers.arxiv_2410_14163.exOne_two_agg_strict_superset`:
  intersecting only $\mathrm{conv}(S_{(1, 0)})$ and $\mathrm{conv}(S_{(0, 1)})$ strictly contains
  $\mathrm{conv}(S)$.
- `Papers.arxiv_2410_14163.exOne_aggSet_one_neg_one`,
  `Papers.arxiv_2410_14163.exOne_three_agg_eq_convexHull`:
  the diagonal aggregation $\lambda = (1, -1)$ together with $(1, 0)$ and $(0, 1)$ recovers
  $\mathrm{conv}(S)$ exactly.

## Source correspondence

- `aggregation_submit.tex` (`arXiv:2410.14163v1`):
  - `ex:n1=n2=1` (`exOneQ₁`..`exOneC₂`, `exOne_bbSet_eq_singleton`, `exOne_nonempty`,
    `exOne_constraintsIndependent`, `exOne_convexHull_eq_singleton`,
    `exOne_two_agg_strict_superset`, `exOne_aggSet_one_neg_one`,
    `exOne_three_agg_eq_convexHull`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_14163

public section

/-- First bilinear matrix $Q_1 = (1)$ for the two-variable example $(x + 1/2) y = 1/2$. -/
def exOneQ₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Explicit definition of `exOneQ₁`. -/
theorem exOneQ₁_def : exOneQ₁ = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `exOneQ₁`. -/
@[simp]
theorem exOneQ₁_apply (i j : Fin 1) : exOneQ₁ i j = 1 := by rfl

/-- Second bilinear matrix $Q_2 = (1)$ for the two-variable example $(x - 1)(y + 3/2) = -1$. -/
def exOneQ₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Explicit definition of `exOneQ₂`. -/
theorem exOneQ₂_def : exOneQ₂ = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `exOneQ₂`. -/
@[simp]
theorem exOneQ₂_apply (i j : Fin 1) : exOneQ₂ i j = 1 := by rfl

/-- Linear $x$-coefficient $a_1 = 0$ for the first constraint
$xy + \frac{1}{2} y - \frac{1}{2} = 0$. -/
def exOneA₁ : Fin 1 → ℝ := fun _ ↦ 0

/-- Explicit definition of `exOneA₁`. -/
theorem exOneA₁_def : exOneA₁ = fun _ ↦ 0 := by rfl

/-- Entrywise evaluation of `exOneA₁`. -/
@[simp]
theorem exOneA₁_apply (i : Fin 1) : exOneA₁ i = 0 := by rfl

/-- Linear $x$-coefficient $a_2 = \frac{3}{2}$ for the second constraint
$xy + \frac{3}{2} x - y - \frac{1}{2} = 0$. -/
noncomputable def exOneA₂ : Fin 1 → ℝ := fun _ ↦ 3 / 2

/-- Explicit definition of `exOneA₂`. -/
theorem exOneA₂_def : exOneA₂ = fun _ ↦ 3 / 2 := by rfl

/-- Entrywise evaluation of `exOneA₂`. -/
@[simp]
theorem exOneA₂_apply (i : Fin 1) : exOneA₂ i = 3 / 2 := by rfl

/-- Linear $y$-coefficient $b_1 = \frac{1}{2}$ for the first constraint. -/
noncomputable def exOneB₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2

/-- Explicit definition of `exOneB₁`. -/
theorem exOneB₁_def : exOneB₁ = fun _ ↦ 1 / 2 := by rfl

/-- Entrywise evaluation of `exOneB₁`. -/
@[simp]
theorem exOneB₁_apply (i : Fin 1) : exOneB₁ i = 1 / 2 := by rfl

/-- Linear $y$-coefficient $b_2 = -1$ for the second constraint. -/
def exOneB₂ : Fin 1 → ℝ := fun _ ↦ -1

/-- Explicit definition of `exOneB₂`. -/
theorem exOneB₂_def : exOneB₂ = fun _ ↦ -1 := by rfl

/-- Entrywise evaluation of `exOneB₂`. -/
@[simp]
theorem exOneB₂_apply (i : Fin 1) : exOneB₂ i = -1 := by rfl

/-- Constant term $c_1 = -\frac{1}{2}$ for the first constraint. -/
noncomputable def exOneC₁ : ℝ := -1 / 2

/-- Explicit value of `exOneC₁`. -/
theorem exOneC₁_def : exOneC₁ = -1 / 2 := by rfl

/-- Constant term $c_2 = -\frac{1}{2}$ for the second constraint. -/
noncomputable def exOneC₂ : ℝ := -1 / 2

/-- Explicit value of `exOneC₂`. -/
theorem exOneC₂_def : exOneC₂ = -1 / 2 := by rfl

private theorem exOne_eval1 (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    bbEval exOneQ₁ exOneA₁ exOneB₁ exOneC₁ p =
      p.1 0 * p.2 0 + (1 / 2 : ℝ) * p.2 0 - 1 / 2 := by
  simp only [bbEval_apply, exOneQ₁, exOneA₁, exOneB₁, exOneC₁, dotProduct, Matrix.mulVec,
    Matrix.of_apply, Fin.sum_univ_one]
  ring

private theorem exOne_eval2 (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    bbEval exOneQ₂ exOneA₂ exOneB₂ exOneC₂ p =
      p.1 0 * p.2 0 + (3 / 2 : ℝ) * p.1 0 - p.2 0 - 1 / 2 := by
  simp only [bbEval_apply, exOneQ₂, exOneA₂, exOneB₂, exOneC₂, dotProduct, Matrix.mulVec,
    Matrix.of_apply, Fin.sum_univ_one]
  ring

/-- The feasible set of the two-variable example is the singleton $\{(1/2, 1/2)\}$. -/
theorem exOne_bbSet_eq_singleton :
    bbSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂ =
      {(fun _ ↦ 1 / 2, fun _ ↦ 1 / 2)} := by
  ext p
  simp only [mem_bbSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, _⟩, h1, h2⟩
    have hxy : p.1 0 = p.2 0 := by linarith
    have hq : (p.1 0 - 1 / 2) * (p.1 0 + 1) = 0 := by
      rw [← hxy] at h1
      linarith
    have hx0 : 0 ≤ p.1 0 := (hx 0).1
    have hval : p.1 0 = 1 / 2 := by
      rcases mul_eq_zero.mp hq with h | h <;> linarith
    ext i
    · fin_cases i; exact hval
    · fin_cases i; exact hxy.symm.trans hval
  · rintro rfl
    refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, by norm_num, by norm_num⟩

/-- The feasible set of the two-variable example is nonempty. -/
theorem exOne_nonempty :
    (bbSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂).Nonempty := by
  rw [exOne_bbSet_eq_singleton]
  exact Set.singleton_nonempty _

/-- The two constraints of the two-variable example are linearly independent. -/
theorem exOne_constraintsIndependent :
    ConstraintsIndependent exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂ := by
  apply constraintsIndependent_of_linear
  intro lam₁ lam₂ h
  have h00 := h (fun _ ↦ 0, fun _ ↦ 0)
  have h10 := h (fun _ ↦ 1, fun _ ↦ 0)
  simp only [exOne_eval1, exOne_eval2] at h00 h10
  constructor <;> linarith

/-- The convex hull of the feasible set of the two-variable example is $\{(1/2, 1/2)\}$. -/
theorem exOne_convexHull_eq_singleton :
    convexHull ℝ (bbSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂) =
      {(fun _ ↦ 1 / 2, fun _ ↦ 1 / 2)} := by
  rw [exOne_bbSet_eq_singleton, convexHull_singleton]

/-- Intersecting only the convex hulls of the two individual constraints strictly overestimates
$\mathrm{conv}(S)$ in the two-variable example, as witnessed by $(1/2, 5/8)$. -/
theorem exOne_two_agg_strict_superset :
    convexHull ℝ (bbSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂) ⊂
      aggClosure exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
        {(1, 0), (0, 1)} := by
  refine ⟨convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ _, ?_⟩
  intro hsub
  let q : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1 / 2, fun _ ↦ 5 / 8)
  have hq_not : q ∉
      convexHull ℝ (bbSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂) := by
    rw [exOne_convexHull_eq_singleton, Set.mem_singleton_iff]
    intro heq
    have := congrArg (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) heq
    norm_num [q] at this
  have hq_mem : q ∈
      aggClosure exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
        {(1, 0), (0, 1)} := by
    rw [mem_aggClosure_iff]
    intro lam hlam
    rcases hlam with rfl | rfl
    · let p₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
      let p₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, fun _ ↦ 1 / 3)
      let p₃ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1 / 2, fun _ ↦ 1 / 2)
      have hp₁ : p₁ ∈ aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
          (1, 0) := by
        rw [mem_aggSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2]
        refine ⟨⟨fun _ ↦ by norm_num [p₁], fun _ ↦ by norm_num [p₁]⟩, by norm_num [p₁]⟩
      have hp₂ : p₂ ∈ aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
          (1, 0) := by
        rw [mem_aggSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2]
        refine ⟨⟨fun _ ↦ by norm_num [p₂], fun _ ↦ by norm_num [p₂]⟩, by norm_num [p₂]⟩
      have hp₃ : p₃ ∈ aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
          (1, 0) := by
        rw [mem_aggSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2]
        refine ⟨⟨fun _ ↦ by norm_num [p₃], fun _ ↦ by norm_num [p₃]⟩, by norm_num [p₃]⟩
      have hcomb : (3 / 8 : ℝ) • p₁ + (3 / 8 : ℝ) • p₂ + (1 / 4 : ℝ) • p₃ = q := by
        ext i <;> fin_cases i <;> norm_num [p₁, p₂, p₃, q]
      rw [← hcomb]
      exact mem_convexHull_three hp₁ hp₂ hp₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · let p₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1 / 3, fun _ ↦ 0)
      let p₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 3 / 5, fun _ ↦ 1)
      have hp₁ : p₁ ∈ aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
          (0, 1) := by
        rw [mem_aggSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2]
        refine ⟨⟨fun _ ↦ by norm_num [p₁], fun _ ↦ by norm_num [p₁]⟩, by norm_num [p₁]⟩
      have hp₂ : p₂ ∈ aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
          (0, 1) := by
        rw [mem_aggSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2]
        refine ⟨⟨fun _ ↦ by norm_num [p₂], fun _ ↦ by norm_num [p₂]⟩, by norm_num [p₂]⟩
      have hcomb : (3 / 8 : ℝ) • p₁ + (5 / 8 : ℝ) • p₂ = q := by
        ext i <;> fin_cases i <;> norm_num [p₁, p₂, q]
      rw [← hcomb]
      exact mem_convexHull_two hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  exact hq_not (hsub hq_mem)

/-- The aggregation with weight $\lambda = (1, -1)$ yields the diagonal line segment
$\{(x, y) \in [0, 1]^2 \mid x = y\}$. -/
theorem exOne_aggSet_one_neg_one :
    aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂ (1, -1) =
      {p | p ∈ unitBox 1 1 ∧ p.1 0 = p.2 0} := by
  ext p
  simp only [mem_aggSet_iff, exOne_eval1, exOne_eval2, Set.mem_ofPred]
  constructor
  · rintro ⟨hbox, h⟩; exact ⟨hbox, by linarith⟩
  · rintro ⟨hbox, h⟩; exact ⟨hbox, by linarith⟩

/-- Adding the single aggregation weight $(1, -1)$ recovers the exact convex hull
$\{(1/2, 1/2)\}$ in the two-variable example. -/
theorem exOne_three_agg_eq_convexHull :
    convexHull ℝ (bbSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂) =
      aggClosure exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂
        {(1, 0), (0, 1), (1, -1)} := by
  apply Set.Subset.antisymm (convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ _)
  intro p hp
  rw [exOne_convexHull_eq_singleton, Set.mem_singleton_iff]
  rw [mem_aggClosure_iff] at hp
  have hp10 := hp (1, 0) (by simp)
  have hp01 := hp (0, 1) (by simp)
  have hp1m1 := hp (1, -1) (by simp)
  have hdiag_conv : Convex ℝ {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) | q ∈ unitBox 1 1 ∧ q.1 0 = q.2 0} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨convex_unitBox 1 1 hq₁.1 hq₂.1 ha hb hab, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hq₁.2, hq₂.2]
  have hpdiag : p ∈ unitBox 1 1 ∧ p.1 0 = p.2 0 := by
    rw [exOne_aggSet_one_neg_one, hdiag_conv.convexHull_eq] at hp1m1
    exact hp1m1
  have hC1 : Convex ℝ {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
      -(1 / 2 : ℝ) < q.1 0 ∧ (1 / 2 : ℝ) / (q.1 0 - (-(1 / 2 : ℝ))) + 0 ≤ q.2 0} := by
    have hconv := (hyperbolaSet_pos_geometry (u := -(1 / 2 : ℝ)) (v := 0)
      (w := 1 / 2) (by norm_num)).2.2.2.2.1
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · have := convex_Ioi (-(1 / 2 : ℝ)) hq₁.1 hq₂.1 ha hb hab
      simpa [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    · have hle := hconv.2 hq₁.1 hq₂.1 ha hb hab
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [hq₁.2, hq₂.2]
  have hsub1 : aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂ (1, 0) ⊆
      {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
        -(1 / 2 : ℝ) < q.1 0 ∧ (1 / 2 : ℝ) / (q.1 0 - (-(1 / 2 : ℝ))) + 0 ≤ q.2 0} := by
    intro q hq
    rw [mem_aggSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2] at hq
    have hpos : 0 < q.1 0 + 1 / 2 := by linarith [(hq.1.1 0).1]
    refine ⟨by linarith, ?_⟩
    have heq : q.2 0 = (1 / 2 : ℝ) / (q.1 0 + 1 / 2) := by
      have : (q.1 0 + 1 / 2) * q.2 0 = 1 / 2 := by linarith [hq.2]
      exact eq_div_of_mul_eq hpos.ne' (by linarith)
    have hsub_eq : q.1 0 - -(1 / 2 : ℝ) = q.1 0 + 1 / 2 := by ring
    rw [hsub_eq, add_zero, heq]
  have hpC1 := convexHull_min hsub1 hC1 hp10
  have hge_half : (1 / 2 : ℝ) ≤ (p.1 0 + 1 / 2) * p.2 0 := by
    have hpos : 0 < p.1 0 + 1 / 2 := by linarith [hpC1.1]
    have h1 : (1 / 2 : ℝ) / (p.1 0 + 1 / 2) ≤ p.2 0 := by
      have hsub_eq : p.1 0 - -(1 / 2 : ℝ) = p.1 0 + 1 / 2 := by ring
      simpa [hsub_eq] using hpC1.2
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hC2 : Convex ℝ {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
      q.1 0 < 1 ∧ (-1 : ℝ) / (q.1 0 - 1) + (-(3 / 2 : ℝ)) ≤ q.2 0} := by
    have hconv := (hyperbolaSet_neg_geometry (u := 1) (v := -(3 / 2 : ℝ))
      (w := -1) (by norm_num)).2.2.2.2.1
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · have := convex_Iio (1 : ℝ) hq₁.1 hq₂.1 ha hb hab
      simpa [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    · have hle := hconv.2 hq₁.1 hq₂.1 ha hb hab
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [hq₁.2, hq₂.2]
  have hsub2 : aggSet exOneQ₁ exOneQ₂ exOneA₁ exOneA₂ exOneB₁ exOneB₂ exOneC₁ exOneC₂ (0, 1) ⊆
      {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
        q.1 0 < 1 ∧ (-1 : ℝ) / (q.1 0 - 1) + (-(3 / 2 : ℝ)) ≤ q.2 0} := by
    intro q hq
    rw [mem_aggSet_iff, mem_unitBox_iff, exOne_eval1, exOne_eval2] at hq
    have hfac : (q.1 0 - 1) * (q.2 0 + 3 / 2) = -1 := by linarith [hq.2]
    have hlt1 : q.1 0 < 1 := by
      have hle1 : q.1 0 ≤ 1 := (hq.1.1 0).2
      have hne1 : q.1 0 ≠ 1 := by
        intro h; rw [h, sub_self, zero_mul] at hfac; norm_num at hfac
      exact lt_of_le_of_ne hle1 hne1
    refine ⟨hlt1, ?_⟩
    have hne : q.1 0 - 1 ≠ 0 := (sub_neg.mpr hlt1).ne
    have : q.2 0 + 3 / 2 = (-1 : ℝ) / (q.1 0 - 1) := eq_div_of_mul_eq hne (by linarith)
    linarith
  have hpC2 := convexHull_min hsub2 hC2 hp01
  have hle_neg1 : (p.1 0 - 1) * (p.2 0 + 3 / 2) ≤ -1 := by
    have hneg : p.1 0 - 1 < 0 := sub_neg.mpr hpC2.1
    have h1 : (-1 : ℝ) / (p.1 0 - 1) ≤ p.2 0 + 3 / 2 := by linarith [hpC2.2]
    have := mul_le_mul_of_nonpos_left h1 hneg.le
    rwa [mul_div_cancel₀ _ hneg.ne] at this
  have hx0 : 0 ≤ p.1 0 := ((mem_unitBox_iff.mp hpdiag.1).1 0).1
  have hxy : p.1 0 = p.2 0 := hpdiag.2
  rw [← hxy] at hge_half hle_neg1
  have hsq_ge : 0 ≤ (p.1 0 - 1 / 2) * (p.1 0 + 1) := by linarith
  have hsq_le : (p.1 0 - 1 / 2) * (p.1 0 + 1) ≤ 0 := by linarith
  have hval : p.1 0 = 1 / 2 := by
    have hzero : (p.1 0 - 1 / 2) * (p.1 0 + 1) = 0 := le_antisymm hsq_le hsq_ge
    rcases mul_eq_zero.mp hzero with h | h <;> linarith
  ext i
  · fin_cases i; exact hval
  · fin_cases i; exact hxy.symm.trans hval

end

end Papers.arxiv_2410_14163
