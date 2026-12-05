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

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite Aggregation Witness for Bilinear Bipartite Equality Constraints

Formalization of the $(1, 2)$ bilinear bipartite witness
$S = \{(x, y_1, y_2) \in [0, 1]^3 \mid x y_1 = 1/2,\; x y_2 = 1/2\}$, proving that its full
aggregation closure equals $\mathrm{conv}(S)$ while every finite aggregation closure strictly
contains $\mathrm{conv}(S)$, and lifting the witness to all positive dimensions $(n_1, n_2)$
with $n_1 + n_2 \ge 3$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_14163.infQ₁` (`infQ₁_def`), `Papers.arxiv_2410_14163.infQ₂`
  (`infQ₂_def`), `Papers.arxiv_2410_14163.infA`, `Papers.arxiv_2410_14163.infB`,
  `Papers.arxiv_2410_14163.infC`: concrete $(1, 2)$ witness data.
- `Papers.arxiv_2410_14163.inf_bbSet_nonempty` and
  `Papers.arxiv_2410_14163.inf_constraintsIndependent`: standing feasibility and linear
  independence assumptions.
- `Papers.arxiv_2410_14163.inf_observation_y_eq`: every point in $S$ and $\mathrm{conv}(S)$
  satisfies $y_1 = y_2$.
- `Papers.arxiv_2410_14163.inf_finite_agg_exists_eps` and
  `Papers.arxiv_2410_14163.inf_finite_agg_strict_superset`: every finite aggregation closure
  strictly contains $\mathrm{conv}(S)$.
- `Papers.arxiv_2410_14163.inf_claim_one`, `Papers.arxiv_2410_14163.inf_claim_two`,
  `Papers.arxiv_2410_14163.inf_convexHull_aggSet_one_zero`,
  `Papers.arxiv_2410_14163.inf_claim_three`: valid inequalities cutting off the full aggregation
  closure.
- `Papers.arxiv_2410_14163.inf_convexHull_eq_explicit` and
  `Papers.arxiv_2410_14163.inf_convexHull_eq_aggClosure_univ`: exact description of
  $\mathrm{conv}(S)$ and equality with the full aggregation closure.
- `Papers.arxiv_2410_14163.exists_infinite_aggClosure_needed`: existence of an
  infinite-aggregation-needed instance for all $n_1, n_2 \ge 1$ with $n_1 + n_2 \ge 3$.

## Source correspondence

- `aggregation_submit.tex` (`arXiv:2410.14163v1`):
  - `eq:finite_agg_counterexample` (`infQ₁`, `infQ₂`, `infA`, `infB`, `infC`)
  - Section 6 (`sec:infinite_agg_needed_proof`): Observation (`inf_observation_y_eq`), finite
    aggregation strict superset (`inf_finite_agg_exists_eps`, `inf_finite_agg_strict_superset`),
    three claims (`inf_claim_one`, `inf_claim_two`, `inf_convexHull_aggSet_one_zero`,
    `inf_claim_three`), explicit convex hull (`eq:part2` = `inf_convexHull_eq_explicit`), and
    equality with the full aggregation closure (`inf_convexHull_eq_aggClosure_univ`)
  - `theorem:infinite_agg_needed` (`exists_infinite_aggClosure_needed`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_14163

public section

/-! ### Concrete $(1, 2)$ witness data and evaluation API -/

/-- First bilinear matrix for the $(1, 2)$ infinite-aggregation witness, selecting $x y_1$. -/
def infQ₁ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

theorem infQ₁_def : infQ₁ = Matrix.of (fun _ j ↦ if j = 0 then 1 else 0) := by
  rfl

@[simp]
theorem infQ₁_apply (i : Fin 1) (j : Fin 2) : infQ₁ i j = if j = 0 then 1 else 0 := by
  rfl

/-- Second bilinear matrix for the $(1, 2)$ infinite-aggregation witness, selecting $x y_2$. -/
def infQ₂ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 1 then 1 else 0

theorem infQ₂_def : infQ₂ = Matrix.of (fun _ j ↦ if j = 1 then 1 else 0) := by
  rfl

@[simp]
theorem infQ₂_apply (i : Fin 1) (j : Fin 2) : infQ₂ i j = if j = 1 then 1 else 0 := by
  rfl

/-- Linear $x$-coefficient vector $a = 0$ for the $(1, 2)$ infinite-aggregation witness. -/
def infA : Fin 1 → ℝ :=
  0

theorem infA_def : infA = 0 := by
  rfl

@[simp]
theorem infA_apply (i : Fin 1) : infA i = 0 := by
  rfl

/-- Linear $y$-coefficient vector $b = 0$ for the $(1, 2)$ infinite-aggregation witness. -/
def infB : Fin 2 → ℝ :=
  0

theorem infB_def : infB = 0 := by
  rfl

@[simp]
theorem infB_apply (j : Fin 2) : infB j = 0 := by
  rfl

/-- Constant term $c = -1/2$ for the $(1, 2)$ infinite-aggregation witness. -/
noncomputable def infC : ℝ :=
  -(1 / 2)

theorem infC_def : infC = -(1 / 2) := by
  rfl

/-- Evaluation of the first constraint function: $x y_1 - 1/2$. -/
theorem inf_bbEval₁ (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    bbEval infQ₁ infA infB infC p = p.1 0 * p.2 0 - 1 / 2 := by
  simp only [bbEval_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
    infQ₁_apply, infA_apply, infB_apply, infC_def]
  norm_num
  ring

/-- Evaluation of the second constraint function: $x y_2 - 1/2$. -/
theorem inf_bbEval₂ (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    bbEval infQ₂ infA infB infC p = p.1 0 * p.2 1 - 1 / 2 := by
  simp only [bbEval_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
    infQ₂_apply, infA_apply, infB_apply, infC_def]
  norm_num
  ring

/-- Membership characterization for the $(1, 2)$ feasible set $S$. -/
theorem mem_inf_bbSet_iff {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ bbSet infQ₁ infQ₂ infA infA infB infB infC infC ↔
      p ∈ unitBox 1 2 ∧ p.1 0 * p.2 0 = 1 / 2 ∧ p.1 0 * p.2 1 = 1 / 2 := by
  rw [mem_bbSet_iff, inf_bbEval₁, inf_bbEval₂, sub_eq_zero, sub_eq_zero]

/-- Membership characterization for the aggregated set $S_\lambda$ of the $(1, 2)$ witness. -/
theorem mem_inf_aggSet_iff {lam : ℝ × ℝ} {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ aggSet infQ₁ infQ₂ infA infA infB infB infC infC lam ↔
      p ∈ unitBox 1 2 ∧
        lam.1 * (p.1 0 * p.2 0 - 1 / 2) + lam.2 * (p.1 0 * p.2 1 - 1 / 2) = 0 := by
  rw [mem_aggSet_iff, inf_bbEval₁, inf_bbEval₂]

private theorem mem_unitBox_one_two_iff {p : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ unitBox 1 2 ↔
      (0 ≤ p.1 0 ∧ p.1 0 ≤ 1) ∧ (0 ≤ p.2 0 ∧ p.2 0 ≤ 1) ∧ (0 ≤ p.2 1 ∧ p.2 1 ≤ 1) := by
  rw [mem_unitBox_iff]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨Set.mem_Icc.mp (hx 0), Set.mem_Icc.mp (hy 0), Set.mem_Icc.mp (hy 1)⟩
  · rintro ⟨hx, hy0, hy1⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i; exact Set.mem_Icc.mpr hx
    · fin_cases j
      · exact Set.mem_Icc.mpr hy0
      · exact Set.mem_Icc.mpr hy1

private theorem pt_ext {p q : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hx : p.1 0 = q.1 0) (hy0 : p.2 0 = q.2 0) (hy1 : p.2 1 = q.2 1) : p = q := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i; exact hx
  · fin_cases j
    · exact hy0
    · exact hy1

/-! ### Standing assumptions and Observation -/

/-- The feasible set $S$ is nonempty, witnessed by $(1, 1/2, 1/2)$. -/
theorem inf_bbSet_nonempty :
    (bbSet infQ₁ infQ₂ infA infA infB infB infC infC).Nonempty := by
  refine ⟨(fun _ ↦ (1 : ℝ), ![1 / 2, 1 / 2]), ?_⟩
  rw [mem_inf_bbSet_iff, mem_unitBox_one_two_iff]
  norm_num

/-- The two bilinear constraints $x y_1 - 1/2$ and $x y_2 - 1/2$ are linearly independent. -/
theorem inf_constraintsIndependent :
    ConstraintsIndependent infQ₁ infQ₂ infA infA infB infB infC infC := by
  apply constraintsIndependent_of_linear
  intro lam₁ lam₂ h
  have h0 := h (0, 0)
  have h1 := h (fun _ ↦ 1, ![1, 0])
  rw [inf_bbEval₁, inf_bbEval₂] at h0 h1
  norm_num at h0 h1
  constructor <;> linarith

/-- Every point of $S$ satisfies $1/2 \le x \le 1$ and $y_1 = y_2$, and hence $\mathrm{conv}(S)$
is contained in the hyperplane $\{p \in [0, 1]^3 \mid y_1 = y_2\}$. -/
theorem inf_observation_y_eq :
    (∀ p ∈ bbSet infQ₁ infQ₂ infA infA infB infB infC infC,
      1 / 2 ≤ p.1 0 ∧ p.1 0 ≤ 1 ∧ p.2 0 = p.2 1) ∧
    convexHull ℝ (bbSet infQ₁ infQ₂ infA infA infB infB infC infC) ⊆
      {p | p ∈ unitBox 1 2 ∧ p.2 0 = p.2 1} := by
  have hS : ∀ p ∈ bbSet infQ₁ infQ₂ infA infA infB infB infC infC,
      1 / 2 ≤ p.1 0 ∧ p.1 0 ≤ 1 ∧ p.2 0 = p.2 1 := by
    intro p hp
    rw [mem_inf_bbSet_iff, mem_unitBox_one_two_iff] at hp
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨_, hy01⟩, _⟩, h1, h2⟩
    have hx_ge : (1 : ℝ) / 2 ≤ p.1 0 := by nlinarith
    have hy_eq : p.2 0 = p.2 1 := mul_left_cancel₀ (by linarith : p.1 0 ≠ 0) (h1.trans h2.symm)
    exact ⟨hx_ge, hx1, hy_eq⟩
  refine ⟨hS, convexHull_min (fun p hp ↦ ⟨bbSet_subset_unitBox _ _ _ _ _ _ _ _ hp,
    (hS p hp).2.2⟩) ?_⟩
  intro p hp q hq a b ha hb hab
  refine ⟨convex_unitBox 1 2 hp.1 hq.1 ha hb hab, ?_⟩
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp.2, hq.2]

/-! ### Strict inclusion for every finite aggregation closure -/

private theorem pt_half_one_mem_inf_bbSet :
    (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![(1 : ℝ), 1]) ∈
      bbSet infQ₁ infQ₂ infA infA infB infB infC infC := by
  rw [mem_inf_bbSet_iff, mem_unitBox_one_two_iff]
  norm_num

private theorem pt_one_half_mem_inf_bbSet :
    (fun _ : Fin 1 ↦ (1 : ℝ), ![(1 : ℝ) / 2, 1 / 2]) ∈
      bbSet infQ₁ infQ₂ infA infA infB infB infC infC := by
  rw [mem_inf_bbSet_iff, mem_unitBox_one_two_iff]
  norm_num

private theorem pt_three_fourths_two_thirds_mem_inf_bbSet :
    (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![(2 : ℝ) / 3, 2 / 3]) ∈
      bbSet infQ₁ infQ₂ infA infA infB infB infC infC := by
  rw [mem_inf_bbSet_iff, mem_unitBox_one_two_iff]
  norm_num

private theorem pt_base_mem_convexHull_inf_bbSet :
    (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![(17 : ℝ) / 24, 17 / 24]) ∈
      convexHull ℝ (bbSet infQ₁ infQ₂ infA infA infB infB infC infC) := by
  have h := mem_convexHull_three pt_one_half_mem_inf_bbSet pt_half_one_mem_inf_bbSet
    pt_three_fourths_two_thirds_mem_inf_bbSet (w₁ := 1 / 4) (w₂ := 1 / 4) (w₃ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq :
      ((1 : ℝ) / 4) • (fun _ : Fin 1 ↦ (1 : ℝ), ![(1 : ℝ) / 2, 1 / 2]) +
        ((1 : ℝ) / 4) • (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![(1 : ℝ), 1]) +
        ((1 : ℝ) / 2) • (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![(2 : ℝ) / 3, 2 / 3]) =
      (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![(17 : ℝ) / 24, 17 / 24]) := by
    apply pt_ext <;> norm_num
  rwa [heq] at h

private theorem pt_nineteen_mem_convexHull_inf_bbSet :
    (fun _ : Fin 1 ↦ (19 : ℝ) / 24, ![(17 : ℝ) / 24, 17 / 24]) ∈
      convexHull ℝ (bbSet infQ₁ infQ₂ infA infA infB infB infC infC) := by
  have h := mem_convexHull_two pt_half_one_mem_inf_bbSet pt_one_half_mem_inf_bbSet
    (w₁ := 5 / 12) (w₂ := 7 / 12) (by norm_num) (by norm_num) (by norm_num)
  have heq :
      ((5 : ℝ) / 12) • (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![(1 : ℝ), 1]) +
        ((7 : ℝ) / 12) • (fun _ : Fin 1 ↦ (1 : ℝ), ![(1 : ℝ) / 2, 1 / 2]) =
      (fun _ : Fin 1 ↦ (19 : ℝ) / 24, ![(17 : ℝ) / 24, 17 / 24]) := by
    apply pt_ext <;> norm_num
  rwa [heq] at h

private theorem inf_exists_eps_mem_convexHull_aggSet_one (θ : ℝ) :
    ∃ ε > 0, (fun _ ↦ (3 : ℝ) / 4, ![17 / 24 + ε, 17 / 24 - ε]) ∈
      convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, θ)) := by
  by_cases hhi : (4 : ℝ) / 3 ≤ θ
  · refine ⟨(1 / 24) * ((θ + 1) / (θ - 1)), ?_, subset_convexHull ℝ _ ?_⟩
    · have hnum : (0 : ℝ) < θ + 1 := by linarith
      have hden : (0 : ℝ) < θ - 1 := by linarith
      positivity
    · rw [mem_inf_aggSet_iff, mem_unitBox_one_two_iff]
      have hden : (0 : ℝ) < θ - 1 := by linarith
      have hε_pos : (0 : ℝ) < (1 / 24) * ((θ + 1) / (θ - 1)) := by
        have hnum : (0 : ℝ) < θ + 1 := by linarith
        positivity
      have hε_le : (1 / 24) * ((θ + 1) / (θ - 1)) ≤ 7 / 24 := by
        rw [show (7 : ℝ) / 24 = (1 / 24) * 7 by norm_num]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [div_le_iff₀ hden]
        linarith
      refine ⟨⟨by norm_num, ?_, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero]; constructor <;> linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; constructor <;> linarith
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hne : θ - 1 ≠ 0 := ne_of_gt hden
        field_simp
        ring
  · push Not at hhi
    by_cases hmid : (-1 : ℝ) ≤ θ
    · set xhat : ℝ := (6 * θ + 6) / (12 + 5 * θ)
      set α : ℝ := (12 + 5 * θ) / (84 - 49 * θ)
      set ε : ℝ := (12 + 5 * θ) / (288 - 168 * θ)
      have hden1 : (0 : ℝ) < 12 + 5 * θ := by linarith
      have hden2 : (0 : ℝ) < 84 - 49 * θ := by linarith
      have hden3 : (0 : ℝ) < 288 - 168 * θ := by linarith
      have hε_pos : 0 < ε := div_pos hden1 hden3
      have hα_pos : 0 < α := div_pos hden1 hden2
      have hα_le : α ≤ 1 := by
        rw [div_le_one hden2]
        linarith
      have hq1_mem : (fun _ : Fin 1 ↦ xhat, ![(1 : ℝ), 10 / 24]) ∈
          aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, θ) := by
        rw [mem_inf_aggSet_iff, mem_unitBox_one_two_iff]
        have hx_nn : 0 ≤ xhat := div_nonneg (by linarith) (le_of_lt hden1)
        have hx_le : xhat ≤ 1 := by
          rw [div_le_one hden1]
          linarith
        refine ⟨⟨⟨hx_nn, hx_le⟩, by norm_num, by norm_num⟩, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, xhat]
        grind
      have hq2_mem : (fun _ : Fin 1 ↦ (19 : ℝ) / 24, ![(17 : ℝ) / 24, 17 / 24]) ∈
          convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, θ)) :=
        convexHull_mono (bbSet_subset_aggSet _ _ _ _ _ _ _ _ _)
          pt_nineteen_mem_convexHull_inf_bbSet
      have hcomb := convex_convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, θ))
        (subset_convexHull ℝ _ hq1_mem) hq2_mem (a := α) (b := 1 - α)
        (le_of_lt hα_pos) (by linarith) (by ring)
      have heq :
          α • (fun _ : Fin 1 ↦ xhat, ![(1 : ℝ), 10 / 24]) +
            (1 - α) • (fun _ : Fin 1 ↦ (19 : ℝ) / 24, ![(17 : ℝ) / 24, 17 / 24]) =
          (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![17 / 24 + ε, 17 / 24 - ε]) := by
        apply pt_ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            xhat, α, ε] <;>
          grind
      exact ⟨ε, hε_pos, heq ▸ hcomb⟩
    · push Not at hmid
      refine ⟨(1 / 24) * ((θ + 1) / (θ - 1)), ?_, subset_convexHull ℝ _ ?_⟩
      · have hratio : (0 : ℝ) < (θ + 1) / (θ - 1) := div_pos_of_neg_of_neg (by linarith)
          (by linarith)
        positivity
      · rw [mem_inf_aggSet_iff, mem_unitBox_one_two_iff]
        have hden : θ - 1 < 0 := by linarith
        have hratio_pos : (0 : ℝ) < (θ + 1) / (θ - 1) :=
          div_pos_of_neg_of_neg (by linarith) hden
        have hratio_lt : (θ + 1) / (θ - 1) < 1 := by
          rw [div_lt_one_of_neg hden]
          linarith
        have hε_pos : (0 : ℝ) < (1 / 24) * ((θ + 1) / (θ - 1)) := by positivity
        have hε_lt : (1 / 24) * ((θ + 1) / (θ - 1)) < 1 / 24 := by linarith
        refine ⟨⟨by norm_num, ?_, ?_⟩, ?_⟩
        · simp only [Matrix.cons_val_zero]; constructor <;> linarith
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; constructor <;> linarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hne : θ - 1 ≠ 0 := ne_of_lt hden
          field_simp
          ring

private theorem inf_exists_eps_mem_convexHull_aggSet (lam : ℝ × ℝ) :
    ∃ ε > 0, (fun _ ↦ (3 : ℝ) / 4, ![17 / 24 + ε, 17 / 24 - ε]) ∈
      convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC lam) := by
  by_cases h1 : lam.1 = 0
  · refine ⟨1 / 24, by norm_num, subset_convexHull ℝ _ ?_⟩
    rw [mem_inf_aggSet_iff, mem_unitBox_one_two_iff, h1]
    norm_num
  · have hscale :
        aggSet infQ₁ infQ₂ infA infA infB infB infC infC lam =
          aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, lam.2 / lam.1) := by
      have h := aggSet_smul_eq infQ₁ infQ₂ infA infA infB infB infC infC h1 (1, lam.2 / lam.1)
      have hpair : (lam.1 * 1, lam.1 * (lam.2 / lam.1)) = lam := by
        ext
        · simp
        · simp [mul_div_cancel₀ _ h1]
      rwa [hpair] at h
    rw [hscale]
    exact inf_exists_eps_mem_convexHull_aggSet_one (lam.2 / lam.1)

/-- For every finite set of aggregation weights $T \subseteq \mathbb{R}^2$, there exists
$\varepsilon_0 > 0$ such that the entire off-diagonal segment
$(3/4, 17/24 + \varepsilon, 17/24 - \varepsilon)$ for $0 \le \varepsilon \le \varepsilon_0$ lies
in the aggregation closure over $T$. -/
theorem inf_finite_agg_exists_eps {T : Set (ℝ × ℝ)} (hT : T.Finite) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
      (fun _ ↦ (3 : ℝ) / 4, ![17 / 24 + ε, 17 / 24 - ε]) ∈
        aggClosure infQ₁ infQ₂ infA infA infB infB infC infC T := by
  classical
  let epsFn : ℝ × ℝ → ℝ := fun lam ↦ Classical.choose (inf_exists_eps_mem_convexHull_aggSet lam)
  have heps_spec : ∀ lam, 0 < epsFn lam ∧
      (fun _ ↦ (3 : ℝ) / 4, ![17 / 24 + epsFn lam, 17 / 24 - epsFn lam]) ∈
        convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC lam) :=
    fun lam ↦ Classical.choose_spec (inf_exists_eps_mem_convexHull_aggSet lam)
  by_cases hs : hT.toFinset.Nonempty
  · refine ⟨hT.toFinset.inf' hs epsFn, (Finset.lt_inf'_iff hs).mpr (fun lam _ ↦ (heps_spec lam).1),
      ?_⟩
    intro ε hε
    rw [mem_aggClosure_iff]
    intro lam hlam
    have hlam_fin : lam ∈ hT.toFinset := hT.mem_toFinset.mpr hlam
    have hle : hT.toFinset.inf' hs epsFn ≤ epsFn lam := Finset.inf'_le epsFn hlam_fin
    have hpos : 0 < epsFn lam := (heps_spec lam).1
    have hε_le : ε ≤ epsFn lam := le_trans hε.2 hle
    set t : ℝ := ε / epsFn lam
    have ht0 : 0 ≤ t := div_nonneg hε.1 (le_of_lt hpos)
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr hε_le
    have hbase : (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![(17 : ℝ) / 24, 17 / 24]) ∈
        convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC lam) :=
      convexHull_mono (bbSet_subset_aggSet _ _ _ _ _ _ _ _ _) pt_base_mem_convexHull_inf_bbSet
    have hcomb := convex_convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC lam)
      (heps_spec lam).2 hbase (a := t) (b := 1 - t) ht0 (by linarith) (by ring)
    have heq :
        t • (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![17 / 24 + epsFn lam, 17 / 24 - epsFn lam]) +
          (1 - t) • (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![(17 : ℝ) / 24, 17 / 24]) =
        (fun _ : Fin 1 ↦ (3 : ℝ) / 4, ![17 / 24 + ε, 17 / 24 - ε]) := by
      have hne : epsFn lam ≠ 0 := ne_of_gt hpos
      apply pt_ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, t] <;>
        grind
    rwa [heq] at hcomb
  · refine ⟨1 / 24, by norm_num, ?_⟩
    intro ε _
    rw [mem_aggClosure_iff]
    intro lam hlam
    exact False.elim (hs ⟨lam, hT.mem_toFinset.mpr hlam⟩)

/-- Every finite aggregation closure of the $(1, 2)$ witness strictly contains
$\mathrm{conv}(S)$. -/
theorem inf_finite_agg_strict_superset {T : Set (ℝ × ℝ)} (hT : T.Finite) :
    convexHull ℝ (bbSet infQ₁ infQ₂ infA infA infB infB infC infC) ⊂
      aggClosure infQ₁ infQ₂ infA infA infB infB infC infC T := by
  refine ⟨convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ T, ?_⟩
  intro hsub
  rcases inf_finite_agg_exists_eps hT with ⟨ε₀, hε₀, hmem⟩
  have hp_agg := hmem ε₀ ⟨le_of_lt hε₀, le_rfl⟩
  have hp_conv := hsub hp_agg
  have hy_eq := (inf_observation_y_eq.2 hp_conv).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy_eq
  linarith

/-! ### Full aggregation closure equals the convex hull -/

/-- The full aggregation closure satisfies $x(y_1 + y_2) \ge 1$. -/
theorem inf_claim_one :
    aggClosure infQ₁ infQ₂ infA infA infB infB infC infC Set.univ ⊆
      {p | p ∈ unitBox 1 2 ∧ 1 ≤ p.1 0 * (p.2 0 + p.2 1)} := by
  have hconv : Convex ℝ
      {p : (Fin 1 → ℝ) × (Fin 2 → ℝ) | p ∈ unitBox 1 2 ∧ 1 ≤ p.1 0 * (p.2 0 + p.2 1)} := by
    intro p hp q hq a b ha hb hab
    refine ⟨convex_unitBox 1 2 hp.1 hq.1 ha hb hab, ?_⟩
    have hpb := mem_unitBox_one_two_iff.mp hp.1
    have hqb := mem_unitBox_one_two_iff.mp hq.1
    set x := p.1 0
    set s := p.2 0 + p.2 1
    set x' := q.1 0
    set s' := q.2 0 + q.2 1
    have hx : 0 ≤ x := hpb.1.1
    have hs : 0 ≤ s := by linarith [hpb.2.1.1, hpb.2.2.1]
    have hx' : 0 ≤ x' := hqb.1.1
    have hs' : 0 ≤ s' := by linarith [hqb.2.1.1, hqb.2.2.1]
    have hxs : 1 ≤ x * s := hp.2
    have hx's' : 1 ≤ x' * s' := hq.2
    have hcross_nn : 0 ≤ x * s' + x' * s := by nlinarith
    have hcross_sq : 4 ≤ (x * s' + x' * s) ^ 2 := by
      nlinarith [sq_nonneg (x * s' - x' * s)]
    have hcross : 2 ≤ x * s' + x' * s := by nlinarith
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hexp : (a * x + b * x') * ((a * p.2 0 + b * q.2 0) + (a * p.2 1 + b * q.2 1)) =
        a ^ 2 * (x * s) + b ^ 2 * (x' * s') + a * b * (x * s' + x' * s) := by
      dsimp [s, s']; ring
    rw [hexp]
    have hab_sq : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by
      calc
        a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 := by ring
        _ = 1 := by rw [hab]; norm_num
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hsub : convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, 1)) ⊆
      {p | p ∈ unitBox 1 2 ∧ 1 ≤ p.1 0 * (p.2 0 + p.2 1)} := by
    refine convexHull_min (fun p hp ↦ ?_) hconv
    rw [mem_inf_aggSet_iff] at hp
    exact ⟨hp.1, by linarith⟩
  intro p hp
  rw [mem_aggClosure_iff] at hp
  exact hsub (hp (1, 1) (Set.mem_univ _))

private theorem inf_aggSet_theta_lt_one {θ : ℝ} (hθ : θ < 1) :
    convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, -θ)) ⊆
      {p | p ∈ unitBox 1 2 ∧ 0 ≤ (p.2 0 - 1 / 2) - θ * (p.2 1 - 1 / 2)} := by
  refine convexHull_min (fun p hp ↦ ?_) ?_
  · rw [mem_inf_aggSet_iff] at hp
    have hpb := mem_unitBox_one_two_iff.mp hp.1
    refine ⟨hp.1, ?_⟩
    have heq : p.1 0 * (p.2 0 - θ * p.2 1) = (1 - θ) / 2 := by linarith [hp.2]
    have hpos : 0 < p.1 0 * (p.2 0 - θ * p.2 1) := by linarith
    have hlin_nn : 0 ≤ p.2 0 - θ * p.2 1 := by
      by_contra hneg
      push Not at hneg
      have : p.1 0 * (p.2 0 - θ * p.2 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpb.1.1 (le_of_lt hneg)
      linarith
    have hid : (p.2 0 - 1 / 2) - θ * (p.2 1 - 1 / 2) = (1 - p.1 0) * (p.2 0 - θ * p.2 1) := by
      linarith [heq]
    rw [hid]
    exact mul_nonneg (by linarith [hpb.1.2]) hlin_nn
  · intro p hp q hq a b ha hb hab
    refine ⟨convex_unitBox 1 2 hp.1 hq.1 ha hb hab, ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hp.2
    have h2 := hq.2
    have hid :
        (a * p.2 0 + b * q.2 0 - 1 / 2) - θ * (a * p.2 1 + b * q.2 1 - 1 / 2) =
          a * ((p.2 0 - 1 / 2) - θ * (p.2 1 - 1 / 2)) +
          b * ((q.2 0 - 1 / 2) - θ * (q.2 1 - 1 / 2)) +
          (a + b - 1) * ((1 - θ) / 2) := by
      ring
    rw [hid, hab, sub_self, zero_mul, add_zero]
    nlinarith

private theorem inf_aggSet_theta_gt_one {θ : ℝ} (hθ : 1 < θ) :
    convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, -θ)) ⊆
      {p | p ∈ unitBox 1 2 ∧ (p.2 0 - 1 / 2) - θ * (p.2 1 - 1 / 2) ≤ 0} := by
  refine convexHull_min (fun p hp ↦ ?_) ?_
  · rw [mem_inf_aggSet_iff] at hp
    have hpb := mem_unitBox_one_two_iff.mp hp.1
    refine ⟨hp.1, ?_⟩
    have heq : p.1 0 * (p.2 0 - θ * p.2 1) = (1 - θ) / 2 := by linarith [hp.2]
    have hneg : p.1 0 * (p.2 0 - θ * p.2 1) < 0 := by linarith
    have hlin_np : p.2 0 - θ * p.2 1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : 0 ≤ p.1 0 * (p.2 0 - θ * p.2 1) := mul_nonneg hpb.1.1 (le_of_lt hpos)
      linarith
    have hid : (p.2 0 - 1 / 2) - θ * (p.2 1 - 1 / 2) = (1 - p.1 0) * (p.2 0 - θ * p.2 1) := by
      linarith [heq]
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hpb.1.2]) hlin_np
  · intro p hp q hq a b ha hb hab
    refine ⟨convex_unitBox 1 2 hp.1 hq.1 ha hb hab, ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hp.2
    have h2 := hq.2
    have hid :
        (a * p.2 0 + b * q.2 0 - 1 / 2) - θ * (a * p.2 1 + b * q.2 1 - 1 / 2) =
          a * ((p.2 0 - 1 / 2) - θ * (p.2 1 - 1 / 2)) +
          b * ((q.2 0 - 1 / 2) - θ * (q.2 1 - 1 / 2)) +
          (a + b - 1) * ((1 - θ) / 2) := by
      ring
    rw [hid, hab, sub_self, zero_mul, add_zero]
    nlinarith

/-- The full aggregation closure is contained in the hyperplane $y_1 = y_2$. -/
theorem inf_claim_two :
    aggClosure infQ₁ infQ₂ infA infA infB infB infC infC Set.univ ⊆
      {p | p ∈ unitBox 1 2 ∧ p.2 0 = p.2 1} := by
  intro p hp
  rw [mem_aggClosure_iff] at hp
  have hbox : p ∈ unitBox 1 2 :=
    convexHull_aggSet_subset_unitBox _ _ _ _ _ _ _ _ (1, 1) (hp (1, 1) (Set.mem_univ _))
  have hpb := mem_unitBox_one_two_iff.mp hbox
  refine ⟨hbox, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    set d : ℝ := p.2 0 - p.2 1
    have hd : 0 < d := sub_pos.mpr hgt
    have hle := (inf_aggSet_theta_gt_one (θ := 1 + d) (by linarith)
      (hp (1, -(1 + d)) (Set.mem_univ _))).2
    have hcontra : 0 < d * (3 / 2 - p.2 1) := mul_pos hd (by linarith [hpb.2.2.2])
    nlinarith
  · by_contra hlt
    push Not at hlt
    set d : ℝ := p.2 1 - p.2 0
    have hd : 0 < d := sub_pos.mpr hlt
    have hge := (inf_aggSet_theta_lt_one (θ := 1 - d) (by linarith)
      (hp (1, -(1 - d)) (Set.mem_univ _))).2
    have hcontra : d * (p.2 1 - 3 / 2) < 0 := mul_neg_of_pos_of_neg hd (by linarith [hpb.2.2.2])
    nlinarith

/-- Exact convex hull of the first individual constraint set $S_{(1, 0)}$:
$\mathrm{conv}(S_{(1, 0)}) = \{(x, y_1, y_2) \in [0, 1]^3 \mid x y_1 \ge 1/2,\; x + y_1 \le 3/2\}$.
-/
theorem inf_convexHull_aggSet_one_zero :
    convexHull ℝ (aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, 0)) =
      {p | p ∈ unitBox 1 2 ∧ 1 / 2 ≤ p.1 0 * p.2 0 ∧ p.1 0 + p.2 0 ≤ 3 / 2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min (fun p hp ↦ ?_) ?_
    · rw [mem_inf_aggSet_iff] at hp
      have hpb := mem_unitBox_one_two_iff.mp hp.1
      have hxy : p.1 0 * p.2 0 = 1 / 2 := by linarith [hp.2]
      have hprod : 0 ≤ (1 - p.1 0) * (1 - p.2 0) :=
        mul_nonneg (by linarith [hpb.1.2]) (by linarith [hpb.2.1.2])
      exact ⟨hp.1, by linarith, by nlinarith⟩
    · intro p hp q hq a b ha hb hab
      refine ⟨convex_unitBox 1 2 hp.1 hq.1 ha hb hab, ?_, ?_⟩
      · have hpb := mem_unitBox_one_two_iff.mp hp.1
        have hqb := mem_unitBox_one_two_iff.mp hq.1
        set x := p.1 0
        set y := p.2 0
        set x' := q.1 0
        set y' := q.2 0
        have hx : 0 ≤ x := hpb.1.1
        have hy : 0 ≤ y := hpb.2.1.1
        have hx' : 0 ≤ x' := hqb.1.1
        have hy' : 0 ≤ y' := hqb.2.1.1
        have hcross_nn : 0 ≤ x * y' + x' * y := by nlinarith
        have hcross_sq : 1 ≤ (x * y' + x' * y) ^ 2 := by
          nlinarith [hp.2.1, hq.2.1, sq_nonneg (x * y' - x' * y)]
        have hcross : 1 ≤ x * y' + x' * y := by nlinarith
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hexp : (a * x + b * x') * (a * y + b * y') =
            a ^ 2 * (x * y) + b ^ 2 * (x' * y') + a * b * (x * y' + x' * y) := by ring
        have hab_sq : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by
          calc a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 := by ring
            _ = 1 := by rw [hab]; norm_num
        rw [hexp]
        nlinarith [hp.2.1, hq.2.1, sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        nlinarith [hp.2.2, hq.2.2]
  · intro p ⟨hbox, hxy, hsum⟩
    have hpb := mem_unitBox_one_two_iff.mp hbox
    set x := p.1 0
    set y₁ := p.2 0
    set y₂ := p.2 1
    have hx_ge : (1 : ℝ) / 2 ≤ x := by nlinarith [hpb.1.1, hpb.2.1.2]
    by_cases hbd : x = 1 / 2 ∨ y₁ = 1
    · have hp_eq : p = (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![1, y₂]) := by
        rcases hbd with hx_eq | hy_one
        · have hy_one : y₁ = 1 := by nlinarith [hpb.2.1.2]
          apply pt_ext <;> simp [x, y₁, y₂, hx_eq, hy_one]
        · have hx_eq : x = 1 / 2 := by linarith
          apply pt_ext <;> simp [x, y₁, y₂, hx_eq, hy_one]
      rw [hp_eq]
      refine subset_convexHull ℝ _ ?_
      rw [mem_inf_aggSet_iff, mem_unitBox_one_two_iff]
      refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hpb.2.2
    · push Not at hbd
      have hx_gt : (1 : ℝ) / 2 < x := lt_of_le_of_ne hx_ge (Ne.symm hbd.1)
      have hy_lt : y₁ < 1 := lt_of_le_of_ne hpb.2.1.2 hbd.2
      have h2x1 : 0 < 2 * x - 1 := by linarith
      have h1y : 0 < 1 - y₁ := by linarith
      have h2xy_diff : 0 < 2 * x - y₁ := by linarith
      have hsq : 4 < (2 * x + y₁) ^ 2 := by nlinarith [sq_pos_of_pos h2xy_diff]
      have hD : 0 < 2 * x + y₁ - 2 := by nlinarith [hpb.1.1, hpb.2.1.1]
      set xtilde : ℝ := (x - 1 / 2) / (1 - y₁)
      set ytilde : ℝ := (1 - y₁) / (2 * x - 1)
      set lam : ℝ := (2 * x * y₁ - 1) / (2 * x + y₁ - 2)
      have hq1_mem : (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![1, y₂]) ∈
          aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, 0) := by
        rw [mem_inf_aggSet_iff, mem_unitBox_one_two_iff]
        refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num⟩
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hpb.2.2
      have hq2_mem : (fun _ : Fin 1 ↦ xtilde, ![ytilde, y₂]) ∈
          aggSet infQ₁ infQ₂ infA infA infB infB infC infC (1, 0) := by
        rw [mem_inf_aggSet_iff, mem_unitBox_one_two_iff]
        have hxt0 : 0 ≤ xtilde := div_nonneg (by linarith) (le_of_lt h1y)
        have hxt1 : xtilde ≤ 1 := (div_le_one h1y).mpr (by linarith)
        have hyt0 : 0 ≤ ytilde := div_nonneg (le_of_lt h1y) (le_of_lt h2x1)
        have hyt1 : ytilde ≤ 1 := (div_le_one h2x1).mpr (by linarith)
        have hprod : xtilde * ytilde = 1 / 2 := by dsimp [xtilde, ytilde]; grind
        refine ⟨⟨⟨hxt0, hxt1⟩, ?_, ?_⟩, ?_⟩
        · simp only [Matrix.cons_val_zero]; exact ⟨hyt0, hyt1⟩
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact hpb.2.2
        · simp only [Matrix.cons_val_zero]; linarith
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hD)
      have hlam1 : lam ≤ 1 := by
        rw [div_le_one hD]
        nlinarith [mul_pos h2x1 h1y]
      have hcomb := mem_convexHull_two hq1_mem hq2_mem hlam0
        (by linarith : 0 ≤ 1 - lam) (by ring)
      have heq :
          lam • (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![1, y₂]) +
            (1 - lam) • (fun _ : Fin 1 ↦ xtilde, ![ytilde, y₂]) = p := by
        apply pt_ext
        · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            lam, xtilde]
          change (2 * x * y₁ - 1) / (2 * x + y₁ - 2) * (1 / 2) +
            (1 - (2 * x * y₁ - 1) / (2 * x + y₁ - 2)) * ((x - 1 / 2) / (1 - y₁)) = x
          grind
        · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, lam, ytilde]
          change (2 * x * y₁ - 1) / (2 * x + y₁ - 2) * 1 +
            (1 - (2 * x * y₁ - 1) / (2 * x + y₁ - 2)) * ((1 - y₁) / (2 * x - 1)) = y₁
          grind
        · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          change lam * y₂ + (1 - lam) * y₂ = y₂
          ring
      rwa [heq] at hcomb

/-- The full aggregation closure satisfies $x + y_1 \le 3/2$. -/
theorem inf_claim_three :
    aggClosure infQ₁ infQ₂ infA infA infB infB infC infC Set.univ ⊆
      {p | p ∈ unitBox 1 2 ∧ p.1 0 + p.2 0 ≤ 3 / 2} := by
  intro p hp
  rw [mem_aggClosure_iff] at hp
  have h10 := hp (1, 0) (Set.mem_univ _)
  rw [inf_convexHull_aggSet_one_zero] at h10
  exact ⟨h10.1, h10.2.2⟩

/-- Exact explicit description of $\mathrm{conv}(S)$ for the $(1, 2)$ witness. -/
theorem inf_convexHull_eq_explicit :
    convexHull ℝ (bbSet infQ₁ infQ₂ infA infA infB infB infC infC) =
      {p | p ∈ unitBox 1 2 ∧ 1 ≤ p.1 0 * (p.2 0 + p.2 1) ∧
        p.1 0 + p.2 0 ≤ 3 / 2 ∧ p.2 0 = p.2 1} := by
  apply Set.Subset.antisymm
  · intro p hp
    have hagg := convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ Set.univ hp
    exact ⟨(inf_claim_one hagg).1, (inf_claim_one hagg).2, (inf_claim_three hagg).2,
      (inf_claim_two hagg).2⟩
  · intro p ⟨hbox, hmul, hsum, hy_eq⟩
    have hpb := mem_unitBox_one_two_iff.mp hbox
    set x := p.1 0
    set y₁ := p.2 0
    have hxy : 1 ≤ 2 * x * y₁ := by
      rw [← hy_eq] at hmul
      linarith
    have hx_ge : (1 : ℝ) / 2 ≤ x := by nlinarith [hpb.1.1, hpb.2.1.2]
    by_cases hbd : x = 1 / 2 ∨ y₁ = 1
    · have hp_eq : p = (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![(1 : ℝ), 1]) := by
        rcases hbd with hx_eq | hy_one
        · have hy_one : y₁ = 1 := by nlinarith [hpb.2.1.2]
          apply pt_ext <;> simp [x, y₁, hx_eq, hy_one, ← hy_eq]
        · have hx_eq : x = 1 / 2 := by linarith
          apply pt_ext <;> simp [x, y₁, hx_eq, hy_one, ← hy_eq]
      rw [hp_eq]
      exact subset_convexHull ℝ _ pt_half_one_mem_inf_bbSet
    · push Not at hbd
      have hx_gt : (1 : ℝ) / 2 < x := lt_of_le_of_ne hx_ge (Ne.symm hbd.1)
      have hy_lt : y₁ < 1 := lt_of_le_of_ne hpb.2.1.2 hbd.2
      have h2x1 : 0 < 2 * x - 1 := by linarith
      have h1y : 0 < 1 - y₁ := by linarith
      have h2xy_diff : 0 < 2 * x - y₁ := by linarith
      have hsq : 4 < (2 * x + y₁) ^ 2 := by
        nlinarith [sq_pos_of_pos h2xy_diff]
      have hD : 0 < 2 * x + y₁ - 2 := by nlinarith [hpb.1.1, hpb.2.1.1]
      set xtilde : ℝ := (x - 1 / 2) / (1 - y₁)
      set ytilde : ℝ := (1 - y₁) / (2 * x - 1)
      set lam : ℝ := (2 * x * y₁ - 1) / (2 * x + y₁ - 2)
      have hpt_mem : (fun _ : Fin 1 ↦ xtilde, ![ytilde, ytilde]) ∈
          bbSet infQ₁ infQ₂ infA infA infB infB infC infC := by
        rw [mem_inf_bbSet_iff, mem_unitBox_one_two_iff]
        have hxt0 : 0 ≤ xtilde := div_nonneg (by linarith) (le_of_lt h1y)
        have hxt1 : xtilde ≤ 1 := (div_le_one h1y).mpr (by linarith)
        have hyt0 : 0 ≤ ytilde := div_nonneg (le_of_lt h1y) (le_of_lt h2x1)
        have hyt1 : ytilde ≤ 1 := (div_le_one h2x1).mpr (by linarith)
        have hprod : xtilde * ytilde = 1 / 2 := by
          dsimp [xtilde, ytilde]
          grind
        refine ⟨⟨⟨hxt0, hxt1⟩, ?_, ?_⟩, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero]; exact ⟨hyt0, hyt1⟩
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact ⟨hyt0, hyt1⟩
        · simp only [Matrix.cons_val_zero]; exact hprod
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact hprod
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hD)
      have hlam1 : lam ≤ 1 := by
        rw [div_le_one hD]
        have hpos_prod : 0 < (2 * x - 1) * (1 - y₁) := mul_pos h2x1 h1y
        nlinarith
      have hcomb := mem_convexHull_two pt_half_one_mem_inf_bbSet hpt_mem hlam0
        (by linarith : 0 ≤ 1 - lam) (by ring)
      have heq :
          lam • (fun _ : Fin 1 ↦ (1 : ℝ) / 2, ![(1 : ℝ), 1]) +
            (1 - lam) • (fun _ : Fin 1 ↦ xtilde, ![ytilde, ytilde]) = p := by
        apply pt_ext
        · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            lam, xtilde]
          change (2 * x * y₁ - 1) / (2 * x + y₁ - 2) * (1 / 2) +
            (1 - (2 * x * y₁ - 1) / (2 * x + y₁ - 2)) * ((x - 1 / 2) / (1 - y₁)) = x
          grind
        · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, lam, ytilde]
          change (2 * x * y₁ - 1) / (2 * x + y₁ - 2) * 1 +
            (1 - (2 * x * y₁ - 1) / (2 * x + y₁ - 2)) * ((1 - y₁) / (2 * x - 1)) = y₁
          grind
        · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero, lam, ytilde]
          rw [← hy_eq]
          grind
      rwa [heq] at hcomb

/-- The full aggregation closure of the $(1, 2)$ witness equals $\mathrm{conv}(S)$. -/
theorem inf_convexHull_eq_aggClosure_univ :
    convexHull ℝ (bbSet infQ₁ infQ₂ infA infA infB infB infC infC) =
      aggClosure infQ₁ infQ₂ infA infA infB infB infC infC Set.univ := by
  apply Set.Subset.antisymm (convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ Set.univ)
  intro p hp
  rw [inf_convexHull_eq_explicit]
  exact ⟨(inf_claim_one hp).1, (inf_claim_one hp).2, (inf_claim_three hp).2, (inf_claim_two hp).2⟩

/-! ### Main existence theorem for all positive dimensions with $n_1 + n_2 \ge 3$ -/

/-- For every $n_1, n_2 \ge 1$ with $n_1 + n_2 \ge 3$, there exists a nonempty, linearly
independent bilinear bipartite equality instance whose full aggregation closure equals its convex
hull while every finite aggregation closure strictly contains its convex hull. -/
theorem exists_infinite_aggClosure_needed {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn : 3 ≤ n₁ + n₂) :
    ∃ (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
      (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ),
      (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂).Nonempty ∧
      ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ ∧
      convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) =
        aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ Set.univ ∧
      ∀ T : Set (ℝ × ℝ), T.Finite →
        convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊂
          aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T :=
  lift_one_two_infinite_agg hn₁ hn₂ hn inf_bbSet_nonempty inf_constraintsIndependent
    inf_convexHull_eq_aggClosure_univ (fun _ hT ↦ inf_finite_agg_strict_superset hT)

end

end Papers.arxiv_2410_14163
