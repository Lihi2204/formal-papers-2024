module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer, "Multicriteria Adjustable
   Robustness", arXiv:2406.07959, https://arxiv.org/abs/2406.07959. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07959.ConstraintEfficiency
public import Papers.arxiv_2406_07959.WeightedSumEfficiency

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2406_07959.PointBased

/-!
# Comparison of Computational Approaches to MARO (Section 4.4)

Formalization of the mutual independence between weighted-sum MARO-efficiency and constraint
MARO-efficiency in Section 4.4 (Figure 6,
`lines 836–899`) of *Multicriteria Adjustable Robustness* (`arXiv:2406.07959v1`, Halser et al.):

- **Figure 6 (left) (`fig6Left_constraint_not_weightedSum`)**: a continuous compact planar instance
  in which decision `x₁ = ![0]` is strictly constraint MARO-efficient (for `ε = ![5, 9]`, `j = 1`),
  yet fails to be weighted sum MARO-efficient for every weight vector `w ∈ probSimplex (Fin 2)`.
- **Figure 6 (right) (`fig6Right_weightedSum_not_constraint`)**: a continuous compact planar
  instance with continuous interval wait-and-see recourse `[0, 1]` matching the literal TikZ
  coordinates of `paper.tex` (`lines 888–890`), in which decision `x₁ = ![0]` is strictly weighted
  sum MARO-efficient (for `w = ![3 / 10, 7 / 10] ∈ probSimplex (Fin 2)`), fails strict constraint
  MARO-efficiency for every `(ε, j)`, and fails non-strict constraint MARO-efficiency for `j = 1`
  (when finite) and for `j = 0` with `ε 1 < 9`, while tying `f_{ε,0}(x₁) = 2 = f_{ε,0}(x₂)` for
  `9 ≤ ε 1` (`fig6Right_isConstraintMaroEfficient_idx0_of_nine_le`).
- **Figure 6 (right) perturbed repair (`fig6RightRepaired_weightedSum_not_constraint`)**: perturbing
  the start of `x₂` from `(2, 6)` to `(19 / 10, 6)` breaks the `j = 0` tie while preserving strict
  weighted sum MARO-efficiency of `![0]`, refuting both strict and (when finite) non-strict
  constraint MARO-efficiency across all `j : Fin 2`.

## Main declarations

- `fig6LeftS`, `fig6LeftU`, `fig6LeftY`, `fig6LeftObj`, `fig6Left_constraint_not_weightedSum`.
- `fig6RightS`, `fig6RightU`, `fig6RightY`, `fig6RightObj`,
  `fig6Right_weightedSum_not_constraint`, `fig6Right_not_constraint_idx0_of_lt_nine`,
  `fig6Right_isConstraintMaroEfficient_idx0_of_nine_le`.
- `fig6RightRepairedObj`, `fig6RightRepaired_weightedSum_not_constraint`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2406.07959v1`, Section 4.4):
- Comparison narrative and Figure 6 (`lines 860–894`):
  `fig6Left_constraint_not_weightedSum`, `fig6Right_weightedSum_not_constraint`,
  `fig6Right_isConstraintMaroEfficient_idx0_of_nine_le`, and
  `fig6RightRepaired_weightedSum_not_constraint`.
-/

public section

namespace Papers.arxiv_2406_07959

open Multiobjective
open PaperLib.Optimization.Multiobjective (epsilonConstraintSet)

/-! ### Figure 6 (left): Constraint MARO-efficient but not weighted sum MARO-efficient -/

section Figure6Left

/-- Three-decision feasible set `{![0], ![1], ![2]} ⊆ Fin 1 → ℝ` for Figure 6 (left). -/
@[expose]
def fig6LeftS : Set (Fin 1 → ℝ) := {![0], ![1], ![2]}

theorem fig6LeftS_def : fig6LeftS = {![0], ![1], ![2]} := rfl

/-- Two-scenario uncertainty set `{![0], ![1]} ⊆ Fin 1 → ℝ` for Figure 6 (left). -/
@[expose]
def fig6LeftU : Set (Fin 1 → ℝ) := {![0], ![1]}

theorem fig6LeftU_def : fig6LeftU = {![0], ![1]} := rfl

/-- Singleton wait-and-see feasible set `{![0]}` for Figure 6 (left). -/
@[expose]
def fig6LeftY (_ _ : Fin 1 → ℝ) : Set (Fin 1 → ℝ) := {![0]}

theorem fig6LeftY_def (x u : Fin 1 → ℝ) : fig6LeftY x u = {![0]} := rfl

/-- Globally continuous bi-objective polynomial map for Figure 6 (left):
`x₁ = ![0]` yields `(5, 7)` (`u₁ = ![0]`) and `(5, 6)` (`u₂ = ![1]`);
`x₂ = ![1]` yields `(2, 8)` (`u₁`) and `(2, 15/2)` (`u₂`);
`x₃ = ![2]` yields `(8, 3)` (`u₁`) and `(8, 2)` (`u₂`). -/
@[expose]
noncomputable def fig6LeftObj (x u _y : Fin 1 → ℝ) : Fin 2 → ℝ :=
  let tx := x 0
  let tu := u 0
  let l0 : ℝ := (tx - 1) * (tx - 2) / 2
  let l1 : ℝ := -tx * (tx - 2)
  let l2 : ℝ := tx * (tx - 1) / 2
  let g0 : Fin 2 → ℝ := (1 - tu) • (![5, 7] : Fin 2 → ℝ) + tu • ![5, 6]
  let g1 : Fin 2 → ℝ := (1 - tu) • (![2, 8] : Fin 2 → ℝ) + tu • ![2, 15 / 2]
  let g2 : Fin 2 → ℝ := (1 - tu) • (![8, 3] : Fin 2 → ℝ) + tu • ![8, 2]
  l0 • g0 + l1 • g1 + l2 • g2

theorem fig6LeftObj_def (x u y : Fin 1 → ℝ) :
    fig6LeftObj x u y =
      let tx := x 0
      let tu := u 0
      let l0 : ℝ := (tx - 1) * (tx - 2) / 2
      let l1 : ℝ := -tx * (tx - 2)
      let l2 : ℝ := tx * (tx - 1) / 2
      let g0 : Fin 2 → ℝ := (1 - tu) • (![5, 7] : Fin 2 → ℝ) + tu • ![5, 6]
      let g1 : Fin 2 → ℝ := (1 - tu) • (![2, 8] : Fin 2 → ℝ) + tu • ![2, 15 / 2]
      let g2 : Fin 2 → ℝ := (1 - tu) • (![8, 3] : Fin 2 → ℝ) + tu • ![8, 2]
      l0 • g0 + l1 • g1 + l2 • g2 := rfl

private lemma fig6LeftObj_eval_00 : fig6LeftObj ![0] ![0] ![0] = ![5, 7] := by
  ext i; fin_cases i <;> (dsimp [fig6LeftObj]; norm_num)

private lemma fig6LeftObj_eval_01 : fig6LeftObj ![0] ![1] ![0] = ![5, 6] := by
  ext i; fin_cases i <;> (dsimp [fig6LeftObj]; norm_num)

private lemma fig6LeftObj_eval_10 : fig6LeftObj ![1] ![0] ![0] = ![2, 8] := by
  ext i; fin_cases i <;> (dsimp [fig6LeftObj]; norm_num)

private lemma fig6LeftObj_eval_11 : fig6LeftObj ![1] ![1] ![0] = ![2, 15 / 2] := by
  ext i; fin_cases i <;> (dsimp [fig6LeftObj]; norm_num)

private lemma fig6LeftObj_eval_20 : fig6LeftObj ![2] ![0] ![0] = ![8, 3] := by
  ext i; fin_cases i <;> (dsimp [fig6LeftObj]; norm_num)

private lemma fig6LeftObj_eval_21 : fig6LeftObj ![2] ![1] ![0] = ![8, 2] := by
  ext i; fin_cases i <;> (dsimp [fig6LeftObj]; norm_num)

private lemma continuous_fig6LeftObj :
    Continuous
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fig6LeftObj p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [fig6LeftObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    fun_prop

private lemma sSup_pair_fin1 (g : (Fin 1 → ℝ) → ℝ) :
    sSup (g '' ({![0], ![1]} : Set (Fin 1 → ℝ))) = max (g ![0]) (g ![1]) := by
  rw [Set.image_pair, csSup_pair]

private lemma maroWeightedObj_fig6Left_zero {w : Fin 2 → ℝ} (hw1 : 0 ≤ w 1) :
    maroWeightedObj fig6LeftU fig6LeftY fig6LeftObj w ![0] = w 0 * 5 + w 1 * 7 := by
  rw [maroWeightedObj_apply, fig6LeftU_def, sSup_pair_fin1,
    maroWeightedInnerVal_eq_of_eq_singleton (fig6LeftY_def ![0] ![0]),
    maroWeightedInnerVal_eq_of_eq_singleton (fig6LeftY_def ![0] ![1]),
    weightedObj_fin_two, weightedObj_fin_two, fig6LeftObj_eval_00, fig6LeftObj_eval_01]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact max_eq_left (by nlinarith)

private lemma maroWeightedObj_fig6Left_one {w : Fin 2 → ℝ} (hw1 : 0 ≤ w 1) :
    maroWeightedObj fig6LeftU fig6LeftY fig6LeftObj w ![1] = w 0 * 2 + w 1 * 8 := by
  rw [maroWeightedObj_apply, fig6LeftU_def, sSup_pair_fin1,
    maroWeightedInnerVal_eq_of_eq_singleton (fig6LeftY_def ![1] ![0]),
    maroWeightedInnerVal_eq_of_eq_singleton (fig6LeftY_def ![1] ![1]),
    weightedObj_fin_two, weightedObj_fin_two, fig6LeftObj_eval_10, fig6LeftObj_eval_11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact max_eq_left (by nlinarith)

private lemma maroWeightedObj_fig6Left_two {w : Fin 2 → ℝ} (hw1 : 0 ≤ w 1) :
    maroWeightedObj fig6LeftU fig6LeftY fig6LeftObj w ![2] = w 0 * 8 + w 1 * 3 := by
  rw [maroWeightedObj_apply, fig6LeftU_def, sSup_pair_fin1,
    maroWeightedInnerVal_eq_of_eq_singleton (fig6LeftY_def ![2] ![0]),
    maroWeightedInnerVal_eq_of_eq_singleton (fig6LeftY_def ![2] ![1]),
    weightedObj_fin_two, weightedObj_fin_two, fig6LeftObj_eval_20, fig6LeftObj_eval_21]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact max_eq_left (by nlinarith)

/-- Figure 6 (left) separation theorem: on the compact continuous
instance `(fig6LeftS, fig6LeftU, fig6LeftY, fig6LeftObj)`, `![0]` is strictly constraint
MARO-efficient (for `ε = ![5, 9]`, `j = 1`), yet is not weighted sum MARO-efficient (nor strictly
weighted sum MARO-efficient) for any weight vector `w ∈ probSimplex (Fin 2)`. -/
theorem fig6Left_constraint_not_weightedSum :
    IsCompact fig6LeftS ∧ fig6LeftS.Nonempty ∧
    IsCompact fig6LeftU ∧ fig6LeftU.Nonempty ∧
    (∀ x u, IsCompact (fig6LeftY x u) ∧ (fig6LeftY x u).Nonempty) ∧
    Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      fig6LeftObj p.1 p.2.1 p.2.2) ∧
    IsStrictlyConstraintMaroEfficient ![5, 9] 1 fig6LeftS fig6LeftU fig6LeftY fig6LeftObj ![0] ∧
    ∀ w ∈ probSimplex (Fin 2),
      ¬ IsWeightedSumMaroEfficient w fig6LeftS fig6LeftU fig6LeftY fig6LeftObj ![0] := by
  have hS_comp : IsCompact fig6LeftS :=
    (((Set.finite_singleton _).insert _).insert _).isCompact
  have hU_comp : IsCompact fig6LeftU :=
    ((Set.finite_singleton _).insert _).isCompact
  have hY_comp : ∀ x u, IsCompact (fig6LeftY x u) ∧ (fig6LeftY x u).Nonempty :=
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩
  have hobj0 : maroConstraintObj fig6LeftU fig6LeftY fig6LeftObj ![5, 9] 1 ![0] =
      ((7 : ℝ) : EReal) := by
    apply le_antisymm
    · refine maroConstraintObj_le_iff.mpr fun u hu ↦ ?_
      rcases hu with rfl | rfl
      · rw [maroConstraintInnerVal_eq_coe_of_eq_singleton (fig6LeftY_def ![0] ![0])
          (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [fig6LeftObj_eval_00]; norm_num,
            fun h1 ↦ (h1 rfl).elim⟩), fig6LeftObj_eval_00]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · rw [maroConstraintInnerVal_eq_coe_of_eq_singleton (fig6LeftY_def ![0] ![1])
          (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [fig6LeftObj_eval_01]; norm_num,
            fun h1 ↦ (h1 rfl).elim⟩), fig6LeftObj_eval_01]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6LeftU_def]))
      rw [maroConstraintInnerVal_eq_coe_of_eq_singleton (fig6LeftY_def ![0] ![0])
        (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [fig6LeftObj_eval_00]; norm_num,
          fun h1 ↦ (h1 rfl).elim⟩), fig6LeftObj_eval_00]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)
  have hobj1 : maroConstraintObj fig6LeftU fig6LeftY fig6LeftObj ![5, 9] 1 ![1] =
      ((8 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine maroConstraintObj_le_iff.mpr fun u hu ↦ ?_
      rcases hu with rfl | rfl
      · rw [maroConstraintInnerVal_eq_coe_of_eq_singleton (fig6LeftY_def ![1] ![0])
          (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [fig6LeftObj_eval_10]; norm_num,
            fun h1 ↦ (h1 rfl).elim⟩), fig6LeftObj_eval_10]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · rw [maroConstraintInnerVal_eq_coe_of_eq_singleton (fig6LeftY_def ![1] ![1])
          (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [fig6LeftObj_eval_11]; norm_num,
            fun h1 ↦ (h1 rfl).elim⟩), fig6LeftObj_eval_11]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6LeftU_def]))
      rw [maroConstraintInnerVal_eq_coe_of_eq_singleton (fig6LeftY_def ![1] ![0])
        (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [fig6LeftObj_eval_10]; norm_num,
          fun h1 ↦ (h1 rfl).elim⟩), fig6LeftObj_eval_10]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)
  have hobj2 : maroConstraintObj fig6LeftU fig6LeftY fig6LeftObj ![5, 9] 1 ![2] = ⊤ := by
    refine top_unique (le_trans ?_
      (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6LeftU_def])))
    rw [maroConstraintInnerVal_eq_top_of_eq_singleton (fig6LeftY_def ![2] ![0]) (i := 0)
      (by decide) (by rw [fig6LeftObj_eval_20]; norm_num)]
  have hcon : IsStrictlyConstraintMaroEfficient ![5, 9] 1 fig6LeftS fig6LeftU fig6LeftY
      fig6LeftObj ![0] := by
    refine isStrictlyConstraintMaroEfficient_iff_lt.mpr ⟨by simp [fig6LeftS_def], ?_⟩
    rintro x' (rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · rw [hobj0, hobj1, EReal.coe_lt_coe_iff]; norm_num
    · rw [hobj0, hobj2]; exact EReal.coe_lt_top 7
  refine ⟨hS_comp, Set.insert_nonempty _ _, hU_comp, Set.insert_nonempty _ _, hY_comp,
    continuous_fig6LeftObj, hcon, fun w hw hws ↦ ?_⟩
  obtain ⟨hnonneg, hsum⟩ := mem_probSimplex_iff.mp hw
  have hw0 : 0 ≤ w 0 := hnonneg 0
  have hw1 : 0 ≤ w 1 := hnonneg 1
  have hsum2 : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
  have hv0 := maroWeightedObj_fig6Left_zero hw1
  have hv1 := maroWeightedObj_fig6Left_one hw1
  have hv2 := maroWeightedObj_fig6Left_two hw1
  by_cases hgt : (1 / 4 : ℝ) < w 0
  · refine hws.2 ![1] (by simp [fig6LeftS_def]) ?_
    rw [hv1, hv0]; linarith
  · refine hws.2 ![2] (by simp [fig6LeftS_def]) ?_
    rw [hv2, hv0]; linarith

end Figure6Left

/-! ### Figure 6 (right): Weighted sum MARO-efficient but not constraint MARO-efficient -/

section Figure6Right

/-- Two-decision feasible set `{![0], ![1]} ⊆ Fin 1 → ℝ` for Figure 6 (right). -/
@[expose]
def fig6RightS : Set (Fin 1 → ℝ) := {![0], ![1]}

theorem fig6RightS_def : fig6RightS = {![0], ![1]} := rfl

/-- Two-scenario uncertainty set `{![0], ![1]} ⊆ Fin 1 → ℝ` for Figure 6 (right). -/
@[expose]
def fig6RightU : Set (Fin 1 → ℝ) := {![0], ![1]}

theorem fig6RightU_def : fig6RightU = {![0], ![1]} := rfl

/-- Continuous interval wait-and-see feasible set `Set.Icc 0 1` for Figure 6 (right). -/
@[expose]
def fig6RightY (_ _ : Fin 1 → ℝ) : Set ℝ := Set.Icc 0 1

theorem fig6RightY_def (x u : Fin 1 → ℝ) : fig6RightY x u = Set.Icc 0 1 := rfl

/-- Globally continuous bi-objective map for Figure 6 (right) (`paper.tex:888-890`):
at `x₁ = ![0]`, scenario `u₁ = ![0]` traces `(2 + 4y, 9 - 6y)` and scenario `u₂ = ![1]` traces
`(2 + 4y, 5 - y)` over `y ∈ [0, 1]`; at `x₂ = ![1]`, both scenarios trace `(2 + 9y/2, 6 - 14y/5)`
from `(2, 6)` to `(6.5, 3.2)` over `y ∈ [0, 1]`. -/
@[expose]
noncomputable def fig6RightObj (x u : Fin 1 → ℝ) (y : ℝ) : Fin 2 → ℝ :=
  let tx := x 0
  let tu := u 0
  let g0 : Fin 2 → ℝ :=
    (1 - tu) • (![2 + 4 * y, 9 - 6 * y] : Fin 2 → ℝ) + tu • ![2 + 4 * y, 5 - y]
  let g1 : Fin 2 → ℝ := ![2 + (9 / 2) * y, 6 - (14 / 5) * y]
  (1 - tx) • g0 + tx • g1

theorem fig6RightObj_def (x u : Fin 1 → ℝ) (y : ℝ) :
    fig6RightObj x u y =
      let tx := x 0
      let tu := u 0
      let g0 : Fin 2 → ℝ :=
        (1 - tu) • (![2 + 4 * y, 9 - 6 * y] : Fin 2 → ℝ) + tu • ![2 + 4 * y, 5 - y]
      let g1 : Fin 2 → ℝ := ![2 + (9 / 2) * y, 6 - (14 / 5) * y]
      (1 - tx) • g0 + tx • g1 := rfl

private lemma fig6RightObj_eval_00 (y : ℝ) :
    fig6RightObj ![0] ![0] y = ![2 + 4 * y, 9 - 6 * y] := by
  ext i; fin_cases i <;> simp [fig6RightObj_def]

private lemma fig6RightObj_eval_01 (y : ℝ) : fig6RightObj ![0] ![1] y = ![2 + 4 * y, 5 - y] := by
  ext i; fin_cases i <;> simp [fig6RightObj_def]

private lemma fig6RightObj_eval_1 (u : Fin 1 → ℝ) (y : ℝ) :
    fig6RightObj ![1] u y = ![2 + (9 / 2) * y, 6 - (14 / 5) * y] := by
  ext i; fin_cases i <;> simp [fig6RightObj_def]

private lemma continuous_fig6RightObj :
    Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ fig6RightObj p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [fig6RightObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    fun_prop

private lemma sInf_add_mul_Icc_fig6 {a b : ℝ} (hb : 0 ≤ b) :
    sInf ((fun y : ℝ ↦ a + b * y) '' Set.Icc 0 1) = a := by
  apply le_antisymm
  · refine csInf_le ⟨a, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
    rintro _ ⟨y, hy, rfl⟩; nlinarith [hy.1]
  · refine le_csInf ⟨a, 0, ⟨le_rfl, zero_le_one⟩, by ring⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; nlinarith [hy.1]

private lemma sInf_sub_mul_Icc_fig6 {a b : ℝ} (hb : 0 ≤ b) :
    sInf ((fun y : ℝ ↦ a - b * y) '' Set.Icc 0 1) = a - b := by
  apply le_antisymm
  · refine csInf_le ⟨a - b, ?_⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
    rintro _ ⟨y, hy, rfl⟩; nlinarith [hy.2]
  · refine le_csInf ⟨a - b, 1, ⟨zero_le_one, le_rfl⟩, by ring⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; nlinarith [hy.2]

private lemma fig6Right_strictlyWeightedSum :
    IsStrictlyWeightedSumMaroEfficient ![3 / 10, 7 / 10] fig6RightS fig6RightU fig6RightY
      fig6RightObj ![0] := by
  let w : Fin 2 → ℝ := ![3 / 10, 7 / 10]
  have hw0 : maroWeightedObj fig6RightU fig6RightY fig6RightObj w ![0] = 41 / 10 := by
    rw [maroWeightedObj_apply, fig6RightU_def, sSup_pair_fin1]
    have hi0 : maroWeightedInnerVal fig6RightY fig6RightObj w ![0] ![0] = 39 / 10 := by
      have hfn : weightedObj w (fig6RightObj ![0] ![0]) = fun y : ℝ ↦ 69 / 10 - 3 * y := by
        ext y; rw [weightedObj_fin_two, fig6RightObj_eval_00]; simp [w]; ring
      rw [maroWeightedInnerVal_apply, fig6RightY_def, hfn, sInf_sub_mul_Icc_fig6 (by norm_num)]
      norm_num
    have hi1 : maroWeightedInnerVal fig6RightY fig6RightObj w ![0] ![1] = 41 / 10 := by
      have hfn : weightedObj w (fig6RightObj ![0] ![1]) = fun y : ℝ ↦ 41 / 10 + (1 / 2) * y := by
        ext y; rw [weightedObj_fin_two, fig6RightObj_eval_01]; simp [w]; ring
      rw [maroWeightedInnerVal_apply, fig6RightY_def, hfn, sInf_add_mul_Icc_fig6 (by norm_num)]
    rw [hi0, hi1]; norm_num
  have hw1 : maroWeightedObj fig6RightU fig6RightY fig6RightObj w ![1] = 419 / 100 := by
    rw [maroWeightedObj_apply, fig6RightU_def, sSup_pair_fin1]
    have hi : ∀ u : Fin 1 → ℝ,
        maroWeightedInnerVal fig6RightY fig6RightObj w ![1] u = 419 / 100 := by
      intro u
      have hfn : weightedObj w (fig6RightObj ![1] u) = fun y : ℝ ↦ 48 / 10 - (61 / 100) * y := by
        ext y; rw [weightedObj_fin_two, fig6RightObj_eval_1]; simp [w]; ring
      rw [maroWeightedInnerVal_apply, fig6RightY_def, hfn, sInf_sub_mul_Icc_fig6 (by norm_num)]
      norm_num
    rw [hi ![0], hi ![1], max_self]
  refine isStrictlyWeightedSumMaroEfficient_iff_lt.mpr ⟨by simp [fig6RightS_def], ?_⟩
  rintro x' (rfl | rfl) hne
  · exact (hne rfl).elim
  · rw [hw0, hw1]; norm_num

private lemma fig6Right_idx0_top_of_lt_four {ε : Fin 2 → ℝ} (hε1 : ε 1 < 4) :
    maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![0] = ⊤ := by
  refine top_unique (le_trans ?_
    (le_maroConstraintObj_of_mem (u := ![1]) (by simp [fig6RightU_def])))
  rw [maroConstraintInnerVal_of_eq_empty]
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  have h1 := hy.2 1 (by decide)
  rw [fig6RightObj_eval_01] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hy2 : y ≤ 1 := hy.1.2
  linarith

private lemma fig6Right_idx0_bounds_of_four_le {ε : Fin 2 → ℝ} (hε1 : 4 ≤ ε 1) :
    maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![1] ≤
      ((2 + (9 / 2) * max 0 (5 * (6 - ε 1) / 14) : ℝ) : EReal) ∧
    ((2 + 4 * max 0 ((9 - ε 1) / 6) : ℝ) : EReal) ≤
      maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![0] := by
  let y0 : ℝ := max 0 ((9 - ε 1) / 6)
  let y1 : ℝ := max 0 (5 * (6 - ε 1) / 14)
  have hy1_mem : y1 ∈ fig6RightY ![1] ![0] := by
    rw [fig6RightY_def]
    exact ⟨le_max_left 0 _, max_le (by norm_num) (by linarith)⟩
  refine ⟨?_, ?_⟩
  · refine maroConstraintObj_le_iff.mpr fun u _ ↦ ?_
    have hy_eps : y1 ∈ epsilonConstraintSet (fig6RightY ![1] u) (fig6RightObj ![1] u) 0 ε := by
      refine ⟨hy1_mem, Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ ?_⟩⟩
      rw [fig6RightObj_eval_1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have hge : 5 * (6 - ε 1) / 14 ≤ y1 := le_max_right 0 _
      linarith
    refine (maroConstraintInnerVal_le_of_mem hy_eps).trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [fig6RightObj_eval_1]; simp only [Matrix.cons_val_zero]; rfl
  · refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def]))
    refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
    have h1 := hy.2 1 (by decide)
    rw [fig6RightObj_eval_00] at h1 ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1 ⊢
    have hy_ge : y0 ≤ y := max_le hy.1.1 (by linarith)
    linarith

private lemma fig6Right_not_strict_constraint_idx0 (ε : Fin 2 → ℝ) :
    ¬ IsStrictlyConstraintMaroEfficient ε 0 fig6RightS fig6RightU fig6RightY fig6RightObj ![0] := by
  by_cases hε1 : ε 1 < 4
  · intro hcon
    have hne : (![1] : Fin 1 → ℝ) ≠ ![0] := by
      intro h; have h0 := congr_fun h 0; norm_num at h0
    exact hcon.maroConstraintObj_ne_top (x' := ![1]) (by simp [fig6RightS_def]) hne
      (fig6Right_idx0_top_of_lt_four hε1)
  · push Not at hε1
    obtain ⟨hle1, hge0⟩ := fig6Right_idx0_bounds_of_four_le hε1
    have hle_real :
        (2 + (9 / 2) * max 0 (5 * (6 - ε 1) / 14) : ℝ) ≤ 2 + 4 * max 0 ((9 - ε 1) / 6) := by
      by_cases h6 : ε 1 ≤ 6
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      · push Not at h6
        rw [max_eq_left (by linarith)]
        by_cases h9 : ε 1 ≤ 9
        · rw [max_eq_right (by linarith)]; linarith
        · push Not at h9
          rw [max_eq_left (by linarith)]; norm_num
    have hle_obj : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![1] ≤
        maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![0] :=
      hle1.trans ((EReal.coe_le_coe_iff.mpr hle_real).trans hge0)
    have hne : (![1] : Fin 1 → ℝ) ≠ ![0] := by
      intro h; have h0 := congr_fun h 0; norm_num at h0
    exact fun hcon ↦ hcon.not_le (x' := ![1]) (by simp [fig6RightS_def]) hne hle_obj

/-- On the literal TikZ coordinates of Figure 6 (right), `![0]` also fails non-strict constraint
MARO-efficiency at `j = 0` whenever `maroConstraintObj ... ε 0 ![0] ≠ ⊤` and `ε 1 < 9`. -/
theorem fig6Right_not_constraint_idx0_of_lt_nine (ε : Fin 2 → ℝ) (hε1_lt : ε 1 < 9)
    (hne_top : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![0] ≠ ⊤) :
    ¬ IsConstraintMaroEfficient ε 0 fig6RightS fig6RightU fig6RightY fig6RightObj ![0] := by
  have hε1 : 4 ≤ ε 1 := by
    by_contra hlt
    exact hne_top (fig6Right_idx0_top_of_lt_four (lt_of_not_ge hlt))
  obtain ⟨hle1, hge0⟩ := fig6Right_idx0_bounds_of_four_le hε1
  have hlt_real :
      (2 + (9 / 2) * max 0 (5 * (6 - ε 1) / 14) : ℝ) < 2 + 4 * max 0 ((9 - ε 1) / 6) := by
    by_cases h6 : ε 1 ≤ 6
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
    · push Not at h6
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  have hlt_obj : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![1] <
      maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![0] :=
    lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt_real) hge0)
  exact fun hcon ↦ hcon.not_lt (x' := ![1]) (by simp [fig6RightS_def]) hlt_obj

/-- Literal TikZ tie witness for Figure 6 (right): whenever `9 ≤ ε 1`, both `![0]` and `![1]`
attain `maroConstraintObj ... ε 0 = 2`, so `![0]` **is** non-strictly constraint MARO-efficient at
`j = 0` on the unperturbed TikZ coordinates. -/
theorem fig6Right_isConstraintMaroEfficient_idx0_of_nine_le (ε : Fin 2 → ℝ) (hε1 : 9 ≤ ε 1) :
    maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![0] = ((2 : ℝ) : EReal) ∧
    maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![1] = ((2 : ℝ) : EReal) ∧
    IsConstraintMaroEfficient ε 0 fig6RightS fig6RightU fig6RightY fig6RightObj ![0] := by
  have h0 : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![0] = ((2 : ℝ) : EReal) := by
    apply le_antisymm
    · refine maroConstraintObj_le_iff.mpr fun u hu ↦ ?_
      rcases hu with rfl | rfl
      · have hy_eps : (0 : ℝ) ∈ epsilonConstraintSet (fig6RightY ![0] ![0])
            (fig6RightObj ![0] ![0]) 0 ε := by
          refine ⟨⟨le_rfl, zero_le_one⟩,
            Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ ?_⟩⟩
          rw [fig6RightObj_eval_00]; simp; linarith
        refine (maroConstraintInnerVal_le_of_mem hy_eps).trans (EReal.coe_le_coe_iff.mpr ?_)
        rw [fig6RightObj_eval_00]; simp
      · have hy_eps : (0 : ℝ) ∈ epsilonConstraintSet (fig6RightY ![0] ![1])
            (fig6RightObj ![0] ![1]) 0 ε := by
          refine ⟨⟨le_rfl, zero_le_one⟩,
            Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ ?_⟩⟩
          rw [fig6RightObj_eval_01]; simp; linarith
        refine (maroConstraintInnerVal_le_of_mem hy_eps).trans (EReal.coe_le_coe_iff.mpr ?_)
        rw [fig6RightObj_eval_01]; simp
    · refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def]))
      refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [fig6RightObj_eval_00]; simp only [Matrix.cons_val_zero]; linarith [hy.1.1]
  have h1 : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 0 ![1] = ((2 : ℝ) : EReal) := by
    apply le_antisymm
    · refine maroConstraintObj_le_iff.mpr fun u _ ↦ ?_
      have hy_eps : (0 : ℝ) ∈ epsilonConstraintSet (fig6RightY ![1] u)
          (fig6RightObj ![1] u) 0 ε := by
        refine ⟨⟨le_rfl, zero_le_one⟩,
          Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ ?_⟩⟩
        rw [fig6RightObj_eval_1]; simp; linarith
      refine (maroConstraintInnerVal_le_of_mem hy_eps).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [fig6RightObj_eval_1]; simp
    · refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def]))
      refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [fig6RightObj_eval_1]; simp only [Matrix.cons_val_zero]; linarith [hy.1.1]
  refine ⟨h0, h1, isConstraintMaroEfficient_iff_le.mpr ⟨by simp [fig6RightS_def], ?_⟩⟩
  rintro x' (rfl | rfl)
  · exact le_rfl
  · rw [h0, h1]

private lemma fig6Right_not_constraint_idx1 (ε : Fin 2 → ℝ) :
    ¬ IsStrictlyConstraintMaroEfficient ε 1 fig6RightS fig6RightU fig6RightY fig6RightObj ![0] ∧
      (maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![0] ≠ ⊤ →
        ¬ IsConstraintMaroEfficient ε 1 fig6RightS fig6RightU fig6RightY fig6RightObj ![0]) := by
  by_cases hε0 : ε 0 < 2
  · have htop0 : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![0] = ⊤ := by
      refine top_unique (le_trans ?_
        (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def])))
      rw [maroConstraintInnerVal_of_eq_empty]
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
      have h0 := hy.2 0 (by decide)
      rw [fig6RightObj_eval_00] at h0
      simp only [Matrix.cons_val_zero] at h0
      have hy1 : 0 ≤ y := hy.1.1
      linarith
    refine ⟨fun hcon ↦ ?_, fun hne_top _ ↦ hne_top htop0⟩
    have hne : (![1] : Fin 1 → ℝ) ≠ ![0] := by
      intro h; have h0 := congr_fun h 0; norm_num at h0
    exact hcon.maroConstraintObj_ne_top (x' := ![1]) (by simp [fig6RightS_def]) hne htop0
  · push Not at hε0
    let t : ℝ := ε 0 - 2
    have ht : 0 ≤ t := by simp [t]; linarith
    let y1 : ℝ := min 1 (2 * t / 9)
    have hy1_mem : y1 ∈ fig6RightY ![1] ![0] := by
      rw [fig6RightY_def]
      exact ⟨le_min zero_le_one (by linarith), min_le_left 1 _⟩
    have hle1 : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![1] ≤
        ((6 - (14 / 5) * y1 : ℝ) : EReal) := by
      refine maroConstraintObj_le_iff.mpr fun u _ ↦ ?_
      have hy1_u : y1 ∈ fig6RightY ![1] u := hy1_mem
      have hy_eps : y1 ∈ epsilonConstraintSet (fig6RightY ![1] u) (fig6RightObj ![1] u) 1 ε := by
        refine ⟨hy1_u, Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun h1 ↦ (h1 rfl).elim⟩⟩
        rw [fig6RightObj_eval_1]; simp only [Matrix.cons_val_zero]
        have hle : y1 ≤ 2 * t / 9 := min_le_right 1 _
        simp only [t] at hle; linarith
      refine (maroConstraintInnerVal_le_of_mem hy_eps).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [fig6RightObj_eval_1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rfl
    have hge0_u0 : ((9 - 6 * min 1 (t / 4) : ℝ) : EReal) ≤
        maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![0] := by
      refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def]))
      refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      have h0 := hy.2 0 (by decide)
      rw [fig6RightObj_eval_00] at h0 ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0 ⊢
      have hy_le : y ≤ min 1 (t / 4) := le_min hy.1.2 (by simp [t]; linarith)
      linarith
    have hge0_u1 : ((5 - min 1 (t / 4) : ℝ) : EReal) ≤
        maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![0] := by
      refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![1]) (by simp [fig6RightU_def]))
      refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      have h0 := hy.2 0 (by decide)
      rw [fig6RightObj_eval_01] at h0 ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0 ⊢
      have hy_le : y ≤ min 1 (t / 4) := le_min hy.1.2 (by simp [t]; linarith)
      linarith
    have hlt_obj : maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![1] <
        maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![0] := by
      by_cases ht1 : t ≤ 16 / 5
      · have hm1 : min 1 (t / 4) = t / 4 := min_eq_right (by linarith)
        have hm2 : y1 = 2 * t / 9 := min_eq_right (by linarith)
        refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u0)
        rw [hm1, hm2]; linarith
      · push Not at ht1
        by_cases ht2 : t ≤ 4
        · have hm1 : min 1 (t / 4) = t / 4 := min_eq_right (by linarith)
          have hm2 : y1 = 2 * t / 9 := min_eq_right (by linarith)
          refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u1)
          rw [hm1, hm2]; linarith
        · push Not at ht2
          have hm1 : min 1 (t / 4) = 1 := min_eq_left (by linarith)
          by_cases ht3 : t ≤ 9 / 2
          · have hm2 : y1 = 2 * t / 9 := min_eq_right (by linarith)
            refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u1)
            rw [hm1, hm2]; linarith
          · push Not at ht3
            have hm2 : y1 = 1 := min_eq_left (by linarith)
            refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u1)
            rw [hm1, hm2]; norm_num
    exact ⟨fun hcon ↦ hcon.isConstraintMaroEfficient.not_lt (x' := ![1])
      (by simp [fig6RightS_def]) hlt_obj,
      fun _ hcon ↦ hcon.not_lt (x' := ![1]) (by simp [fig6RightS_def]) hlt_obj⟩

/-- Figure 6 (right) separation theorem: on the compact continuous
instance `(fig6RightS, fig6RightU, fig6RightY, fig6RightObj)`, `![0]` is strictly weighted sum
MARO-efficient for `w = ![3 / 10, 7 / 10] ∈ probSimplex (Fin 2)`, yet fails to be strictly
constraint MARO-efficient for every `(ε, j)` (and fails non-strict constraint MARO-efficiency
for `j = 1` whenever `maroConstraintObj` is finite). -/
theorem fig6Right_weightedSum_not_constraint :
    IsCompact fig6RightS ∧ fig6RightS.Nonempty ∧
    IsCompact fig6RightU ∧ fig6RightU.Nonempty ∧
    (∀ x u, IsCompact (fig6RightY x u) ∧ (fig6RightY x u).Nonempty) ∧
    Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ fig6RightObj p.1 p.2.1 p.2.2) ∧
    (![3 / 10, 7 / 10] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) ∧
    IsStrictlyWeightedSumMaroEfficient ![3 / 10, 7 / 10] fig6RightS fig6RightU fig6RightY
      fig6RightObj ![0] ∧
    (∀ (ε : Fin 2 → ℝ) (j : Fin 2),
      ¬ IsStrictlyConstraintMaroEfficient ε j fig6RightS fig6RightU fig6RightY
        fig6RightObj ![0]) ∧
    (∀ (ε : Fin 2 → ℝ),
      maroConstraintObj fig6RightU fig6RightY fig6RightObj ε 1 ![0] ≠ ⊤ →
        ¬ IsConstraintMaroEfficient ε 1 fig6RightS fig6RightU fig6RightY fig6RightObj ![0]) := by
  have hw_mem : (![3 / 10, 7 / 10] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) := by
    rw [mem_probSimplex_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [Fin.sum_univ_two]; norm_num
  refine ⟨((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _,
    ((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _,
    fun _ _ ↦ ⟨isCompact_Icc, ⟨0, le_rfl, zero_le_one⟩⟩,
    continuous_fig6RightObj, hw_mem, fig6Right_strictlyWeightedSum,
    fun ε ↦ Fin.forall_fin_two.mpr
      ⟨fig6Right_not_strict_constraint_idx0 ε, (fig6Right_not_constraint_idx1 ε).1⟩,
    fun ε ↦ (fig6Right_not_constraint_idx1 ε).2⟩

end Figure6Right

/-! ### Perturbed Figure 6 (right): breaking the `f₁ = 2` tie across both indices -/

section Figure6RightRepaired

/-- Perturbed bi-objective map for Figure 6 (right) breaking the `f₁ = 2` tie at `y = 0`:
`x₁ = ![0]` keeps `(2 + 4y, 9 - 6y)` (`u₁`) and `(2 + 4y, 5 - y)` (`u₂`), while `x₂ = ![1]`
traces `(19/10 + 23y/5, 6 - 14y/5)` from `(1.9, 6)` to `(6.5, 3.2)`. -/
@[expose]
noncomputable def fig6RightRepairedObj (x u : Fin 1 → ℝ) (y : ℝ) : Fin 2 → ℝ :=
  let tx := x 0
  let tu := u 0
  let g0 : Fin 2 → ℝ :=
    (1 - tu) • (![2 + 4 * y, 9 - 6 * y] : Fin 2 → ℝ) + tu • ![2 + 4 * y, 5 - y]
  let g1 : Fin 2 → ℝ := ![19 / 10 + (23 / 5) * y, 6 - (14 / 5) * y]
  (1 - tx) • g0 + tx • g1

theorem fig6RightRepairedObj_def (x u : Fin 1 → ℝ) (y : ℝ) :
    fig6RightRepairedObj x u y =
      let tx := x 0
      let tu := u 0
      let g0 : Fin 2 → ℝ :=
        (1 - tu) • (![2 + 4 * y, 9 - 6 * y] : Fin 2 → ℝ) + tu • ![2 + 4 * y, 5 - y]
      let g1 : Fin 2 → ℝ := ![19 / 10 + (23 / 5) * y, 6 - (14 / 5) * y]
      (1 - tx) • g0 + tx • g1 := rfl

private lemma fig6RightRepairedObj_eval_00 (y : ℝ) :
    fig6RightRepairedObj ![0] ![0] y = ![2 + 4 * y, 9 - 6 * y] := by
  ext i; fin_cases i <;> simp [fig6RightRepairedObj_def]

private lemma fig6RightRepairedObj_eval_01 (y : ℝ) :
    fig6RightRepairedObj ![0] ![1] y = ![2 + 4 * y, 5 - y] := by
  ext i; fin_cases i <;> simp [fig6RightRepairedObj_def]

private lemma fig6RightRepairedObj_eval_1 (u : Fin 1 → ℝ) (y : ℝ) :
    fig6RightRepairedObj ![1] u y = ![19 / 10 + (23 / 5) * y, 6 - (14 / 5) * y] := by
  ext i; fin_cases i <;> simp [fig6RightRepairedObj_def]

private lemma continuous_fig6RightRepairedObj :
    Continuous
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ fig6RightRepairedObj p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;>
    simp only [fig6RightRepairedObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    fun_prop

private lemma fig6RightRepaired_strictlyWeightedSum :
    IsStrictlyWeightedSumMaroEfficient ![3 / 10, 7 / 10] fig6RightS fig6RightU fig6RightY
      fig6RightRepairedObj ![0] := by
  let w : Fin 2 → ℝ := ![3 / 10, 7 / 10]
  have hw0 : maroWeightedObj fig6RightU fig6RightY fig6RightRepairedObj w ![0] = 41 / 10 := by
    rw [maroWeightedObj_apply, fig6RightU_def, sSup_pair_fin1]
    have hi0 : maroWeightedInnerVal fig6RightY fig6RightRepairedObj w ![0] ![0] = 39 / 10 := by
      have hfn : weightedObj w (fig6RightRepairedObj ![0] ![0]) =
          fun y : ℝ ↦ 69 / 10 - 3 * y := by
        ext y; rw [weightedObj_fin_two, fig6RightRepairedObj_eval_00]; simp [w]; ring
      rw [maroWeightedInnerVal_apply, fig6RightY_def, hfn, sInf_sub_mul_Icc_fig6 (by norm_num)]
      norm_num
    have hi1 : maroWeightedInnerVal fig6RightY fig6RightRepairedObj w ![0] ![1] = 41 / 10 := by
      have hfn : weightedObj w (fig6RightRepairedObj ![0] ![1]) =
          fun y : ℝ ↦ 41 / 10 + (1 / 2) * y := by
        ext y; rw [weightedObj_fin_two, fig6RightRepairedObj_eval_01]; simp [w]; ring
      rw [maroWeightedInnerVal_apply, fig6RightY_def, hfn, sInf_add_mul_Icc_fig6 (by norm_num)]
    rw [hi0, hi1]; norm_num
  have hw1 :
      maroWeightedObj fig6RightU fig6RightY fig6RightRepairedObj w ![1] = 419 / 100 := by
    rw [maroWeightedObj_apply, fig6RightU_def, sSup_pair_fin1]
    have hi : ∀ u : Fin 1 → ℝ,
        maroWeightedInnerVal fig6RightY fig6RightRepairedObj w ![1] u = 419 / 100 := by
      intro u
      have hfn : weightedObj w (fig6RightRepairedObj ![1] u) =
          fun y : ℝ ↦ 477 / 100 - (58 / 100) * y := by
        ext y; rw [weightedObj_fin_two, fig6RightRepairedObj_eval_1]; simp [w]; ring
      rw [maroWeightedInnerVal_apply, fig6RightY_def, hfn, sInf_sub_mul_Icc_fig6 (by norm_num)]
      norm_num
    rw [hi ![0], hi ![1], max_self]
  refine isStrictlyWeightedSumMaroEfficient_iff_lt.mpr ⟨by simp [fig6RightS_def], ?_⟩
  rintro x' (rfl | rfl) hne
  · exact (hne rfl).elim
  · rw [hw0, hw1]; norm_num

private lemma fig6RightRepaired_not_constraint_idx0 (ε : Fin 2 → ℝ) :
    ¬ IsStrictlyConstraintMaroEfficient ε 0 fig6RightS fig6RightU fig6RightY
        fig6RightRepairedObj ![0] ∧
      (maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 0 ![0] ≠ ⊤ →
        ¬ IsConstraintMaroEfficient ε 0 fig6RightS fig6RightU fig6RightY
          fig6RightRepairedObj ![0]) := by
  by_cases hε1 : ε 1 < 4
  · have htop0 : maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 0 ![0] = ⊤ := by
      refine top_unique (le_trans ?_
        (le_maroConstraintObj_of_mem (u := ![1]) (by simp [fig6RightU_def])))
      rw [maroConstraintInnerVal_of_eq_empty]
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
      have h1 := hy.2 1 (by decide)
      rw [fig6RightRepairedObj_eval_01] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hy2 : y ≤ 1 := hy.1.2
      linarith
    refine ⟨fun hcon ↦ ?_, fun hne_top _ ↦ hne_top htop0⟩
    have hne : (![1] : Fin 1 → ℝ) ≠ ![0] := by
      intro h; have h0 := congr_fun h 0; norm_num at h0
    exact hcon.maroConstraintObj_ne_top (x' := ![1]) (by simp [fig6RightS_def]) hne htop0
  · push Not at hε1
    let y0 : ℝ := max 0 ((9 - ε 1) / 6)
    let y1 : ℝ := max 0 (5 * (6 - ε 1) / 14)
    have hy1_mem : y1 ∈ fig6RightY ![1] ![0] := by
      rw [fig6RightY_def]
      exact ⟨le_max_left 0 _, max_le (by norm_num) (by linarith)⟩
    have hle1 : maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 0 ![1] ≤
        ((19 / 10 + (23 / 5) * y1 : ℝ) : EReal) := by
      refine maroConstraintObj_le_iff.mpr fun u _ ↦ ?_
      have hy_eps : y1 ∈ epsilonConstraintSet (fig6RightY ![1] u)
          (fig6RightRepairedObj ![1] u) 0 ε := by
        refine ⟨hy1_mem, Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ ?_⟩⟩
        rw [fig6RightRepairedObj_eval_1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        have hge : 5 * (6 - ε 1) / 14 ≤ y1 := le_max_right 0 _
        linarith
      refine (maroConstraintInnerVal_le_of_mem hy_eps).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [fig6RightRepairedObj_eval_1]; simp only [Matrix.cons_val_zero]; rfl
    have hge0 : ((2 + 4 * y0 : ℝ) : EReal) ≤
        maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 0 ![0] := by
      refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def]))
      refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      have h1 := hy.2 1 (by decide)
      rw [fig6RightRepairedObj_eval_00] at h1 ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1 ⊢
      have hy_ge : y0 ≤ y := max_le hy.1.1 (by linarith)
      linarith
    have hlt_real : (19 / 10 + (23 / 5) * y1 : ℝ) < 2 + 4 * y0 := by
      by_cases h6 : ε 1 ≤ 6
      · have hy0_eq : y0 = (9 - ε 1) / 6 := max_eq_right (by linarith)
        have hy1_eq : y1 = 5 * (6 - ε 1) / 14 := max_eq_right (by linarith)
        rw [hy0_eq, hy1_eq]; linarith
      · push Not at h6
        have hy1_eq : y1 = 0 := max_eq_left (by linarith)
        by_cases h9 : ε 1 ≤ 9
        · have hy0_eq : y0 = (9 - ε 1) / 6 := max_eq_right (by linarith)
          rw [hy0_eq, hy1_eq]; linarith
        · push Not at h9
          have hy0_eq : y0 = 0 := max_eq_left (by linarith)
          rw [hy0_eq, hy1_eq]; norm_num
    have hlt_obj : maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 0 ![1] <
        maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 0 ![0] :=
      lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt_real) hge0)
    exact ⟨fun hcon ↦ hcon.isConstraintMaroEfficient.not_lt (x' := ![1])
      (by simp [fig6RightS_def]) hlt_obj,
      fun _ hcon ↦ hcon.not_lt (x' := ![1]) (by simp [fig6RightS_def]) hlt_obj⟩

private lemma fig6RightRepaired_not_constraint_idx1 (ε : Fin 2 → ℝ) :
    ¬ IsStrictlyConstraintMaroEfficient ε 1 fig6RightS fig6RightU fig6RightY
        fig6RightRepairedObj ![0] ∧
      (maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 1 ![0] ≠ ⊤ →
        ¬ IsConstraintMaroEfficient ε 1 fig6RightS fig6RightU fig6RightY
          fig6RightRepairedObj ![0]) := by
  by_cases hε0 : ε 0 < 2
  · have htop0 : maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 1 ![0] = ⊤ := by
      refine top_unique (le_trans ?_
        (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def])))
      rw [maroConstraintInnerVal_of_eq_empty]
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
      have h0 := hy.2 0 (by decide)
      rw [fig6RightRepairedObj_eval_00] at h0
      simp only [Matrix.cons_val_zero] at h0
      have hy1 : 0 ≤ y := hy.1.1
      linarith
    refine ⟨fun hcon ↦ ?_, fun hne_top _ ↦ hne_top htop0⟩
    have hne : (![1] : Fin 1 → ℝ) ≠ ![0] := by
      intro h; have h0 := congr_fun h 0; norm_num at h0
    exact hcon.maroConstraintObj_ne_top (x' := ![1]) (by simp [fig6RightS_def]) hne htop0
  · push Not at hε0
    let t : ℝ := ε 0 - 2
    have ht : 0 ≤ t := by simp [t]; linarith
    let y1 : ℝ := min 1 (5 * t / 23)
    have hy1_mem : y1 ∈ fig6RightY ![1] ![0] := by
      rw [fig6RightY_def]
      exact ⟨le_min zero_le_one (by linarith), min_le_left 1 _⟩
    have hle1 : maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 1 ![1] ≤
        ((6 - (14 / 5) * y1 : ℝ) : EReal) := by
      refine maroConstraintObj_le_iff.mpr fun u _ ↦ ?_
      have hy_eps : y1 ∈ epsilonConstraintSet (fig6RightY ![1] u)
          (fig6RightRepairedObj ![1] u) 1 ε := by
        refine ⟨hy1_mem, Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun h1 ↦ (h1 rfl).elim⟩⟩
        rw [fig6RightRepairedObj_eval_1]; simp only [Matrix.cons_val_zero]
        have hle : y1 ≤ 5 * t / 23 := min_le_right 1 _
        simp only [t] at hle; linarith
      refine (maroConstraintInnerVal_le_of_mem hy_eps).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [fig6RightRepairedObj_eval_1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rfl
    have hge0_u0 : ((9 - 6 * min 1 (t / 4) : ℝ) : EReal) ≤
        maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 1 ![0] := by
      refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [fig6RightU_def]))
      refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      have h0 := hy.2 0 (by decide)
      rw [fig6RightRepairedObj_eval_00] at h0 ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0 ⊢
      have hy_le : y ≤ min 1 (t / 4) := le_min hy.1.2 (by simp [t]; linarith)
      linarith
    have hge0_u1 : ((5 - min 1 (t / 4) : ℝ) : EReal) ≤
        maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 1 ![0] := by
      refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![1]) (by simp [fig6RightU_def]))
      refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      have h0 := hy.2 0 (by decide)
      rw [fig6RightRepairedObj_eval_01] at h0 ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0 ⊢
      have hy_le : y ≤ min 1 (t / 4) := le_min hy.1.2 (by simp [t]; linarith)
      linarith
    have hlt_obj : maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 1 ![1] <
        maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε 1 ![0] := by
      by_cases ht1 : t ≤ 16 / 5
      · have hm1 : min 1 (t / 4) = t / 4 := min_eq_right (by linarith)
        have hm2 : y1 = 5 * t / 23 := min_eq_right (by linarith)
        refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u0)
        rw [hm1, hm2]; linarith
      · push Not at ht1
        by_cases ht2 : t ≤ 4
        · have hm1 : min 1 (t / 4) = t / 4 := min_eq_right (by linarith)
          have hm2 : y1 = 5 * t / 23 := min_eq_right (by linarith)
          refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u1)
          rw [hm1, hm2]; linarith
        · push Not at ht2
          have hm1 : min 1 (t / 4) = 1 := min_eq_left (by linarith)
          by_cases ht3 : t ≤ 23 / 5
          · have hm2 : y1 = 5 * t / 23 := min_eq_right (by linarith)
            refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u1)
            rw [hm1, hm2]; linarith
          · push Not at ht3
            have hm2 : y1 = 1 := min_eq_left (by linarith)
            refine lt_of_le_of_lt hle1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hge0_u1)
            rw [hm1, hm2]; norm_num
    exact ⟨fun hcon ↦ hcon.isConstraintMaroEfficient.not_lt (x' := ![1])
      (by simp [fig6RightS_def]) hlt_obj,
      fun _ hcon ↦ hcon.not_lt (x' := ![1]) (by simp [fig6RightS_def]) hlt_obj⟩

/-- Perturbed Figure 6 (right) separation theorem: breaking the `f₁ = 2` tie by starting `x₂`
at `(19 / 10, 6)` preserves strict weighted-sum MARO-efficiency of `![0]` for
`w = ![3 / 10, 7 / 10]` while refuting both strict and (whenever finite) non-strict constraint
MARO-efficiency across every `(ε, j)` (`j : Fin 2`). -/
theorem fig6RightRepaired_weightedSum_not_constraint :
    IsCompact fig6RightS ∧ fig6RightS.Nonempty ∧
    IsCompact fig6RightU ∧ fig6RightU.Nonempty ∧
    (∀ x u, IsCompact (fig6RightY x u) ∧ (fig6RightY x u).Nonempty) ∧
    Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦
      fig6RightRepairedObj p.1 p.2.1 p.2.2) ∧
    (![3 / 10, 7 / 10] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) ∧
    IsStrictlyWeightedSumMaroEfficient ![3 / 10, 7 / 10] fig6RightS fig6RightU fig6RightY
      fig6RightRepairedObj ![0] ∧
    (∀ (ε : Fin 2 → ℝ) (j : Fin 2),
      ¬ IsStrictlyConstraintMaroEfficient ε j fig6RightS fig6RightU fig6RightY
        fig6RightRepairedObj ![0]) ∧
    (∀ (ε : Fin 2 → ℝ) (j : Fin 2),
      maroConstraintObj fig6RightU fig6RightY fig6RightRepairedObj ε j ![0] ≠ ⊤ →
        ¬ IsConstraintMaroEfficient ε j fig6RightS fig6RightU fig6RightY
          fig6RightRepairedObj ![0]) := by
  have hw_mem : (![3 / 10, 7 / 10] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) := by
    rw [mem_probSimplex_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [Fin.sum_univ_two]; norm_num
  refine ⟨((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _,
    ((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _,
    fun _ _ ↦ ⟨isCompact_Icc, ⟨0, le_rfl, zero_le_one⟩⟩,
    continuous_fig6RightRepairedObj, hw_mem, fig6RightRepaired_strictlyWeightedSum,
    fun ε ↦ Fin.forall_fin_two.mpr
      ⟨(fig6RightRepaired_not_constraint_idx0 ε).1,
        (fig6RightRepaired_not_constraint_idx1 ε).1⟩,
    fun ε ↦ Fin.forall_fin_two.mpr
      ⟨(fig6RightRepaired_not_constraint_idx0 ε).2,
        (fig6RightRepaired_not_constraint_idx1 ε).2⟩⟩

end Figure6RightRepaired

end Papers.arxiv_2406_07959
