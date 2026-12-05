module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, J. M. Calabuig, L. M. García
   Raffi, E. A. Sánchez Pérez, S. Sanjuan, "A Bellman-Ford algorithm for the
   path-length-weighted distance in graphs", arXiv:2411.00819, https://arxiv.org/abs/2411.00819,
   DOI: https://doi.org/10.3390/math12162590. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00819.Algorithm
public import Papers.arxiv_2411_00819.SpecialCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Examples and Joint Non-Vacuity Witnesses

Formalizes the worked examples from Sections 3, 4, and 5 of R. Arnau, J. M. Calabuig,
L. M. García Raffi, E. A. Sánchez Pérez, and S. Sanjuan, *"A Bellman-Ford algorithm for the
path-length-weighted distance in graphs"* (`arXiv:2411.00819`,
`main.tex`), together with non-degenerate joint non-vacuity
witnesses for the main theorems.

## Main definitions

* `Papers.arxiv_2411_00819.example31Graph`, `Papers.arxiv_2411_00819.example31Weight`: the
  6-vertex directed acyclic graph of Example 3.1 (`graph_fail`, `main.tex:238-263`).
* `Papers.arxiv_2411_00819.example5Graph`, `Papers.arxiv_2411_00819.example5Weight`: the
  7-vertex directed acyclic graph satisfying Eq. (5.3) from Section 5 (`fig_graph_special_case`,
  `main.tex:654-683`).

## Main results

* `Papers.arxiv_2411_00819.example31_bellman_principle_fails` and
  `Papers.arxiv_2411_00819.example31_bellmanFordPLW_eq`: exact verification of Example 3.1
  (`d_φ(v₄, v₀) = 2`, naive extension gives `8`, optimal path gives `29 / 4 = 7.25`, and
  `bellmanFordPLW` returns `29 / 4`).
* `Papers.arxiv_2411_00819.tree_longer_path_closer` and
  `Papers.arxiv_2411_00819.totalDist_invSquare_lt_invLength`: qualitative Section 4 properties
  for trees (`main.tex:482-485`) and inverse-square weights (`main.tex:518-524`).
* `Papers.arxiv_2411_00819.example5_pathPareto_eq`,
  `Papers.arxiv_2411_00819.example5_pathPareto1_eq`, and
  `Papers.arxiv_2411_00819.example5_plwDist_0_6`: exact verification that
  `𝒫*(v₀, v₅) = {P₁, P₄, P₅}`, `𝒫_1*(v₀, v₅) = {P₁}`, and `d_φ(v₀, v₆) = d(P₁ ⊔ (v₅, v₆)) = 6`
  (`main.tex:662-683`).
* `Papers.arxiv_2411_00819.condition3_nonvacuity_witness`: concrete non-degenerate 4-vertex
  acyclic graph witnessing `Condition3Edge` and `Condition3` for `k = 1` and `k = 2`.
-/

public section

namespace Papers.arxiv_2411_00819

open scoped NNReal ENNReal

section Example31

/-- The 6-vertex acyclic digraph of Example 3.1 (`graph_fail`, `main.tex:238-263`):
edges `5 → 4`, `4 → 3 → 0`, and `4 → 2 → 1 → 0`. -/
def example31Graph : Digraph (Fin 6) :=
  Digraph.mk' fun u v ↦
    (u == 5 && v == 4) || (u == 4 && v == 3) || (u == 3 && v == 0) ||
    (u == 4 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 0)

private local instance instDecidableAdjExample31 : DecidableRel example31Graph.Adj := by
  unfold example31Graph
  infer_instance

/-- Edge proximity weights of Example 3.1 (`main.tex:252-261`):
`φ(5,4)=20`, `φ(4,3)=3`, `φ(3,0)=1`, `φ(4,2)=3`, `φ(2,1)=4`, `φ(1,0)=2`. -/
def example31Weight (u v : Fin 6) : ℝ≥0 :=
  if u = 5 ∧ v = 4 then 20
  else if u = 4 ∧ v = 3 then 3
  else if u = 3 ∧ v = 0 then 1
  else if u = 4 ∧ v = 2 then 3
  else if u = 2 ∧ v = 1 then 4
  else if u = 1 ∧ v = 0 then 2
  else 0

/-- `example31Graph` is acyclic (every arc strictly decreases the vertex index). -/
theorem example31Graph_acyclic : Relation.Acyclic example31Graph.Adj := by
  refine ⟨fun x hx ↦ ?_⟩
  have hstep : ∀ u v : Fin 6, example31Graph.Adj u v → v.val < u.val := by decide
  have hlt : ∀ a b : Fin 6, Relation.TransGen example31Graph.Adj a b → b.val < a.val := by
    intro a b hab
    induction hab with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact lt_trans (hstep _ _ h) ih
  exact Nat.lt_irrefl x.val (hlt x x hx)

/-- Every edge of `example31Graph` has strictly positive weight. -/
theorem example31Weight_pos : ∀ u v : Fin 6, example31Graph.Adj u v → 0 < example31Weight u v := by
  intro u v huv
  fin_cases u <;> fin_cases v <;>
    first
    | exact absurd huv (by decide)
    | simp [example31Weight]

/-- The optimal path `P = (v₄, v₃, v₀)` from `v₄` to `v₀` in Example 3.1 (`main.tex:250`). -/
def example31PathP : Walk example31Graph 4 0 :=
  .cons (by decide : example31Graph.Adj 4 3) (.single (by decide : example31Graph.Adj 3 0))

/-- The suboptimal path `(v₄, v₂, v₁, v₀)` from `v₄` to `v₀` in Example 3.1. -/
def example31PathAlt : Walk example31Graph 4 0 :=
  .cons (by decide : example31Graph.Adj 4 2)
    (.cons (by decide : example31Graph.Adj 2 1) (.single (by decide : example31Graph.Adj 1 0)))

/-- The naive Bellman–Ford extension `Q = (v₅, v₄) ⊔ P` (`main.tex:254`). -/
def example31PathQ : Walk example31Graph 5 0 :=
  (Walk.single (by decide : example31Graph.Adj 5 4)).append example31PathP

/-- The optimal path `Q' = (v₅, v₄, v₂, v₁, v₀)` (`main.tex:259`). -/
def example31PathQ' : Walk example31Graph 5 0 :=
  (Walk.single (by decide : example31Graph.Adj 5 4)).append example31PathAlt

private theorem example31_walks_from_4 (p : Walk example31Graph 4 0) :
    p = example31PathP ∨ p = example31PathAlt := by
  cases p with
  | cons h1 p1 =>
    rename_i v
    fin_cases v
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · cases p1 with
      | cons h2 p2 =>
        rename_i w
        fin_cases w
        · exact absurd h2 (by decide)
        · cases p2 with
          | cons h3 p3 =>
            rename_i z
            fin_cases z
            · cases p3 with
              | nil =>
                right
                apply Walk.support_injective
                simp [example31PathAlt]
              | cons h4 p4 =>
                exact absurd (Walk.eq_nil_of_acyclic example31Graph_acyclic (.cons h4 p4)) (by simp)
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
    · cases p1 with
      | cons h2 p2 =>
        rename_i w
        fin_cases w
        · cases p2 with
          | nil =>
            left
            apply Walk.support_injective
            simp [example31PathP]
          | cons h3 p3 =>
            exact absurd (Walk.eq_nil_of_acyclic example31Graph_acyclic (.cons h3 p3)) (by simp)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)

private theorem example31_walks_from_5 (p : Walk example31Graph 5 0) :
    p = example31PathQ ∨ p = example31PathQ' := by
  cases p with
  | cons h1 p1 =>
    rename_i v
    fin_cases v
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rcases example31_walks_from_4 p1 with rfl | rfl
      · left; apply Walk.support_injective; simp [example31PathQ, example31PathP]
      · right; apply Walk.support_injective; simp [example31PathQ', example31PathAlt]
    · exact absurd h1 (by decide)

/-- **Example 3.1 (`graph_fail`, `main.tex:238-263`)**:
* `P = (v₄, v₃, v₀)` has length `2` and distance `2 = d_φ(v₄, v₀)` (strictly smaller than `3`),
* `Q = (v₅, v₄) ⊔ P` has length `3` and distance `8`, matching `(φ(v₅, v₄), 1) ⊞ (d(P), l(P))`,
* `Q' = (v₅, v₄, v₂, v₁, v₀)` has length `4` and distance `29 / 4 = 7.25 < 8`, with
  `d_φ(v₅, v₀) = 29 / 4`. -/
theorem example31_bellman_principle_fails :
    example31PathP.length = 2 ∧
    example31PathP.totalDist invLengthWeight example31Weight = 2 ∧
    plwDist example31Graph invLengthWeight example31Weight 4 0 = 2 ∧
    example31PathQ.length = 3 ∧
    example31PathQ.totalDist invLengthWeight example31Weight = 8 ∧
    boxplusPaper invLengthWeight (example31Weight 5 4, 1)
      (example31PathP.totalDist invLengthWeight example31Weight, example31PathP.length) =
      (8, 3) ∧
    example31PathQ'.length = 4 ∧
    example31PathQ'.totalDist invLengthWeight example31Weight = 29 / 4 ∧
    example31PathQ'.totalDist invLengthWeight example31Weight <
      example31PathQ.totalDist invLengthWeight example31Weight ∧
    plwDist example31Graph invLengthWeight example31Weight 5 0 = ((29 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hP_len : example31PathP.length = 2 := by simp [example31PathP]
  have hP_dist : example31PathP.totalDist invLengthWeight example31Weight = 2 := by
    apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq, hP_len]
    simp only [example31PathP, Walk.weightSum_cons, Walk.weightSum_single, example31Weight]
    push_cast; norm_num
  have hAlt_dist : example31PathAlt.totalDist invLengthWeight example31Weight = 3 := by
    apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq]
    simp only [example31PathAlt, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
      Walk.weightSum_single, example31Weight]
    push_cast; norm_num
  have hQ_len : example31PathQ.length = 3 := by simp [example31PathQ, example31PathP]
  have hQ_dist : example31PathQ.totalDist invLengthWeight example31Weight = 8 := by
    apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq, hQ_len]
    simp only [example31PathQ, example31PathP, Walk.weightSum_append, Walk.weightSum_cons,
      Walk.weightSum_single, example31Weight]
    push_cast; norm_num
  have hQ'_len : example31PathQ'.length = 4 := by simp [example31PathQ', example31PathAlt]
  have hQ'_dist : example31PathQ'.totalDist invLengthWeight example31Weight = 29 / 4 := by
    apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq, hQ'_len]
    simp only [example31PathQ', example31PathAlt, Walk.weightSum_append, Walk.weightSum_cons,
      Walk.weightSum_single, example31Weight]
    push_cast; norm_num
  have hd4 : plwDist example31Graph invLengthWeight example31Weight 4 0 = 2 := by
    apply le_antisymm
    · calc
        plwDist example31Graph invLengthWeight example31Weight 4 0
          ≤ (example31PathP.totalDist invLengthWeight example31Weight : ℝ≥0∞) :=
            plwDist_le_totalDist example31PathP
        _ = 2 := by rw [hP_dist]; norm_num
    · rw [le_plwDist_iff]
      intro p
      rcases example31_walks_from_4 p with rfl | rfl
      · rw [hP_dist]; norm_num
      · rw [hAlt_dist]; norm_num
  have hd5 : plwDist example31Graph invLengthWeight example31Weight 5 0 =
      ((29 / 4 : ℝ≥0) : ℝ≥0∞) := by
    apply le_antisymm
    · calc
        plwDist example31Graph invLengthWeight example31Weight 5 0
          ≤ (example31PathQ'.totalDist invLengthWeight example31Weight : ℝ≥0∞) :=
            plwDist_le_totalDist example31PathQ'
        _ = ((29 / 4 : ℝ≥0) : ℝ≥0∞) := by rw [hQ'_dist]
    · rw [le_plwDist_iff]
      intro p
      rcases example31_walks_from_5 p with rfl | rfl
      · rw [hQ_dist]
        exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
      · rw [hQ'_dist]
  have hbox : boxplusPaper invLengthWeight (example31Weight 5 4, 1)
      (example31PathP.totalDist invLengthWeight example31Weight, example31PathP.length) =
      (8, 3) := by
    rw [hP_dist, hP_len, boxplusPaper_eq]
    simp only [invLengthWeight_eq, example31Weight, Prod.mk.injEq]
    refine ⟨?_, by norm_num⟩
    apply NNReal.coe_injective
    push_cast
    norm_num
  refine ⟨hP_len, hP_dist, hd4, hQ_len, hQ_dist, hbox, hQ'_len, hQ'_dist, ?_, hd5⟩
  rw [hQ'_dist, hQ_dist, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

/-- `bellmanFordPLW` computes the exact optimal distance `29 / 4` on Example 3.1 (jointly
inhabiting `bellmanFordPLW_eq_plwDist` and `isExtendedQuasiMetric_plwDist`). -/
theorem example31_bellmanFordPLW_eq :
    bellmanFordPLW example31Graph invLengthWeight example31Weight 0 5 =
      ((29 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [bellmanFordPLW_eq_plwDist example31Graph_acyclic invLengthWeight_antitoneOn 0 5]
  exact example31_bellman_principle_fails.2.2.2.2.2.2.2.2.2

end Example31

section QualitativeSection4Properties

/-- **Tree phenomenon (Section 4 Item (1), `main.tex:482-485`)**: in an acyclic directed tree
`3 → 2 → 1 → 0`, a vertex farther from the root `0` in hop count (`3`, passing through `2` and `1`)
can have strictly smaller path-length-weighted distance to `0` than its intermediate ancestors
`2` and `1`. -/
theorem tree_longer_path_closer :
    ∃ (G : Digraph (Fin 4)) (φ : Fin 4 → Fin 4 → ℝ≥0),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      plwDist G invLengthWeight φ 3 0 < plwDist G invLengthWeight φ 2 0 ∧
      plwDist G invLengthWeight φ 2 0 < plwDist G invLengthWeight φ 1 0 := by
  let G : Digraph (Fin 4) := Digraph.mk' fun u v ↦
    (u == 3 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 0)
  let φ : Fin 4 → Fin 4 → ℝ≥0 := fun u v ↦ if u = 1 ∧ v = 0 then 10 else 1
  have h32 : G.Adj 3 2 := by decide
  have h21 : G.Adj 2 1 := by decide
  have h10 : G.Adj 1 0 := by decide
  have hacyc : Relation.Acyclic G.Adj := by
    refine ⟨fun x hx ↦ ?_⟩
    have hstep : ∀ u v : Fin 4, G.Adj u v → v.val < u.val := by decide
    have hlt : ∀ a b : Fin 4, Relation.TransGen G.Adj a b → b.val < a.val := by
      intro a b hab
      induction hab with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact lt_trans (hstep _ _ h) ih
    exact Nat.lt_irrefl x.val (hlt x x hx)
  have h1 : plwDist G invLengthWeight φ 1 0 = 10 := by
    apply le_antisymm
    · calc
        plwDist G invLengthWeight φ 1 0
          ≤ ((Walk.single h10).totalDist invLengthWeight φ : ℝ≥0∞) := plwDist_le_totalDist _
        _ = 10 := by
          rw [Walk.totalDist_single, invLengthWeight_eq]
          simp [φ]
    · rw [le_plwDist_iff]
      intro p
      cases p with
      | cons h p1 =>
        rename_i v
        fin_cases v
        · cases p1 with
          | nil =>
            rw [Walk.totalDist_eq, invLengthWeight_eq]; simp [φ]
          | cons h' p2 =>
            exact absurd (Walk.eq_nil_of_acyclic hacyc (.cons h' p2)) (by simp)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
  have h2 : plwDist G invLengthWeight φ 2 0 = ((11 / 2 : ℝ≥0) : ℝ≥0∞) := by
    let p2 : Walk G 2 0 := .cons h21 (.single h10)
    have hp2_dist : p2.totalDist invLengthWeight φ = 11 / 2 := by
      apply NNReal.coe_injective
      rw [Walk.totalDist_eq, invLengthWeight_eq]
      simp only [p2, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
        Walk.weightSum_single, φ]
      push_cast; norm_num
    apply le_antisymm
    · calc
        plwDist G invLengthWeight φ 2 0
          ≤ (p2.totalDist invLengthWeight φ : ℝ≥0∞) := plwDist_le_totalDist p2
        _ = ((11 / 2 : ℝ≥0) : ℝ≥0∞) := by rw [hp2_dist]
    · rw [le_plwDist_iff]
      intro p
      cases p with
      | cons h p1 =>
        rename_i v
        fin_cases v
        · exact absurd h (by decide)
        · cases p1 with
          | cons h' p2' =>
            rename_i w
            fin_cases w
            · cases p2' with
              | nil =>
                have heq : (Walk.cons h (Walk.cons h' Walk.nil)) = p2 := by
                  apply Walk.support_injective; simp [p2]
                rw [heq, hp2_dist]
              | cons h'' p3' =>
                exact absurd (Walk.eq_nil_of_acyclic hacyc (.cons h'' p3')) (by simp)
            · exact absurd h' (by decide)
            · exact absurd h' (by decide)
            · exact absurd h' (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
  have h3 : plwDist G invLengthWeight φ 3 0 ≤ 4 := by
    let p3 : Walk G 3 0 := .cons h32 (.cons h21 (.single h10))
    have hp3_dist : p3.totalDist invLengthWeight φ = 4 := by
      apply NNReal.coe_injective
      rw [Walk.totalDist_eq, invLengthWeight_eq]
      simp only [p3, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
        Walk.weightSum_single, φ]
      push_cast; norm_num
    calc
      plwDist G invLengthWeight φ 3 0
        ≤ (p3.totalDist invLengthWeight φ : ℝ≥0∞) := plwDist_le_totalDist p3
      _ = 4 := by rw [hp3_dist]; norm_num
  refine ⟨G, φ, hacyc, fun u v _ ↦ by dsimp only [φ]; split_ifs <;> norm_num, ?_, ?_⟩
  · calc
      plwDist G invLengthWeight φ 3 0 ≤ ((4 : ℝ≥0) : ℝ≥0∞) := by simpa using h3
      _ < ((11 / 2 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
      _ = plwDist G invLengthWeight φ 2 0 := h2.symm
  · rw [h2, h1]
    exact ENNReal.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)

/-- **Inverse-square shrinking (Section 4 Item (2), `main.tex:518-524`)**: for any positive-weight
walk of length at least `2`, using `W_t = 1 / t²` yields a strictly smaller total distance than
using `W_t = 1 / t`. -/
theorem totalDist_invSquare_lt_invLength {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0}
    {a b : V} (p : Walk G a b) (hlen : 2 ≤ p.length) (hsum : 0 < p.weightSum φ) :
    p.totalDist (invPowWeight 2) φ < p.totalDist invLengthWeight φ := by
  rw [← NNReal.coe_lt_coe, totalDist_invPowWeight, totalDist_invLengthWeight,
    Walk.meanEdgeWeight_eq]
  push_cast
  have hn : (2 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hlen
  have hnpos : (0 : ℝ) < (p.length : ℝ) := by linarith
  have hpow : (p.length : ℝ) < (p.length : ℝ) ^ (2 : ℝ) := by
    have : (p.length : ℝ) ^ (2 : ℝ) = (p.length : ℝ) * (p.length : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
    rw [this]
    nlinarith
  exact div_lt_div_of_pos_left (by exact_mod_cast hsum) hnpos hpow

end QualitativeSection4Properties

section Example5SpecialCase

/-- The 7-vertex acyclic digraph from Section 5 (`fig_graph_special_case`, `main.tex:654-683`)
realizing the five paths `P₁, ..., P₅` from `v₀` to `v₅` and the final edge `(v₅, v₆)`. -/
def example5Graph : Digraph (Fin 7) :=
  Digraph.mk' fun u v ↦
    (u == 0 && v == 1) || (u == 1 && v == 3) || (u == 3 && v == 5) ||
    (u == 0 && v == 2) || (u == 2 && v == 3) || (u == 2 && v == 4) ||
    (u == 4 && v == 5) || (u == 0 && v == 3) || (u == 0 && v == 5) ||
    (u == 5 && v == 6)

private local instance instDecidableAdjExample5 : DecidableRel example5Graph.Adj := by
  unfold example5Graph
  infer_instance

/-- Monotone edge proximity weights for `example5Graph` satisfying Eq. (5.3) (`Condition2Edge`)
and reproducing all five path lengths, sums, and distances of `main.tex:666-670`. -/
def example5Weight (u v : Fin 7) : ℝ≥0 :=
  if u = 0 ∧ v = 1 then 4
  else if u = 1 ∧ v = 3 then 4
  else if u = 3 ∧ v = 5 then 7
  else if u = 0 ∧ v = 2 then 5
  else if u = 2 ∧ v = 3 then 6
  else if u = 2 ∧ v = 4 then 7
  else if u = 4 ∧ v = 5 then 9
  else if u = 0 ∧ v = 3 then 6
  else if u = 0 ∧ v = 5 then 5
  else if u = 5 ∧ v = 6 then 9
  else 0

/-- `example5Graph` is acyclic. -/
theorem example5Graph_acyclic : Relation.Acyclic example5Graph.Adj := by
  refine ⟨fun x hx ↦ ?_⟩
  have hstep : ∀ u v : Fin 7, example5Graph.Adj u v → u.val < v.val := by decide
  have hlt : ∀ a b : Fin 7, Relation.TransGen example5Graph.Adj a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact lt_trans ih (hstep _ _ h)
  exact Nat.lt_irrefl x.val (hlt x x hx)

/-- `example5Graph` with `example5Weight` satisfies Eq. (5.3) (`Condition2Edge`). -/
theorem example5Graph_condition2Edge : Condition2Edge example5Graph example5Weight := by
  rw [condition2Edge_iff]
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd hab (by decide)
    | exact absurd hbc (by decide)
    | simp [example5Weight]
  all_goals norm_num

/-- Path `P₁ = (v₀, v₁, v₃, v₅)` (`l = 3, s = 15, d = 5`, `main.tex:666`). -/
def example5P1 : Walk example5Graph 0 5 :=
  .cons (by decide : example5Graph.Adj 0 1)
    (.cons (by decide : example5Graph.Adj 1 3) (.single (by decide : example5Graph.Adj 3 5)))

/-- Path `P₂ = (v₀, v₂, v₃, v₅)` (`l = 3, s = 18, d = 6`, `main.tex:667`). -/
def example5P2 : Walk example5Graph 0 5 :=
  .cons (by decide : example5Graph.Adj 0 2)
    (.cons (by decide : example5Graph.Adj 2 3) (.single (by decide : example5Graph.Adj 3 5)))

/-- Path `P₃ = (v₀, v₂, v₄, v₅)` (`l = 3, s = 21, d = 7`, `main.tex:668`). -/
def example5P3 : Walk example5Graph 0 5 :=
  .cons (by decide : example5Graph.Adj 0 2)
    (.cons (by decide : example5Graph.Adj 2 4) (.single (by decide : example5Graph.Adj 4 5)))

/-- Path `P₄ = (v₀, v₃, v₅)` (`l = 2, s = 13, d = 13/2`, `main.tex:669`). -/
def example5P4 : Walk example5Graph 0 5 :=
  .cons (by decide : example5Graph.Adj 0 3) (.single (by decide : example5Graph.Adj 3 5))

/-- Path `P₅ = (v₀, v₅)` (`l = 1, s = 5, d = 5`, `main.tex:670`). -/
def example5P5 : Walk example5Graph 0 5 :=
  .single (by decide : example5Graph.Adj 0 5)

/-- Verification of lengths, weight sums, and distances of `P₁, ..., P₅` (`main.tex:666-670`). -/
theorem example5_paths_metrics :
    (example5P1.length = 3 ∧ example5P1.weightSum example5Weight = 15 ∧
      example5P1.totalDist invLengthWeight example5Weight = 5) ∧
    (example5P2.length = 3 ∧ example5P2.weightSum example5Weight = 18 ∧
      example5P2.totalDist invLengthWeight example5Weight = 6) ∧
    (example5P3.length = 3 ∧ example5P3.weightSum example5Weight = 21 ∧
      example5P3.totalDist invLengthWeight example5Weight = 7) ∧
    (example5P4.length = 2 ∧ example5P4.weightSum example5Weight = 13 ∧
      example5P4.totalDist invLengthWeight example5Weight = 13 / 2) ∧
    (example5P5.length = 1 ∧ example5P5.weightSum example5Weight = 5 ∧
      example5P5.totalDist invLengthWeight example5Weight = 5) := by
  refine ⟨⟨by simp [example5P1], by simp [example5P1, example5Weight]; norm_num, ?_⟩,
    ⟨by simp [example5P2], by simp [example5P2, example5Weight]; norm_num, ?_⟩,
    ⟨by simp [example5P3], by simp [example5P3, example5Weight]; norm_num, ?_⟩,
    ⟨by simp [example5P4], by simp [example5P4, example5Weight]; norm_num, ?_⟩,
    ⟨by simp [example5P5], by simp [example5P5, example5Weight], ?_⟩⟩
  · apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq]
    simp only [example5P1, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
      Walk.weightSum_single, example5Weight]
    push_cast; norm_num
  · apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq]
    simp only [example5P2, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
      Walk.weightSum_single, example5Weight]
    push_cast; norm_num
  · apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq]
    simp only [example5P3, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
      Walk.weightSum_single, example5Weight]
    push_cast; norm_num
  · apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq]
    simp only [example5P4, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
      Walk.weightSum_single, example5Weight]
    push_cast; norm_num
  · apply NNReal.coe_injective
    rw [Walk.totalDist_eq, invLengthWeight_eq]
    simp only [example5P5, Walk.length_single, Walk.weightSum_single, example5Weight]
    push_cast; norm_num

private theorem example5_walk_3_5 (p : Walk example5Graph 3 5) :
    p = Walk.single (by decide : example5Graph.Adj 3 5) := by
  cases p with
  | cons h p1 =>
    rename_i v
    fin_cases v
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · cases p1 with
      | nil => apply Walk.support_injective; simp
      | cons h' p2 =>
        exact absurd (Walk.eq_nil_of_acyclic example5Graph_acyclic (.cons h' p2)) (by simp)
    · exact absurd h (by decide)

private theorem example5_walk_4_5 (p : Walk example5Graph 4 5) :
    p = Walk.single (by decide : example5Graph.Adj 4 5) := by
  cases p with
  | cons h p1 =>
    rename_i v
    fin_cases v
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · cases p1 with
      | nil => apply Walk.support_injective; simp
      | cons h' p2 =>
        exact absurd (Walk.eq_nil_of_acyclic example5Graph_acyclic (.cons h' p2)) (by simp)
    · exact absurd h (by decide)

/-- Every walk from `v₀` to `v₅` in `example5Graph` is one of `P₁, P₂, P₃, P₄, P₅`. -/
theorem example5_all_walks_0_5 (p : Walk example5Graph 0 5) :
    p = example5P1 ∨ p = example5P2 ∨ p = example5P3 ∨ p = example5P4 ∨ p = example5P5 := by
  cases p with
  | cons h1 p1 =>
    rename_i v
    fin_cases v
    · exact absurd h1 (by decide)
    · cases p1 with
      | cons h2 p2 =>
        rename_i w
        fin_cases w
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · rw [example5_walk_3_5 p2]
          left; apply Walk.support_injective; simp [example5P1]
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
    · cases p1 with
      | cons h2 p2 =>
        rename_i w
        fin_cases w
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · rw [example5_walk_3_5 p2]
          right; left; apply Walk.support_injective; simp [example5P2]
        · rw [example5_walk_4_5 p2]
          right; right; left; apply Walk.support_injective; simp [example5P3]
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
    · rw [example5_walk_3_5 p1]
      right; right; right; left; apply Walk.support_injective; simp [example5P4]
    · exact absurd h1 (by decide)
    · cases p1 with
      | nil =>
        right; right; right; right; apply Walk.support_injective; simp [example5P5]
      | cons h2 p2 =>
        exact absurd (Walk.eq_nil_of_acyclic example5Graph_acyclic (.cons h2 p2)) (by simp)
    · exact absurd h1 (by decide)

/-- **General Pareto front in Section 5 example (`main.tex:674`)**:
`𝒫*(v₀, v₅) = {P₁, P₄, P₅}`. -/
theorem example5_pathPareto_eq :
    pathPareto example5Graph example5Weight 0 5 = {example5P1, example5P4, example5P5} := by
  have ⟨⟨hl1, hs1, _⟩, ⟨hl2, hs2, _⟩, ⟨hl3, hs3, _⟩, ⟨hl4, hs4, _⟩, ⟨hl5, hs5, _⟩⟩ :=
    example5_paths_metrics
  ext p
  simp only [mem_pathPareto_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hp
    rcases example5_all_walks_0_5 p with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      refine hp example5P1 ?_
      rw [pathLt_iff_ne_pair, pathLe_iff]
      refine ⟨⟨by omega, by rw [hs1, hs2]; norm_num⟩, fun h ↦ ?_⟩
      have h' : (15 : ℝ≥0) = 18 := by simpa [hs1, hs2] using congrArg Prod.fst h
      norm_num at h'
    · exfalso
      refine hp example5P1 ?_
      rw [pathLt_iff_ne_pair, pathLe_iff]
      refine ⟨⟨by omega, by rw [hs1, hs3]; norm_num⟩, fun h ↦ ?_⟩
      have h' : (15 : ℝ≥0) = 21 := by simpa [hs1, hs3] using congrArg Prod.fst h
      norm_num at h'
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) q hlt
    · rw [pathLt_iff_ne_pair, pathLe_iff] at hlt
      rcases example5_all_walks_0_5 q with rfl | rfl | rfl | rfl | rfl
      · exact hlt.2 rfl
      · have : (18 : ℝ≥0) ≤ 15 := by simpa [hs1, hs2] using hlt.1.2
        norm_num at this
      · have : (21 : ℝ≥0) ≤ 15 := by simpa [hs1, hs3] using hlt.1.2
        norm_num at this
      · have := hlt.1.1; omega
      · have := hlt.1.1; omega
    · rw [pathLt_iff_ne_pair, pathLe_iff] at hlt
      rcases example5_all_walks_0_5 q with rfl | rfl | rfl | rfl | rfl
      · have : (15 : ℝ≥0) ≤ 13 := by simpa [hs1, hs4] using hlt.1.2
        norm_num at this
      · have : (18 : ℝ≥0) ≤ 13 := by simpa [hs2, hs4] using hlt.1.2
        norm_num at this
      · have : (21 : ℝ≥0) ≤ 13 := by simpa [hs3, hs4] using hlt.1.2
        norm_num at this
      · exact hlt.2 rfl
      · have := hlt.1.1; omega
    · rw [pathLt_iff_ne_pair, pathLe_iff] at hlt
      rcases example5_all_walks_0_5 q with rfl | rfl | rfl | rfl | rfl
      · have : (15 : ℝ≥0) ≤ 5 := by simpa [hs1, hs5] using hlt.1.2
        norm_num at this
      · have : (18 : ℝ≥0) ≤ 5 := by simpa [hs2, hs5] using hlt.1.2
        norm_num at this
      · have : (21 : ℝ≥0) ≤ 5 := by simpa [hs3, hs5] using hlt.1.2
        norm_num at this
      · have : (13 : ℝ≥0) ≤ 5 := by simpa [hs4, hs5] using hlt.1.2
        norm_num at this
      · exact hlt.2 rfl

/-- **Sharpened Pareto front in Section 5 example (`main.tex:679`)**:
`𝒫_1*(v₀, v₅) = {P₁}` (strictly smaller than `𝒫*(v₀, v₅) = {P₁, P₄, P₅}`). -/
theorem example5_pathPareto1_eq :
    pathPareto1 example5Graph invLengthWeight example5Weight 0 5 = {example5P1} := by
  have ⟨⟨hl1, _, hd1⟩, ⟨hl2, _, hd2⟩, ⟨hl3, _, hd3⟩, ⟨hl4, _, hd4⟩, ⟨hl5, _, hd5⟩⟩ :=
    example5_paths_metrics
  ext p
  simp only [mem_pathPareto1_iff, Set.mem_singleton_iff]
  constructor
  · intro hp
    rcases example5_all_walks_0_5 p with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso
      refine hp example5P1 ?_
      rw [pathLt1_iff, pathLe1_iff, pathLe1_iff]
      refine ⟨⟨by omega, by rw [hd1, hd2]; norm_num⟩, fun h ↦ ?_⟩
      have h' : (6 : ℝ≥0) ≤ 5 := by simpa [hd1, hd2] using h.2
      norm_num at h'
    · exfalso
      refine hp example5P1 ?_
      rw [pathLt1_iff, pathLe1_iff, pathLe1_iff]
      refine ⟨⟨by omega, by rw [hd1, hd3]; norm_num⟩, fun h ↦ ?_⟩
      have h' : (7 : ℝ≥0) ≤ 5 := by simpa [hd1, hd3] using h.2
      norm_num at h'
    · exfalso
      refine hp example5P1 ?_
      rw [pathLt1_iff, pathLe1_iff, pathLe1_iff]
      refine ⟨⟨by omega, ?_⟩, fun h ↦ by have := h.1; omega⟩
      rw [hd1, hd4, ← NNReal.coe_le_coe]; push_cast; norm_num
    · exfalso
      refine hp example5P1 ?_
      rw [pathLt1_iff, pathLe1_iff, pathLe1_iff]
      exact ⟨⟨by omega, by rw [hd1, hd5]⟩, fun h ↦ by have := h.1; omega⟩
  · rintro rfl q hlt
    rw [pathLt1_iff, pathLe1_iff, pathLe1_iff] at hlt
    rcases example5_all_walks_0_5 q with rfl | rfl | rfl | rfl | rfl
    · exact hlt.2 hlt.1
    · have : (6 : ℝ≥0) ≤ 5 := by simpa [hd1, hd2] using hlt.1.2
      norm_num at this
    · have : (7 : ℝ≥0) ≤ 5 := by simpa [hd1, hd3] using hlt.1.2
      norm_num at this
    · have := hlt.1.1; omega
    · have := hlt.1.1; omega

/-- **Final distance in Section 5 example (`main.tex:682`)**:
`d_φ(v₀, v₆) = d(P₁ ⊔ (v₅, v₆)) = 6`. -/
theorem example5_plwDist_0_6 :
    plwDist example5Graph invLengthWeight example5Weight 0 6 =
      ((example5P1.append (Walk.single (by decide : example5Graph.Adj 5 6))).totalDist
        invLengthWeight example5Weight : ℝ≥0∞) ∧
    plwDist example5Graph invLengthWeight example5Weight 0 6 = 6 := by
  have h56 : example5Graph.Adj 5 6 := by decide
  have hval : (example5P1.append (Walk.single h56)).totalDist invLengthWeight example5Weight = 6 :=
    by
      apply NNReal.coe_injective
      rw [Walk.totalDist_eq, invLengthWeight_eq]
      simp only [example5P1, Walk.length_append, Walk.length_cons, Walk.length_single,
        Walk.weightSum_append, Walk.weightSum_cons, Walk.weightSum_single, example5Weight]
      push_cast; norm_num
  have hdecomp : ∀ q : Walk example5Graph 0 6,
      ∃ p : Walk example5Graph 0 5, q = p.append (Walk.single h56) := by
    intro q
    have haux : ∀ {u v : Fin 7} (w : Walk example5Graph u v), u ≠ 6 →
        ∀ (hv : v = 6), ∃ p : Walk example5Graph u 5,
          (hv ▸ w : Walk example5Graph u 6) = p.append (Walk.single h56) := by
      intro u v w
      induction w with
      | nil => intro hu hv; exact absurd hv hu
      | cons hab w' ih =>
        rename_i a b c
        intro _ hc
        subst hc
        by_cases hb : b = 6
        · subst hb
          have ha5 : a = 5 := by
            fin_cases a <;> first | rfl | exact absurd hab (by decide)
          subst ha5
          rw [Walk.eq_nil_of_acyclic example5Graph_acyclic w']
          exact ⟨Walk.nil, by rw [Walk.nil_append, Walk.single_eq_cons]⟩
        · obtain ⟨p', hp'⟩ := ih hb rfl
          exact ⟨.cons hab p', by simp [hp']⟩
    exact haux q (by decide) rfl
  have heq : plwDist example5Graph invLengthWeight example5Weight 0 6 =
      ((example5P1.append (Walk.single h56)).totalDist invLengthWeight example5Weight : ℝ≥0∞) := by
    apply le_antisymm
    · exact plwDist_le_totalDist _
    · rw [le_plwDist_iff]
      intro q
      obtain ⟨p, rfl⟩ := hdecomp q
      have hpareto := iInf_append_eq_iInf_pathPareto1_of_condition2Edge example5Graph_acyclic
        le_rfl example5Graph_condition2Edge (a := 0) (Walk.single h56)
      have h1 : (⨅ r : Walk example5Graph 0 5,
            ((r.append (Walk.single h56)).totalDist invLengthWeight example5Weight : ℝ≥0∞)) ≤
          ((p.append (Walk.single h56)).totalDist invLengthWeight example5Weight : ℝ≥0∞) :=
        iInf_le _ p
      rw [invLengthWeight_eq_invPowWeight] at h1 ⊢
      rw [hpareto] at h1
      have h2 : (⨅ r ∈ pathPareto1 example5Graph (invPowWeight 1) example5Weight 0 5,
            ((r.append (Walk.single h56)).totalDist (invPowWeight 1) example5Weight : ℝ≥0∞)) =
          ((example5P1.append (Walk.single h56)).totalDist (invPowWeight 1)
            example5Weight : ℝ≥0∞) := by
        rw [← invLengthWeight_eq_invPowWeight, example5_pathPareto1_eq, iInf_singleton]
      exact h2 ▸ h1
  refine ⟨heq, ?_⟩
  rw [heq, hval]
  norm_num

end Example5SpecialCase

section Condition3Witness

/-- **Joint non-vacuity witness for Section 5 Item 2 (`Condition3Edge`, `Condition3`,
`pareto2_append_mono_of_condition3`, and `iInf_append_eq_iInf_pathPareto2_of_condition3`)**:
a concrete 4-vertex acyclic digraph with strictly positive decreasing edge weights satisfying
`Condition3Edge`, `Condition3` for `k = 1` and `k = 2`, and nontrivial paths `P ≼^2 P'`. -/
theorem condition3_nonvacuity_witness :
    ∃ (G : Digraph (Fin 4)) (φ : Fin 4 → Fin 4 → ℝ≥0)
      (p p' : Walk G 0 2) (r : Walk G 2 3),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      Condition3Edge G φ ∧
      Condition3 G invLengthWeight φ ∧
      Condition3 G (invPowWeight 2) φ ∧
      1 ≤ p.length ∧ p.length < p'.length ∧ 1 ≤ r.length ∧
      pathLe2 invLengthWeight φ p p' ∧
      pathLe2 (invPowWeight 2) φ p p' ∧
      (p.append r).totalDist invLengthWeight φ ≤ (p'.append r).totalDist invLengthWeight φ ∧
      (p.append r).totalDist (invPowWeight 2) φ ≤
        (p'.append r).totalDist (invPowWeight 2) φ := by
  let G : Digraph (Fin 4) := Digraph.mk' fun u v ↦
    (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 0 && v == 2) || (u == 2 && v == 3)
  let φ : Fin 4 → Fin 4 → ℝ≥0 := fun u v ↦
    if u = 0 ∧ v = 1 then 16
    else if u = 1 ∧ v = 2 then 8
    else if u = 0 ∧ v = 2 then 5
    else if u = 2 ∧ v = 3 then 1
    else 0
  have hstep : ∀ u v : Fin 4, G.Adj u v → u.val < v.val := by decide
  have hacyc : Relation.Acyclic G.Adj := by
    refine ⟨fun x hx ↦ ?_⟩
    have hlt : ∀ a b : Fin 4, Relation.TransGen G.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact lt_trans ih (hstep _ _ h)
    exact Nat.lt_irrefl x.val (hlt x x hx)
  have hlen_le : ∀ {u v : Fin 4} (w : Walk G u v), u.val + w.length ≤ v.val := by
    intro u v w
    induction w with
    | nil => simp
    | cons h _ ih =>
      have := hstep _ _ h
      simp only [Walk.length_cons]
      omega
  have hpos : ∀ u v : Fin 4, G.Adj u v → 0 < φ u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | simp [φ]
  have hc3e : Condition3Edge G φ := by
    rw [condition3Edge_iff]
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd hab (by decide) | exact absurd hbc (by decide) | simp [φ]
    norm_num
  have hc3_1 : Condition3 G invLengthWeight φ := condition3_of_condition3Edge_k_eq_one hc3e
  have hphi5 : ∀ u v : Fin 4, G.Adj u v → v.val ≤ 2 → (5 : ℝ≥0) ≤ φ u v := by
    intro u v huv hv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | (dsimp at hv; omega) | simp [φ]
    all_goals norm_num
  have hc3_2 : Condition3 G (invPowWeight 2) φ := by
    rw [condition3_iff]
    intro a b c q hq hbc
    have hbound := hlen_le q
    have hbc_lt := hstep b c hbc
    cases q with
    | nil => simp at hq
    | cons h1 q1 =>
      rename_i v
      have h1_lt := hstep a v h1
      have hq1_bound := hlen_le q1
      have hb_cases : b = 1 ∨ b = 2 := by
        fin_cases b <;> fin_cases c <;>
          first | exact absurd hbc (by decide) | omega
      rcases hb_cases with rfl | rfl
      · have hc2 : c = 2 := by
          fin_cases c <;> first | rfl | exact absurd hbc (by decide)
        subst hc2
        have ha0 : a = 0 := Fin.ext (by simp only [Walk.length_cons] at hbound; omega)
        have hv1 : v = 1 := Fin.ext (by omega)
        subst ha0; subst hv1
        rw [Walk.eq_nil_of_acyclic hacyc q1, totalDist_invPowWeight, ← NNReal.coe_le_coe]
        simp only [Walk.weightSum_cons, Walk.weightSum_nil, add_zero, Walk.length_cons,
          Walk.length_nil, zero_add, φ]
        push_cast; norm_num
      · have hc3 : c = 3 := by
          fin_cases c <;> first | rfl | exact absurd hbc (by decide)
        subst hc3
        have hv2 : v.val ≤ 2 := by omega
        have hw5 : (5 : ℝ≥0) ≤ (Walk.cons h1 q1).weightSum φ := by
          rw [Walk.weightSum_cons]
          exact le_trans (hphi5 a v h1 hv2) le_self_add
        have hlen2 : (Walk.cons h1 q1).length ≤ 2 := by
          simp only [Walk.length_cons] at hbound ⊢; omega
        have hlen1 : 1 ≤ (Walk.cons h1 q1).length := by simp
        rw [totalDist_invPowWeight, ← NNReal.coe_le_coe]
        have hφ23 : ((φ 2 3 : ℝ≥0) : ℝ) = 1 := by simp [φ]
        rw [hφ23]
        push_cast
        have hw5' : (5 : ℝ) ≤ ((Walk.cons h1 q1).weightSum φ : ℝ) := by exact_mod_cast hw5
        have hlen2' : ((Walk.cons h1 q1).length : ℝ) ≤ 2 := by exact_mod_cast hlen2
        have hlen1' : (1 : ℝ) ≤ ((Walk.cons h1 q1).length : ℝ) := by exact_mod_cast hlen1
        have hpow_pos : (0 : ℝ) < ((Walk.cons h1 q1).length : ℝ) ^ (2 : ℝ) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hpow_le : ((Walk.cons h1 q1).length : ℝ) ^ (2 : ℝ) ≤ 4 := by
          have : ((Walk.cons h1 q1).length : ℝ) ^ (2 : ℝ) =
              ((Walk.cons h1 q1).length : ℝ) ^ (2 : ℕ) := by norm_cast
          rw [this]
          nlinarith
        rw [le_div_iff₀ hpow_pos]
        linarith
  let p : Walk G 0 2 := .single (by decide : G.Adj 0 2)
  let p' : Walk G 0 2 :=
    .cons (by decide : G.Adj 0 1) (.single (by decide : G.Adj 1 2))
  let r : Walk G 2 3 := .single (by decide : G.Adj 2 3)
  have hle1 : pathLe2 invLengthWeight φ p p' := by
    rw [pathLe2_iff]
    refine ⟨by simp [p, p'], ?_⟩
    rw [totalDist_invLengthWeight, totalDist_invLengthWeight, Walk.meanEdgeWeight_eq,
      Walk.meanEdgeWeight_eq, ← NNReal.coe_le_coe]
    simp only [p, p', Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
      Walk.weightSum_single, φ]
    push_cast; norm_num
  have hle2 : pathLe2 (invPowWeight 2) φ p p' := by
    rw [pathLe2_iff]
    refine ⟨by simp [p, p'], ?_⟩
    rw [totalDist_invPowWeight, totalDist_invPowWeight, ← NNReal.coe_le_coe]
    simp only [p, p', Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
      Walk.weightSum_single, φ]
    push_cast; norm_num
  have hmono1 : (p.append r).totalDist invLengthWeight φ ≤
      (p'.append r).totalDist invLengthWeight φ := by
    rw [invLengthWeight_eq_invPowWeight]
    exact pareto2_append_mono_of_condition3 le_rfl (invLengthWeight_eq_invPowWeight ▸ hc3_1)
      (by simp [p]) (invLengthWeight_eq_invPowWeight ▸ hle1) r
  have hmono2 : (p.append r).totalDist (invPowWeight 2) φ ≤
      (p'.append r).totalDist (invPowWeight 2) φ :=
    pareto2_append_mono_of_condition3 (by norm_num) hc3_2 (by simp [p]) hle2 r
  exact ⟨G, φ, p, p', r, hacyc, hpos, hc3e, hc3_1, hc3_2, by simp [p], by simp [p, p'],
    by simp [r], hle1, hle2, hmono1, hmono2⟩

end Condition3Witness

end Papers.arxiv_2411_00819
