module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amr Elmasry, "Breaking the Bellman-Ford
   Shortest-Path Bound", arXiv:2410.23383, https://arxiv.org/abs/2410.23383. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_23383.Procedures

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutations of Lemma 6, Theorem 1, and Theorem 2 (`arXiv:2410.23383`)

Explicit acyclic weighted digraph counterexamples proving under standard Lean axioms that:

1. **Lemma 6 (`\label{j-times}`, `main.tex:483–486`) is false**: on an 8-vertex, 9-arc acyclic
   digraph `lemma6Counterexample`, after `j - 1 = 2` iterations of the Snakes Algorithm, arc
   `(6, 7)` remains negative (`-1 < 0`) and every snake with head `(6, 7)` has length at most
   `2 < 3 = j` (its unique maximal snake is `5 → 6 → 7` of length `2`, shrinking from length `3`
   after iteration `1`).
2. **Theorem 1's `< √(2n)` iteration bound and inductive invariant (`main.tex:497–522`) are
   false**: on the acyclic family `snakesHardGraph k` (`n = 2k` vertices, `m = k(k+1)/2` arcs),
   the Snakes Algorithm executes exact `k = n / 2` iterations (`≥ √(2n)` for every `k ≥ 4`, and
   `Ω(n)` asymptotically, refuting any `O(√n)` bound). On `snakesHardGraph 6`, after `j = 5`
   iterations arc `(10, 11)` remains negative while every walk in the graph has length at most
   `11 < 15 = 5 · 6 / 2`, refuting the inductive distance invariant (`main.tex:504, 519`).
3. **Linear-iteration lower bound on sparse acyclic graphs**: on `snakesSparseHardGraph k`
   (`n = 3k` vertices, `m ≤ 4k` arcs), the Snakes Algorithm still executes exact `k = n / 3`
   iterations (`> √(2n)` for all `k ≥ 7`).
4. **Theorem 2's Improved Snakes iteration bound (`main.tex:539–568`) is false**: for `k ≥ 80`
   on `snakesHardGraph k`, `m ≥ n · log n` so `c = ⌈n log n / m⌉ = 1`, making both the literal
   and weight-adjusting variants of Algorithm 8 identical to Algorithm 7 and requiring `k = n / 2`
   iterations (refuting `c · j'(j'+1)/2 ≤ n`, `j' ≤ √(2n / c)`, and `O(min(√n, √(m / log n)))`).

All counterexamples are strictly acyclic finite directed graphs, satisfying every standing and
local hypothesis of `arXiv:2410.23383`.
-/

public section

namespace Papers.arxiv_2410_23383

private theorem walkWeight_map_cast {V : Type*} (G : WeightedDigraph V) {H : Digraph V}
    {u v₁ v₂ : V} (h : v₁ = v₂) (p : DirectedWalk H u v₁)
    (hH : ∀ {x y : V}, H.Adj x y → G.digraph.Adj x y) :
    G.walkWeight ((h ▸ p).map hH) = G.walkWeight (p.map hH) := by
  subst h
  rfl

private theorem le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private theorem lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

private theorem exists_adm_single {V : Type*} (G : WeightedDigraph V) {u v : V} {c : ℝ}
    (hadj : G.digraph.Adj u v) (hw : G.weight u v ≤ 0) (hc : c = G.weight u v) :
    ∃ (a : V) (p : DirectedWalk G.admissibleDigraph a v),
      c = G.walkWeight (p.map (fun h ↦ h.1)) := by
  let e : G.admissibleDigraph.Adj u v := ⟨hadj, hw⟩
  refine ⟨u, .single e, ?_⟩
  have hm := DirectedWalk.map_single (fun {_ _} (h : G.admissibleDigraph.Adj _ _) ↦ h.1) e
  exact hc.trans <| (G.walkWeight_single hadj).symm.trans (congrArg G.walkWeight hm).symm

private theorem exists_nonneg_single {V : Type*} (G : WeightedDigraph V) {d₀ : V → ℝ}
    {u v : V} {c : ℝ} (hadj : G.digraph.Adj u v) (hw : 0 ≤ G.weight u v)
    (hc : c = d₀ u + G.weight u v) :
    ∃ (a : V) (p : DirectedWalk G.nonnegDigraph a v),
      c = d₀ a + G.walkWeight (p.map (fun h ↦ h.1)) := by
  let e : G.nonnegDigraph.Adj u v := ⟨hadj, hw⟩
  refine ⟨u, .single e, ?_⟩
  have hm := DirectedWalk.map_single (fun {_ _} (h : G.nonnegDigraph.Adj _ _) ↦ h.1) e
  exact hc.trans <| congrArg (d₀ u + ·) <|
    (G.walkWeight_single hadj).symm.trans (congrArg G.walkWeight hm).symm

/-! ### 1. Refutation of Lemma 6 (`\label{j-times}`, `main.tex:483–486`) -/

section RefuteLemma6

/-- Adjacency relation of the 8-vertex, 9-arc acyclic counterexample to Lemma 6:
negative arcs `(0,1), (2,3), (4,5), (6,7)` and positive arcs
`(1,2), (1,4), (3,4), (1,6), (5,6)`. -/
def lemma6Adj (u v : Fin 8) : Prop :=
  (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 4 ∧ v.1 = 5) ∨ (u.1 = 6 ∧ v.1 = 7) ∨
  (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 1 ∧ v.1 = 4) ∨ (u.1 = 3 ∧ v.1 = 4) ∨
  (u.1 = 1 ∧ v.1 = 6) ∨ (u.1 = 5 ∧ v.1 = 6)

/-- Weight function of `lemma6Counterexample`: `-3` on even-source arcs, `1` on arcs out of `1`,
and `2` on arcs out of `3` or `5`. -/
def lemma6Weight (u _ : Fin 8) : ℝ :=
  if u.1 % 2 = 0 then -3 else if u.1 = 1 then 1 else 2

/-- The 8-vertex, 9-arc acyclic weighted digraph refuting Lemma 6 (`\label{j-times}`,
`main.tex:483–486`). -/
@[expose] def lemma6Counterexample : WeightedDigraph (Fin 8) where
  digraph := ⟨lemma6Adj⟩
  weight := lemma6Weight

/-- `lemma6Counterexample` is strictly acyclic (every arc increases vertex index). -/
theorem lemma6Counterexample_isAcyclic : IsAcyclic lemma6Counterexample.digraph := by
  refine isAcyclic_of_order_lt Fin.val fun u v huv ↦ ?_
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- `lemma6Counterexample` satisfies the standing assumption `NoNonposCycle`. -/
theorem lemma6Counterexample_noNonposCycle : lemma6Counterexample.NoNonposCycle :=
  WeightedDigraph.noNonposCycle_of_isAcyclic lemma6Counterexample_isAcyclic

/-- `lemma6Counterexample` has negative arcs (standing non-vacuity witness). -/
theorem lemma6Counterexample_hasNegativeArc : lemma6Counterexample.HasNegativeArc := by
  rw [WeightedDigraph.hasNegativeArc_iff]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
  change lemma6Weight ⟨0, by omega⟩ ⟨1, by omega⟩ < 0
  simp only [lemma6Weight]
  norm_num

private def l6Exp1 (v : Fin 8) : ℝ :=
  if v.1 % 2 = 0 then 0 else -3

private def l6Conn1 (v : Fin 8) : ℝ :=
  if v.1 = 0 then 0 else if v.1 % 2 = 0 then -2 else -3

private def l6Exp2 (v : Fin 8) : ℝ :=
  if v.1 = 3 ∨ v.1 = 5 ∨ v.1 = 7 then -2 else 0

private def l6Conn2 (v : Fin 8) : ℝ :=
  if v.1 = 3 ∨ v.1 = 5 ∨ v.1 = 7 then -2
  else if v.1 = 4 ∨ v.1 = 6 then -1
  else 0

private theorem l6Exp1_eq : expandPotential lemma6Counterexample = l6Exp1 := by
  symm
  refine expandPotential_eq_of_feasible_attained lemma6Counterexample
    lemma6Counterexample_noNonposCycle l6Exp1 ?_ ?_ ?_
  · intro v
    simp only [l6Exp1]
    split_ifs <;> norm_num
  · intro u v ⟨hadj, hw⟩
    change lemma6Adj u v at hadj
    change lemma6Weight u v ≤ 0 at hw
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [l6Exp1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [l6Exp1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [l6Exp1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [l6Exp1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
  · intro v
    rcases v with ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, .nil, by simp [l6Exp1]⟩
    · refine exists_adm_single lemma6Counterexample (u := ⟨0, by omega⟩)
        (Or.inl ⟨rfl, rfl⟩) ?_ ?_ <;>
        simp only [l6Exp1, lemma6Counterexample, lemma6Weight] <;> norm_num
    · exact ⟨⟨2, by omega⟩, .nil, by simp [l6Exp1]⟩
    · refine exists_adm_single lemma6Counterexample (u := ⟨2, by omega⟩)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_ ?_ <;>
        simp only [l6Exp1, lemma6Counterexample, lemma6Weight] <;> norm_num
    · exact ⟨⟨4, by omega⟩, .nil, by simp [l6Exp1]⟩
    · refine exists_adm_single lemma6Counterexample (u := ⟨4, by omega⟩)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_ ?_ <;>
        simp only [l6Exp1, lemma6Counterexample, lemma6Weight] <;> norm_num
    · exact ⟨⟨6, by omega⟩, .nil, by simp [l6Exp1]⟩
    · refine exists_adm_single lemma6Counterexample (u := ⟨6, by omega⟩)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ?_ ?_ <;>
        simp only [l6Exp1, lemma6Counterexample, lemma6Weight] <;> norm_num

private theorem l6Conn1_eq :
    connectDijkstra lemma6Counterexample (expandPotential lemma6Counterexample) = l6Conn1 := by
  rw [l6Exp1_eq]
  symm
  refine connectDijkstra_eq_of_feasible_attained lemma6Counterexample l6Exp1 l6Conn1 ?_ ?_ ?_
  · intro v
    simp only [l6Conn1, l6Exp1]
    split_ifs <;> try omega
    all_goals norm_num
  · intro u v ⟨hadj, hw⟩
    change lemma6Adj u v at hadj
    change 0 ≤ lemma6Weight u v at hw
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [lemma6Weight, h1] at hw; norm_num at hw
    · simp only [l6Conn1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [l6Conn1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [l6Conn1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [l6Conn1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
    · simp only [l6Conn1, lemma6Counterexample, lemma6Weight, h1, h2]; norm_num
  · intro v
    rcases v with ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, .nil, by simp [l6Conn1, l6Exp1]⟩
    · exact ⟨⟨1, by omega⟩, .nil, by simp [l6Conn1, l6Exp1]⟩
    · refine exists_nonneg_single lemma6Counterexample (u := ⟨1, by omega⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) ?_ ?_ <;>
        simp only [l6Conn1, l6Exp1, lemma6Counterexample, lemma6Weight] <;> norm_num
    · exact ⟨⟨3, by omega⟩, .nil, by simp [l6Conn1, l6Exp1]⟩
    · refine exists_nonneg_single lemma6Counterexample (u := ⟨1, by omega⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) ?_ ?_ <;>
        simp only [l6Conn1, l6Exp1, lemma6Counterexample, lemma6Weight] <;> norm_num
    · exact ⟨⟨5, by omega⟩, .nil, by simp [l6Conn1, l6Exp1]⟩
    · refine exists_nonneg_single lemma6Counterexample (u := ⟨1, by omega⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) ?_ ?_ <;>
        simp only [l6Conn1, l6Exp1, lemma6Counterexample, lemma6Weight] <;> norm_num
    · exact ⟨⟨7, by omega⟩, .nil, by simp [l6Conn1, l6Exp1]⟩

private theorem l6Iter1_weight (u v : Fin 8) :
    (snakesIter lemma6Counterexample 1).weight u v =
      lemma6Weight u v + l6Conn1 u - l6Conn1 v := by
  rw [snakesIter_succ_weight lemma6Counterexample 0 u v, snakesIter_zero, l6Conn1_eq]
  rfl

private theorem l6Exp2_eq :
    expandPotential (snakesIter lemma6Counterexample 1) = l6Exp2 := by
  symm
  refine expandPotential_eq_of_feasible_attained (snakesIter lemma6Counterexample 1)
    (snakesIter_noNonposCycle lemma6Counterexample lemma6Counterexample_noNonposCycle 1)
    l6Exp2 ?_ ?_ ?_
  · intro v
    simp only [l6Exp2]
    split_ifs <;> norm_num
  · intro u v ⟨hadj, hw⟩
    change lemma6Adj u v at hadj
    rw [l6Iter1_weight] at hw ⊢
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [l6Exp2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Exp2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Exp2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Exp2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Exp2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Exp2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [lemma6Weight, l6Conn1, h1, h2] at hw; norm_num at hw
    · simp only [l6Exp2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [lemma6Weight, l6Conn1, h1, h2] at hw; norm_num at hw
  · intro v
    rcases v with ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, .nil, by simp [l6Exp2]⟩
    · exact ⟨⟨1, by omega⟩, .nil, by simp [l6Exp2]⟩
    · exact ⟨⟨2, by omega⟩, .nil, by simp [l6Exp2]⟩
    · refine exists_adm_single (snakesIter lemma6Counterexample 1) (u := ⟨2, by omega⟩)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_ ?_ <;>
        simp only [l6Iter1_weight, l6Exp2, lemma6Weight, l6Conn1] <;> norm_num
    · exact ⟨⟨4, by omega⟩, .nil, by simp [l6Exp2]⟩
    · refine exists_adm_single (snakesIter lemma6Counterexample 1) (u := ⟨4, by omega⟩)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_ ?_ <;>
        simp only [l6Iter1_weight, l6Exp2, lemma6Weight, l6Conn1] <;> norm_num
    · exact ⟨⟨6, by omega⟩, .nil, by simp [l6Exp2]⟩
    · refine exists_adm_single (snakesIter lemma6Counterexample 1) (u := ⟨6, by omega⟩)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ?_ ?_ <;>
        simp only [l6Iter1_weight, l6Exp2, lemma6Weight, l6Conn1] <;> norm_num

private theorem l6Conn2_eq :
    connectDijkstra (snakesIter lemma6Counterexample 1)
      (expandPotential (snakesIter lemma6Counterexample 1)) = l6Conn2 := by
  rw [l6Exp2_eq]
  symm
  refine connectDijkstra_eq_of_feasible_attained (snakesIter lemma6Counterexample 1)
    l6Exp2 l6Conn2 ?_ ?_ ?_
  · intro v
    simp only [l6Conn2, l6Exp2]
    split_ifs <;> norm_num
  · intro u v ⟨hadj, hw⟩
    change lemma6Adj u v at hadj
    rw [l6Iter1_weight] at hw ⊢
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [l6Conn2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [lemma6Weight, l6Conn1, h1, h2] at hw; norm_num at hw
    · simp only [lemma6Weight, l6Conn1, h1, h2] at hw; norm_num at hw
    · simp only [lemma6Weight, l6Conn1, h1, h2] at hw; norm_num at hw
    · simp only [l6Conn2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Conn2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Conn2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Conn2, lemma6Weight, l6Conn1, h1, h2]; norm_num
    · simp only [l6Conn2, lemma6Weight, l6Conn1, h1, h2]; norm_num
  · intro v
    rcases v with ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, .nil, by simp [l6Conn2, l6Exp2]⟩
    · exact ⟨⟨1, by omega⟩, .nil, by simp [l6Conn2, l6Exp2]⟩
    · exact ⟨⟨2, by omega⟩, .nil, by simp [l6Conn2, l6Exp2]⟩
    · exact ⟨⟨3, by omega⟩, .nil, by simp [l6Conn2, l6Exp2]⟩
    · refine exists_nonneg_single (snakesIter lemma6Counterexample 1) (u := ⟨3, by omega⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) ?_ ?_ <;>
        simp only [l6Iter1_weight, l6Conn2, l6Exp2, lemma6Weight, l6Conn1] <;> norm_num
    · exact ⟨⟨5, by omega⟩, .nil, by simp [l6Conn2, l6Exp2]⟩
    · refine exists_nonneg_single (snakesIter lemma6Counterexample 1) (u := ⟨5, by omega⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))) ?_ ?_ <;>
        simp only [l6Iter1_weight, l6Conn2, l6Exp2, lemma6Weight, l6Conn1] <;> norm_num
    · exact ⟨⟨7, by omega⟩, .nil, by simp [l6Conn2, l6Exp2]⟩

private theorem l6Iter2_weight (u v : Fin 8) :
    (snakesIter lemma6Counterexample 2).weight u v =
      (lemma6Weight u v + l6Conn1 u - l6Conn1 v) + l6Conn2 u - l6Conn2 v := by
  rw [snakesIter_succ_weight lemma6Counterexample 1 u v, l6Iter1_weight, l6Conn2_eq]

/-- **Refutation of Lemma 6 (`\label{j-times}`, `main.tex:483–486`)**: after `j - 1 = 2`
iterations of the Snakes Algorithm on the strictly acyclic graph `lemma6Counterexample`:
1. Arc `(6, 7)` remains strictly negative (`-1 < 0`) and admits a maximal snake `5 → 6 → 7` of
   length `2 < 3 = j`.
2. Every snake with head `(6, 7)` has length at most `2` (so no snake with head `(6, 7)` has
   length `≥ 3`). -/
theorem refute_lemma6_j_times :
    let G₂ := snakesIter lemma6Counterexample 2
    (∃ s : Snake G₂, s.mid = ⟨6, by omega⟩ ∧ s.stop = ⟨7, by omega⟩ ∧
      s.IsMaximal ∧ s.length = 2) ∧
    (∀ s : Snake G₂, s.mid = ⟨6, by omega⟩ → s.stop = ⟨7, by omega⟩ → s.length ≤ 2) := by
  set G₂ := snakesIter lemma6Counterexample 2
  have h56_adj : G₂.digraph.Adj ⟨5, by omega⟩ ⟨6, by omega⟩ :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
  have h56_w : G₂.weight ⟨5, by omega⟩ ⟨6, by omega⟩ = 0 := by
    rw [l6Iter2_weight]; simp only [lemma6Weight, l6Conn1, l6Conn2]; norm_num
  have h67_adj : G₂.digraph.Adj ⟨6, by omega⟩ ⟨7, by omega⟩ :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h67_neg : G₂.weight ⟨6, by omega⟩ ⟨7, by omega⟩ < 0 := by
    rw [l6Iter2_weight]; simp only [lemma6Weight, l6Conn1, l6Conn2]; norm_num
  have hno_in5 : ∀ x : Fin 8, ¬ G₂.zeroDigraph.Adj x ⟨5, by omega⟩ := by
    intro x ⟨hadj, hw⟩
    change lemma6Adj x ⟨5, by omega⟩ at hadj
    rw [l6Iter2_weight] at hw
    rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ |
      ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · simp only [lemma6Weight, l6Conn1, l6Conn2, h1] at hw; norm_num at hw
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
  have hin6_eq5 : ∀ x : Fin 8, G₂.zeroDigraph.Adj x ⟨6, by omega⟩ → x = ⟨5, by omega⟩ := by
    intro x ⟨hadj, hw⟩
    change lemma6Adj x ⟨6, by omega⟩ at hadj
    rw [l6Iter2_weight] at hw
    rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
      ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · dsimp only at h2; omega
    · simp only [lemma6Weight, l6Conn1, l6Conn2, h1] at hw; norm_num at hw
    · exact Fin.ext h1
  have h56_zero : G₂.zeroDigraph.Adj ⟨5, by omega⟩ ⟨6, by omega⟩ := ⟨h56_adj, h56_w⟩
  let s₅ : Snake G₂ := ⟨⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩,
    .single h56_zero, h67_adj, h67_neg⟩
  refine ⟨⟨s₅, rfl, rfl, (Snake.isMaximal_iff s₅).mpr hno_in5, ?_⟩, ?_⟩
  · exact s₅.length_eq_tail_add_one.trans (congrArg (· + 1) (DirectedWalk.length_single h56_zero))
  intro s hmid _
  have htail_le : s.tail.length ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpos : 0 < s.tail.length := by omega
    obtain ⟨x, p', hlast, hlen, _⟩ := s.tail.exists_snoc_of_pos hpos
    have hx5 : x = ⟨5, by omega⟩ := hin6_eq5 x (hmid ▸ hlast)
    have hp'_pos : 0 < p'.length := by omega
    obtain ⟨y, _, hlast2, _, _⟩ := p'.exists_snoc_of_pos hp'_pos
    exact hno_in5 y (hx5 ▸ hlast2)
  rw [Snake.length_eq_tail_add_one]
  omega

/-- Existential disproof of the universal claim of Lemma 6 (`\label{j-times}`, `main.tex:483–486`):
there exists a finite strictly acyclic weighted digraph satisfying `NoNonposCycle` in which,
after `2` iterations (`j = 3`), there is a maximal snake of length `< 3`. -/
theorem exists_counterexample_lemma6_j_times :
    ∃ (V : Type) (_ : Fintype V) (G : WeightedDigraph V),
      IsAcyclic G.digraph ∧ G.NoNonposCycle ∧
      ∃ s : Snake (snakesIter G 2), s.IsMaximal ∧ s.length < 3 := by
  obtain ⟨⟨s, _, _, hmax, hlen⟩, _⟩ := refute_lemma6_j_times
  exact ⟨Fin 8, inferInstance, lemma6Counterexample, lemma6Counterexample_isAcyclic,
    lemma6Counterexample_noNonposCycle, s, hmax, by omega⟩

end RefuteLemma6

/-! ### 2. Exact `n / 2`-Iteration Family `snakesHardGraph k` and Refutation of Theorem 1 -/

section RefuteTheorem1

/-- Adjacency of the `2k`-vertex acyclic counterexample family `G_k`:
negative arcs `(2i, 2i+1)` for `i < k`, and positive shortcut arcs `(2j+1, 2i)` for `j < i < k`. -/
def snakesHardAdj (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  (u.1 % 2 = 0 ∧ v.1 = u.1 + 1) ∨ (u.1 % 2 = 1 ∧ v.1 % 2 = 0 ∧ u.1 < v.1)

/-- Arc weights of `G_k`: `-k` on `(2i, 2i+1)` and `j + 1` on `(2j+1, 2i)`. -/
def snakesHardWeight (k : ℕ) (u _ : Fin (2 * k)) : ℝ :=
  if u.1 % 2 = 0 then -(k : ℝ) else ((u.1 / 2 + 1 : ℕ) : ℝ)

/-- The `2k`-vertex acyclic weighted digraph `G_k` on which the Snakes Algorithm executes
exact `k = n / 2` iterations. -/
@[expose] def snakesHardGraph (k : ℕ) : WeightedDigraph (Fin (2 * k)) where
  digraph := ⟨snakesHardAdj k⟩
  weight := snakesHardWeight k

/-- `snakesHardGraph k` is strictly acyclic for every `k`. -/
theorem snakesHardGraph_isAcyclic (k : ℕ) : IsAcyclic (snakesHardGraph k).digraph := by
  refine isAcyclic_of_order_lt Fin.val fun u v huv ↦ ?_
  rcases huv with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega

/-- `snakesHardGraph k` has no nonpositive cycles for every `k`. -/
theorem snakesHardGraph_noNonposCycle (k : ℕ) : (snakesHardGraph k).NoNonposCycle :=
  WeightedDigraph.noNonposCycle_of_isAcyclic (snakesHardGraph_isAcyclic k)

private def hardExp (k r : ℕ) (v : Fin (2 * k)) : ℝ :=
  if v.1 % 2 = 0 then 0 else if v.1 / 2 < r then 0 else -((k - r : ℕ) : ℝ)

private def hardConn (k r : ℕ) (v : Fin (2 * k)) : ℝ :=
  if v.1 % 2 = 0 then
    if r < v.1 / 2 then -((k - r - 1 : ℕ) : ℝ) else 0
  else
    if v.1 / 2 < r then 0 else -((k - r : ℕ) : ℝ)

/-- Exact closed-form invariant of the arc weights of `snakesHardGraph k` after `r ≤ k`
iterations of the Snakes Algorithm. -/
theorem snakesHardGraph_iter_inv (k : ℕ) :
    ∀ r : ℕ, r ≤ k →
      (∀ u v : Fin (2 * k), u.1 % 2 = 0 → v.1 = u.1 + 1 →
        (snakesIter (snakesHardGraph k) r).weight u v =
          if u.1 / 2 < r then 0 else -((k - r : ℕ) : ℝ)) ∧
      (∀ u v : Fin (2 * k), u.1 % 2 = 1 → v.1 % 2 = 0 → u.1 < v.1 →
        (r ≤ u.1 / 2 →
          (snakesIter (snakesHardGraph k) r).weight u v = ((u.1 / 2 + 1 - r : ℕ) : ℝ)) ∧
        (u.1 / 2 < r → 0 ≤ (snakesIter (snakesHardGraph k) r).weight u v))
  | 0, _ => by
    refine ⟨fun u _ hu _ ↦ ?_, fun u _ hu _ _ ↦ ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩⟩
    · simp only [snakesIter_zero, snakesHardGraph, snakesHardWeight, hu, ↓reduceIte,
        Nat.not_lt_zero, Nat.sub_zero]
    · have hne : u.1 % 2 ≠ 0 := by omega
      simp only [snakesIter_zero, snakesHardGraph, snakesHardWeight, hne, ↓reduceIte, Nat.sub_zero]
  | r + 1, hr => by
    obtain ⟨hneg, hpos⟩ := snakesHardGraph_iter_inv k r (Nat.le_of_succ_le hr)
    set Gr := snakesIter (snakesHardGraph k) r
    have hGr_no : Gr.NoNonposCycle :=
      snakesIter_noNonposCycle (snakesHardGraph k) (snakesHardGraph_noNonposCycle k) r
    have hexp : expandPotential Gr = hardExp k r := by
      symm
      refine expandPotential_eq_of_feasible_attained Gr hGr_no (hardExp k r) ?_ ?_ ?_
      · intro v
        simp only [hardExp]
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · exact neg_nonpos.mpr (Nat.cast_nonneg _)
      · intro u v ⟨hadj, hw⟩
        change snakesHardAdj k u v at hadj
        rcases hadj with ⟨hu0, hvu⟩ | ⟨hu1, hv0, huv⟩
        · have hdiv : v.1 / 2 = u.1 / 2 := by omega
          have hne : v.1 % 2 ≠ 0 := by omega
          rw [hneg u v hu0 hvu]
          simp only [hardExp, hu0, hne, hdiv, ↓reduceIte, zero_add]
          split_ifs <;> linarith
        · have hne : u.1 % 2 ≠ 0 := by omega
          have hlt : u.1 / 2 < r := by
            by_contra hge
            push Not at hge
            have hwt := (hpos u v hu1 hv0 huv).1 hge
            have h1 : (1 : ℝ) ≤ ((u.1 / 2 + 1 - r : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ u.1 / 2 + 1 - r)
            linarith
          have hnn : 0 ≤ Gr.weight u v := (hpos u v hu1 hv0 huv).2 hlt
          simp only [hardExp, hv0, hne, hlt, ↓reduceIte, zero_add]
          exact hnn
      · intro v
        by_cases hv0 : v.1 % 2 = 0
        · exact ⟨v, .nil, by simp [hardExp, hv0]⟩
        · by_cases hlt : v.1 / 2 < r
          · exact ⟨v, .nil, by simp [hardExp, hv0, hlt]⟩
          · let u : Fin (2 * k) := ⟨v.1 - 1, by omega⟩
            have hu0 : u.1 % 2 = 0 := by simp only [u]; omega
            have hvu : v.1 = u.1 + 1 := by simp only [u]; omega
            have hudiv : u.1 / 2 = v.1 / 2 := by simp only [u]; omega
            have hadj : Gr.digraph.Adj u v := Or.inl ⟨hu0, hvu⟩
            have hw : Gr.weight u v = -((k - r : ℕ) : ℝ) := by
              rw [hneg u v hu0 hvu, hudiv]
              simp only [hlt, ↓reduceIte]
            refine exists_adm_single Gr (u := u) hadj
              (by rw [hw]; exact neg_nonpos.mpr (Nat.cast_nonneg _)) ?_
            simp only [hw, hardExp, hv0, hlt, ↓reduceIte]
    have hconn : connectDijkstra Gr (expandPotential Gr) = hardConn k r := by
      rw [hexp]
      symm
      refine connectDijkstra_eq_of_feasible_attained Gr (hardExp k r) (hardConn k r) ?_ ?_ ?_
      · intro v
        simp only [hardConn, hardExp]
        split_ifs
        · exact neg_nonpos.mpr (Nat.cast_nonneg _)
        · exact le_rfl
        · exact le_rfl
        · exact le_rfl
      · intro u v ⟨hadj, hw⟩
        change snakesHardAdj k u v at hadj
        rcases hadj with ⟨hu0, hvu⟩ | ⟨hu1, hv0, huv⟩
        · have hne : v.1 % 2 ≠ 0 := by omega
          have hdiv : v.1 / 2 = u.1 / 2 := by omega
          have hlt : u.1 / 2 < r := by
            by_contra hge
            have hwt := hneg u v hu0 hvu
            simp only [hge, ↓reduceIte] at hwt
            have hpos_kr : (0 : ℝ) < ((k - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - r)
            linarith
          have hnotgt : ¬ r < u.1 / 2 := by omega
          rw [hneg u v hu0 hvu]
          simp only [hardConn, hu0, hne, hdiv, hlt, hnotgt, ↓reduceIte, add_zero, le_rfl]
        · have hne : u.1 % 2 ≠ 0 := by omega
          by_cases hlt : u.1 / 2 < r
          · have hnn : 0 ≤ Gr.weight u v := (hpos u v hu1 hv0 huv).2 hlt
            simp only [hardConn, hv0, hne, hlt, ↓reduceIte, zero_add]
            split_ifs
            · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans hnn
            · exact hnn
          · push Not at hlt
            have hwt := (hpos u v hu1 hv0 huv).1 hlt
            have hvgt : r < v.1 / 2 := by omega
            have hnotlt : ¬ u.1 / 2 < r := by omega
            simp only [hardConn, hv0, hne, hvgt, hnotlt, ↓reduceIte, hwt]
            have hkr : ((k - r : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : k - r = (k - r - 1) + 1)
            have hj1 : (1 : ℝ) ≤ ((u.1 / 2 + 1 - r : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ u.1 / 2 + 1 - r)
            linarith
      · intro v
        by_cases hv0 : v.1 % 2 = 0
        · by_cases hvgt : r < v.1 / 2
          · let u : Fin (2 * k) := ⟨2 * r + 1, by omega⟩
            have hu1 : u.1 % 2 = 1 := by simp only [u]; omega
            have huv : u.1 < v.1 := by simp only [u]; omega
            have hudiv : u.1 / 2 = r := by simp only [u]; omega
            have hadj : Gr.digraph.Adj u v := Or.inr ⟨hu1, hv0, huv⟩
            have hw : Gr.weight u v = 1 := by
              have h1 := (hpos u v hu1 hv0 huv).1 (by omega)
              rw [h1, hudiv]
              exact_mod_cast (by omega : r + 1 - r = 1)
            refine exists_nonneg_single Gr (u := u) hadj (by rw [hw]; norm_num) ?_
            have hune : u.1 % 2 ≠ 0 := by omega
            have hunlt : ¬ u.1 / 2 < r := by omega
            simp only [hw, hardConn, hardExp, hv0, hvgt, hune, hunlt, ↓reduceIte]
            have hkr : ((k - r : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : k - r = (k - r - 1) + 1)
            linarith
          · exact ⟨v, .nil, by simp [hardConn, hardExp, hv0, hvgt]⟩
        · exact ⟨v, .nil, by simp [hardConn, hardExp, hv0]⟩
    refine ⟨?_, ?_⟩
    · intro u v hu0 hvu
      rw [snakesIter_succ_weight (snakesHardGraph k) r u v, hconn, hneg u v hu0 hvu]
      have hvne : v.1 % 2 ≠ 0 := by omega
      have hdiv : v.1 / 2 = u.1 / 2 := by omega
      simp only [hardConn, hu0, hvne, hdiv, ↓reduceIte]
      by_cases h1 : u.1 / 2 < r
      · have h2 : u.1 / 2 < r + 1 := by omega
        have h3 : ¬ r < u.1 / 2 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; norm_num
      · by_cases h2 : u.1 / 2 = r
        · have hlt : u.1 / 2 < r + 1 := by omega
          have h3 : ¬ r < u.1 / 2 := by omega
          simp only [h1, hlt, h3, ↓reduceIte]; ring
        · have hlt : ¬ u.1 / 2 < r + 1 := by omega
          have h3 : r < u.1 / 2 := by omega
          simp only [h1, hlt, h3, ↓reduceIte]
          have hsub : ((k - (r + 1) : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k - (r + 1) = k - r - 1)
          linarith
    · intro u v hu1 hv0 huv
      refine ⟨fun hge ↦ ?_, fun _ ↦ ?_⟩
      · have hge' : r ≤ u.1 / 2 := by omega
        have hune : u.1 % 2 ≠ 0 := by omega
        have hunlt : ¬ u.1 / 2 < r := by omega
        have hvgt : r < v.1 / 2 := by omega
        rw [snakesIter_succ_weight (snakesHardGraph k) r u v, hconn, (hpos u v hu1 hv0 huv).1 hge']
        simp only [hardConn, hune, hv0, hunlt, hvgt, ↓reduceIte]
        have hkr : ((k - r : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : k - r = (k - r - 1) + 1)
        have hj : ((u.1 / 2 + 1 - r : ℕ) : ℝ) = ((u.1 / 2 + 1 - (r + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : u.1 / 2 + 1 - r = (u.1 / 2 + 1 - (r + 1)) + 1)
        linarith
      · exact snakesIter_nonneg_of_nonneg (snakesHardGraph k) (Or.inr ⟨hu1, hv0, huv⟩)
          (by
            have hune : u.1 % 2 ≠ 0 := by omega
            simp only [snakesHardGraph, snakesHardWeight, hune, ↓reduceIte]
            exact Nat.cast_nonneg _)
          (r + 1)

/-- **Exact iteration count on `snakesHardGraph k`**: on `n = 2k` vertices, the Snakes Algorithm
executes exact `k = n / 2` iterations. -/
theorem snakesHardGraph_iterations_eq (k : ℕ) :
    snakesIterations (snakesHardGraph k) (snakesHardGraph_noNonposCycle k) = k := by
  rw [snakesIterations_eq_iff]
  constructor
  · rw [WeightedDigraph.allNonneg_iff]
    intro u v hadj
    obtain ⟨hneg, hpos⟩ := snakesHardGraph_iter_inv k k le_rfl
    change snakesHardAdj k u v at hadj
    rcases hadj with ⟨hu0, hvu⟩ | ⟨hu1, hv0, huv⟩
    · have hlt : u.1 / 2 < k := by omega
      rw [hneg u v hu0 hvu]
      simp only [hlt, ↓reduceIte, le_rfl]
    · exact (hpos u v hu1 hv0 huv).2 (by omega)
  · intro r hr
    rw [WeightedDigraph.hasNegativeArc_iff]
    obtain ⟨hneg, _⟩ := snakesHardGraph_iter_inv k r (le_of_lt hr)
    let u : Fin (2 * k) := ⟨2 * r, by omega⟩
    let v : Fin (2 * k) := ⟨2 * r + 1, by omega⟩
    have hu0 : u.1 % 2 = 0 := by simp only [u]; omega
    have hvu : v.1 = u.1 + 1 := by simp only [u, v]
    have hnotlt : ¬ u.1 / 2 < r := by simp only [u]; omega
    refine ⟨u, v, Or.inl ⟨hu0, hvu⟩, ?_⟩
    rw [hneg u v hu0 hvu]
    simp only [hnotlt, ↓reduceIte]
    have hpos_kr : (0 : ℝ) < ((k - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - r)
    linarith

/-- **Refutation of Theorem 1's `< √(2n)` bound (`main.tex:497–522`)**: for every `k ≥ 4`,
the strictly acyclic graph `snakesHardGraph k` on `n = 2k` vertices requires `k` iterations with
`2n ≤ k²` (so `s ≤ k` for every real `s` with `s² = 2n`, i.e. `√(2n) ≤ k`, and strictly
`> √(2n)` for `k ≥ 5`) and `n < k(k+1)/2`. -/
theorem refute_theorem1_sqrt_bound (k : ℕ) (hk : 4 ≤ k) :
    let hno := snakesHardGraph_noNonposCycle k
    let iters := snakesIterations (snakesHardGraph k) hno
    let n := Fintype.card (Fin (2 * k))
    2 * n ≤ iters * iters ∧
    (∀ s : ℝ, s ^ 2 = 2 * (n : ℝ) → s ≤ (iters : ℝ)) ∧
    n < iters * (iters + 1) / 2 := by
  dsimp only
  have hit : snakesIterations (snakesHardGraph k) (snakesHardGraph_noNonposCycle k) = k :=
    snakesHardGraph_iterations_eq k
  have hcard : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin (2 * k)
  refine ⟨?_, ?_, ?_⟩
  · rw [hit, hcard]
    nlinarith
  · intro s hs
    rw [hcard] at hs
    rw [hit]
    have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hs
    exact le_of_sq_le_sq_nonneg (Nat.cast_nonneg k) (by nlinarith)
  · rw [hit, hcard]
    have hmul : (2 * k + 1) * 2 ≤ k * (k + 1) := by nlinarith
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr hmul)

/-- **Asymptotic refutation of Theorem 1**: for every constant `C : ℝ`, there exists a strictly
acyclic finite weighted digraph `G_k` on `n = 2k` vertices where `C * √n < iters` (i.e.
`C * s < iters` for every `s ≥ 0` with `s² = n`, establishing an `Ω(n)` worst-case iteration
count). -/
theorem refute_theorem1_bigO_sqrt (C : ℝ) :
    ∃ k : ℕ, ∀ s : ℝ, 0 ≤ s → s ^ 2 = (Fintype.card (Fin (2 * k)) : ℝ) →
      C * s <
        (snakesIterations (snakesHardGraph k) (snakesHardGraph_noNonposCycle k) : ℝ) := by
  let M : ℕ := Nat.ceil (max C 0) + 1
  let k : ℕ := 2 * M * M + 1
  refine ⟨k, fun s hs_nn hs_sq ↦ ?_⟩
  rw [snakesHardGraph_iterations_eq k]
  rw [Fintype.card_fin] at hs_sq
  have hCM : C ≤ (M : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max C 0) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Nat.le_succ (Nat.ceil (max C 0)))
    linarith
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast] at hs_sq
  have h2M2 : 2 * (M : ℝ) ^ 2 < (k : ℝ) := by
    have hnat : 2 * M * M < k := by omega
    have hcast' : ((2 * M * M : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hnat
    push_cast at hcast'
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq_lt : ((M : ℝ) * s) ^ 2 < (k : ℝ) ^ 2 := by
    rw [mul_pow, hs_sq]
    nlinarith
  have hMk : (M : ℝ) * s < (k : ℝ) := lt_of_sq_lt_sq_nonneg hk_pos.le hsq_lt
  have hle : C * s ≤ (M : ℝ) * s := mul_le_mul_of_nonneg_right hCM hs_nn
  linarith

/-- **Refutation of Theorem 1's inductive distance invariant (`main.tex:504, 519`)**:
on `snakesHardGraph 6` (`n = 12`), after `j = 5` iterations arc `(10, 11)` remains strictly
negative (`-1 < 0`), yet every directed walk in the entire graph has length at most `11`,
so even counting an artificial arc from `s'`, the head `(10, 11)` sits at distance at most
`12 < 15 = 5 · (5 + 1) / 2`. -/
theorem refute_theorem1_inductive_invariant :
    let G₅ := snakesIter (snakesHardGraph 6) 5
    G₅.digraph.Adj ⟨10, by omega⟩ ⟨11, by omega⟩ ∧
    G₅.weight ⟨10, by omega⟩ ⟨11, by omega⟩ < 0 ∧
    (∀ (u v : Fin 12) (p : DirectedWalk G₅.digraph u v), p.length + 1 < 5 * (5 + 1) / 2) := by
  obtain ⟨hneg, _⟩ := snakesHardGraph_iter_inv 6 5 (by omega)
  refine ⟨Or.inl ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hwt := hneg ⟨10, by omega⟩ ⟨11, by omega⟩ (by norm_num) (by norm_num)
    rw [hwt]
    norm_num
  · intro _ _ p
    have hlt := p.length_lt_card_of_nodup ((snakesHardGraph_isAcyclic 6).support_nodup p)
    rw [Fintype.card_fin] at hlt
    omega

end RefuteTheorem1

/-! ### 3. Sparse `Ω(n)`-Iteration Acyclic Family (`m ≤ 4n / 3`) -/

section SparseCounterexample

/-- Adjacency of the sparse acyclic family `S_k` on `3k` vertices (`m ≤ 4k` arcs):
- `(3i + 1, 3i + 2)` (`i < k`, weight `-k`)
- `(3j + 2, 3(j + 1))` (`j + 1 < k`, weight `j + 1`)
- `(3i, 3(i + 1))` (`1 ≤ i`, `i + 1 < k`, weight `0`)
- `(3i, 3i + 1)` (`1 ≤ i < k`, weight `0`). -/
def snakesSparseAdj (k : ℕ) (u v : Fin (3 * k)) : Prop :=
  (u.1 % 3 = 1 ∧ v.1 = u.1 + 1) ∨
  (u.1 % 3 = 2 ∧ v.1 = u.1 + 1) ∨
  (u.1 % 3 = 0 ∧ 3 ≤ u.1 ∧ v.1 = u.1 + 3) ∨
  (u.1 % 3 = 0 ∧ 3 ≤ u.1 ∧ v.1 = u.1 + 1)

/-- Arc weights of `S_k`. -/
def snakesSparseWeight (k : ℕ) (u _ : Fin (3 * k)) : ℝ :=
  if u.1 % 3 = 1 then -(k : ℝ)
  else if u.1 % 3 = 2 then ((u.1 / 3 + 1 : ℕ) : ℝ)
  else 0

/-- Sparse `3k`-vertex acyclic weighted digraph `S_k` with at most `4k` arcs on which the Snakes
Algorithm still executes exact `k = n / 3` iterations. -/
@[expose] def snakesSparseHardGraph (k : ℕ) : WeightedDigraph (Fin (3 * k)) where
  digraph := ⟨snakesSparseAdj k⟩
  weight := snakesSparseWeight k

/-- `snakesSparseHardGraph k` is strictly acyclic for every `k`. -/
theorem snakesSparseHardGraph_isAcyclic (k : ℕ) : IsAcyclic (snakesSparseHardGraph k).digraph := by
  refine isAcyclic_of_order_lt Fin.val fun u v huv ↦ ?_
  rcases huv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

/-- `snakesSparseHardGraph k` has no nonpositive cycles for every `k`. -/
theorem snakesSparseHardGraph_noNonposCycle (k : ℕ) : (snakesSparseHardGraph k).NoNonposCycle :=
  WeightedDigraph.noNonposCycle_of_isAcyclic (snakesSparseHardGraph_isAcyclic k)

/-- `snakesSparseHardGraph k` is sparse: its arc count is at most `4 * k` (`≤ 4n / 3`). -/
theorem snakesSparseHardGraph_arcCount_le (k : ℕ) :
    (snakesSparseHardGraph k).arcCount ≤ 4 * k := by
  by_cases hk : k = 0
  · subst hk
    have h0 : (snakesSparseHardGraph 0).arcCount ≤ Fintype.card (Fin 0) :=
      WeightedDigraph.arcCount_le_card _ (fun x ↦ Fin.elim0 x) (fun u _ _ ↦ Fin.elim0 u)
    simpa using h0
  · have hpos : 0 < 3 * k := by omega
    let z : Fin (3 * k) := ⟨0, hpos⟩
    let f : Fin 4 × Fin k → Fin (3 * k) × Fin (3 * k) := fun ⟨t, i⟩ ↦
      if t.1 = 0 then (⟨3 * i.1 + 1, by omega⟩, ⟨3 * i.1 + 2, by omega⟩)
      else if t.1 = 1 then
        if h : i.1 + 1 < k then (⟨3 * i.1 + 2, by omega⟩, ⟨3 * (i.1 + 1), by omega⟩) else (z, z)
      else if t.1 = 2 then
        if h : i.1 + 1 < k then (⟨3 * i.1, by omega⟩, ⟨3 * (i.1 + 1), by omega⟩) else (z, z)
      else (⟨3 * i.1, by omega⟩, ⟨3 * i.1 + 1, by omega⟩)
    have hle := WeightedDigraph.arcCount_le_card (snakesSparseHardGraph k) f (by
      intro u v huv
      change snakesSparseAdj k u v at huv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
      · refine ⟨(⟨0, by omega⟩, ⟨u.1 / 3, by omega⟩), ?_⟩
        dsimp only [f]
        simp only [↓reduceIte, Prod.mk.injEq, Fin.ext_iff]
        omega
      · refine ⟨(⟨1, by omega⟩, ⟨u.1 / 3, by omega⟩), ?_⟩
        have hlt : u.1 / 3 + 1 < k := by omega
        dsimp only [f]
        norm_num
        simp only [hlt, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff]
        omega
      · refine ⟨(⟨2, by omega⟩, ⟨u.1 / 3, by omega⟩), ?_⟩
        have hlt : u.1 / 3 + 1 < k := by omega
        dsimp only [f]
        norm_num
        simp only [hlt, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff]
        omega
      · refine ⟨(⟨3, by omega⟩, ⟨u.1 / 3, by omega⟩), ?_⟩
        dsimp only [f]
        norm_num
        simp only [Fin.ext_iff]
        omega)
    simpa [Fintype.card_prod, Fintype.card_fin] using hle

private def sparseExp (k r : ℕ) (v : Fin (3 * k)) : ℝ :=
  if v.1 % 3 = 2 then (if v.1 / 3 < r then 0 else -((k - r : ℕ) : ℝ)) else 0

private def sparseConn (k r : ℕ) (v : Fin (3 * k)) : ℝ :=
  if v.1 % 3 = 2 then (if v.1 / 3 < r then 0 else -((k - r : ℕ) : ℝ))
  else if r < v.1 / 3 then -((k - r - 1 : ℕ) : ℝ)
  else 0

/-- Exact closed-form invariant of `snakesSparseHardGraph k` after `r ≤ k` iterations. -/
theorem snakesSparseHardGraph_iter_inv (k : ℕ) :
    ∀ r : ℕ, r ≤ k →
      (∀ u v : Fin (3 * k), u.1 % 3 = 1 → v.1 = u.1 + 1 →
        (snakesIter (snakesSparseHardGraph k) r).weight u v =
          if u.1 / 3 < r then 0 else -((k - r : ℕ) : ℝ)) ∧
      (∀ u v : Fin (3 * k), u.1 % 3 = 2 → v.1 = u.1 + 1 →
        (r ≤ u.1 / 3 →
          (snakesIter (snakesSparseHardGraph k) r).weight u v = ((u.1 / 3 + 1 - r : ℕ) : ℝ)) ∧
        (u.1 / 3 < r → 0 ≤ (snakesIter (snakesSparseHardGraph k) r).weight u v)) ∧
      (∀ u v : Fin (3 * k), u.1 % 3 = 0 → 3 ≤ u.1 → v.1 = u.1 + 3 →
        (r < u.1 / 3 → (snakesIter (snakesSparseHardGraph k) r).weight u v = 0) ∧
        (u.1 / 3 ≤ r → 0 ≤ (snakesIter (snakesSparseHardGraph k) r).weight u v)) ∧
      (∀ u v : Fin (3 * k), u.1 % 3 = 0 → 3 ≤ u.1 → v.1 = u.1 + 1 →
        (snakesIter (snakesSparseHardGraph k) r).weight u v = 0)
  | 0, _ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u _ hu _
      simp only [snakesIter_zero, snakesSparseHardGraph, snakesSparseWeight, hu, ↓reduceIte,
        Nat.not_lt_zero, Nat.sub_zero]
    · intro u _ hu _
      exact ⟨fun _ ↦ by
          simp only [snakesIter_zero, snakesSparseHardGraph, snakesSparseWeight, hu, Nat.sub_zero]
          norm_num,
        fun hlt ↦ by omega⟩
    · intro u _ hu _ _
      have hne1 : u.1 % 3 ≠ 1 := by omega
      have hne2 : u.1 % 3 ≠ 2 := by omega
      exact ⟨fun _ ↦ by simp only [snakesIter_zero, snakesSparseHardGraph, snakesSparseWeight,
          hne1, hne2, ↓reduceIte],
        fun _ ↦ by simp only [snakesIter_zero, snakesSparseHardGraph, snakesSparseWeight,
          hne1, hne2, ↓reduceIte]; exact le_rfl⟩
    · intro u _ hu _ _
      have hne1 : u.1 % 3 ≠ 1 := by omega
      have hne2 : u.1 % 3 ≠ 2 := by omega
      simp only [snakesIter_zero, snakesSparseHardGraph, snakesSparseWeight, hne1, hne2, ↓reduceIte]
  | r + 1, hr => by
    obtain ⟨hneg, hjump, hspine, hdrop⟩ := snakesSparseHardGraph_iter_inv k r (Nat.le_of_succ_le hr)
    set Gr := snakesIter (snakesSparseHardGraph k) r
    have hGr_no : Gr.NoNonposCycle :=
      snakesIter_noNonposCycle (snakesSparseHardGraph k) (snakesSparseHardGraph_noNonposCycle k) r
    have hexp : expandPotential Gr = sparseExp k r := by
      symm
      refine expandPotential_eq_of_feasible_attained Gr hGr_no (sparseExp k r) ?_ ?_ ?_
      · intro v
        simp only [sparseExp]
        split_ifs
        · exact le_rfl
        · exact neg_nonpos.mpr (Nat.cast_nonneg _)
        · exact le_rfl
      · intro u v ⟨hadj, hw⟩
        change snakesSparseAdj k u v at hadj
        rcases hadj with ⟨hu1, hvu⟩ | ⟨hu2, hvu⟩ | ⟨hu0, hu3, hvu⟩ | ⟨hu0, hu3, hvu⟩
        · have hv2 : v.1 % 3 = 2 := by omega
          have hune : u.1 % 3 ≠ 2 := by omega
          have hdiv : v.1 / 3 = u.1 / 3 := by omega
          rw [hneg u v hu1 hvu]
          simp only [sparseExp, hv2, hune, hdiv, ↓reduceIte, zero_add]
          split_ifs <;> linarith
        · have hvne : v.1 % 3 ≠ 2 := by omega
          have hlt : u.1 / 3 < r := by
            by_contra hge
            push Not at hge
            have hwt := (hjump u v hu2 hvu).1 hge
            have h1 : (1 : ℝ) ≤ ((u.1 / 3 + 1 - r : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ u.1 / 3 + 1 - r)
            linarith
          have hnn : 0 ≤ Gr.weight u v := (hjump u v hu2 hvu).2 hlt
          simp only [sparseExp, hu2, hvne, hlt, ↓reduceIte, zero_add]
          exact hnn
        · have hune : u.1 % 3 ≠ 2 := by omega
          have hvne : v.1 % 3 ≠ 2 := by omega
          have hnn : 0 ≤ Gr.weight u v := by
            by_cases hgt : r < u.1 / 3
            · rw [(hspine u v hu0 hu3 hvu).1 hgt]
            · exact (hspine u v hu0 hu3 hvu).2 (by omega)
          simp only [sparseExp, hune, hvne, ↓reduceIte, zero_add]
          exact hnn
        · have hune : u.1 % 3 ≠ 2 := by omega
          have hvne : v.1 % 3 ≠ 2 := by omega
          rw [hdrop u v hu0 hu3 hvu]
          simp only [sparseExp, hune, hvne, ↓reduceIte, zero_add, le_rfl]
      · intro v
        by_cases hv2 : v.1 % 3 = 2
        · by_cases hlt : v.1 / 3 < r
          · exact ⟨v, .nil, by simp [sparseExp, hv2, hlt]⟩
          · let u : Fin (3 * k) := ⟨v.1 - 1, by omega⟩
            have hu1 : u.1 % 3 = 1 := by simp only [u]; omega
            have hvu : v.1 = u.1 + 1 := by simp only [u]; omega
            have hudiv : u.1 / 3 = v.1 / 3 := by simp only [u]; omega
            have hw : Gr.weight u v = -((k - r : ℕ) : ℝ) := by
              rw [hneg u v hu1 hvu, hudiv]
              simp only [hlt, ↓reduceIte]
            refine exists_adm_single Gr (u := u) (Or.inl ⟨hu1, hvu⟩)
              (by rw [hw]; exact neg_nonpos.mpr (Nat.cast_nonneg _)) ?_
            simp only [hw, sparseExp, hv2, hlt, ↓reduceIte]
        · exact ⟨v, .nil, by simp [sparseExp, hv2]⟩
    have hconn : connectDijkstra Gr (expandPotential Gr) = sparseConn k r := by
      rw [hexp]
      symm
      refine connectDijkstra_eq_of_feasible_attained Gr (sparseExp k r) (sparseConn k r) ?_ ?_ ?_
      · intro v
        simp only [sparseConn, sparseExp]
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · exact neg_nonpos.mpr (Nat.cast_nonneg _)
        · exact le_rfl
      · intro u v ⟨hadj, hw⟩
        change snakesSparseAdj k u v at hadj
        rcases hadj with ⟨hu1, hvu⟩ | ⟨hu2, hvu⟩ | ⟨hu0, hu3, hvu⟩ | ⟨hu0, hu3, hvu⟩
        · have hv2 : v.1 % 3 = 2 := by omega
          have hune : u.1 % 3 ≠ 2 := by omega
          have hdiv : v.1 / 3 = u.1 / 3 := by omega
          have hlt : u.1 / 3 < r := by
            by_contra hge
            have hwt := hneg u v hu1 hvu
            simp only [hge, ↓reduceIte] at hwt
            have hpos_kr : (0 : ℝ) < ((k - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - r)
            linarith
          have hnotgt : ¬ r < u.1 / 3 := by omega
          rw [hneg u v hu1 hvu]
          simp only [sparseConn, hv2, hune, hdiv, hlt, hnotgt, ↓reduceIte, add_zero, le_rfl]
        · have hvne : v.1 % 3 ≠ 2 := by omega
          by_cases hlt : u.1 / 3 < r
          · have hnn : 0 ≤ Gr.weight u v := (hjump u v hu2 hvu).2 hlt
            simp only [sparseConn, hu2, hvne, hlt, ↓reduceIte, zero_add]
            split_ifs
            · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans hnn
            · exact hnn
          · push Not at hlt
            have hwt := (hjump u v hu2 hvu).1 hlt
            have hvgt : r < v.1 / 3 := by omega
            have hnotlt : ¬ u.1 / 3 < r := by omega
            simp only [sparseConn, hu2, hvne, hvgt, hnotlt, ↓reduceIte, hwt]
            have hkr : ((k - r : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : k - r = (k - r - 1) + 1)
            have hj1 : (1 : ℝ) ≤ ((u.1 / 3 + 1 - r : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ u.1 / 3 + 1 - r)
            linarith
        · have hune : u.1 % 3 ≠ 2 := by omega
          have hvne : v.1 % 3 ≠ 2 := by omega
          have hnn : 0 ≤ Gr.weight u v := by
            by_cases hgt : r < u.1 / 3
            · rw [(hspine u v hu0 hu3 hvu).1 hgt]
            · exact (hspine u v hu0 hu3 hvu).2 (by omega)
          simp only [sparseConn, hune, hvne, ↓reduceIte]
          by_cases hgt : r < u.1 / 3
          · have hvgt : r < v.1 / 3 := by omega
            simp only [hgt, hvgt, ↓reduceIte]
            linarith
          · simp only [hgt, ↓reduceIte, zero_add]
            split_ifs
            · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans hnn
            · exact hnn
        · have hune : u.1 % 3 ≠ 2 := by omega
          have hvne : v.1 % 3 ≠ 2 := by omega
          have hdiv : v.1 / 3 = u.1 / 3 := by omega
          rw [hdrop u v hu0 hu3 hvu]
          simp only [sparseConn, hune, hvne, hdiv, ↓reduceIte, add_zero, le_rfl]
      · have hspine_walk : ∀ (d : ℕ) (_ : r + 1 + d < k),
            ∃ p : DirectedWalk Gr.nonnegDigraph ⟨3 * (r + 1), by omega⟩
              ⟨3 * (r + 1 + d), by omega⟩,
              Gr.walkWeight (p.map (fun h ↦ h.1)) = 0 := by
          intro d
          induction d with
          | zero =>
            intro _
            exact ⟨.nil, by simp only [DirectedWalk.map_nil, WeightedDigraph.walkWeight_nil]⟩
          | succ d ih =>
            intro hd
            obtain ⟨p, hpw⟩ := ih (by omega)
            let a : Fin (3 * k) := ⟨3 * (r + 1 + d), by omega⟩
            let b : Fin (3 * k) := ⟨3 * (r + 1 + d + 1), by omega⟩
            have ha0 : a.1 % 3 = 0 := by simp only [a]; omega
            have ha3 : 3 ≤ a.1 := by simp only [a]; omega
            have hba : b.1 = a.1 + 3 := by simp only [a, b]; omega
            have hw0 : Gr.weight a b = 0 := (hspine a b ha0 ha3 hba).1 (by simp only [a]; omega)
            let eab : Gr.nonnegDigraph.Adj a b :=
              ⟨Or.inr (Or.inr (Or.inl ⟨ha0, ha3, hba⟩)), by rw [hw0]⟩
            refine ⟨p.append (.single eab), ?_⟩
            rw [DirectedWalk.map_append, Gr.walkWeight_append, hpw, zero_add]
            have hms := DirectedWalk.map_single
              (fun {_ _} (h : Gr.nonnegDigraph.Adj _ _) ↦ h.1) eab
            exact (congrArg Gr.walkWeight hms).trans ((Gr.walkWeight_single eab.1).trans hw0)
        intro v
        by_cases hv2 : v.1 % 3 = 2
        · exact ⟨v, .nil, by simp [sparseConn, sparseExp, hv2]⟩
        · by_cases hvgt : r < v.1 / 3
          · let u₀ : Fin (3 * k) := ⟨3 * r + 2, by omega⟩
            let b₁ : Fin (3 * k) := ⟨3 * (r + 1), by omega⟩
            have hu₀2 : u₀.1 % 3 = 2 := by simp only [u₀]; omega
            have hb₁u : b₁.1 = u₀.1 + 1 := by simp only [u₀, b₁]; omega
            have hw1 : Gr.weight u₀ b₁ = 1 := by
              have h1 := (hjump u₀ b₁ hu₀2 hb₁u).1 (by simp only [u₀]; omega)
              rw [h1]
              have hd : u₀.1 / 3 = r := by simp only [u₀]; omega
              rw [hd]
              exact_mod_cast (by omega : r + 1 - r = 1)
            have hstep1 : Gr.nonnegDigraph.Adj u₀ b₁ :=
              ⟨Or.inr (Or.inl ⟨hu₀2, hb₁u⟩), by rw [hw1]; norm_num⟩
            obtain ⟨psp, hpsp⟩ := hspine_walk (v.1 / 3 - (r + 1)) (by omega)
            have hidx : 3 * (r + 1 + (v.1 / 3 - (r + 1))) = 3 * (v.1 / 3) := by omega
            let b_i : Fin (3 * k) := ⟨3 * (v.1 / 3), by omega⟩
            have hbi_eq : (⟨3 * (r + 1 + (v.1 / 3 - (r + 1))), by omega⟩ : Fin (3 * k)) = b_i :=
              Fin.ext hidx
            let psp' : DirectedWalk Gr.nonnegDigraph b₁ b_i := hbi_eq ▸ psp
            have hpsp'_w : Gr.walkWeight (psp'.map (fun h ↦ h.1)) = 0 := by
              rw [walkWeight_map_cast Gr hbi_eq psp, hpsp]
            have hu₀_val : sparseExp k r u₀ = -((k - r : ℕ) : ℝ) := by
              have hd : u₀.1 / 3 = r := by simp only [u₀]; omega
              have hnotlt : ¬ u₀.1 / 3 < r := by omega
              simp only [sparseExp, hu₀2, hnotlt, ↓reduceIte]
            have hkr : ((k - r : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : k - r = (k - r - 1) + 1)
            by_cases hv0 : v.1 % 3 = 0
            · have hv_eq : b_i = v := Fin.ext (by simp only [b_i]; omega)
              let pfull : DirectedWalk Gr.nonnegDigraph u₀ v := hv_eq ▸ (.cons hstep1 psp')
              refine ⟨u₀, pfull, ?_⟩
              have hpw : Gr.walkWeight (pfull.map (fun h ↦ h.1)) = 1 := by
                rw [walkWeight_map_cast Gr hv_eq (.cons hstep1 psp'),
                  DirectedWalk.map_cons, WeightedDigraph.walkWeight_cons, hw1, hpsp'_w, add_zero]
              rw [hpw, hu₀_val]
              simp only [sparseConn, hv2, hvgt, ↓reduceIte]
              linarith
            · have hv1 : v.1 % 3 = 1 := by omega
              have hbi0 : b_i.1 % 3 = 0 := by simp only [b_i]; omega
              have hbi3 : 3 ≤ b_i.1 := by simp only [b_i]; omega
              have hvbi : v.1 = b_i.1 + 1 := by simp only [b_i]; omega
              have hdw : Gr.weight b_i v = 0 := hdrop b_i v hbi0 hbi3 hvbi
              have hdrop_adj : Gr.nonnegDigraph.Adj b_i v :=
                ⟨Or.inr (Or.inr (Or.inr ⟨hbi0, hbi3, hvbi⟩)), by rw [hdw]⟩
              refine ⟨u₀, .cons hstep1 (psp'.append (.single hdrop_adj)), ?_⟩
              have hms := DirectedWalk.map_single
                (fun {_ _} (h : Gr.nonnegDigraph.Adj _ _) ↦ h.1) hdrop_adj
              have hw_drop :
                  Gr.walkWeight ((DirectedWalk.single hdrop_adj).map (fun h ↦ h.1)) = 0 :=
                (congrArg Gr.walkWeight hms).trans ((Gr.walkWeight_single hdrop_adj.1).trans hdw)
              rw [DirectedWalk.map_cons, WeightedDigraph.walkWeight_cons,
                DirectedWalk.map_append, Gr.walkWeight_append, hpsp'_w, hw_drop, zero_add, add_zero]
              simp only [hw1, hu₀_val, sparseConn, hv2, hvgt, ↓reduceIte]
              linarith
          · exact ⟨v, .nil, by simp [sparseConn, sparseExp, hv2, hvgt]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v hu1 hvu
      rw [snakesIter_succ_weight (snakesSparseHardGraph k) r u v, hconn, hneg u v hu1 hvu]
      have hv2 : v.1 % 3 = 2 := by omega
      have hune : u.1 % 3 ≠ 2 := by omega
      have hdiv : v.1 / 3 = u.1 / 3 := by omega
      simp only [sparseConn, hv2, hune, hdiv, ↓reduceIte]
      by_cases h1 : u.1 / 3 < r
      · have h2 : u.1 / 3 < r + 1 := by omega
        have h3 : ¬ r < u.1 / 3 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; norm_num
      · by_cases h2 : u.1 / 3 = r
        · have hlt : u.1 / 3 < r + 1 := by omega
          have h3 : ¬ r < u.1 / 3 := by omega
          simp only [h1, hlt, h3, ↓reduceIte]; ring
        · have hlt : ¬ u.1 / 3 < r + 1 := by omega
          have h3 : r < u.1 / 3 := by omega
          simp only [h1, hlt, h3, ↓reduceIte]
          have hsub : ((k - (r + 1) : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k - (r + 1) = k - r - 1)
          linarith
    · intro u v hu2 hvu
      refine ⟨fun hge ↦ ?_, fun _ ↦ ?_⟩
      · have hge' : r ≤ u.1 / 3 := by omega
        have hvne : v.1 % 3 ≠ 2 := by omega
        have hunlt : ¬ u.1 / 3 < r := by omega
        have hvgt : r < v.1 / 3 := by omega
        rw [snakesIter_succ_weight (snakesSparseHardGraph k) r u v, hconn,
          (hjump u v hu2 hvu).1 hge']
        simp only [sparseConn, hu2, hvne, hunlt, hvgt, ↓reduceIte]
        have hkr : ((k - r : ℕ) : ℝ) = ((k - r - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : k - r = (k - r - 1) + 1)
        have hj : ((u.1 / 3 + 1 - r : ℕ) : ℝ) = ((u.1 / 3 + 1 - (r + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : u.1 / 3 + 1 - r = (u.1 / 3 + 1 - (r + 1)) + 1)
        linarith
      · exact snakesIter_nonneg_of_nonneg (snakesSparseHardGraph k) (Or.inr (Or.inl ⟨hu2, hvu⟩))
          (by
            have h21 : (2 : ℕ) ≠ 1 := by omega
            simp only [snakesSparseHardGraph, snakesSparseWeight, hu2, h21, ↓reduceIte]
            exact Nat.cast_nonneg _)
          (r + 1)
    · intro u v hu0 hu3 hvu
      refine ⟨fun hgt ↦ ?_, fun _ ↦ ?_⟩
      · have hgt' : r < u.1 / 3 := by omega
        have hvgt : r < v.1 / 3 := by omega
        have hune : u.1 % 3 ≠ 2 := by omega
        have hvne : v.1 % 3 ≠ 2 := by omega
        rw [snakesIter_succ_weight (snakesSparseHardGraph k) r u v, hconn,
          (hspine u v hu0 hu3 hvu).1 hgt']
        simp only [sparseConn, hune, hvne, hgt', hvgt, ↓reduceIte]; ring
      · exact snakesIter_nonneg_of_nonneg (snakesSparseHardGraph k)
          (Or.inr (Or.inr (Or.inl ⟨hu0, hu3, hvu⟩)))
          (by
            have hne1 : u.1 % 3 ≠ 1 := by omega
            have hne2 : u.1 % 3 ≠ 2 := by omega
            simp only [snakesSparseHardGraph, snakesSparseWeight, hne1, hne2, ↓reduceIte]
            exact le_rfl)
          (r + 1)
    · intro u v hu0 hu3 hvu
      have hune : u.1 % 3 ≠ 2 := by omega
      have hvne : v.1 % 3 ≠ 2 := by omega
      have hdiv : v.1 / 3 = u.1 / 3 := by omega
      rw [snakesIter_succ_weight (snakesSparseHardGraph k) r u v, hconn, hdrop u v hu0 hu3 hvu]
      simp only [sparseConn, hune, hvne, hdiv, ↓reduceIte]
      split_ifs <;> ring

/-- **Exact iteration count on sparse `snakesSparseHardGraph k`**: on `n = 3k` vertices and
at most `4k` arcs, the Snakes Algorithm executes exact `k = n / 3` iterations. -/
theorem snakesSparseHardGraph_iterations_eq (k : ℕ) :
    snakesIterations (snakesSparseHardGraph k) (snakesSparseHardGraph_noNonposCycle k) = k := by
  rw [snakesIterations_eq_iff]
  constructor
  · rw [WeightedDigraph.allNonneg_iff]
    intro u v hadj
    obtain ⟨hneg, hjump, hspine, hdrop⟩ := snakesSparseHardGraph_iter_inv k k le_rfl
    change snakesSparseAdj k u v at hadj
    rcases hadj with ⟨hu1, hvu⟩ | ⟨hu2, hvu⟩ | ⟨hu0, hu3, hvu⟩ | ⟨hu0, hu3, hvu⟩
    · rw [hneg u v hu1 hvu]; simp only [show u.1 / 3 < k by omega, ↓reduceIte, le_rfl]
    · exact (hjump u v hu2 hvu).2 (by omega)
    · exact (hspine u v hu0 hu3 hvu).2 (by omega)
    · rw [hdrop u v hu0 hu3 hvu]
  · intro r hr
    rw [WeightedDigraph.hasNegativeArc_iff]
    obtain ⟨hneg, _, _, _⟩ := snakesSparseHardGraph_iter_inv k r (le_of_lt hr)
    let u : Fin (3 * k) := ⟨3 * r + 1, by omega⟩
    let v : Fin (3 * k) := ⟨3 * r + 2, by omega⟩
    have hu1 : u.1 % 3 = 1 := by simp only [u]; omega
    have hvu : v.1 = u.1 + 1 := by simp only [u, v]
    have hnotlt : ¬ u.1 / 3 < r := by simp only [u]; omega
    refine ⟨u, v, Or.inl ⟨hu1, hvu⟩, ?_⟩
    rw [hneg u v hu1 hvu]
    simp only [hnotlt, ↓reduceIte]
    have hpos_kr : (0 : ℝ) < ((k - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - r)
    linarith

/-- Even on sparse strictly acyclic graphs (`m ≤ 4n / 3`), for every `k ≥ 7` the Snakes
Algorithm takes strictly more than `√(2n)` iterations (`2n < k²`, so `s < k` for every real `s`
with `s² = 2n`). -/
theorem refute_theorem1_sparse (k : ℕ) (hk : 7 ≤ k) :
    let hno := snakesSparseHardGraph_noNonposCycle k
    let iters := snakesIterations (snakesSparseHardGraph k) hno
    (snakesSparseHardGraph k).arcCount ≤ 4 * k ∧
    2 * Fintype.card (Fin (3 * k)) < iters * iters ∧
    (∀ s : ℝ, s ^ 2 = 2 * (Fintype.card (Fin (3 * k)) : ℝ) → s < (iters : ℝ)) := by
  dsimp only
  have hit : snakesIterations (snakesSparseHardGraph k)
      (snakesSparseHardGraph_noNonposCycle k) = k :=
    snakesSparseHardGraph_iterations_eq k
  refine ⟨snakesSparseHardGraph_arcCount_le k, ?_, ?_⟩
  · rw [hit, Fintype.card_fin]
    nlinarith
  · intro s hs
    rw [hit]
    rw [Fintype.card_fin] at hs
    have hk' : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcast : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hs
    exact lt_of_sq_lt_sq_nonneg (Nat.cast_nonneg k) (by nlinarith)

end SparseCounterexample

/-! ### 4. Refutation of Theorem 2 (Improved Snakes Algorithm, `main.tex:539–568`) -/

section RefuteTheorem2

/-- Repetition count `c = ⌈(n · ⌈log₂ n⌉) / m⌉` used in Algorithm 8 (The Improved Snakes
Algorithm, `main.tex:532, 546`), with `Nat.clog 2 n = ⌈log₂ n⌉ ≥ log₂ n > ln n`. -/
noncomputable def improvedExpansionCount (n m : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) * (Nat.clog 2 n : ℝ) / (m : ℝ))

/-- Lower bound `(k / 2)² ≤ m` on the arc count of `snakesHardGraph k`. -/
theorem snakesHardGraph_arcCount_ge (k : ℕ) :
    (k / 2) * (k / 2) ≤ (snakesHardGraph k).arcCount := by
  let f : Fin (k / 2) × Fin (k / 2) → Fin (2 * k) × Fin (2 * k) := fun ⟨a, b⟩ ↦
    (⟨2 * a.1 + 1, by omega⟩, ⟨2 * (k / 2 + b.1), by omega⟩)
  have hinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 : 2 * a₁.1 + 1 = 2 * a₂.1 + 1 :=
      congrArg (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1.1) h
    have h2 : 2 * (k / 2 + b₁.1) = 2 * (k / 2 + b₂.1) :=
      congrArg (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.2.1) h
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  have hadj : ∀ p : Fin (k / 2) × Fin (k / 2),
      (snakesHardGraph k).digraph.Adj (f p).1 (f p).2 := by
    rintro ⟨a, b⟩
    refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp only [f] <;> omega
  simpa [Fintype.card_prod, Fintype.card_fin] using
    WeightedDigraph.card_le_arcCount (snakesHardGraph k) f hinj hadj

private theorem two_mul_le_two_pow_div_nine : ∀ k : ℕ, 80 ≤ k → 2 * k ≤ 2 ^ (k / 9) := by
  suffices h : ∀ q : ℕ, 8 ≤ q → 2 * (9 * q + 8) ≤ 2 ^ q by
    intro k hk
    have hq : 8 ≤ k / 9 := by omega
    have h1 := h (k / 9) hq
    exact le_trans (by omega : 2 * k ≤ 2 * (9 * (k / 9) + 8)) h1
  intro q
  induction q with
  | zero => intro h; omega
  | succ q ih =>
    intro hq
    by_cases h8 : q < 8
    · have hq7 : q = 7 := by omega
      subst hq7
      norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
      linarith [hih, hpow]

/-- For every `k ≥ 80`, `snakesHardGraph k` lies in the dense regime `n · ⌈log₂ n⌉ ≤ m`
(`main.tex:560`), so `c = ⌈(n · log n) / m⌉ = 1` (for base-2 `⌈log₂ n⌉`, and a fortiori for any
real `0 < logn ≤ ⌈log₂ n⌉`, including `ln n` and `log₂ n`). -/
theorem improvedExpansionCount_snakesHardGraph_eq_one (k : ℕ) (hk : 80 ≤ k) :
    improvedExpansionCount (Fintype.card (Fin (2 * k))) (snakesHardGraph k).arcCount = 1 := by
  rw [Fintype.card_fin]
  set m := (snakesHardGraph k).arcCount
  have hm_ge : (k / 2) * (k / 2) ≤ m := snakesHardGraph_arcCount_ge k
  have hclog_le : Nat.clog 2 (2 * k) ≤ k / 9 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (two_mul_le_two_pow_div_nine k hk)
  have hclog_pos : 0 < Nat.clog 2 (2 * k) :=
    Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < 2 * k)
  have hnlog_le_m_nat : (2 * k) * Nat.clog 2 (2 * k) ≤ m := by
    have h1 : (2 * k) * Nat.clog 2 (2 * k) ≤ (2 * k) * (k / 9) :=
      Nat.mul_le_mul_left (2 * k) hclog_le
    have h2 : (2 * k) * (k / 9) ≤ (k / 2) * (k / 2) := by
      have ha : 9 * (k / 9) ≤ k := Nat.mul_div_le k 9
      have hb : k ≤ 2 * (k / 2) + 1 := by omega
      nlinarith
    exact h1.trans (h2.trans hm_ge)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hpos_m : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hm_ge
    exact_mod_cast hpos_m
  have hratio_pos : 0 < ((2 * k : ℕ) : ℝ) * (Nat.clog 2 (2 * k) : ℝ) / (m : ℝ) := by
    refine div_pos (mul_pos ?_ ?_) hm_pos
    · exact_mod_cast (by omega : 0 < 2 * k)
    · exact_mod_cast hclog_pos
  have hratio_le : ((2 * k : ℕ) : ℝ) * (Nat.clog 2 (2 * k) : ℝ) / (m : ℝ) ≤ 1 := by
    refine (div_le_one hm_pos).mpr ?_
    exact_mod_cast hnlog_le_m_nat
  have hge1 : 1 ≤ improvedExpansionCount (2 * k) m :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr hratio_pos)
  have hle1 : improvedExpansionCount (2 * k) m ≤ 1 :=
    Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using hratio_le)
  omega

/-- **Refutation of Theorem 2 (`main.tex:539–568`)**: for every `k ≥ 80`, on the strictly acyclic
digraph `snakesHardGraph k` (`n = 2k` vertices, `m = arcCount`), the Improved Snakes repetition
parameter is `c = 1` (even using `⌈log₂ n⌉`, and hence also for `log₂ n` or `ln n`), both the
literal and weight-adjusting variants of Algorithm 8 coincide with Algorithm 7, and the algorithm
executes `j' = k = n / 2` iterations — refuting both `c · j'(j'+1)/2 ≤ n` and `j' ≤ √(2n / c)`
(`main.tex:563`). -/
theorem refute_theorem2_improved_snakes (k : ℕ) (hk : 80 ≤ k) :
    let G := snakesHardGraph k
    let hno := snakesHardGraph_noNonposCycle k
    let n := Fintype.card (Fin (2 * k))
    let c := improvedExpansionCount n G.arcCount
    let iters := snakesIterations G hno
    c = 1 ∧
    improvedSnakesStepLiteral G c = snakesStep G ∧
    improvedSnakesStepWithAdjust G c = snakesStep G ∧
    n < c * (iters * (iters + 1) / 2) ∧
    2 * n < c * iters * iters ∧
    (∀ s : ℝ, s ^ 2 = 2 * (n : ℝ) / (c : ℝ) → s < (iters : ℝ)) := by
  dsimp only
  have hc : improvedExpansionCount (Fintype.card (Fin (2 * k)))
      (snakesHardGraph k).arcCount = 1 :=
    improvedExpansionCount_snakesHardGraph_eq_one k hk
  have hit : snakesIterations (snakesHardGraph k) (snakesHardGraph_noNonposCycle k) = k :=
    snakesHardGraph_iterations_eq k
  have hcard : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin (2 * k)
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]
    exact improvedSnakesStepLiteral_eq_snakesStep (snakesHardGraph k)
      (snakesHardGraph_noNonposCycle k) le_rfl
  · rw [hc]
    exact improvedSnakesStepWithAdjust_one (snakesHardGraph k)
  · rw [hc, hit, hcard, one_mul]
    have hmul : (2 * k + 1) * 2 ≤ k * (k + 1) := by nlinarith
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr hmul)
  · rw [hc, hit, hcard, one_mul]
    nlinarith
  · intro s hs
    rw [hc, hcard] at hs
    rw [hit]
    simp only [Nat.cast_one, div_one] at hs
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hs
    have hk' : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact lt_of_sq_lt_sq_nonneg (Nat.cast_nonneg k) (by nlinarith)

end RefuteTheorem2

/-! ### 5. Standing-Hypothesis Non-Vacuity Witness -/

/-- Joint non-vacuity of the standing hypotheses (`IsAcyclic`, `NoNonposCycle`, and
`HasNegativeArc`) on concrete non-degenerate finite graphs (`lemma6Counterexample`,
`snakesHardGraph 5`, and `snakesSparseHardGraph 7`). -/
theorem standing_hypotheses_nonvacuous :
    (IsAcyclic lemma6Counterexample.digraph ∧
      lemma6Counterexample.NoNonposCycle ∧ lemma6Counterexample.HasNegativeArc) ∧
    (IsAcyclic (snakesHardGraph 5).digraph ∧
      (snakesHardGraph 5).NoNonposCycle ∧ (snakesHardGraph 5).HasNegativeArc) ∧
    (IsAcyclic (snakesSparseHardGraph 7).digraph ∧
      (snakesSparseHardGraph 7).NoNonposCycle ∧ (snakesSparseHardGraph 7).HasNegativeArc) := by
  refine ⟨⟨lemma6Counterexample_isAcyclic, lemma6Counterexample_noNonposCycle,
      lemma6Counterexample_hasNegativeArc⟩,
    ⟨snakesHardGraph_isAcyclic 5, snakesHardGraph_noNonposCycle 5, ?_⟩,
    ⟨snakesSparseHardGraph_isAcyclic 7, snakesSparseHardGraph_noNonposCycle 7, ?_⟩⟩
  · rw [WeightedDigraph.hasNegativeArc_iff]
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
    simp only [snakesHardGraph, snakesHardWeight]
    norm_num
  · rw [WeightedDigraph.hasNegativeArc_iff]
    refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
    simp only [snakesSparseHardGraph, snakesSparseWeight]
    norm_num

end Papers.arxiv_2410_23383
