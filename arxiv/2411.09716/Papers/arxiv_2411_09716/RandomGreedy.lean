module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2411_09716.GreedyProcess
public import Papers.arxiv_2411_09716.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Stable Tables: Randomized Greedy Matching Comparison

This module formalizes Section 7 of Kenny Peng, *"Stable Tables"*
(`arXiv:2411.09716v1`), comparing stable circular-table matchings under random preferences with
sequential randomized greedy matching on path and cycle graphs.

Building on `Papers.arxiv_2411_09716.GreedyProcess` (`greedyMatchingPMF`), we specialize
sequential randomized greedy matching to `pathGraph m` and `SimpleGraph.cycleGraph n` (and bridge
the cycle process to `PMF (TableMatching n)`), derive the path-splitting recurrences and the
$C_n \to P_{n-2}$ reduction from the underlying stochastic process, prove Flory's alternating
closed-form formula, establish the repaired per-person probability $f^*(n) = U_{n-2} / n$, and
prove $\lim_{n \to \infty} f^*(n) = 1 / e^2 > 1 / 9$.

## Main declarations

- **Path and cycle specializations (Section 7)**:
  - `Papers.arxiv_2411_09716.pathGraph`: the path graph $P_m$ on `Fin m`.
  - `Papers.arxiv_2411_09716.pathGreedyUnmatchedExpected`: expected number $U_m$ of unmatched
    vertices under `greedyMatchingPMF (pathGraph m) Finset.univ`.
  - `Papers.arxiv_2411_09716.cycleGreedyUnmatchedProb`: probability $f^*(n)$ that a given person
    at an $n$-person circular table $C_n$ is unmatched under `greedyMatchingPMF (cycleGraph n)`.
  - `Papers.arxiv_2411_09716.pathGreedyAllMatchedProb`,
    `Papers.arxiv_2411_09716.cycleGreedyAllMatchedProb`: probability that every person is matched
    on $P_m$ and $C_n$, together with `cycleGreedyAllMatchedProb_six` ($2/3$) and
    `cycleGreedyUnmatchedProb_six` ($1/9$).
  - `Papers.arxiv_2411_09716.cycleGreedyTableMatchingPMF`: induced `PMF (TableMatching n)` on
    `SimpleGraph.cycleGraph n`.
- **Recurrence and Flory's closed-form formula (Proposition 6)**:
  - `Papers.arxiv_2411_09716.mul_pathGreedyUnmatchedExpected_eq_two_mul_sum`,
    `Papers.arxiv_2411_09716.pathGreedyUnmatchedExpected_recurrence`: linear recurrences for
    $U_m$.
  - `Papers.arxiv_2411_09716.floryPathFormula`: Flory's closed-form expression
    $\sum_{k=0}^{m-1} (-2)^k (m - k) / k!$ for $U_m$.
  - `Papers.arxiv_2411_09716.pathGreedyUnmatchedExpected_eq_flory`,
    `Papers.arxiv_2411_09716.cycleGreedyUnmatchedProb_eq_flory`: Flory's formula and the repaired
    formula for $f^*(n)$ ($n \ge 3$) including the normalizing factor $1/n$.
  - `Papers.arxiv_2411_09716.unnormalizedRandomFormula`,
    `Papers.arxiv_2411_09716.unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six`:
    evaluation at $n = 6$ showing that omitting $1/n$ yields $2/3 \ne 1/9$.
- **Asymptotic limit and comparison with stable matching**:
  - `Papers.arxiv_2411_09716.tendsto_cycleGreedyUnmatchedProb`,
    `Papers.arxiv_2411_09716.tendsto_cycleGreedyUnmatchedProb_one_div_exp_two`: convergence
    $\lim_{n \to \infty} f^*(n) = e^{-2} = 1 / e^2$.
  - `Papers.arxiv_2411_09716.one_ninth_lt_exp_neg_two`,
    `Papers.arxiv_2411_09716.one_ninth_lt_one_div_exp_two`: strict inequality $1 / 9 < 1 / e^2$.

## Formalization Notes

- In Proposition 6 (line 400 of `main.tex`), the formula written for the probability
  $f^*(n)$ that a given individual at an $n$-person circular table is unmatched omits the
  normalizing factor $1/n$, yielding the expected total number of unmatched people $U_{n-2}$ rather
  than the per-person probability $f^*(n) = U_{n-2} / n$. For $n = 6$, the unnormalized sum
  evaluates to $2/3$ whereas $f^*(6) = 1/9$
  (`unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six`), and dividing by $n$ yields the
  stated limit $\lim_{n \to \infty} f^*(n) = 1 / e^2$ (`tendsto_cycleGreedyUnmatchedProb`).
-/

public section

namespace Papers.arxiv_2411_09716

open Filter Topology
open scoped Fin.NatCast

/-! ### 1. Path graph and cycle graph specializations (Section 7) -/

section PathAndCycle

/-- The path graph $P_m$ on vertex set `Fin m` with edges `{k, k + 1}`. -/
@[expose] def pathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelPathGraphAdj (m : ℕ) : DecidableRel (pathGraph m).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma availEdges_pathGraph_add_two (m : ℕ) :
    availEdges (pathGraph (m + 2)) Finset.univ =
      Finset.univ.image (fun j : Fin (m + 1) ↦
        s((⟨j.val, by omega⟩ : Fin (m + 2)), ⟨j.val + 1, by omega⟩)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.subset_univ, and_true, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · refine ⟨⟨u.val, by omega⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext h⟩)
      · refine ⟨⟨v.val, by omega⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext h⟩)
    · rintro ⟨j, he⟩
      rcases Sym2.eq_iff.mp he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

private lemma pathGraph_edge_injOn (m : ℕ) :
    Set.InjOn
      (fun j : Fin (m + 1) ↦ s((⟨j.val, by omega⟩ : Fin (m + 2)), ⟨j.val + 1, by omega⟩))
      ↑(Finset.univ : Finset (Fin (m + 1))) := by
  intro j₁ _ j₂ _ h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h1)
  · have hv1 : j₁.val = j₂.val + 1 := congrArg Fin.val h1
    have hv2 : j₁.val + 1 = j₂.val := congrArg Fin.val h2
    omega

private lemma pathGraph_sdiff_split (m j : ℕ) (hj : j < m + 1) :
    let e : Sym2 (Fin (m + 2)) := s(⟨j, by omega⟩, ⟨j + 1, by omega⟩)
    let S₁ : Finset (Fin (m + 2)) := Finset.univ.filter (fun v ↦ v.val < j)
    let S₂ : Finset (Fin (m + 2)) := Finset.univ.filter (fun v ↦ j + 1 < v.val)
    Finset.univ \ e.toFinset = S₁ ∪ S₂ ∧ Disjoint S₁ S₂ ∧
      (∀ e' ∈ availEdges (pathGraph (m + 2)) (S₁ ∪ S₂),
        e' ∈ availEdges (pathGraph (m + 2)) S₁ ∨ e' ∈ availEdges (pathGraph (m + 2)) S₂) := by
  intro e S₁ S₂
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Sym2.mem_toFinset, Sym2.mem_iff,
      Finset.mem_union, Finset.mem_filter, S₁, S₂, e, Fin.ext_iff]
    omega
  · rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hv₁ hv₂
    omega
  · intro e' he'
    induction e' using Sym2.ind with
    | _ u v =>
      have hadj : (pathGraph (m + 2)).Adj u v :=
        SimpleGraph.mem_edgeFinset.mp (mem_availEdges.mp he').1
      have hsub := (mem_availEdges.mp he').2
      simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, S₁, S₂] at hsub
      rcases hsub with ⟨hu₁ | hu₂, hv₁ | hv₂⟩
      · left
        exact mem_availEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by
          simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, S₁, hu₁, hv₁]⟩
      · change u.val + 1 = v.val ∨ v.val + 1 = u.val at hadj
        omega
      · change u.val + 1 = v.val ∨ v.val + 1 = u.val at hadj
        omega
      · right
        exact mem_availEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by
          simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, S₂, hu₂, hv₂]⟩

private lemma pathGraph_left_equiv (m j : ℕ) (hj : j < m + 1) :
    let φ : Fin j → Fin (m + 2) := fun k ↦ ⟨k.val, by omega⟩
    Finset.univ.image φ = Finset.univ.filter (fun v : Fin (m + 2) ↦ v.val < j) ∧
      Set.InjOn φ ↑(Finset.univ : Finset (Fin j)) ∧
      ∀ u ∈ (Finset.univ : Finset (Fin j)), ∀ v ∈ (Finset.univ : Finset (Fin j)),
        (pathGraph (m + 2)).Adj (φ u) (φ v) ↔ (pathGraph j).Adj u v := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, φ]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.isLt
    · intro hv
      exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) hab)
  · intro u _ v _
    rfl

private lemma pathGraph_right_equiv (m j : ℕ) (hj : j < m + 1) :
    let φ : Fin (m - j) → Fin (m + 2) := fun k ↦ ⟨j + 2 + k.val, by omega⟩
    Finset.univ.image φ = Finset.univ.filter (fun v : Fin (m + 2) ↦ j + 1 < v.val) ∧
      Set.InjOn φ ↑(Finset.univ : Finset (Fin (m - j))) ∧
      ∀ u ∈ (Finset.univ : Finset (Fin (m - j))), ∀ v ∈ (Finset.univ : Finset (Fin (m - j))),
        (pathGraph (m + 2)).Adj (φ u) (φ v) ↔ (pathGraph (m - j)).Adj u v := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, φ]
    constructor
    · rintro ⟨k, rfl⟩
      dsimp
      omega
    · intro hv
      exact ⟨⟨v.val - (j + 2), by omega⟩, Fin.ext (by dsimp; omega)⟩
  · intro a _ b _ hab
    have hval : (φ a).val = (φ b).val := congrArg Fin.val hab
    dsimp [φ] at hval
    exact Fin.ext (by omega)
  · intro u _ v _
    dsimp [pathGraph, φ]
    omega

/-- Expected number $U_m$ of unmatched vertices under randomized greedy matching on the path
graph `pathGraph m`. -/
@[expose] noncomputable def pathGreedyUnmatchedExpected (m : ℕ) : ℝ :=
  greedyExpectedUnmatched (pathGraph m) Finset.univ

@[simp]
theorem pathGreedyUnmatchedExpected_zero : pathGreedyUnmatchedExpected 0 = 0 := by
  unfold pathGreedyUnmatchedExpected
  have hE : availEdges (pathGraph 0) Finset.univ = ∅ := by
    ext e
    obtain ⟨v, _⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
    exact Fin.elim0 v
  rw [greedyExpectedUnmatched_of_empty _ hE]
  simp

@[simp]
theorem pathGreedyUnmatchedExpected_one : pathGreedyUnmatchedExpected 1 = 1 := by
  unfold pathGreedyUnmatchedExpected
  have hE : availEdges (pathGraph 1) Finset.univ = ∅ := by
    ext e
    simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, Finset.subset_univ, and_true,
      Finset.notMem_empty, iff_false]
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      fin_cases u; fin_cases v
      change (0 : Fin 1).val + 1 = 0 ∨ (0 : Fin 1).val + 1 = 0 at h
      omega
  rw [greedyExpectedUnmatched_of_empty _ hE]
  simp

/-- Path-splitting recurrence for `pathGreedyUnmatchedExpected` derived from `greedyMatchingPMF`. -/
theorem pathGreedyUnmatchedExpected_add_two (m : ℕ) :
    pathGreedyUnmatchedExpected (m + 2) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (m + 1),
          (pathGreedyUnmatchedExpected j + pathGreedyUnmatchedExpected (m - j)) := by
  unfold pathGreedyUnmatchedExpected
  have hE_eq := availEdges_pathGraph_add_two m
  have hE : (availEdges (pathGraph (m + 2)) Finset.univ).Nonempty := by
    rw [hE_eq]
    exact (Finset.univ_nonempty (α := Fin (m + 1))).image _
  rw [greedyExpectedUnmatched_of_nonempty _ hE, pmfExpect_uniformPMF, hE_eq,
    Finset.card_image_of_injOn (pathGraph_edge_injOn m), Finset.card_fin,
    Finset.sum_image (fun x hx y hy h ↦ pathGraph_edge_injOn m hx hy h)]
  have hterm :
      ∀ j : Fin (m + 1),
        greedyExpectedUnmatched (pathGraph (m + 2))
            (Finset.univ \ s((⟨j.val, by omega⟩ : Fin (m + 2)), ⟨j.val + 1, by omega⟩).toFinset) =
          greedyExpectedUnmatched (pathGraph j.val) Finset.univ +
            greedyExpectedUnmatched (pathGraph (m - j.val)) Finset.univ := by
    intro j
    rcases pathGraph_sdiff_split m j.val j.isLt with ⟨hsdiff, hdisj, hno⟩
    rw [hsdiff, greedyExpectedUnmatched_union _ _ _ hdisj hno]
    rcases pathGraph_left_equiv m j.val j.isLt with ⟨hL_im, hL_inj, hL_adj⟩
    rcases pathGraph_right_equiv m j.val j.isLt with ⟨hR_im, hR_inj, hR_adj⟩
    rw [← hL_im, greedyExpectedUnmatched_image _ _ _ _ hL_inj hL_adj,
      ← hR_im, greedyExpectedUnmatched_image _ _ _ _ hR_inj hR_adj]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    greedyExpectedUnmatched (pathGraph j) Finset.univ +
      greedyExpectedUnmatched (pathGraph (m - j)) Finset.univ) (m + 1)]

/-- Recurrence equation for `pathGreedyUnmatchedExpected m` when `2 ≤ m`. -/
theorem pathGreedyUnmatchedExpected_two_le {m : ℕ} (hm : 2 ≤ m) :
    pathGreedyUnmatchedExpected m =
      (1 / (m - 1 : ℝ)) *
        ∑ j ∈ Finset.range (m - 1),
          (pathGreedyUnmatchedExpected j + pathGreedyUnmatchedExpected (m - 2 - j)) := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [pathGreedyUnmatchedExpected_add_two]
    have hcast : ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by
      push_cast
      ring
    have hlen : k + 2 - 1 = k + 1 := by omega
    rw [hcast, hlen]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2

/-- On $P_2$, the single edge matches both vertices with probability $1$. -/
theorem pathGreedyUnmatchedExpected_two : pathGreedyUnmatchedExpected 2 = 0 := by
  rw [pathGreedyUnmatchedExpected_add_two]
  norm_num

/-- On $P_3$, either edge leaves $P_1$, giving expected unmatched count $1$. -/
theorem pathGreedyUnmatchedExpected_three : pathGreedyUnmatchedExpected 3 = 1 := by
  rw [pathGreedyUnmatchedExpected_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyUnmatchedExpected_two]

/-- On $P_4$, choosing the middle edge leaves two isolated vertices while either outer edge
leaves $P_2$, giving expected unmatched count $2 / 3$. -/
theorem pathGreedyUnmatchedExpected_four : pathGreedyUnmatchedExpected 4 = 2 / 3 := by
  rw [pathGreedyUnmatchedExpected_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyUnmatchedExpected_two,
    pathGreedyUnmatchedExpected_three]

/-- Probability that randomized greedy matching leaves no unmatched vertices on a path graph
$P_m$, defined directly from `greedyMatchingPMF (pathGraph m) Finset.univ`. -/
@[expose] noncomputable def pathGreedyAllMatchedProb (m : ℕ) : ℝ :=
  greedyAllMatchedProb (pathGraph m) Finset.univ

@[simp]
theorem pathGreedyAllMatchedProb_zero : pathGreedyAllMatchedProb 0 = 1 := by
  unfold pathGreedyAllMatchedProb
  have hE : availEdges (pathGraph 0) Finset.univ = ∅ := by
    ext e
    obtain ⟨v, _⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
    exact Fin.elim0 v
  rw [greedyAllMatchedProb_of_empty _ hE]
  simp

@[simp]
theorem pathGreedyAllMatchedProb_one : pathGreedyAllMatchedProb 1 = 0 := by
  unfold pathGreedyAllMatchedProb
  have hE : availEdges (pathGraph 1) Finset.univ = ∅ := by
    ext e
    simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, Finset.subset_univ, and_true,
      Finset.notMem_empty, iff_false]
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      fin_cases u; fin_cases v
      change (0 : Fin 1).val + 1 = 0 ∨ (0 : Fin 1).val + 1 = 0 at h
      omega
  rw [greedyAllMatchedProb_of_empty _ hE]
  simp

/-- Path-splitting recurrence for `pathGreedyAllMatchedProb` derived from `greedyMatchingPMF`. -/
theorem pathGreedyAllMatchedProb_add_two (m : ℕ) :
    pathGreedyAllMatchedProb (m + 2) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (m + 1),
          pathGreedyAllMatchedProb j * pathGreedyAllMatchedProb (m - j) := by
  unfold pathGreedyAllMatchedProb
  have hE_eq := availEdges_pathGraph_add_two m
  have hE : (availEdges (pathGraph (m + 2)) Finset.univ).Nonempty := by
    rw [hE_eq]
    exact (Finset.univ_nonempty (α := Fin (m + 1))).image _
  rw [greedyAllMatchedProb_of_nonempty _ hE, pmfExpect_uniformPMF, hE_eq,
    Finset.card_image_of_injOn (pathGraph_edge_injOn m), Finset.card_fin,
    Finset.sum_image (fun x hx y hy h ↦ pathGraph_edge_injOn m hx hy h)]
  have hterm :
      ∀ j : Fin (m + 1),
        greedyAllMatchedProb (pathGraph (m + 2))
            (Finset.univ \ s((⟨j.val, by omega⟩ : Fin (m + 2)), ⟨j.val + 1, by omega⟩).toFinset) =
          greedyAllMatchedProb (pathGraph j.val) Finset.univ *
            greedyAllMatchedProb (pathGraph (m - j.val)) Finset.univ := by
    intro j
    rcases pathGraph_sdiff_split m j.val j.isLt with ⟨hsdiff, hdisj, hno⟩
    rw [hsdiff, greedyAllMatchedProb_union _ _ _ hdisj hno]
    rcases pathGraph_left_equiv m j.val j.isLt with ⟨hL_im, hL_inj, hL_adj⟩
    rcases pathGraph_right_equiv m j.val j.isLt with ⟨hR_im, hR_inj, hR_adj⟩
    rw [← hL_im, greedyAllMatchedProb_image _ _ _ _ hL_inj hL_adj,
      ← hR_im, greedyAllMatchedProb_image _ _ _ _ hR_inj hR_adj]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    greedyAllMatchedProb (pathGraph j) Finset.univ *
      greedyAllMatchedProb (pathGraph (m - j)) Finset.univ) (m + 1)]

/-- Recurrence equation for `pathGreedyAllMatchedProb m` when `2 ≤ m`. -/
theorem pathGreedyAllMatchedProb_two_le {m : ℕ} (hm : 2 ≤ m) :
    pathGreedyAllMatchedProb m =
      (1 / (m - 1 : ℝ)) *
        ∑ j ∈ Finset.range (m - 1),
          pathGreedyAllMatchedProb j * pathGreedyAllMatchedProb (m - 2 - j) := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [pathGreedyAllMatchedProb_add_two]
    have hcast : ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by
      push_cast
      ring
    have hlen : k + 2 - 1 = k + 1 := by omega
    rw [hcast, hlen]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2

/-- On $P_2$, randomized greedy matching produces a perfect matching with probability $1$. -/
theorem pathGreedyAllMatchedProb_two : pathGreedyAllMatchedProb 2 = 1 := by
  rw [pathGreedyAllMatchedProb_add_two]
  norm_num

/-- On $P_3$, randomized greedy matching produces a perfect matching with probability $0$. -/
theorem pathGreedyAllMatchedProb_three : pathGreedyAllMatchedProb 3 = 0 := by
  rw [pathGreedyAllMatchedProb_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyAllMatchedProb_two]

/-- On $P_4$, two of the three edges lead to a perfect matching while the middle edge leaves two
isolated vertices, giving perfection probability $2 / 3$ (Section 7, line 393). -/
theorem pathGreedyAllMatchedProb_four : pathGreedyAllMatchedProb 4 = 2 / 3 := by
  rw [pathGreedyAllMatchedProb_add_two]
  norm_num [Finset.sum_range_succ, pathGreedyAllMatchedProb_two,
    pathGreedyAllMatchedProb_three]

private lemma availEdges_cycleGraph_three_add (k : ℕ) :
    availEdges (SimpleGraph.cycleGraph (k + 3)) Finset.univ =
      Finset.univ.image (fun i : Fin (k + 3) ↦ s(i, i + 1)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.subset_univ, and_true, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact ⟨u, rfl⟩
      · exact ⟨v, Sym2.eq_swap⟩
    · rintro ⟨i, he⟩
      rcases Sym2.eq_iff.mp he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact TauCeti.cycleGraph_adj_add_one (by omega) u
      · exact (TauCeti.cycleGraph_adj_add_one (by omega) v).symm

private lemma cycleGraph_edge_injOn (k : ℕ) :
    Set.InjOn (fun i : Fin (k + 3) ↦ s(i, i + 1)) ↑(Finset.univ : Finset (Fin (k + 3))) := by
  intro i _ j _ h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have h2' : i + 1 + 1 = i := by rw [h2, h1.symm]
    have hzero : (1 : Fin (k + 3)) + 1 = 0 := by
      calc (1 : Fin (k + 3)) + 1 = (i + 1 + 1) - i := by abel
        _ = i - i := by rw [h2']
        _ = 0 := sub_self i
    have hval : ((1 : Fin (k + 3)) + 1).val = 0 := congrArg Fin.val hzero
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k + 3),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < k + 3)] at hval
    omega

private lemma cycleGraph_sdiff_equiv (k : ℕ) (i : Fin (k + 3)) :
    let φ : Fin (k + 1) → Fin (k + 3) := fun t ↦ i + ⟨2 + t.val, by omega⟩
    Finset.univ.image φ = Finset.univ \ s(i, i + 1).toFinset ∧
      Set.InjOn φ ↑(Finset.univ : Finset (Fin (k + 1))) ∧
      ∀ u ∈ (Finset.univ : Finset (Fin (k + 1))), ∀ v ∈ (Finset.univ : Finset (Fin (k + 1))),
        (SimpleGraph.cycleGraph (k + 3)).Adj (φ u) (φ v) ↔ (pathGraph (k + 1)).Adj u v := by
  intro φ
  have hφ_inj : Set.InjOn φ ↑(Finset.univ : Finset (Fin (k + 1))) := by
    intro a _ b _ hab
    have hab' := add_left_cancel hab
    have hval : 2 + a.val = 2 + b.val := by
      have hv := congrArg Fin.val hab'
      simpa [Nat.mod_eq_of_lt (by omega : 2 + a.val < k + 3),
        Nat.mod_eq_of_lt (by omega : 2 + b.val < k + 3)] using hv
    exact Fin.ext (by omega)
  refine ⟨?_, hφ_inj, ?_⟩
  · ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Sym2.mem_toFinset, Sym2.mem_iff, φ]
    constructor
    · rintro ⟨t, rfl⟩
      refine not_or.mpr ⟨?_, ?_⟩
      · intro h
        have hzero : (⟨2 + t.val, by omega⟩ : Fin (k + 3)) = 0 := by
          calc (⟨2 + t.val, by omega⟩ : Fin (k + 3))
            _ = (i + ⟨2 + t.val, by omega⟩) - i := by abel
            _ = i - i := by rw [h]
            _ = 0 := sub_self i
        have hv : 2 + t.val = 0 := congrArg Fin.val hzero
        omega
      · intro h
        have hone : (⟨2 + t.val, by omega⟩ : Fin (k + 3)) = 1 :=
          add_left_cancel (a := i) h
        have hv : 2 + t.val = 1 := by
          have hv' := congrArg Fin.val hone
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k + 3)] at hv'
          exact hv'
        omega
    · intro hnot
      rcases not_or.mp hnot with ⟨hwi, hwi1⟩
      let d : Fin (k + 3) := w - i
      have hd0 : d ≠ 0 := fun h ↦ hwi (sub_eq_zero.mp h)
      have hd1 : d ≠ 1 := fun h ↦ hwi1 (by rw [← h, add_sub_cancel])
      have hd_ge : 2 ≤ d.val := by
        have h0 : d.val ≠ 0 := fun h ↦ hd0 (Fin.ext h)
        have h1 : d.val ≠ 1 := fun h ↦ hd1 (Fin.ext (by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
          exact h))
        omega
      refine ⟨⟨d.val - 2, by omega⟩, ?_⟩
      have hd_eq : (⟨2 + (d.val - 2), by omega⟩ : Fin (k + 3)) = d := Fin.ext (by dsimp; omega)
      rw [hd_eq]
      exact add_sub_cancel i w
  · intro u _ v _
    rw [SimpleGraph.cycleGraph_adj]
    dsimp [φ, pathGraph]
    have hdiff : ∀ a b : Fin (k + 1),
        (i + (⟨2 + a.val, by omega⟩ : Fin (k + 3))) -
          (i + (⟨2 + b.val, by omega⟩ : Fin (k + 3))) = 1 ↔ b.val + 1 = a.val := by
      intro a b
      have hsub :
          (i + (⟨2 + a.val, by omega⟩ : Fin (k + 3))) -
            (i + (⟨2 + b.val, by omega⟩ : Fin (k + 3))) =
            (⟨2 + a.val, by omega⟩ : Fin (k + 3)) - (⟨2 + b.val, by omega⟩ : Fin (k + 3)) := by
        abel_nf
      rw [hsub, sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one']
      dsimp
      rw [Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      by_cases hb : b.val = k
      · rw [hb, show 1 + (2 + k) = k + 3 by omega, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 + (2 + b.val) < k + 3)]
        omega
    rw [hdiff u v, hdiff v u, or_comm]

/-- Probability that randomized greedy matching leaves every person matched at an $n$-person
circular table $C_n$, defined directly from `greedyMatchingPMF (SimpleGraph.cycleGraph n)`. -/
@[expose] noncomputable def cycleGreedyAllMatchedProb (n : ℕ) : ℝ :=
  greedyAllMatchedProb (SimpleGraph.cycleGraph n) Finset.univ

@[simp]
theorem cycleGreedyAllMatchedProb_zero : cycleGreedyAllMatchedProb 0 = 1 := by
  unfold cycleGreedyAllMatchedProb
  have hE : availEdges (SimpleGraph.cycleGraph 0) Finset.univ = ∅ := by
    ext e
    obtain ⟨v, _⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
    exact Fin.elim0 v
  rw [greedyAllMatchedProb_of_empty _ hE]
  simp

@[simp]
theorem cycleGreedyAllMatchedProb_one : cycleGreedyAllMatchedProb 1 = 0 := by
  unfold cycleGreedyAllMatchedProb
  have hE : availEdges (SimpleGraph.cycleGraph 1) Finset.univ = ∅ := by
    ext e
    simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, Finset.subset_univ, and_true,
      Finset.notMem_empty, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact SimpleGraph.cycleGraph_one_adj (u := u) (v := v)
  rw [greedyAllMatchedProb_of_empty _ hE]
  simp

private lemma cycleGreedyAllMatchedProb_two : cycleGreedyAllMatchedProb 2 = 1 := by
  unfold cycleGreedyAllMatchedProb
  have hE_eq : availEdges (SimpleGraph.cycleGraph 2) Finset.univ = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.subset_univ, and_true, Finset.mem_singleton, SimpleGraph.cycleGraph_two_eq_top,
        SimpleGraph.top_adj]
      fin_cases u <;> fin_cases v <;> decide
  have hE : (availEdges (SimpleGraph.cycleGraph 2) Finset.univ).Nonempty := by
    rw [hE_eq]; exact Finset.singleton_nonempty _
  rw [greedyAllMatchedProb_of_nonempty _ hE, pmfExpect_uniformPMF, hE_eq]
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ s((0 : Fin 2), 1).toFinset = ∅ := by
    ext v; fin_cases v <;> simp
  have hE_empty : availEdges (SimpleGraph.cycleGraph 2) (∅ : Finset (Fin 2)) = ∅ := by
    ext e
    simp only [mem_availEdges, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
    intro _ hsub
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
    exact Finset.notMem_empty v (hsub ▸ hv)
  simp [hsdiff, greedyAllMatchedProb_of_empty _ hE_empty]

/-- For $n \ge 2$, `cycleGreedyAllMatchedProb n` equals `pathGreedyAllMatchedProb (n - 2)`
(the $C_n \to P_{n-2}$ reduction after selecting the first random match). -/
theorem cycleGreedyAllMatchedProb_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    cycleGreedyAllMatchedProb n = pathGreedyAllMatchedProb (n - 2) := by
  match n with
  | 0 | 1 => omega
  | 2 => simp [cycleGreedyAllMatchedProb_two]
  | k + 3 =>
    unfold cycleGreedyAllMatchedProb
    have hE_eq := availEdges_cycleGraph_three_add k
    have hE : (availEdges (SimpleGraph.cycleGraph (k + 3)) Finset.univ).Nonempty := by
      rw [hE_eq]
      exact (Finset.univ_nonempty (α := Fin (k + 3))).image _
    rw [greedyAllMatchedProb_of_nonempty _ hE, pmfExpect_uniformPMF, hE_eq,
      Finset.card_image_of_injOn (cycleGraph_edge_injOn k), Finset.card_fin,
      Finset.sum_image (fun x hx y hy h ↦ cycleGraph_edge_injOn k hx hy h)]
    have hconst :
        ∑ i : Fin (k + 3),
            greedyAllMatchedProb (SimpleGraph.cycleGraph (k + 3))
              (Finset.univ \ s(i, i + 1).toFinset) =
          ((k + 3 : ℕ) : ℝ) * pathGreedyAllMatchedProb (k + 1) := by
      have hterm : ∀ i : Fin (k + 3),
          greedyAllMatchedProb (SimpleGraph.cycleGraph (k + 3))
            (Finset.univ \ s(i, i + 1).toFinset) =
            pathGreedyAllMatchedProb (k + 1) := by
        intro i
        rcases cycleGraph_sdiff_equiv k i with ⟨him, hinj, hadj⟩
        rw [← him, greedyAllMatchedProb_image _ _ _ _ hinj hadj]
        rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hconst, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    rfl

/-- At a $6$-person circular table, randomized greedy matching leaves everyone matched with
probability $2 / 3$ (Section 7, line 393). -/
theorem cycleGreedyAllMatchedProb_six : cycleGreedyAllMatchedProb 6 = 2 / 3 := by
  rw [cycleGreedyAllMatchedProb_of_two_le (by omega)]
  exact pathGreedyAllMatchedProb_four

/-- Probability $f^*(n)$ that a given person at an $n$-person circular table $C_n$ is unmatched
under sequential randomized greedy matching on `SimpleGraph.cycleGraph n`. -/
@[expose] noncomputable def cycleGreedyUnmatchedProb (n : ℕ) : ℝ :=
  if h : n = 0 then 0
  else greedyVertexUnmatchedProb (SimpleGraph.cycleGraph n) Finset.univ ⟨0, Nat.pos_of_ne_zero h⟩

@[simp]
theorem cycleGreedyUnmatchedProb_zero : cycleGreedyUnmatchedProb 0 = 0 := by
  simp [cycleGreedyUnmatchedProb]

@[simp]
theorem cycleGreedyUnmatchedProb_one : cycleGreedyUnmatchedProb 1 = 1 := by
  simp only [cycleGreedyUnmatchedProb, Nat.one_ne_zero, ↓reduceDIte]
  have hE : availEdges (SimpleGraph.cycleGraph 1) Finset.univ = ∅ := by
    ext e
    simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, Finset.subset_univ, and_true,
      Finset.notMem_empty, iff_false]
    induction e using Sym2.ind with
    | _ u v => exact SimpleGraph.cycleGraph_one_adj (u := u) (v := v)
  exact greedyVertexUnmatchedProb_of_empty _ hE 0

@[simp]
theorem cycleGreedyUnmatchedProb_two : cycleGreedyUnmatchedProb 2 = 0 := by
  simp only [cycleGreedyUnmatchedProb, OfNat.ofNat_ne_zero, ↓reduceDIte]
  have hE_eq : availEdges (SimpleGraph.cycleGraph 2) Finset.univ = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.subset_univ, and_true, Finset.mem_singleton, SimpleGraph.cycleGraph_two_eq_top,
        SimpleGraph.top_adj]
      fin_cases u <;> fin_cases v <;> decide
  have hE : (availEdges (SimpleGraph.cycleGraph 2) Finset.univ).Nonempty := by
    rw [hE_eq]; exact Finset.singleton_nonempty _
  change greedyVertexUnmatchedProb (SimpleGraph.cycleGraph 2) Finset.univ 0 = 0
  rw [greedyVertexUnmatchedProb_of_nonempty _ hE 0, pmfExpect_uniformPMF, hE_eq]
  simp

private lemma cycleGraph_rot_equiv (n : ℕ) [NeZero n] :
    let σ : Fin n → Fin n := (· + 1)
    Finset.univ.image σ = Finset.univ ∧
      Set.InjOn σ ↑(Finset.univ : Finset (Fin n)) ∧
      ∀ u ∈ (Finset.univ : Finset (Fin n)), ∀ v ∈ (Finset.univ : Finset (Fin n)),
        (SimpleGraph.cycleGraph n).Adj (σ u) (σ v) ↔ (SimpleGraph.cycleGraph n).Adj u v := by
  intro σ
  refine ⟨?_, ?_, ?_⟩
  · ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, σ]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨w - 1, sub_add_cancel w 1⟩⟩
  · intro a _ b _ h
    exact add_right_cancel h
  · intro u _ v _
    rcases n with _ | _ | m
    · exact absurd rfl (NeZero.ne 0)
    · simp [SimpleGraph.cycleGraph_one_eq_bot]
    · simp only [SimpleGraph.cycleGraph_adj, σ]
      have h1 : (u + 1) - (v + 1) = u - v := by abel
      have h2 : (v + 1) - (u + 1) = v - u := by abel
      rw [h1, h2]

/-- By rotational symmetry of `SimpleGraph.cycleGraph n`, every seat `i : Fin n` has the same
unmatched probability `cycleGreedyUnmatchedProb n` under randomized greedy matching. -/
theorem greedyVertexUnmatchedProb_cycleGraph_eq {n : ℕ} [NeZero n] (i : Fin n) :
    greedyVertexUnmatchedProb (SimpleGraph.cycleGraph n) Finset.univ i =
      cycleGreedyUnmatchedProb n := by
  rcases cycleGraph_rot_equiv n with ⟨him, hinj, hadj⟩
  have hstep : ∀ v : Fin n,
      greedyVertexUnmatchedProb (SimpleGraph.cycleGraph n) Finset.univ (v + 1) =
        greedyVertexUnmatchedProb (SimpleGraph.cycleGraph n) Finset.univ v := by
    intro v
    have h := greedyVertexUnmatchedProb_image (SimpleGraph.cycleGraph n)
      (SimpleGraph.cycleGraph n) (· + 1) Finset.univ hinj hadj (Finset.mem_univ v)
    rw [him] at h
    exact h
  have hnat : ∀ k : ℕ,
      greedyVertexUnmatchedProb (SimpleGraph.cycleGraph n) Finset.univ (k : Fin n) =
        greedyVertexUnmatchedProb (SimpleGraph.cycleGraph n) Finset.univ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_add_one, hstep (k : Fin n), ih]
  have hn0 : n ≠ 0 := NeZero.ne n
  have h0 : (⟨0, Nat.pos_of_ne_zero hn0⟩ : Fin n) = 0 := rfl
  simp only [cycleGreedyUnmatchedProb, hn0, ↓reduceDIte, h0]
  simpa using hnat i.val

/-- For $n \ge 3$, $f^*(n)$ equals `pathGreedyUnmatchedExpected (n - 2) / n`, derived from
rotational symmetry and the $C_n \to P_{n-2}$ reduction of `greedyMatchingPMF`. -/
theorem cycleGreedyUnmatchedProb_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    cycleGreedyUnmatchedProb n = pathGreedyUnmatchedExpected (n - 2) / n := by
  match n with
  | 0 | 1 | 2 => omega
  | k + 3 =>
    have hsum_vert :
        greedyExpectedUnmatched (SimpleGraph.cycleGraph (k + 3)) Finset.univ =
          ((k + 3 : ℕ) : ℝ) * cycleGreedyUnmatchedProb (k + 3) := by
      rw [greedyExpectedUnmatched_eq_sum_vertex]
      simp_rw [greedyVertexUnmatchedProb_cycleGraph_eq, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
    have hcycle_path :
        greedyExpectedUnmatched (SimpleGraph.cycleGraph (k + 3)) Finset.univ =
          pathGreedyUnmatchedExpected (k + 1) := by
      have hE_eq := availEdges_cycleGraph_three_add k
      have hE : (availEdges (SimpleGraph.cycleGraph (k + 3)) Finset.univ).Nonempty := by
        rw [hE_eq]
        exact (Finset.univ_nonempty (α := Fin (k + 3))).image _
      rw [greedyExpectedUnmatched_of_nonempty _ hE, pmfExpect_uniformPMF, hE_eq,
        Finset.card_image_of_injOn (cycleGraph_edge_injOn k), Finset.card_fin,
        Finset.sum_image (fun x hx y hy h ↦ cycleGraph_edge_injOn k hx hy h)]
      have hconst :
          ∑ i : Fin (k + 3),
              greedyExpectedUnmatched (SimpleGraph.cycleGraph (k + 3))
                (Finset.univ \ s(i, i + 1).toFinset) =
            ((k + 3 : ℕ) : ℝ) * pathGreedyUnmatchedExpected (k + 1) := by
        have hterm : ∀ i : Fin (k + 3),
            greedyExpectedUnmatched (SimpleGraph.cycleGraph (k + 3))
              (Finset.univ \ s(i, i + 1).toFinset) =
              pathGreedyUnmatchedExpected (k + 1) := by
          intro i
          rcases cycleGraph_sdiff_equiv k i with ⟨him, hinj, hadj⟩
          rw [← him, greedyExpectedUnmatched_image _ _ _ _ hinj hadj]
          rfl
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hconst, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    have hk3 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hk3, mul_comm, show k + 3 - 2 = k + 1 by omega]
    exact hsum_vert.symm.trans hcycle_path

/-- At a $6$-person circular table, the probability that a given person is unmatched under
randomized greedy matching is $(2 / 3) / 6 = 1 / 9$. -/
theorem cycleGreedyUnmatchedProb_six : cycleGreedyUnmatchedProb 6 = 1 / 9 := by
  rw [cycleGreedyUnmatchedProb_of_three_le (by omega)]
  norm_num [pathGreedyUnmatchedExpected_four]

private noncomputable def edgesToTableMatching (n : ℕ) [NeZero n]
    (M : Finset (Sym2 (Fin n))) : TableMatching n :=
  @dite (TableMatching n)
    (M ∈ (greedyMatchingPMF (SimpleGraph.cycleGraph n) Finset.univ).support)
    (Classical.propDecidable _)
    (fun hM ↦
      let hmax := isMaximalMatchingOn_of_mem_support (SimpleGraph.cycleGraph n)
        (Finset.univ : Finset (Fin n)).card Finset.univ le_rfl M hM
      let S : (SimpleGraph.cycleGraph n).Subgraph :=
        { verts := {i : Fin n | i ∈ M.biUnion Sym2.toFinset}
          Adj := fun i j ↦ i ≠ j ∧ s(i, j) ∈ M
          adj_sub := fun {i j} h ↦ by
            have he := (mem_availEdges.mp (hmax.1 s(i, j) h.2)).1
            exact SimpleGraph.mem_edgeFinset.mp he
          edge_vert := fun {i j} h ↦
            Finset.mem_biUnion.mpr ⟨s(i, j), h.2, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left i j)⟩
          symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩ }
      have hIsM : S.IsMatching := by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨e, heM, hie⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hadj := SimpleGraph.mem_edgeFinset.mp (mem_availEdges.mp (hmax.1 s(a, b) heM)).1
          have hne : a ≠ b := hadj.ne
          have hmem : i = a ∨ i = b := Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hie)
          have hex : ∃ j, S.Adj i j := by
            rcases hmem with rfl | rfl
            · exact ⟨b, hne, heM⟩
            · exact ⟨a, hne.symm, Sym2.eq_swap ▸ heM⟩
          rcases hex with ⟨j, hj⟩
          refine ⟨j, hj, fun j' hj' ↦ ?_⟩
          by_contra hne_j
          have heq_e : s(i, j) = s(i, j') := by
            by_contra hne_e
            have hdisj := hmax.2.1 s(i, j) hj.2 s(i, j') hj'.2 hne_e
            exact Finset.disjoint_left.mp hdisj
              (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left i j))
              (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left i j'))
          rcases Sym2.eq_iff.mp heq_e with ⟨_, hjj'⟩ | ⟨hij', _⟩
          · exact hne_j hjj'.symm
          · exact hj'.1 hij'
      have hSupp : S.verts = S.support := by
        ext i
        constructor
        · intro hi
          obtain ⟨j, hj, _⟩ := hIsM hi
          exact ⟨j, hj⟩
        · rintro ⟨j, hj⟩
          exact S.edge_vert hj
      (TableMatching.equivCycleMatching n).symm ⟨S, hIsM, hSupp⟩)
    (fun _ ↦ TableMatching.emptyMatching)

private lemma isUnmatched_edgesToTableMatching_iff {n : ℕ} [NeZero n]
    {M : Finset (Sym2 (Fin n))}
    (hM : M ∈ (greedyMatchingPMF (SimpleGraph.cycleGraph n) Finset.univ).support)
    (i : Fin n) :
    (edgesToTableMatching n M).IsUnmatched i ↔ i ∉ M.biUnion Sym2.toFinset := by
  rw [edgesToTableMatching, dite_eq_left hM, TableMatching.isUnmatched_iff,
    TableMatching.equivCycleMatching_symm_apply_eq_iff]
  simp

/-- The `PMF (TableMatching n)` induced by sequential randomized greedy matching on
`SimpleGraph.cycleGraph n`. -/
noncomputable def cycleGreedyTableMatchingPMF (n : ℕ) [NeZero n] : PMF (TableMatching n) :=
  (greedyMatchingPMF (SimpleGraph.cycleGraph n) Finset.univ).map (edgesToTableMatching n)

/-- Under `cycleGreedyTableMatchingPMF n`, the probability that seat `i` is unmatched equals
`cycleGreedyUnmatchedProb n`. -/
theorem cycleGreedyUnmatchedProb_eq_tableMatching {n : ℕ} [NeZero n] (i : Fin n) :
    cycleGreedyUnmatchedProb n =
      pmfExpect (cycleGreedyTableMatchingPMF n) (fun μ ↦ if μ.IsUnmatched i then 1 else 0) := by
  rw [← greedyVertexUnmatchedProb_cycleGraph_eq i, cycleGreedyTableMatchingPMF]
  exact greedyVertexUnmatchedProb_eq_pmfExpect_map (SimpleGraph.cycleGraph n) Finset.univ i
    (edgesToTableMatching n) (fun μ ↦ μ.IsUnmatched i) fun M hM ↦
      isUnmatched_edgesToTableMatching_iff hM i

/-- Under `cycleGreedyTableMatchingPMF n`, the probability that every seat is matched equals
`cycleGreedyAllMatchedProb n`. -/
theorem cycleGreedyAllMatchedProb_eq_tableMatching (n : ℕ) [NeZero n] :
    cycleGreedyAllMatchedProb n =
      pmfExpect (cycleGreedyTableMatchingPMF n) (fun μ ↦ if μ.IsPerfect then 1 else 0) := by
  unfold cycleGreedyAllMatchedProb
  rw [cycleGreedyTableMatchingPMF]
  refine greedyAllMatchedProb_eq_pmfExpect_map (SimpleGraph.cycleGraph n) Finset.univ
    (edgesToTableMatching n) TableMatching.IsPerfect fun M hM ↦ ?_
  rw [TableMatching.isPerfect_def]
  simp only [isUnmatched_edgesToTableMatching_iff hM, not_not, Finset.subset_iff,
    Finset.mem_univ, forall_true_left]

end PathAndCycle

/-! ### 2. Linear recurrences for `pathGreedyUnmatchedExpected` -/

/-- Symmetry of the subpaths $P_j$ and $P_{m - 2 - j}$ yields
$(m - 1) U_m = 2 \sum_{r = 0}^{m - 2} U_r$ for all $m \ge 2$. -/
theorem mul_pathGreedyUnmatchedExpected_eq_two_mul_sum {m : ℕ} (hm : 2 ≤ m) :
    ((m - 1 : ℕ) : ℝ) * pathGreedyUnmatchedExpected m =
      2 * ∑ r ∈ Finset.range (m - 1), pathGreedyUnmatchedExpected r := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [show k + 2 - 1 = k + 1 by omega, pathGreedyUnmatchedExpected_add_two]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul, Finset.sum_add_distrib]
    have hrefl :
        ∑ j ∈ Finset.range (k + 1), pathGreedyUnmatchedExpected (k - j) =
          ∑ j ∈ Finset.range (k + 1), pathGreedyUnmatchedExpected j :=
      Finset.sum_range_reflect pathGreedyUnmatchedExpected (k + 1)
    rw [hrefl]
    ring

/-- Differencing consecutive cumulative recurrences yields the second-order linear recurrence
$(m - 1) U_m = (m - 2) U_{m - 1} + 2 U_{m - 2}$ for all $m \ge 3$. -/
theorem pathGreedyUnmatchedExpected_recurrence {m : ℕ} (hm : 3 ≤ m) :
    ((m - 1 : ℕ) : ℝ) * pathGreedyUnmatchedExpected m =
      ((m - 2 : ℕ) : ℝ) * pathGreedyUnmatchedExpected (m - 1) +
        2 * pathGreedyUnmatchedExpected (m - 2) := by
  rw [mul_pathGreedyUnmatchedExpected_eq_two_mul_sum (by omega)]
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  conv_lhs => rw [hm1]
  rw [Finset.sum_range_succ, mul_add]
  have hprev := mul_pathGreedyUnmatchedExpected_eq_two_mul_sum (m := m - 1) (by omega)
  rw [show m - 1 - 1 = m - 2 by omega] at hprev
  rw [← hprev]

/-! ### 3. Flory's closed-form formula and repaired Proposition 6 -/

/-- Flory's alternating closed-form formula $\sum_{k=0}^{m-1} (-2)^k (m - k) / k!$ for the
expected number of unmatched vertices on a path $P_m$. -/
@[expose] noncomputable def floryPathFormula (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, ((-2 : ℝ) ^ k * ((m - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ)

@[simp]
theorem floryPathFormula_zero : floryPathFormula 0 = 0 := by
  simp [floryPathFormula]

@[simp]
theorem floryPathFormula_one : floryPathFormula 1 = 1 := by
  simp [floryPathFormula]

/-- Flory's formula vanishes at $m = 2$. -/
theorem floryPathFormula_two : floryPathFormula 2 = 0 := by
  simp only [floryPathFormula, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]

private noncomputable def expNegTwoPartialSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-2 : ℝ) ^ k / (Nat.factorial k : ℝ)

private lemma floryPathFormula_add_one_eq (m : ℕ) :
    floryPathFormula (m + 1) =
      ((m + 1 : ℕ) : ℝ) * expNegTwoPartialSum (m + 1) + 2 * expNegTwoPartialSum m := by
  unfold floryPathFormula expNegTwoPartialSum
  have hsplit :
      ∑ k ∈ Finset.range (m + 1), ((-2 : ℝ) ^ k * ((m + 1 - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ) =
        ∑ k ∈ Finset.range (m + 1),
          (((m + 1 : ℕ) : ℝ) * ((-2 : ℝ) ^ k / (Nat.factorial k : ℝ)) -
            ((-2 : ℝ) ^ k * (k : ℝ)) / (Nat.factorial k : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
    rw [Nat.cast_sub hle]
    ring
  rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htail :
      ∑ k ∈ Finset.range (m + 1), ((-2 : ℝ) ^ k * (k : ℝ)) / (Nat.factorial k : ℝ) =
        -2 * ∑ j ∈ Finset.range m, (-2 : ℝ) ^ j / (Nat.factorial j : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    field_simp [hj1]
  rw [htail]
  ring

private lemma floryPathFormula_recurrence (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * floryPathFormula (m + 3) =
      ((m + 1 : ℕ) : ℝ) * floryPathFormula (m + 2) + 2 * floryPathFormula (m + 1) := by
  rw [floryPathFormula_add_one_eq (m + 2), floryPathFormula_add_one_eq (m + 1),
    floryPathFormula_add_one_eq m]
  have hS1 :
      expNegTwoPartialSum (m + 1) =
        expNegTwoPartialSum m + (-2 : ℝ) ^ m / (Nat.factorial m : ℝ) := by
    simp [expNegTwoPartialSum, Finset.sum_range_succ]
  have hS2 :
      expNegTwoPartialSum (m + 2) =
        expNegTwoPartialSum (m + 1) + (-2 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
    simp [expNegTwoPartialSum, Finset.sum_range_succ]
  have hS3 :
      expNegTwoPartialSum (m + 3) =
        expNegTwoPartialSum (m + 2) + (-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := by
    simp [expNegTwoPartialSum, Finset.sum_range_succ]
  set b : ℝ := (-2 : ℝ) ^ m / (Nat.factorial (m + 1) : ℝ)
  have ht0 : (-2 : ℝ) ^ m / (Nat.factorial m : ℝ) = ((m + 1 : ℕ) : ℝ) * b := by
    dsimp [b]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1]
  have ht1 : (-2 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) = -2 * b := by
    dsimp [b]
    rw [pow_succ']
    ring
  have ht2 :
      ((m + 2 : ℕ) : ℝ) * ((-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)) = 4 * b := by
    dsimp [b]
    rw [Nat.factorial_succ, Nat.cast_mul, show (-2 : ℝ) ^ (m + 2) = 4 * (-2 : ℝ) ^ m by
      rw [pow_succ', pow_succ']; ring]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm2]
  rw [hS3, hS2, hS1, ht0, ht1]
  have hL :
      ((m + 2 : ℕ) : ℝ) *
        (((m + 3 : ℕ) : ℝ) *
            (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b +
              (-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)) +
          2 * (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b)) =
        ((m + 2 : ℕ) : ℝ) *
            (((m + 3 : ℕ) : ℝ) * (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b) +
              2 * (expNegTwoPartialSum m + ((m + 1 : ℕ) : ℝ) * b + -2 * b)) +
          ((m + 3 : ℕ) : ℝ) *
            (((m + 2 : ℕ) : ℝ) * ((-2 : ℝ) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ))) := by
    ring
  rw [hL, ht2]
  push_cast
  ring

/-- For every path length $m$, the expected number of unmatched vertices under randomized greedy
matching equals Flory's alternating sum `floryPathFormula m`. -/
theorem pathGreedyUnmatchedExpected_eq_flory (m : ℕ) :
    pathGreedyUnmatchedExpected m = floryPathFormula m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rcases m with _ | _ | _ | k
      · simp
      · simp
      · rw [pathGreedyUnmatchedExpected_two, floryPathFormula_two]
      · have hrec := pathGreedyUnmatchedExpected_recurrence (m := k + 3) (by omega)
        rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at hrec
        rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ← floryPathFormula_recurrence k] at hrec
        have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hk2 hrec

/-- Repaired Proposition 6: for every circular table of size $n \ge 3$,
the probability $f^*(n)$ that a given person is unmatched under randomized greedy matching is
$(1 / n) \sum_{k=0}^{n-3} (-2)^k (n - 2 - k) / k!$. -/
theorem cycleGreedyUnmatchedProb_eq_flory {n : ℕ} (hn : 3 ≤ n) :
    cycleGreedyUnmatchedProb n =
      (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range (n - 2),
          ((-2 : ℝ) ^ k * ((n - 2 - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ) := by
  rw [cycleGreedyUnmatchedProb_of_three_le hn, pathGreedyUnmatchedExpected_eq_flory,
    floryPathFormula, one_div_mul_eq_div]

/-- The unnormalized expression $\sum_{k=0}^{n-3} (-2)^k (n - 2 - k) / k!$ written in
Proposition 6 (line 400 of `main.tex`), which equals the
expected total number of unmatched people $U_{n-2}$ rather than the per-person probability
$f^*(n) = U_{n-2} / n$. -/
@[expose] noncomputable def unnormalizedRandomFormula (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - 2), ((-2 : ℝ) ^ k * ((n - 2 - k : ℕ) : ℝ)) / (Nat.factorial k : ℝ)

/-- `unnormalizedRandomFormula n` equals `floryPathFormula (n - 2)`. -/
theorem unnormalizedRandomFormula_eq_flory (n : ℕ) :
    unnormalizedRandomFormula n = floryPathFormula (n - 2) := rfl

/-- At $n = 6$, the unnormalized sum in Proposition 6 evaluates to $2 / 3$ (the expected
number of unmatched people at a $6$-person table). -/
theorem unnormalizedRandomFormula_six : unnormalizedRandomFormula 6 = 2 / 3 := by
  rw [unnormalizedRandomFormula_eq_flory, ← pathGreedyUnmatchedExpected_eq_flory]
  exact pathGreedyUnmatchedExpected_four

/-- Counterexample at $n = 6$ showing that `unnormalizedRandomFormula 6 = 2 / 3` differs from the
true per-person unmatched probability `cycleGreedyUnmatchedProb 6 = 1 / 9`. -/
theorem unnormalizedRandomFormula_six_ne_cycleGreedyUnmatchedProb_six :
    unnormalizedRandomFormula 6 ≠ cycleGreedyUnmatchedProb 6 := by
  rw [unnormalizedRandomFormula_six, cycleGreedyUnmatchedProb_six]
  norm_num

/-! ### 4. Asymptotic limit $1 / e^2$ and comparison $1 / 9 < 1 / e^2$ -/

private lemma tendsto_expNegTwoPartialSum :
    Tendsto expNegTwoPartialSum atTop (nhds (Real.exp (-2))) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)).tendsto_sum_nat

private lemma tendsto_ratio_add_one_div_add_three :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds 1) := by
  have hden : Tendsto (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hzero : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (2 : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  rw [sub_zero] at hsub
  refine hsub.congr fun m ↦ ?_
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm3]
  push_cast
  ring

private lemma tendsto_two_div_add_three :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))

/-- As the table size $n \to \infty$, the probability $f^*(n)$ that a given individual is
unmatched under randomized greedy matching converges to $e^{-2} = 1 / e^2$ (line 405). -/
theorem tendsto_cycleGreedyUnmatchedProb :
    Tendsto cycleGreedyUnmatchedProb atTop (nhds (Real.exp (-2))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 3]
  have hrew :
      ∀ m : ℕ,
        cycleGreedyUnmatchedProb (m + 3) =
          (((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * expNegTwoPartialSum (m + 1) +
            ((2 : ℝ) / ((m + 3 : ℕ) : ℝ)) * expNegTwoPartialSum m := by
    intro m
    rw [cycleGreedyUnmatchedProb_of_three_le (by omega), show m + 3 - 2 = m + 1 by omega,
      pathGreedyUnmatchedExpected_eq_flory, floryPathFormula_add_one_eq]
    have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm3]
  simp_rw [hrew]
  have h1 := tendsto_ratio_add_one_div_add_three.mul
    (tendsto_expNegTwoPartialSum.comp (tendsto_add_atTop_nat 1))
  have h2 := tendsto_two_div_add_three.mul tendsto_expNegTwoPartialSum
  simpa using h1.add h2

private lemma exp_neg_two_eq_one_div_exp_two : Real.exp (-2) = 1 / Real.exp 2 := by
  rw [Real.exp_neg, one_div]

private lemma exp_neg_two_eq_inv_exp_one_sq : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
  rw [Real.exp_neg, sq, ← Real.exp_add]
  norm_num

/-- Equivalent form $\lim_{n \to \infty} f^*(n) = 1 / e^2$ matching line 405 of Section 7. -/
theorem tendsto_cycleGreedyUnmatchedProb_one_div_exp_two :
    Tendsto cycleGreedyUnmatchedProb atTop (nhds (1 / Real.exp 2)) := by
  rw [← exp_neg_two_eq_one_div_exp_two]
  exact tendsto_cycleGreedyUnmatchedProb

/-- Equivalent form $\lim_{n \to \infty} f^*(n) = (e^2)^{-1}$. -/
theorem tendsto_cycleGreedyUnmatchedProb_inv_exp_one_sq :
    Tendsto cycleGreedyUnmatchedProb atTop (nhds ((Real.exp 1 ^ 2)⁻¹)) := by
  rw [← exp_neg_two_eq_inv_exp_one_sq]
  exact tendsto_cycleGreedyUnmatchedProb

/-- The limiting unmatched probability under randomized greedy matching exceeds the stable
matching limit $1 / 9$: $1 / 9 < e^{-2}$ (lines 407–408). -/
theorem one_ninth_lt_exp_neg_two : (1 / 9 : ℝ) < Real.exp (-2) := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 < 9 := by
    calc
      Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 3 * 3 := mul_lt_mul'' h1 h1 h0 h0
      _ = 9 := by norm_num
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
  norm_num
  exact h2

/-- Equivalent comparison $1 / 9 < 1 / e^2$ between the limiting unmatched probabilities of
stable matching and randomized greedy matching. -/
theorem one_ninth_lt_one_div_exp_two : (1 / 9 : ℝ) < 1 / Real.exp 2 := by
  rw [← exp_neg_two_eq_one_div_exp_two]
  exact one_ninth_lt_exp_neg_two

end Papers.arxiv_2411_09716
