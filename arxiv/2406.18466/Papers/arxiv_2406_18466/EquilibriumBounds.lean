module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nicholas Day, J. Robert Johnson,
   "Equilibria in a Hypercube Spatial Voting Model", arXiv:2406.18466,
   https://arxiv.org/abs/2406.18466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18466.VoronoiGame

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Equilibrium Uniqueness, Marginal Bounds, and Subcube Thresholds

This module formalizes the core equilibrium conditions of Section 3 of A. Nicholas Day and
J. Robert Johnson, *Equilibria in a Hypercube Spatial Voting Model* (`arXiv:2406.18466v1`):

- **Uniqueness at the majority point**:
  `cubePayoff₁_update_zero_of_eq_one`, `cubePayoff₁_update_one_of_eq_zero`,
  `eq_zero_of_isCubeEquilibrium`, `eq_majorityPoint_of_isCubeEquilibrium`,
  `exists_isCubeEquilibrium_iff_zero`, `exists_isCubeEquilibrium_iff_majorityPoint`,
  `isCubeEquilibrium_zero_iff_isCubeBestResponse`, `isCubeEquilibrium_zero_iff_forall_le`.
- **Global and local marginal bounds**:
  `exists_marginalZeroWeight_lt_odd`, `exists_marginalZeroWeight_lt_even`,
  `isCubeEquilibrium_zero_of_ge_bound`, `isCubeEquilibrium_majorityPoint_of_ge_bound`,
  `isLocalCubeEquilibrium_zero_zero`, `isLocalCubeEquilibrium_zero_of_ge_bound`.
- **Co-dimension $t$ subcube bounds**:
  `subcubeWeight`, `subcubeThreshold`, `subcubeThreshold_one_zero_odd`,
  `subcubeThreshold_one_zero_even`, `subcubeThreshold_three_two_one`,
  `not_cubePayoff₁_gt_half_of_subcubeWeight_ge`,
  `not_cubePayoff₁_gt_half_of_subcubeWeight_ge_odd`,
  `isCubeEquilibrium_zero_of_subcubeWeight_recover`.

## Source correspondence

- **Section 3, Proposition 1 (`\label{weighted-equilibrium}`, lines 136–144)**:
  `eq_zero_of_isCubeEquilibrium` through `isCubeEquilibrium_zero_iff_forall_le`.
- **Section 3, Theorem 2 (`\label{hypercube-mvt1}`, lines 150–203)**:
  `exists_marginalZeroWeight_lt_odd`, `exists_marginalZeroWeight_lt_even`,
  `isCubeEquilibrium_zero_of_ge_bound`, `isCubeEquilibrium_majorityPoint_of_ge_bound`.
- **Section 3, Theorem 3 (`\label{local-mvt}`, lines 216–218)**:
  `isLocalCubeEquilibrium_zero_zero`, `isLocalCubeEquilibrium_zero_of_ge_bound`.
- **Section 3, Theorem 4 (`\label{hypercube-mvt2}`, lines 220–272)**:
  `subcubeWeight` through `isCubeEquilibrium_zero_of_subcubeWeight_recover`.

## Formalization Notes

- **Proof of Theorem 2 (`main.tex` lines 190, 201)**: line 190 writes $\leqslant (3k-2)/4$ instead
  of strict $< (3k-2)/4$, and line 201 writes $3/4 - 1/(2d)$ for even $d$ instead of the theorem
  statement's $3/4 - 1/(4(d-1))$ (refuted for $d = 4$ in `Sharpness.lean`).
- **Theorem 4 boundary $m = t / 2$ (`main.tex` lines 227, 263)**: the statement writes
  $0 \leqslant m \leqslant t/2$, whereas line 263 of the proof invokes strict $m < t/2$
  (`2 * m < t`); at $t = 2m$ with even $k$, the tie-set coefficient exceeds
  $\frac{1}{2}\binom{k}{t}$ (counterexample in `Sharpness.lean`; repaired here by `2 * m < t`, or
  `2 * m ≤ t` for odd $k$).
-/

@[expose] public section

namespace Papers.arxiv_2406_18466

open scoped BigOperators

section GeneralHelpers

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma fin_two_ne_zero_iff (a : Fin 2) : a ≠ 0 ↔ a = 1 := by fin_cases a <;> decide

private lemma fin_two_ne_one_iff (a : Fin 2) : a ≠ 1 ↔ a = 0 := by fin_cases a <;> decide

private lemma hammingDist_eq_add_erase {d : ℕ} (V C : Fin d → Fin 2) (i : Fin d) :
    hammingDist V C = (if V i ≠ C i then 1 else 0) +
      ∑ j ∈ Finset.univ.erase i, (if V j ≠ C j then 1 else 0) := by
  rw [hammingDist, Finset.card_filter]
  exact (Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ if V j ≠ C j then 1 else 0)
    (Finset.mem_univ i)).symm

/-- Splitting a finite sum over `Fin d → Fin 2` across the Voronoi partition induced by `A` and
`B`. -/
theorem sum_cube_partition_voronoi {d : ℕ} (f : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) :
    ∑ V : Fin d → Fin 2, f V = (∑ V ∈ cubeVoronoiCell A B, f V) +
      (∑ V ∈ cubeVoronoiTie A B, f V) + ∑ V ∈ cubeVoronoiCell B A, f V := by
  have h12 := Finset.sum_union (f := f) (disjoint_cubeVoronoiCell A B)
  have hdisj : Disjoint (cubeVoronoiCell A B ∪ cubeVoronoiCell B A) (cubeVoronoiTie A B) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_cubeVoronoiCell_cubeVoronoiTie A B,
      disjoint_cubeVoronoiCell_swap_cubeVoronoiTie A B⟩
  have h12t := Finset.sum_union (f := f) hdisj
  rw [cubeVoronoiCell_union_cubeVoronoiCell_union_cubeVoronoiTie A B] at h12t; linarith

end GeneralHelpers

section WeightedEquilibrium

/-- Moving a single coordinate `i` of `B` from `1` to `0` captures precisely the subcube
`{V | V i = 0}` with no ties, yielding payoff `marginalZeroWeight μ i`. -/
theorem cubePayoff₁_update_zero_of_eq_one {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    {B : Fin d → Fin 2} {i : Fin d} (hBi : B i = 1) :
    cubePayoff₁ μ (Function.update B i 0) B = marginalZeroWeight μ i := by
  let A' := Function.update B i 0
  have hdist : ∀ V : Fin d → Fin 2, (V i = 0 → hammingDist V A' < hammingDist V B) ∧
      (V i = 1 → hammingDist V B < hammingDist V A') := fun V ↦ by
    have hrest : ∑ j ∈ Finset.univ.erase i, (if V j ≠ A' j then 1 else 0) =
        ∑ j ∈ Finset.univ.erase i, (if V j ≠ B j then 1 else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [A', Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hA'i : A' i = 0 := Function.update_self i 0 B
    rw [hammingDist_eq_add_erase V A' i, hammingDist_eq_add_erase V B i, hrest, hA'i, hBi]
    exact ⟨fun h0 ↦ by simp [h0], fun h1 ↦ by simp [h1]⟩
  have hcell : cubeVoronoiCell A' B = Finset.univ.filter fun V : Fin d → Fin 2 ↦ V i = 0 := by
    ext V; simp only [mem_cubeVoronoiCell, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin_two_eq_zero_or_one (V i) with h0 | h1
    · exact iff_of_true ((hdist V).1 h0) h0
    · exact iff_of_false (not_lt.mpr ((hdist V).2 h1).le) (by simp [h1])
  have htie : cubeVoronoiTie A' B = ∅ := by
    ext V; simp only [mem_cubeVoronoiTie, Finset.notMem_empty, iff_false]
    rcases fin_two_eq_zero_or_one (V i) with h0 | h1
    · exact ((hdist V).1 h0).ne
    · exact ((hdist V).2 h1).ne'
  rw [cubePayoff₁_def, hcell, htie, Finset.sum_empty, mul_zero, add_zero, marginalZeroWeight_def]

/-- Moving a single coordinate `i` of `B` from `0` to `1` captures `{V | V i = 1}` with no ties,
yielding payoff `1 - marginalZeroWeight μ i` for any probability distribution `μ`. -/
theorem cubePayoff₁_update_one_of_eq_zero {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {B : Fin d → Fin 2} {i : Fin d} (hBi : B i = 0) :
    cubePayoff₁ μ (Function.update B i 1) B = 1 - marginalZeroWeight μ i := by
  let S : Finset (Fin d) := {i}
  have hflipB : cubeFlip S B i = 1 := by simp [S, hBi]
  have hupd : cubeFlip S (Function.update B i 1) = Function.update (cubeFlip S B) i 0 := by
    ext j; by_cases hji : j = i
    · subst hji; simp [S]
    · simp [S, hji]
  have hpay := cubePayoff₁_comp_cubeFlip (μ ∘ cubeFlip S) S (Function.update B i 1) B
  have hcomp : (μ ∘ cubeFlip S) ∘ cubeFlip S = μ := by ext X; simp [cubeFlip_cubeFlip]
  rw [hcomp, hupd, cubePayoff₁_update_zero_of_eq_one (μ ∘ cubeFlip S) hflipB,
    marginalZeroWeight_comp_cubeFlip hμ S i,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_singleton_self i) h] at hpay
  exact hpay

/-- Equilibria of the hypercube Voronoi game are symmetric in the two players. -/
theorem isCubeEquilibrium_symm {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {A B : Fin d → Fin 2}
    (h : IsCubeEquilibrium μ A B) : IsCubeEquilibrium μ B A := by
  rw [isCubeEquilibrium_iff_forall_le] at h ⊢; exact ⟨h.2, h.1⟩

/-- Symmetry equivalence for `IsCubeEquilibrium`. -/
theorem isCubeEquilibrium_comm {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {A B : Fin d → Fin 2} :
    IsCubeEquilibrium μ A B ↔ IsCubeEquilibrium μ B A :=
  ⟨isCubeEquilibrium_symm, isCubeEquilibrium_symm⟩

/-- In any equilibrium `(A, B)` under a probability distribution `μ`, Player 1's payoff is
`1 / 2`. -/
theorem cubePayoff₁_eq_half_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {A B : Fin d → Fin 2} (heq : IsCubeEquilibrium μ A B) :
    cubePayoff₁ μ A B = 1 / 2 := by
  have h1 : 1 / 2 ≤ cubePayoff₁ μ A B := by simpa [cubePayoff₁_self hμ B] using heq.1 B
  have h2 : 1 / 2 ≤ cubePayoff₂ μ A B := by simpa [cubePayoff₂_self hμ A] using heq.2 A
  linarith [cubePayoff₁_add_cubePayoff₂ hμ A B]

/-- In any equilibrium `(A, B)` under a probability distribution `μ`, Player 2's payoff is
`1 / 2`. -/
theorem cubePayoff₂_eq_half_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {A B : Fin d → Fin 2} (heq : IsCubeEquilibrium μ A B) :
    cubePayoff₂ μ A B = 1 / 2 := by
  rw [cubePayoff₂_eq_swap]
  exact cubePayoff₁_eq_half_of_isCubeEquilibrium hμ (isCubeEquilibrium_symm heq)

private lemma eq_zero_right_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hm : ∀ i, 1 / 2 < marginalZeroWeight μ i)
    {A B : Fin d → Fin 2} (heq : IsCubeEquilibrium μ A B) : B = 0 := by
  by_contra hB; obtain ⟨i, hi⟩ := Function.ne_iff.mp hB
  have hle := heq.1 (Function.update B i 0)
  rw [cubePayoff₁_update_zero_of_eq_one μ ((fin_two_ne_zero_iff (B i)).mp hi),
    cubePayoff₁_eq_half_of_isCubeEquilibrium hμ heq] at hle
  exact (hm i).not_ge hle

/-- If `w_i^0 > 1 / 2` for every coordinate `i`, any equilibrium `(A, B)` must satisfy
`A = 0 ∧ B = 0`. -/
theorem eq_zero_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hm : ∀ i, 1 / 2 < marginalZeroWeight μ i)
    {A B : Fin d → Fin 2} (heq : IsCubeEquilibrium μ A B) : A = 0 ∧ B = 0 :=
  ⟨eq_zero_right_of_isCubeEquilibrium hμ hm (isCubeEquilibrium_symm heq),
    eq_zero_right_of_isCubeEquilibrium hμ hm heq⟩

/-- If no coordinate has marginal zero weight `1 / 2`, any equilibrium `(A, B)` must co-locate
both players at `majorityPoint μ`. -/
theorem eq_majorityPoint_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hneq : ∀ i, marginalZeroWeight μ i ≠ 1 / 2)
    {A B : Fin d → Fin 2} (heq : IsCubeEquilibrium μ A B) :
    A = majorityPoint μ ∧ B = majorityPoint μ := by
  obtain ⟨S, hS, hmaj⟩ := exists_cubeFlip_majorityPoint hμ hneq
  have heq' : IsCubeEquilibrium (μ ∘ cubeFlip S) (cubeFlip S A) (cubeFlip S B) := by
    rwa [isCubeEquilibrium_comp_cubeFlip_iff, cubeFlip_cubeFlip, cubeFlip_cubeFlip]
  obtain ⟨hA', hB'⟩ := eq_zero_of_isCubeEquilibrium (isProbDist_comp_cubeFlip hμ S) hS heq'
  have h0 : cubeFlip S 0 = majorityPoint μ := by rw [← hmaj, cubeFlip_cubeFlip]
  exact ⟨by rw [← cubeFlip_cubeFlip S A, hA', h0], by rw [← cubeFlip_cubeFlip S B, hB', h0]⟩

/-- When `w_i^0 > 1 / 2` for all `i`, an equilibrium exists if and only if `(0, 0)` is an
equilibrium. -/
theorem exists_isCubeEquilibrium_iff_zero {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hm : ∀ i, 1 / 2 < marginalZeroWeight μ i) :
    (∃ A B, IsCubeEquilibrium μ A B) ↔ IsCubeEquilibrium μ 0 0 := by
  refine ⟨fun ⟨A, B, h⟩ ↦ ?_, fun h ↦ ⟨0, 0, h⟩⟩
  obtain ⟨rfl, rfl⟩ := eq_zero_of_isCubeEquilibrium hμ hm h; exact h

/-- When `w_i^0 ≠ 1 / 2` for all `i`, an equilibrium exists if and only if co-locating at
`majorityPoint μ` is an equilibrium. -/
theorem exists_isCubeEquilibrium_iff_majorityPoint {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hneq : ∀ i, marginalZeroWeight μ i ≠ 1 / 2) :
    (∃ A B, IsCubeEquilibrium μ A B) ↔
      IsCubeEquilibrium μ (majorityPoint μ) (majorityPoint μ) := by
  refine ⟨fun ⟨A, B, h⟩ ↦ ?_, fun h ↦ ⟨majorityPoint μ, majorityPoint μ, h⟩⟩
  obtain ⟨rfl, rfl⟩ := eq_majorityPoint_of_isCubeEquilibrium hμ hneq h; exact h

/-- `(0, 0)` is an equilibrium if and only if `0` is a best response to `0`. -/
theorem isCubeEquilibrium_zero_iff_isCubeBestResponse {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} :
    IsCubeEquilibrium μ 0 0 ↔ IsCubeBestResponse μ 0 0 := by
  rw [isCubeEquilibrium_iff_forall_le, isCubeBestResponse_iff, and_self]

/-- For any probability distribution `μ`, `0` is a best response to `0` if and only if every
deviation `X` earns at most `1 / 2`. -/
theorem isCubeBestResponse_zero_iff_forall_le {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    IsCubeBestResponse μ 0 0 ↔ ∀ X : Fin d → Fin 2, cubePayoff₁ μ X 0 ≤ 1 / 2 := by
  simp only [isCubeBestResponse_iff, cubePayoff₁_self hμ]

/-- For any probability distribution `μ`, `(0, 0)` is an equilibrium if and only if every
deviation `X` against `0` earns at most `1 / 2`. -/
theorem isCubeEquilibrium_zero_iff_forall_le {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    IsCubeEquilibrium μ 0 0 ↔ ∀ X : Fin d → Fin 2, cubePayoff₁ μ X 0 ≤ 1 / 2 :=
  isCubeEquilibrium_zero_iff_isCubeBestResponse.trans (isCubeBestResponse_zero_iff_forall_le hμ)

end WeightedEquilibrium

section DoubleCountingAndMVT1

private lemma support_one_sum_marginalZeroWeight {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (X : Fin d → Fin 2) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ X i = 1), marginalZeroWeight μ i =
      ∑ V : Fin d → Fin 2, (((Finset.univ.filter fun i : Fin d ↦ X i = 1).filter
        fun i ↦ V i = 0).card : ℝ) * μ V := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ X i = 1
  calc ∑ i ∈ S, marginalZeroWeight μ i
      = ∑ i ∈ S, ∑ V : Fin d → Fin 2, (if V i = 0 then μ V else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [marginalZeroWeight_def, Finset.sum_filter]
    _ = ∑ V : Fin d → Fin 2, ∑ i ∈ S, (if V i = 0 then μ V else 0) := Finset.sum_comm
    _ = ∑ V : Fin d → Fin 2, ((S.filter fun i ↦ V i = 0).card : ℝ) * μ V :=
        Finset.sum_congr rfl fun V _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma card_support_zero_and_dist {d : ℕ} (X V : Fin d → Fin 2) :
    let S := Finset.univ.filter fun i : Fin d ↦ X i = 1
    let c := (S.filter fun i ↦ V i = 0).card
    let b := (S.filter fun i ↦ V i = 1).card
    let a := (Finset.univ.filter fun i : Fin d ↦ X i = 0 ∧ V i ≠ 0).card
    c + b = hammingNorm X ∧ hammingDist V 0 = a + b ∧ hammingDist V X = a + c := by
  intro S c b a
  have hcb : c + b = hammingNorm X := by
    have hb_eq : S.filter (fun i ↦ V i = 1) = S.filter (fun i ↦ ¬ V i = 0) := by
      ext i; simp [fin_two_ne_zero_iff]
    rw [hammingNorm_eq_card_filter_eq_one]
    change (S.filter (fun i ↦ V i = 0)).card + (S.filter (fun i ↦ V i = 1)).card = S.card
    rw [hb_eq]; exact Finset.card_filter_add_card_filter_not (s := S) (fun i ↦ V i = 0)
  have hV0 : hammingDist V 0 = a + b := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin d ↦ V i ≠ 0) (fun i ↦ X i = 0)
    have ha' : (Finset.univ.filter fun i : Fin d ↦ V i ≠ 0).filter (fun i ↦ X i = 0) =
        Finset.univ.filter fun i : Fin d ↦ X i = 0 ∧ V i ≠ 0 := by ext i; simp [and_comm]
    have hb' : (Finset.univ.filter fun i : Fin d ↦ V i ≠ 0).filter (fun i ↦ ¬ X i = 0) =
        S.filter fun i ↦ V i = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      rw [← ne_eq, fin_two_ne_zero_iff (X i), fin_two_ne_zero_iff (V i)]; exact and_comm
    rw [ha', hb'] at hs; simpa [hammingDist] using hs.symm
  have hVX : hammingDist V X = a + c := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin d ↦ V i ≠ X i) (fun i ↦ X i = 0)
    have ha' : (Finset.univ.filter fun i : Fin d ↦ V i ≠ X i).filter (fun i ↦ X i = 0) =
        Finset.univ.filter fun i : Fin d ↦ X i = 0 ∧ V i ≠ 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [h2] using h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by simpa [h1] using h2, h1⟩⟩
    have hc' : (Finset.univ.filter fun i : Fin d ↦ V i ≠ X i).filter (fun i ↦ ¬ X i = 0) =
        S.filter fun i ↦ V i = 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      rw [← ne_eq, fin_two_ne_zero_iff (X i)]
      exact ⟨fun ⟨hvx, hx⟩ ↦ ⟨hx, (fin_two_ne_one_iff (V i)).mp (hx ▸ hvx)⟩,
        fun ⟨hx, hv⟩ ↦ ⟨by simp [hx, hv], hx⟩⟩
    rw [ha', hc'] at hs; simpa [hammingDist] using hs.symm
  exact ⟨hcb, hV0, hVX⟩

private lemma card_support_zero_lt_half_of_mem_cell {d : ℕ} {X V : Fin d → Fin 2}
    (hV : V ∈ cubeVoronoiCell X 0) :
    2 * ((Finset.univ.filter fun i : Fin d ↦ X i = 1).filter fun i ↦ V i = 0).card <
      hammingNorm X := by
  have h := card_support_zero_and_dist X V; rw [mem_cubeVoronoiCell] at hV; omega

private lemma two_mul_card_support_zero_eq_of_mem_tie {d : ℕ} {X V : Fin d → Fin 2}
    (hV : V ∈ cubeVoronoiTie 0 X) :
    2 * ((Finset.univ.filter fun i : Fin d ↦ X i = 1).filter fun i ↦ V i = 0).card =
      hammingNorm X := by
  have h := card_support_zero_and_dist X V; rw [mem_cubeVoronoiTie] at hV; omega

private lemma cubeVoronoiTie_zero_eq_empty_of_odd {d : ℕ} {X : Fin d → Fin 2}
    (hodd : Odd (hammingNorm X)) : cubeVoronoiTie 0 X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro V hV; have h := two_mul_card_support_zero_eq_of_mem_tie hV; rcases hodd with ⟨r, hr⟩; omega

private lemma sum_filter_le_of_forall_ge {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    {S : Finset (Fin d)} (X : Fin d → Fin 2) {b : ℝ}
    (hS : S = Finset.univ.filter fun i : Fin d ↦ X i = 1)
    (hge : ∀ i, X i = 1 → b ≤ marginalZeroWeight μ i) :
    (S.card : ℝ) * b ≤ ∑ i ∈ S, marginalZeroWeight μ i := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  subst hS
  exact Finset.sum_le_sum fun i hi ↦ hge i (Finset.mem_filter.mp hi).2

/-- If `hammingNorm X` is positive and odd and `1 / 2 < cubePayoff₁ μ X 0`, then some coordinate
`i` with `X i = 1` satisfies `marginalZeroWeight μ i < 3 / 4 - 1 / (4 * (hammingNorm X : ℝ))`. -/
theorem exists_marginalZeroWeight_lt_odd {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin d → Fin 2} (hpos : 0 < hammingNorm X)
    (hodd : Odd (hammingNorm X)) (hpay : 1 / 2 < cubePayoff₁ μ X 0) :
    ∃ i : Fin d, X i = 1 ∧ marginalZeroWeight μ i < 3 / 4 - 1 / (4 * (hammingNorm X : ℝ)) := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ X i = 1
  let c : (Fin d → Fin 2) → ℕ := fun V ↦ (S.filter fun i ↦ V i = 0).card
  have hScard : S.card = hammingNorm X := (hammingNorm_eq_card_filter_eq_one X).symm
  have htie_empty : cubeVoronoiTie 0 X = ∅ := cubeVoronoiTie_zero_eq_empty_of_odd hodd
  let x₁ : ℝ := ∑ V ∈ cubeVoronoiCell 0 X, μ V; let x₃ : ℝ := ∑ V ∈ cubeVoronoiCell X 0, μ V
  have hx_sum : x₁ + x₃ = 1 := by
    have hp := sum_cube_partition_voronoi μ 0 X
    rw [htie_empty, Finset.sum_empty, add_zero, hμ.sum_eq_one] at hp; exact hp.symm
  have hx₃ : cubePayoff₁ μ X 0 = x₃ := by
    rw [cubePayoff₁_def, cubeVoronoiTie_comm, htie_empty, Finset.sum_empty, mul_zero, add_zero]
  rcases hodd with ⟨r, hr⟩
  have hpart := sum_cube_partition_voronoi (fun V ↦ (c V : ℝ) * μ V) 0 X
  rw [htie_empty, Finset.sum_empty, add_zero] at hpart
  have h1_le : ∑ V ∈ cubeVoronoiCell 0 X, (c V : ℝ) * μ V ≤ (hammingNorm X : ℝ) * x₁ :=
    (Finset.sum_le_sum fun V _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_filter_le _ _).trans hScard.le)) (hμ.nonneg V)).trans_eq
      (Finset.mul_sum _ _ _).symm
  have h3_le : ∑ V ∈ cubeVoronoiCell X 0, (c V : ℝ) * μ V ≤ (r : ℝ) * x₃ :=
    (Finset.sum_le_sum fun V hV ↦ by
      have hclt := card_support_zero_lt_half_of_mem_cell hV
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by dsimp only [c, S]; omega : c V ≤ r)) (hμ.nonneg V)).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hsum_lt : ∑ i ∈ S, marginalZeroWeight μ i < (3 * (hammingNorm X : ℝ) - 1) / 4 := by
    rw [support_one_sum_marginalZeroWeight, hpart]
    have hk_cast : (hammingNorm X : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
    have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hx₁_lt : x₁ < 1 / 2 := by linarith
    have hstep : (r : ℝ) + ((r : ℝ) + 1) * x₁ < (r : ℝ) + ((r : ℝ) + 1) * (1 / 2) := by nlinarith
    have hlin : (hammingNorm X : ℝ) * x₁ + (r : ℝ) * x₃ = (r : ℝ) + ((r : ℝ) + 1) * x₁ := by
      rw [show x₃ = 1 - x₁ by linarith, hk_cast]; ring
    have hrhs : (r : ℝ) + ((r : ℝ) + 1) * (1 / 2) = (3 * (hammingNorm X : ℝ) - 1) / 4 := by
      rw [hk_cast]; ring
    linarith
  by_contra hnot; push Not at hnot
  have hk_ne : (hammingNorm X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hlo := sum_filter_le_of_forall_ge μ X rfl hnot
  rw [show (3 * (hammingNorm X : ℝ) - 1) / 4 =
      (S.card : ℝ) * (3 / 4 - 1 / (4 * (hammingNorm X : ℝ))) by rw [hScard]; field_simp] at hsum_lt
  linarith

/-- If `hammingNorm X` is positive and even and `1 / 2 < cubePayoff₁ μ X 0`, then some coordinate
`i` with `X i = 1` satisfies `marginalZeroWeight μ i < 3 / 4 - 1 / (2 * (hammingNorm X : ℝ))`. -/
theorem exists_marginalZeroWeight_lt_even {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin d → Fin 2} (hpos : 0 < hammingNorm X)
    (heven : Even (hammingNorm X)) (hpay : 1 / 2 < cubePayoff₁ μ X 0) :
    ∃ i : Fin d, X i = 1 ∧ marginalZeroWeight μ i < 3 / 4 - 1 / (2 * (hammingNorm X : ℝ)) := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ X i = 1
  let c : (Fin d → Fin 2) → ℕ := fun V ↦ (S.filter fun i ↦ V i = 0).card
  have hScard : S.card = hammingNorm X := (hammingNorm_eq_card_filter_eq_one X).symm
  let x₁ : ℝ := ∑ V ∈ cubeVoronoiCell 0 X, μ V
  let x₂ : ℝ := ∑ V ∈ cubeVoronoiTie 0 X, μ V
  let x₃ : ℝ := ∑ V ∈ cubeVoronoiCell X 0, μ V
  have hx₂_nonneg : 0 ≤ x₂ := Finset.sum_nonneg fun V _ ↦ hμ.nonneg V
  have hx_sum : x₁ + x₂ + x₃ = 1 :=
    (sum_cube_partition_voronoi μ 0 X).symm.trans hμ.sum_eq_one
  have hx₃ : cubePayoff₁ μ X 0 = x₃ + (1 / 2 : ℝ) * x₂ := by
    rw [cubePayoff₁_def, cubeVoronoiTie_comm]
  rcases heven with ⟨r, hr⟩; have hr_ge : 1 ≤ r := by omega
  have hpart := sum_cube_partition_voronoi (fun V ↦ (c V : ℝ) * μ V) 0 X
  have h1_le : ∑ V ∈ cubeVoronoiCell 0 X, (c V : ℝ) * μ V ≤ (hammingNorm X : ℝ) * x₁ :=
    (Finset.sum_le_sum fun V _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_filter_le _ _).trans hScard.le)) (hμ.nonneg V)).trans_eq
      (Finset.mul_sum _ _ _).symm
  have h2_eq : ∑ V ∈ cubeVoronoiTie 0 X, (c V : ℝ) * μ V = (r : ℝ) * x₂ :=
    (Finset.sum_congr rfl fun V hV ↦ by
      have hceq := two_mul_card_support_zero_eq_of_mem_tie hV
      rw [show c V = r by dsimp only [c, S]; omega]).trans (Finset.mul_sum _ _ _).symm
  have h3_le : ∑ V ∈ cubeVoronoiCell X 0, (c V : ℝ) * μ V ≤ ((r : ℝ) - 1) * x₃ :=
    (Finset.sum_le_sum fun V hV ↦ by
      have hclt := card_support_zero_lt_half_of_mem_cell hV
      have hcast : (c V : ℝ) ≤ (r : ℝ) - 1 := by
        have := Nat.cast_le (α := ℝ).mpr (by dsimp only [c, S]; omega : c V ≤ r - 1)
        rwa [Nat.cast_sub hr_ge, Nat.cast_one] at this
      exact mul_le_mul_of_nonneg_right hcast (hμ.nonneg V)).trans_eq (Finset.mul_sum _ _ _).symm
  have hsum_lt : ∑ i ∈ S, marginalZeroWeight μ i < (3 * (hammingNorm X : ℝ) - 2) / 4 := by
    rw [support_one_sum_marginalZeroWeight, hpart]
    have hk_cast : (hammingNorm X : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
    have hr1_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_ge; linarith
    have hnonneg : 0 ≤ (((r : ℝ) - 1) / 2) * x₂ := by positivity
    have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hx_lt : x₁ + x₂ / 2 < 1 / 2 := by linarith
    have hstep : ((r : ℝ) - 1) + ((r : ℝ) + 1) * (x₁ + x₂ / 2) <
        ((r : ℝ) - 1) + ((r : ℝ) + 1) * (1 / 2) := by nlinarith
    have hdiff : ((r : ℝ) - 1) + ((r : ℝ) + 1) * (x₁ + x₂ / 2) -
        ((hammingNorm X : ℝ) * x₁ + (r : ℝ) * x₂ + ((r : ℝ) - 1) * x₃) =
        (((r : ℝ) - 1) / 2) * x₂ := by rw [show x₃ = 1 - x₁ - x₂ by linarith, hk_cast]; ring
    have hrhs : ((r : ℝ) - 1) + ((r : ℝ) + 1) * (1 / 2) = (3 * (hammingNorm X : ℝ) - 2) / 4 := by
      rw [hk_cast]; ring
    linarith
  by_contra hnot; push Not at hnot
  have hk_ne : (hammingNorm X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hlo := sum_filter_le_of_forall_ge μ X rfl hnot
  rw [show (3 * (hammingNorm X : ℝ) - 2) / 4 =
      (S.card : ℝ) * (3 / 4 - 1 / (2 * (hammingNorm X : ℝ))) by
    rw [hScard]; field_simp; ring] at hsum_lt
  linarith

private lemma mvt1_bound_even_k {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    (Odd d → 3 / 4 - 1 / (2 * (k : ℝ)) ≤ 3 / 4 - 1 / (4 * (d : ℝ))) ∧
    (Even d → 3 / 4 - 1 / (2 * (k : ℝ)) ≤ 3 / 4 - 1 / (4 * ((d : ℝ) - 1))) := by
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hkd' : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hkd
  refine ⟨fun _ ↦ by
      have := one_div_le_one_div_of_le h2k_pos (by linarith : 2 * (k : ℝ) ≤ 4 * (d : ℝ)); linarith,
    fun _ ↦ by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hk2.trans hkd)
      have := one_div_le_one_div_of_le h2k_pos (by linarith : 2 * (k : ℝ) ≤ 4 * ((d : ℝ) - 1))
      linarith⟩

private lemma mvt1_bound_odd_k {d k : ℕ} (hk_pos : 0 < k) (hk_odd : Odd k) (hkd : k ≤ d) :
    (Odd d → 3 / 4 - 1 / (4 * (k : ℝ)) ≤ 3 / 4 - 1 / (4 * (d : ℝ))) ∧
    (Even d → 3 / 4 - 1 / (4 * (k : ℝ)) ≤ 3 / 4 - 1 / (4 * ((d : ℝ) - 1))) := by
  have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
  refine ⟨fun _ ↦ by
      have := one_div_le_one_div_of_le h4k_pos (by gcongr : 4 * (k : ℝ) ≤ 4 * (d : ℝ)); linarith,
    fun hd_even ↦ by
      have hlt_d : k < d :=
        lt_of_le_of_ne hkd fun hEq ↦ (Nat.not_odd_iff_even.mpr hd_even) (hEq ▸ hk_odd)
      have hcast : (k : ℝ) ≤ (d : ℝ) - 1 := by
        have := Nat.cast_le (α := ℝ).mpr (by omega : k ≤ d - 1)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have := one_div_le_one_div_of_le h4k_pos (by linarith : 4 * (k : ℝ) ≤ 4 * ((d : ℝ) - 1))
      linarith⟩

private lemma mvt1_dim_bound_of_ge {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hodd : Odd d → ∀ i : Fin d, 3 / 4 - 1 / (4 * (d : ℝ)) ≤ marginalZeroWeight μ i)
    (heven : Even d → ∀ i : Fin d, 3 / 4 - 1 / (4 * ((d : ℝ) - 1)) ≤ marginalZeroWeight μ i)
    {k : ℕ} (hk_pos : 0 < k) (hkd : k ≤ d) (i : Fin d) :
    (Even k → 3 / 4 - 1 / (2 * (k : ℝ)) ≤ marginalZeroWeight μ i) ∧
    (Odd k → 3 / 4 - 1 / (4 * (k : ℝ)) ≤ marginalZeroWeight μ i) := by
  refine ⟨fun hk_even ↦ ?_, fun hk_odd ↦ ?_⟩
  · have hm := mvt1_bound_even_k (by rcases hk_even with ⟨r, hr⟩; omega) hkd
    rcases Nat.even_or_odd d with hd | hd <;>
      [linarith [hm.2 hd, heven hd i]; linarith [hm.1 hd, hodd hd i]]
  · have hm := mvt1_bound_odd_k hk_pos hk_odd hkd
    rcases Nat.even_or_odd d with hd | hd <;>
      [linarith [hm.2 hd, heven hd i]; linarith [hm.1 hd, hodd hd i]]

/-- **Hypercube Median Voter Theorem**: if `w_i^0 ≥ 3 / 4 - 1 / (4 * d)` when `d` is odd and
`w_i^0 ≥ 3 / 4 - 1 / (4 * (d - 1))` when `d` is even, then `(0, 0)` is an equilibrium. -/
theorem isCubeEquilibrium_zero_of_ge_bound {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ)
    (hodd : Odd d → ∀ i : Fin d, 3 / 4 - 1 / (4 * (d : ℝ)) ≤ marginalZeroWeight μ i)
    (heven : Even d → ∀ i : Fin d, 3 / 4 - 1 / (4 * ((d : ℝ) - 1)) ≤ marginalZeroWeight μ i) :
    IsCubeEquilibrium μ 0 0 := by
  rw [isCubeEquilibrium_zero_iff_forall_le hμ]; intro X; by_contra hlt; push Not at hlt
  have hX0 : X ≠ 0 := fun h0 ↦ by subst h0; rw [cubePayoff₁_self hμ] at hlt; exact lt_irrefl _ hlt
  have hpos : 0 < hammingNorm X := hammingNorm_pos_iff.mpr hX0
  have hle_d : hammingNorm X ≤ d := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  rcases Nat.even_or_odd (hammingNorm X) with hXk_even | hXk_odd
  · obtain ⟨i, _, hi⟩ := exists_marginalZeroWeight_lt_even hμ hpos hXk_even hlt
    linarith [(mvt1_dim_bound_of_ge hodd heven hpos hle_d i).1 hXk_even]
  · obtain ⟨i, _, hi⟩ := exists_marginalZeroWeight_lt_odd hμ hpos hXk_odd hlt
    linarith [(mvt1_dim_bound_of_ge hodd heven hpos hle_d i).2 hXk_odd]

/-- Majority-point form of the Hypercube Median Voter Theorem: if for every coordinate `i`, the
majority share `max (w_i^0) (1 - w_i^0)` satisfies the dimension-dependent lower bound, then
co-locating at `majorityPoint μ` is an equilibrium. -/
theorem isCubeEquilibrium_majorityPoint_of_ge_bound {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ)
    (hodd : Odd d → ∀ i : Fin d,
      3 / 4 - 1 / (4 * (d : ℝ)) ≤ max (marginalZeroWeight μ i) (1 - marginalZeroWeight μ i))
    (heven : Even d → ∀ i : Fin d,
      3 / 4 - 1 / (4 * ((d : ℝ) - 1)) ≤
        max (marginalZeroWeight μ i) (1 - marginalZeroWeight μ i)) :
    IsCubeEquilibrium μ (majorityPoint μ) (majorityPoint μ) := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ marginalZeroWeight μ i ≤ 1 / 2
  have hmaj : cubeFlip S (majorityPoint μ) = 0 := by
    ext i; by_cases hi : marginalZeroWeight μ i ≤ 1 / 2
    · simp only [cubeFlip_apply, S, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte,
        (majorityPoint_eq_one_iff μ i).mpr hi]; simp
    · simp only [cubeFlip_apply, S, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte,
        (majorityPoint_eq_zero_iff μ i).mpr (lt_of_not_ge hi)]; rfl
  have hflip_w : ∀ i : Fin d, marginalZeroWeight (μ ∘ cubeFlip S) i =
      max (marginalZeroWeight μ i) (1 - marginalZeroWeight μ i) := fun i ↦ by
    rw [marginalZeroWeight_comp_cubeFlip hμ S i]
    by_cases hi : marginalZeroWeight μ i ≤ 1 / 2
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte]
      exact (max_eq_right (by linarith)).symm
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
  have heq0 : IsCubeEquilibrium (μ ∘ cubeFlip S) 0 0 :=
    isCubeEquilibrium_zero_of_ge_bound (isProbDist_comp_cubeFlip hμ S)
      (fun hd i ↦ by rw [hflip_w i]; exact hodd hd i)
      (fun hd i ↦ by rw [hflip_w i]; exact heven hd i)
  rw [← hmaj, isCubeEquilibrium_comp_cubeFlip_iff, cubeFlip_cubeFlip] at heq0; exact heq0

/-- Every configuration `(0, 0)` is unconditionally a `0`-local equilibrium. -/
theorem isLocalCubeEquilibrium_zero_zero {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) :
    IsLocalCubeEquilibrium μ 0 0 0 := by
  rw [isLocalCubeEquilibrium_iff_forall_le]
  refine ⟨fun A' hdist ↦ ?_, fun B' hdist ↦ ?_⟩ <;>
    (rw [hammingDist_comm] at hdist
     have h0 := eq_of_hammingDist_eq_zero (Nat.eq_zero_of_le_zero hdist); subst h0; rfl)

/-- Local Median Voter Theorem: if for `0 < k` we have `w_i^0 ≥ 3 / 4 - 1 / (4 * k)` for every
`i : Fin d`, then `(0, 0)` is a `k`-local equilibrium. -/
theorem isLocalCubeEquilibrium_zero_of_ge_bound {d k : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ)
    (hbound : 0 < k → ∀ i : Fin d, 3 / 4 - 1 / (4 * (k : ℝ)) ≤ marginalZeroWeight μ i) :
    IsLocalCubeEquilibrium μ k 0 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact isLocalCubeEquilibrium_zero_zero μ
  have hstep : ∀ X : Fin d → Fin 2, hammingDist 0 X ≤ k → cubePayoff₁ μ X 0 ≤ 1 / 2 := by
    intro X hdist; by_contra hlt; push Not at hlt
    have hX0 : X ≠ 0 := fun h0 ↦ by subst h0; rw [cubePayoff₁_self hμ] at hlt; exact lt_irrefl _ hlt
    have hpos : 0 < hammingNorm X := hammingNorm_pos_iff.mpr hX0
    have hnorm_le : hammingNorm X ≤ k := by simpa [hammingDist_zero_left] using hdist
    rcases Nat.even_or_odd (hammingNorm X) with hXk_even | hXk_odd
    · obtain ⟨i, _, hi⟩ := exists_marginalZeroWeight_lt_even hμ hpos hXk_even hlt
      have h2m_pos : (0 : ℝ) < 2 * (hammingNorm X : ℝ) := by positivity
      have hcmp : 2 * (hammingNorm X : ℝ) ≤ 4 * (k : ℝ) := by
        have : (hammingNorm X : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnorm_le; linarith
      linarith [hbound hk_pos i, one_div_le_one_div_of_le h2m_pos hcmp]
    · obtain ⟨i, _, hi⟩ := exists_marginalZeroWeight_lt_odd hμ hpos hXk_odd hlt
      have h4m_pos : (0 : ℝ) < 4 * (hammingNorm X : ℝ) := by positivity
      have hinv : 1 / (4 * (k : ℝ)) ≤ 1 / (4 * (hammingNorm X : ℝ)) :=
        one_div_le_one_div_of_le h4m_pos (by gcongr)
      linarith [hbound hk_pos i]
  rw [isLocalCubeEquilibrium_iff_forall_le]; simp only [cubePayoff₁_self hμ]; exact ⟨hstep, hstep⟩

end DoubleCountingAndMVT1

section SubcubeWeightsAndMVT2

/-- The co-dimension `t` subcube weight `w_I^m` of vertices `X ∈ Q_d` having at most `m` ones on
the coordinate set `I`. -/
def subcubeWeight {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (I : Finset (Fin d)) (m : ℕ) : ℝ :=
  ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ (I.filter fun i ↦ X i = 1).card ≤ m), μ X

/-- Definitional expansion of `subcubeWeight`. -/
theorem subcubeWeight_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (I : Finset (Fin d)) (m : ℕ) :
    subcubeWeight μ I m =
      ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ (I.filter fun i ↦ X i = 1).card ≤ m),
        μ X := rfl

/-- `subcubeWeight` is nonnegative for any probability distribution. -/
theorem subcubeWeight_nonneg {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (I : Finset (Fin d)) (m : ℕ) :
    0 ≤ subcubeWeight μ I m := Finset.sum_nonneg fun X _ ↦ hμ.nonneg X

/-- `subcubeWeight` is at most `1` for any probability distribution. -/
theorem subcubeWeight_le_one {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (I : Finset (Fin d)) (m : ℕ) :
    subcubeWeight μ I m ≤ 1 := by
  rw [subcubeWeight_def, ← hμ.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun X _ _ ↦ hμ.nonneg X

/-- For a singleton coordinate set `{i}` and `m = 0`, `subcubeWeight μ {i} 0` equals
`marginalZeroWeight μ i`. -/
@[simp]
theorem subcubeWeight_singleton_zero {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (i : Fin d) :
    subcubeWeight μ {i} 0 = marginalZeroWeight μ i := by
  rw [subcubeWeight_def, marginalZeroWeight_def]; congr 1; ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_singleton, forall_eq]
  exact fin_two_ne_one_iff (X i)

/-- The combinatorial threshold `subcubeThreshold k t m` appearing in the subcube equilibrium
condition. -/
noncomputable def subcubeThreshold (k t m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 + (∑ i ∈ Finset.range (m + 1),
    (((k - 1) / 2).choose (t - i) * ((k + 2) / 2).choose i : ℕ) : ℝ) / (k.choose t : ℝ))

/-- Definitional expansion of `subcubeThreshold`. -/
theorem subcubeThreshold_def (k t m : ℕ) :
    subcubeThreshold k t m = (1 / 2 : ℝ) * (1 + (∑ i ∈ Finset.range (m + 1),
      (((k - 1) / 2).choose (t - i) * ((k + 2) / 2).choose i : ℕ) : ℝ) / (k.choose t : ℝ)) :=
  rfl

/-- At `t = 1, m = 0` and odd `k`, `subcubeThreshold k 1 0 = 3 / 4 - 1 / (4 * k)`. -/
theorem subcubeThreshold_one_zero_odd {k : ℕ} (hk : Odd k) :
    subcubeThreshold k 1 0 = 3 / 4 - 1 / (4 * (k : ℝ)) := by
  rcases hk with ⟨r, rfl⟩
  have h1 : (2 * r + 1 - 1) / 2 = r := by omega
  have h2 : (2 * r + 1 + 2) / 2 = r + 1 := by omega
  have hkne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  rw [subcubeThreshold_def, show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one]
  simp only [tsub_zero, Nat.choose_zero_right, mul_one, Nat.choose_one_right, h1, h2]
  push_cast; field_simp; ring

/-- At `t = 1, m = 0` and positive even `k`, `subcubeThreshold k 1 0 = 3 / 4 - 1 / (2 * k)`. -/
theorem subcubeThreshold_one_zero_even {k : ℕ} (hk : Even k) (hk0 : 0 < k) :
    subcubeThreshold k 1 0 = 3 / 4 - 1 / (2 * (k : ℝ)) := by
  rcases hk with ⟨r, hr⟩; have hr1 : 1 ≤ r := by omega
  have h1 : (k - 1) / 2 = r - 1 := by omega
  have h2 : (k + 2) / 2 = r + 1 := by omega
  rw [subcubeThreshold_def, show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one]
  simp only [tsub_zero, Nat.choose_zero_right, mul_one, Nat.choose_one_right, h1, h2]
  have hk_cast : (k : ℝ) = 2 * (r : ℝ) := by rw [show k = 2 * r by omega]; push_cast; ring
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hr1, Nat.cast_one, hk_cast]; field_simp; ring

/-- Exact numerical value `subcubeThreshold 3 2 1 = 5 / 6`. -/
theorem subcubeThreshold_three_two_one : subcubeThreshold 3 2 1 = 5 / 6 := by
  rw [subcubeThreshold_def]; norm_num [Finset.sum_range_succ, Nat.choose]

private lemma card_powersetCard_filter_inter_le {α : Type*} [DecidableEq α]
    {S A B : Finset α} (hdisj : Disjoint A B) (hunion : A ∪ B = S) {t m : ℕ} (hmt : m ≤ t) :
    ((S.powersetCard t).filter fun I ↦ (I ∩ B).card ≤ m).card =
      ∑ i ∈ Finset.range (m + 1), A.card.choose (t - i) * B.card.choose i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun I : Finset α ↦ (I ∩ B).card)
    (t := Finset.range (m + 1)) fun I hI ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hI).2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); have hit : i ≤ t := him.trans hmt
  have hflt : ((S.powersetCard t).filter fun I ↦ (I ∩ B).card ≤ m).filter
      (fun I ↦ (I ∩ B).card = i) = (S.powersetCard t).filter fun I ↦ (I ∩ B).card = i := by
    ext I; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hI, _⟩, hc⟩ ↦ ⟨hI, hc⟩, fun ⟨hI, hc⟩ ↦ ⟨⟨hI, hc ▸ him⟩, hc⟩⟩
  rw [hflt, ← Finset.card_powersetCard (t - i) A, ← Finset.card_powersetCard i B,
    ← Finset.card_product]
  refine Finset.card_bij (fun I _ ↦ (I ∩ A, I ∩ B)) (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hI
    have hsplit : I = (I ∩ A) ∪ (I ∩ B) := by
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hI.1.1]
    have hcs : (I ∩ A).card + (I ∩ B).card = t := by
      rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right), ← hsplit, hI.1.2]
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]; dsimp only
    exact ⟨⟨Finset.inter_subset_right, by omega⟩, ⟨Finset.inter_subset_right, hI.2⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hI₁ hI₂
    obtain ⟨hA, hB⟩ := Prod.ext_iff.mp heq; dsimp only at hA hB
    rw [show I₁ = (I₁ ∩ A) ∪ (I₁ ∩ B) from by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hI₁.1.1],
      show I₂ = (I₂ ∩ A) ∪ (I₂ ∩ B) from by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hI₂.1.1], hA, hB]
  · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hpA, hcard1⟩, ⟨hpB, hcard2⟩⟩
    have hIA : (p.1 ∪ p.2) ∩ A = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hpA,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hpB), Finset.union_empty]
    have hIB : (p.1 ∪ p.2) ∩ B = p.2 := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hpA), Finset.empty_union,
        Finset.inter_eq_left.mpr hpB]
    refine ⟨p.1 ∪ p.2, ?_, Prod.ext hIA hIB⟩; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    have hsubS : p.1 ∪ p.2 ⊆ S := by
      rw [← hunion]; exact Finset.union_subset (hpA.trans Finset.subset_union_left)
        (hpB.trans Finset.subset_union_right)
    have hcu : (p.1 ∪ p.2).card = t := by
      rw [Finset.card_union_of_disjoint (hdisj.mono hpA hpB), hcard1, hcard2]; omega
    exact ⟨⟨hsubS, hcu⟩, by rw [hIB, hcard2]⟩

private lemma fin_split_card_lt {k z : ℕ} (hz : z ≤ k) :
    (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < z).card = z := by
  have himg : (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < z) = (Finset.range z).attach.image
      fun x ↦ (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hz⟩ : Fin k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hj ↦ ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨x, hx, hxj⟩ ↦ by subst hxj; exact hx⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)]; simp

private lemma subcubeCombo_fin_spec {k t m z : ℕ} (hz : z ≤ k) (hmt : m ≤ t) :
    ∑ i ∈ Finset.range (m + 1), z.choose (t - i) * (k - z).choose i =
      (((Finset.univ : Finset (Fin k)).powersetCard t).filter
        fun I ↦ (I ∩ Finset.univ.filter (fun j : Fin k ↦ z ≤ (j : ℕ))).card ≤ m).card := by
  let A : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < z
  let B : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ z ≤ (j : ℕ)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun j _ hlt hle ↦ by omega
  have hunion : A ∪ B = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      A, B]; omega
  have hAcard : A.card = z := fin_split_card_lt hz
  have hBcard : B.card = k - z := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hAcard] at hc; omega
  have hLHS : ∑ i ∈ Finset.range (m + 1), z.choose (t - i) * (k - z).choose i =
      ∑ i ∈ Finset.range (m + 1), A.card.choose (t - i) * B.card.choose i := by rw [hAcard, hBcard]
  exact hLHS.trans (card_powersetCard_filter_inter_le hdisj hunion hmt).symm

private lemma subcubeCombo_mono_left {k t m z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) (hzk : z₂ ≤ k)
    (hmt : m ≤ t) :
    ∑ i ∈ Finset.range (m + 1), z₁.choose (t - i) * (k - z₁).choose i ≤
      ∑ i ∈ Finset.range (m + 1), z₂.choose (t - i) * (k - z₂).choose i := by
  rw [subcubeCombo_fin_spec (hz.trans hzk) hmt, subcubeCombo_fin_spec hzk hmt]
  refine Finset.card_le_card fun I hI ↦ ?_; simp only [Finset.mem_filter] at hI ⊢
  refine ⟨hI.1, le_trans (Finset.card_le_card fun j hj ↦ ?_) hI.2⟩
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hz.trans hj.2⟩

private lemma subcubeCombo_lt_choose {k t m : ℕ} (htpos : 1 ≤ t) (hm : 2 * m ≤ t) (htk : t ≤ k) :
    ∑ i ∈ Finset.range (m + 1), ((k - 1) / 2).choose (t - i) * ((k + 2) / 2).choose i <
      k.choose t := by
  have hkpos : 1 ≤ k := htpos.trans htk; let z₀ : ℕ := (k - 1) / 2
  let A : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < z₀
  let B : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ z₀ ≤ (j : ℕ)
  have hAcard : A.card = z₀ := fin_split_card_lt (by omega)
  have hBcard : B.card = (k + 2) / 2 := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun j _ hlt hle ↦ by omega
    have hunion : A ∪ B = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        A, B]; omega
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hAcard] at hc; omega
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun j _ hlt hle ↦ by omega
  have hk_card : ((Finset.univ : Finset (Fin k)).powersetCard t).card = k.choose t := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [show ((k + 2) / 2) = k - z₀ by omega, subcubeCombo_fin_spec (by omega) (by omega),
    ← hk_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  obtain ⟨s₁, hs₁B, hs₁card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right t B.card)
  obtain ⟨s₂, hs₂A, hs₂card⟩ := Finset.exists_subset_card_eq
    (by rw [hAcard, hBcard]; omega : t - min t B.card ≤ A.card)
  have hIcard : (s₁ ∪ s₂).card = t := by
    rw [Finset.card_union_of_disjoint (hdisj.mono hs₂A hs₁B).symm, hs₁card, hs₂card]
    exact Nat.add_sub_cancel' (Nat.min_le_left t B.card)
  have hIB : (s₁ ∪ s₂) ∩ B = s₁ := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs₁B,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hs₂A), Finset.union_empty]
  have hm_lt : m < ((s₁ ∪ s₂) ∩ B).card := by rw [hIB, hs₁card, hBcard]; omega
  intro heq
  have hImem : s₁ ∪ s₂ ∈ (Finset.univ : Finset (Fin k)).powersetCard t :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩
  rw [← heq] at hImem; exact hm_lt.not_ge (Finset.mem_filter.mp hImem).2

private lemma two_mul_subcubeCombo_tie_le {k t m : ℕ} (heven : Even k) (hm : 2 * m < t) :
    2 * ∑ i ∈ Finset.range (m + 1), (k / 2).choose (t - i) * (k / 2).choose i ≤ k.choose t := by
  rcases heven with ⟨a, ha⟩
  rw [show k / 2 = a by omega, show k = a + a by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a.choose i * a.choose j) t]
  let g : ℕ → ℕ := fun i ↦ a.choose (t - i) * a.choose i
  rw [show ∑ i ∈ Finset.range (t + 1), a.choose i * a.choose (t - i) =
      ∑ i ∈ Finset.range (t + 1), g i from Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _]
  let s₁ : Finset ℕ := Finset.range (m + 1); let s₂ : Finset ℕ := s₁.image fun i ↦ t - i
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [s₁, Finset.mem_range, s₂, Finset.mem_image] at hx₁ hx₂
    rcases hx₂ with ⟨i, hi, rfl⟩; omega
  have hs₂_sum : ∑ j ∈ s₂, g j = ∑ i ∈ s₁, g i := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i ≤ t := by simp only [s₁, Finset.mem_range] at hi; omega
      simp only [g, Nat.sub_sub_self hit, Nat.mul_comm]
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [s₁, Finset.mem_coe, Finset.mem_range] at hi₁ hi₂; dsimp only at heq; omega
  have hsub : s₁ ∪ s₂ ⊆ Finset.range (t + 1) := fun x hx ↦ by
    simp only [Finset.mem_union, s₁, s₂, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with hx | ⟨i, hi, rfl⟩ <;> omega
  calc 2 * ∑ i ∈ Finset.range (m + 1), g i = (∑ i ∈ s₁, g i) + ∑ j ∈ s₂, g j := by
        rw [hs₂_sum, two_mul]
    _ = ∑ x ∈ s₁ ∪ s₂, g x := (Finset.sum_union hdisj).symm
    _ ≤ ∑ x ∈ Finset.range (t + 1), g x := Finset.sum_le_sum_of_subset hsub

private lemma not_cubePayoff₁_gt_half_subcubeWeight_core {d k t m : ℕ}
    {μ : (Fin d → Fin 2) → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    (htpos : 1 ≤ t) (hm : 2 * m ≤ t) (htk : t ≤ k) (hstrict : Odd k ∨ 2 * m < t)
    (hbound : ∀ I : Finset (Fin d), I.card = t → subcubeWeight μ I m ≥ subcubeThreshold k t m) :
    ¬ ∃ X : Fin d → Fin 2, hammingNorm X = k ∧ 1 / 2 < cubePayoff₁ μ X 0 := by
  rintro ⟨X, hk_eq, hpay⟩
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ X i = 1
  have hScard : S.card = k := by rw [← hk_eq, hammingNorm_eq_card_filter_eq_one]
  let ℐ : Finset (Finset (Fin d)) := S.powersetCard t
  have hℐ_card : ℐ.card = k.choose t := by rw [Finset.card_powersetCard, hScard]
  have hℐ_pos : 0 < k.choose t := Nat.choose_pos htk; have hmt : m ≤ t := by omega
  let countV : (Fin d → Fin 2) → ℕ :=
    fun V ↦ (ℐ.filter fun I ↦ (I.filter fun i ↦ V i = 1).card ≤ m).card
  have hswap : ∑ I ∈ ℐ, subcubeWeight μ I m = ∑ V : Fin d → Fin 2, (countV V : ℝ) * μ V := by
    calc ∑ I ∈ ℐ, subcubeWeight μ I m
        = ∑ I ∈ ℐ, ∑ V : Fin d → Fin 2,
            (if (I.filter fun i ↦ V i = 1).card ≤ m then μ V else 0) :=
          Finset.sum_congr rfl fun I _ ↦ by rw [subcubeWeight_def, Finset.sum_filter]
      _ = ∑ V : Fin d → Fin 2, ∑ I ∈ ℐ,
            (if (I.filter fun i ↦ V i = 1).card ≤ m then μ V else 0) := Finset.sum_comm
      _ = ∑ V : Fin d → Fin 2, (countV V : ℝ) * μ V := Finset.sum_congr rfl fun V _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let f : ℕ → ℕ := fun z ↦ ∑ i ∈ Finset.range (m + 1), z.choose (t - i) * (k - z).choose i
  have hcount_eq : ∀ V : Fin d → Fin 2, countV V = f ((S.filter fun i ↦ V i = 0).card) := by
    intro V; let Z := S.filter fun i ↦ V i = 0; let O := S.filter fun i ↦ V i = 1
    have hdisj : Disjoint Z O := Finset.disjoint_filter.mpr fun i _ h0 h1 ↦ by simp [h0] at h1
    have hunion : Z ∪ O = S := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Z, O]
      refine ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi, fun hi ↦ ?_⟩
      rcases fin_two_eq_zero_or_one (V i) with h0 | h1
      · exact Or.inl ⟨hi, h0⟩
      · exact Or.inr ⟨hi, h1⟩
    have hcard_sum : Z.card + O.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
    have hflt_eq : (ℐ.filter fun I ↦ (I.filter fun i ↦ V i = 1).card ≤ m) =
        ℐ.filter fun I ↦ (I ∩ O).card ≤ m := Finset.filter_congr fun I hI ↦ by
      have hIS : I ⊆ S := (Finset.mem_powersetCard.mp hI).1
      rw [show I.filter (fun i ↦ V i = 1) = I ∩ O from by
        ext i; simp only [Finset.mem_filter, Finset.mem_inter, O]
        exact ⟨fun ⟨hi, hv⟩ ↦ ⟨hi, hIS hi, hv⟩, fun ⟨hi, _, hv⟩ ↦ ⟨hi, hv⟩⟩]
    rw [show countV V = (ℐ.filter fun I ↦ (I.filter fun i ↦ V i = 1).card ≤ m).card from rfl,
      hflt_eq, card_powersetCard_filter_inter_le hdisj hunion hmt,
      show O.card = k - Z.card by omega]
  let C₁ : ℕ := k.choose t; let C₃ : ℕ := f ((k - 1) / 2); have hk_pos : 1 ≤ k := htpos.trans htk
  have hC₃_lt : C₃ < C₁ := by
    dsimp only [C₁, C₃, f]; rw [show k - (k - 1) / 2 = (k + 2) / 2 by omega]
    exact subcubeCombo_lt_choose htpos hm htk
  have h3_bound : ∀ V ∈ cubeVoronoiCell X 0, countV V ≤ C₃ := fun V hV ↦ by
    rw [hcount_eq V]; have hclt := card_support_zero_lt_half_of_mem_cell hV
    exact subcubeCombo_mono_left (by dsimp only [S]; omega) (by omega) hmt
  let x₁ : ℝ := ∑ V ∈ cubeVoronoiCell 0 X, μ V; let x₂ : ℝ := ∑ V ∈ cubeVoronoiTie 0 X, μ V
  let x₃ : ℝ := ∑ V ∈ cubeVoronoiCell X 0, μ V
  have hx₂_nonneg : 0 ≤ x₂ := Finset.sum_nonneg fun V _ ↦ hμ.nonneg V
  have hx_sum : x₁ + x₂ + x₃ = 1 := (sum_cube_partition_voronoi μ 0 X).symm.trans hμ.sum_eq_one
  have hx_lt : x₁ + x₂ / 2 < 1 / 2 := by
    have : cubePayoff₁ μ X 0 = x₃ + (1 / 2 : ℝ) * x₂ := by rw [cubePayoff₁_def, cubeVoronoiTie_comm]
    linarith
  have hpart := sum_cube_partition_voronoi (fun V ↦ (countV V : ℝ) * μ V) 0 X
  have hsum1 : ∑ V ∈ cubeVoronoiCell 0 X, (countV V : ℝ) * μ V ≤ (C₁ : ℝ) * x₁ :=
    (Finset.sum_le_sum fun V _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hℐ_card.le)) (hμ.nonneg V)).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hsum3 : ∑ V ∈ cubeVoronoiCell X 0, (countV V : ℝ) * μ V ≤ (C₃ : ℝ) * x₃ :=
    (Finset.sum_le_sum fun V hV ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (h3_bound V hV)) (hμ.nonneg V)).trans_eq (Finset.mul_sum _ _ _).symm
  have hsum_lt : ∑ I ∈ ℐ, subcubeWeight μ I m < (1 / 2 : ℝ) * ((C₁ : ℝ) + (C₃ : ℝ)) := by
    rw [hswap, hpart]
    have hC_pos : (0 : ℝ) < (C₁ : ℝ) - (C₃ : ℝ) := by
      have : (C₃ : ℝ) < (C₁ : ℝ) := Nat.cast_lt.mpr hC₃_lt; linarith
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · have h2mt : 2 * m < t :=
        hstrict.elim (fun ho ↦ ((Nat.not_odd_iff_even.mpr hk_even) ho).elim) id
      let C₂ : ℕ := f (k / 2)
      have h2C₂ : 2 * C₂ ≤ C₁ := by
        dsimp only [C₁, C₂, f]
        rw [show k - k / 2 = k / 2 by rcases hk_even with ⟨a, rfl⟩; omega]
        exact two_mul_subcubeCombo_tie_le hk_even h2mt
      have hsum2 : ∑ V ∈ cubeVoronoiTie 0 X, (countV V : ℝ) * μ V = (C₂ : ℝ) * x₂ :=
        (Finset.sum_congr rfl fun V hV ↦ by
          have hceq := two_mul_card_support_zero_eq_of_mem_tie hV
          rw [hcount_eq V,
            show (S.filter fun i ↦ V i = 0).card = k / 2 by dsimp only [S]; omega]).trans
          (Finset.mul_sum _ _ _).symm
      have hC₂_bound : (C₂ : ℝ) - (C₃ : ℝ) ≤ ((C₁ : ℝ) - (C₃ : ℝ)) / 2 := by
        have : 2 * (C₂ : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast h2C₂
        have : (0 : ℝ) ≤ (C₃ : ℝ) := Nat.cast_nonneg C₃; linarith
      have hlin : (C₁ : ℝ) * x₁ + (C₂ : ℝ) * x₂ + (C₃ : ℝ) * x₃ ≤
          (C₃ : ℝ) + ((C₁ : ℝ) - (C₃ : ℝ)) * (x₁ + x₂ / 2) := by
        rw [show x₃ = 1 - x₁ - x₂ by linarith]; nlinarith
      have hstrict_lt : (C₃ : ℝ) + ((C₁ : ℝ) - (C₃ : ℝ)) * (x₁ + x₂ / 2) <
          (C₃ : ℝ) + ((C₁ : ℝ) - (C₃ : ℝ)) * (1 / 2) := by nlinarith
      linarith
    · have htie_empty : cubeVoronoiTie 0 X = ∅ :=
        cubeVoronoiTie_zero_eq_empty_of_odd (hk_eq.symm ▸ hk_odd)
      have hsum2 : ∑ V ∈ cubeVoronoiTie 0 X, (countV V : ℝ) * μ V = 0 := by simp [htie_empty]
      have hx₂_zero : x₂ = 0 := by simp [x₂, htie_empty]
      have hlin : (C₁ : ℝ) * x₁ + (C₃ : ℝ) * x₃ = (C₃ : ℝ) + ((C₁ : ℝ) - (C₃ : ℝ)) * x₁ := by
        rw [show x₃ = 1 - x₁ by linarith]; ring
      have hstrict_lt : (C₃ : ℝ) + ((C₁ : ℝ) - (C₃ : ℝ)) * x₁ <
          (C₃ : ℝ) + ((C₁ : ℝ) - (C₃ : ℝ)) * (1 / 2) := by nlinarith
      linarith
  have hC₃_eq : (C₃ : ℝ) = (∑ i ∈ Finset.range (m + 1),
      (((k - 1) / 2).choose (t - i) * ((k + 2) / 2).choose i : ℕ) : ℝ) := by
    have hkz : k - (k - 1) / 2 = (k + 2) / 2 := by omega
    simp only [C₃, f, hkz, Nat.cast_sum]
  have hC₁_ne : (C₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℐ_pos.ne'
  have hlower : (1 / 2 : ℝ) * ((C₁ : ℝ) + (C₃ : ℝ)) ≤ ∑ I ∈ ℐ, subcubeWeight μ I m := by
    calc (1 / 2 : ℝ) * ((C₁ : ℝ) + (C₃ : ℝ))
        = (ℐ.card : ℝ) * subcubeThreshold k t m := by
          rw [hℐ_card, subcubeThreshold_def, ← hC₃_eq]
          change (1 / 2 : ℝ) * ((C₁ : ℝ) + (C₃ : ℝ)) =
            (C₁ : ℝ) * ((1 / 2 : ℝ) * (1 + (C₃ : ℝ) / (C₁ : ℝ)))
          field_simp
      _ = ∑ _ ∈ ℐ, subcubeThreshold k t m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ ℐ, subcubeWeight μ I m :=
          Finset.sum_le_sum fun I hI ↦ hbound I (Finset.mem_powersetCard.mp hI).2
  linarith

/-- **Repaired subcube equilibrium condition**: if `2 * m < t ≤ k` and every `t`-element
coordinate subset `I` satisfies `subcubeWeight μ I m ≥ subcubeThreshold k t m`, then no position
`X` at Hamming weight `k` beats `0`. -/
theorem not_cubePayoff₁_gt_half_of_subcubeWeight_ge {d k t m : ℕ}
    {μ : (Fin d → Fin 2) → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    (hm : 2 * m < t) (htk : t ≤ k)
    (hbound : ∀ I : Finset (Fin d), I.card = t → subcubeWeight μ I m ≥ subcubeThreshold k t m) :
    ¬ ∃ X : Fin d → Fin 2, hammingNorm X = k ∧ 1 / 2 < cubePayoff₁ μ X 0 :=
  not_cubePayoff₁_gt_half_subcubeWeight_core hμ (by omega) hm.le htk (Or.inr hm) hbound

/-- **Odd-`k` subcube equilibrium condition**: when `k` is odd, `1 ≤ t ≤ k`, and `2 * m ≤ t`,
every `t`-element coordinate subset satisfying `subcubeWeight μ I m ≥ subcubeThreshold k t m`
rules out any winning deviation `X` at Hamming weight `k`. -/
theorem not_cubePayoff₁_gt_half_of_subcubeWeight_ge_odd {d k t m : ℕ}
    {μ : (Fin d → Fin 2) → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    (hkodd : Odd k) (htpos : 1 ≤ t) (hm : 2 * m ≤ t) (htk : t ≤ k)
    (hbound : ∀ I : Finset (Fin d), I.card = t → subcubeWeight μ I m ≥ subcubeThreshold k t m) :
    ¬ ∃ X : Fin d → Fin 2, hammingNorm X = k ∧ 1 / 2 < cubePayoff₁ μ X 0 :=
  not_cubePayoff₁_gt_half_subcubeWeight_core hμ htpos hm htk (Or.inl hkodd) hbound

/-- Recovery of the global marginal-weight theorem (`hypercube-mvt1`) from the `t = 1, m = 0`
specialization of `not_cubePayoff₁_gt_half_of_subcubeWeight_ge`. -/
theorem isCubeEquilibrium_zero_of_subcubeWeight_recover {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ)
    (hodd : Odd d → ∀ i : Fin d, 3 / 4 - 1 / (4 * (d : ℝ)) ≤ marginalZeroWeight μ i)
    (heven : Even d → ∀ i : Fin d, 3 / 4 - 1 / (4 * ((d : ℝ) - 1)) ≤ marginalZeroWeight μ i) :
    IsCubeEquilibrium μ 0 0 := by
  rw [isCubeEquilibrium_zero_iff_forall_le hμ]; intro X; by_contra hlt; push Not at hlt
  have hX0 : X ≠ 0 := fun h0 ↦ by subst h0; rw [cubePayoff₁_self hμ] at hlt; exact lt_irrefl _ hlt
  have hpos : 0 < hammingNorm X := hammingNorm_pos_iff.mpr hX0
  have hle_d : hammingNorm X ≤ d := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  let k := hammingNorm X
  have hbound : ∀ I : Finset (Fin d), I.card = 1 →
      subcubeWeight μ I 0 ≥ subcubeThreshold k 1 0 := fun I hI ↦ by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI; rw [subcubeWeight_singleton_zero]
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · rw [subcubeThreshold_one_zero_even hk_even hpos]
      exact (mvt1_dim_bound_of_ge hodd heven hpos hle_d i).1 hk_even
    · rw [subcubeThreshold_one_zero_odd hk_odd]
      exact (mvt1_dim_bound_of_ge hodd heven hpos hle_d i).2 hk_odd
  exact not_cubePayoff₁_gt_half_of_subcubeWeight_ge hμ (by decide) hpos hbound ⟨X, rfl, hlt⟩

end SubcubeWeightsAndMVT2

end Papers.arxiv_2406_18466
