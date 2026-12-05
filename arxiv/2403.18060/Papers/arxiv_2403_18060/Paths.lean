module

/- Source paper attribution (adapted work):
   Adapted from: Elliot Krop, Aryan Mittal, and Michael C. Wigal,
   "The Cordiality Game and the Game Cordiality Number", arXiv:2403.18060 (v2),
   https://arxiv.org/abs/2403.18060v2 (DOI: 10.1007/s00373-024-02798-1).
   Copyright (c) 2024 Elliot Krop, Aryan Mittal, and Michael C. Wigal; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original authors is implied.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2403_18060.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Game Cordiality and Game Balance Numbers of Path Graphs

This module formalizes Section 2 (small path base cases, the general path upper bound, and Open
Question 1) together with the path lower bound and Open Question 2 of Section 4 of Elliot Krop,
Aryan Mittal, and Michael C. Wigal, *The Cordiality Game and the Game Cordiality Number*
(`arXiv:2403.18060v2`), on Mathlib's path graphs `SimpleGraph.pathGraph n` in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2403_18060.ncard_edgeSet_pathGraph`: edge count `(pathGraph n).edgeSet.ncard = n -
  1`.
- `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_zero`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_one`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_two`,
  `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_zero`,
  `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_one`,
  `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_two`: exact values on $P_0, P_1, P_2$.
- `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_three`,
  `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_three`,
  `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_three`,
  `Papers.arxiv_2403_18060.not_gameCordialityPassNumber_pathGraph_three_eq_zero`: exact game
  cordiality values
  $c_g(P_3) = c'_g(P_3) = 0$ and $c^*_g(P_3) = 2 \ne 0$ on $P_3$.
- `Papers.arxiv_2403_18060.makerWins_pathGraph_four_le_one`,
  `Papers.arxiv_2403_18060.secondMakerWinsPass_pathGraph_four_le_one`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_four`,
  `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_four`,
  `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_four`: $c_g(P_4) = c'_g(P_4) =
  c^*_g(P_4) = 1$.
- `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_five`,
  `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_five`,
  `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_five`,
  `Papers.arxiv_2403_18060.gameCordiality_pathGraph_five_le_two`: $c_g(P_5) = c'_g(P_5) =
  c^*_g(P_5) = 2$.
- `Papers.arxiv_2403_18060.makerWins_pathGraph_six_le_one`,
  `Papers.arxiv_2403_18060.secondMakerWinsPass_pathGraph_six_le_one`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_six`,
  `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_six`,
  `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_six`: $c_g(P_6) = c'_g(P_6) =
  c^*_g(P_6) = 1$.
- `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_step`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_le_mod_six`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_le`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_le_of_mod_three_eq_zero`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_le_of_mod_three_eq_one`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_le_of_mod_three_eq_two`,
  `Papers.arxiv_2403_18060.three_mul_gameCordialityNumber_pathGraph_le`,
  `Papers.arxiv_2403_18060.two_mul_gameCordialityNumber_pathGraph_le`: period-$6$ subgame step,
  modulo-$6$ floor
  bound, modulo-$3$ upper bound for $c_g(P_n)$ ($n \ge 3$), and universal $2 c_g(P_n) \le n$ bound.
- `Papers.arxiv_2403_18060.PathGameCordialityZeroOneInfinitelyOften`: open question asking whether
  $c_g(P_n) = 0$ and $c_g(P_n) = 1$ each hold for infinitely many $n$.
- `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_step`,
  `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_nonneg`,
  `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_nonneg_all`,
  `Papers.arxiv_2403_18060.GameBalanceNonnegQuestion`,
  `Papers.arxiv_2403_18060.gameBalanceNonnegQuestion_iff_forall`: step inequality
  $b_g(P_{n - 2}) \le b_g(P_n)$, nonnegativity $b_g(P_n) \ge 0$, and the open question whether
  $b_g(G) \ge 0$ holds for every finite graph $G$.

## Source correspondence

- Section 2, Lemma 2.1 (`\label{base}`, `arXiv:2403.18060v2`, p. 3):
  - (i) `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_three`,
    `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_three`,
    `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_three`,
    `Papers.arxiv_2403_18060.not_gameCordialityPassNumber_pathGraph_three_eq_zero`.
  - (ii) `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_four`,
    `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_four`,
    `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_four`.
  - (iii) `Papers.arxiv_2403_18060.gameCordiality_pathGraph_five_le_two` (strengthened to exact
    value `2` in
    `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_five`,
    `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_five`,
    `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_five`).
  - (iv) `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_six`,
    `Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_six`,
    `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_six`.
- Section 2, Theorem 2.2 (`\label{ub}`, `arXiv:2403.18060v2`, pp. 4–5):
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_step`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_le_mod_six`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_le`.
- Section 2, Open Question 1 (`\label{lbc}`, `arXiv:2403.18060v2`, p. 5):
  `Papers.arxiv_2403_18060.PathGameCordialityZeroOneInfinitelyOften`.
- Section 4, Theorem 4.1 (`\label{lb}`, `arXiv:2403.18060v2`, p. 11):
  `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_step`,
  `Papers.arxiv_2403_18060.gameBalanceNumber_pathGraph_nonneg`.
- Section 4, Open Question 2 (`\label{blbc}`, `arXiv:2403.18060v2`, p. 12):
  `Papers.arxiv_2403_18060.GameBalanceNonnegQuestion`,
  `Papers.arxiv_2403_18060.gameBalanceNonnegQuestion_iff_forall`.

## Formalization Notes

- Lemma 2.1(i) (`\label{base}`, Section 2, p. 3 of `arXiv:2403.18060v2`) states
  $c_g(P_3) = c'_g(P_3) = c^*_g(P_3) = 0$. While $c_g(P_3) = 0$
  (`Papers.arxiv_2403_18060.gameCordialityNumber_pathGraph_three`) and $c'_g(P_3) = 0$
  (`Papers.arxiv_2403_18060.gameCordialityImpishNumber_pathGraph_three`) hold, in the pass-once
  game on $P_3$
  Impish can claim the central vertex `1 : Fin 3` on move 1 and pass after Admirable's reply,
  forcing Admirable to claim both endpoints `{0, 2}` and yielding cut discrepancy `2`. Accordingly,
  $c^*_g(P_3) = 2 \ne 0$ (`Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_three`,
  `Papers.arxiv_2403_18060.not_gameCordialityPassNumber_pathGraph_three_eq_zero`). Downstream
  arguments in
  Sections 2 and 3 use $c^*_g(P_4) = 1$ and $c^*_g(P_6) = 1$ rather than $c^*_g(P_3)$, so no
  subsequent theorem is affected.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2403_18060

/-! ### 1. Path Graph Edge Count and Prefix/Suffix Subgraph Decompositions -/

private lemma card_edgeFinset_pathGraph (n : ℕ) : #(pathGraph n).edgeFinset = n - 1 := by
  refine Eq.trans ?_ (show #(Finset.univ : Finset (Fin (n - 1))) = n - 1 by simp)
  symm
  refine Finset.card_bij (fun i _ ↦ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)) ?_ ?_ ?_
  · intro i _
    exact mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl rfl))
  · intro i₁ _ i₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · exact Fin.ext (Fin.mk.inj h₁)
    · have := Fin.mk.inj h₁; have := Fin.mk.inj h₂; omega
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases pathGraph_adj.mp he with huv | hvu
    · refine ⟨⟨u.1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hv : (⟨u.1 + 1, by omega⟩ : Fin n) = v := Fin.ext huv
      rw [hv]
    · refine ⟨⟨v.1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hu : (⟨v.1 + 1, by omega⟩ : Fin n) = u := Fin.ext hvu
      rw [hu, Sym2.eq_swap]

/-- The path graph `pathGraph n` has `n - 1` edges. -/
theorem ncard_edgeSet_pathGraph (n : ℕ) : (pathGraph n).edgeSet.ncard = n - 1 := by
  rw [← (pathGraph n).coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_pathGraph]

private lemma edgeBoundaryDiscrepancy_eq_natAbs_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    G.edgeBoundaryDiscrepancy A =
      (2 * (#(G.edgeBoundaryFinset A) : ℤ) - (#G.edgeFinset : ℤ)).natAbs := by
  rw [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset,
    edgeBoundaryCard_eq_card_edgeBoundaryFinset]

private def pathSuffixFinset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ n - k ≤ i.1

private lemma card_pathSuffixFinset {n k : ℕ} (hk : k ≤ n) :
    #(pathSuffixFinset n k) = k := by
  refine Eq.trans ?_ (show #(Finset.univ : Finset (Fin k)) = k by simp)
  symm
  refine Finset.card_bij (fun j _ ↦ ⟨n - k + j.1, by omega⟩) ?_ ?_ ?_
  · intro j _
    simp only [pathSuffixFinset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro j₁ _ j₂ _ heq
    have := Fin.mk.inj heq; exact Fin.ext (by omega)
  · intro i hi
    simp only [pathSuffixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 - (n - k), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private def pathInduceSuffixIso {n k : ℕ} (hk : k ≤ n) :
    (pathGraph n).induce ((pathSuffixFinset n k : Finset (Fin n)) : Set (Fin n)) ≃g
      pathGraph k where
  toFun x := ⟨x.1.1 - (n - k), by
    have hx := (Finset.mem_filter.mp x.2).2; omega⟩
  invFun j := ⟨⟨n - k + j.1, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  left_inv x := by
    have hx := (Finset.mem_filter.mp x.2).2
    ext; dsimp; omega
  right_inv j := by
    ext; dsimp; omega
  map_rel_iff' := by
    intro x y
    have hx := (Finset.mem_filter.mp x.2).2
    have hy := (Finset.mem_filter.mp y.2).2
    simp only [Equiv.coe_fn_mk, pathGraph_adj, induce_adj]
    omega

private def pathInducePrefixIso {n k : ℕ} (hk : k ≤ n) :
    (pathGraph n).induce
      ((Finset.univ \ pathSuffixFinset n k : Finset (Fin n)) : Set (Fin n)) ≃g
      pathGraph (n - k) where
  toFun x := ⟨x.1.1, by
    have hx := x.2
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, pathSuffixFinset,
      Finset.mem_filter] at hx
    omega⟩
  invFun j := ⟨⟨j.1, by omega⟩, by
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, pathSuffixFinset,
      Finset.mem_filter]; omega⟩
  left_inv x := by ext; rfl
  right_inv j := by ext; rfl
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, pathGraph_adj, induce_adj]

private lemma edgeBoundaryCard_pathSuffixFinset {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (pathGraph n).edgeBoundaryCard (pathSuffixFinset n k) = 1 := by
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset]
  have hSing : (pathGraph n).edgeBoundaryFinset (pathSuffixFinset n k) =
      {s(⟨n - k - 1, by omega⟩, ⟨n - k, by omega⟩)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [sym2_mem_edgeBoundaryFinset_iff, Finset.mem_singleton, Sym2.eq_iff, pathGraph_adj]
    simp only [pathSuffixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [hSing, Finset.card_singleton]

/-! ### 2. Small Base Cases $n = 0, 1, 2$ -/

private lemma pathGraph_zero_eq_bot : pathGraph 0 = ⊥ := by
  ext u; exact Fin.elim0 u

private lemma pathGraph_one_eq_bot : pathGraph 1 = ⊥ := by
  ext u v; simp only [pathGraph_adj, bot_adj, iff_false]; omega

/-- Game cordiality number of the empty path graph: `c_g(P_0) = 0`. -/
@[simp, grind =]
theorem gameCordialityNumber_pathGraph_zero : gameCordialityNumber (pathGraph 0) = 0 := by
  rw [pathGraph_zero_eq_bot, gameCordialityNumber_bot]

/-- Impish-starts game cordiality number of the empty path graph: `c'_g(P_0) = 0`. -/
@[simp, grind =]
theorem gameCordialityImpishNumber_pathGraph_zero :
    gameCordialityImpishNumber (pathGraph 0) = 0 := by
  rw [pathGraph_zero_eq_bot, gameCordialityImpishNumber_bot]

/-- Pass-once game cordiality number of the empty path graph: `c^*_g(P_0) = 0`. -/
@[simp, grind =]
theorem gameCordialityPassNumber_pathGraph_zero :
    gameCordialityPassNumber (pathGraph 0) = 0 := by
  rw [pathGraph_zero_eq_bot, gameCordialityPassNumber_bot]

/-- Game balance number of the empty path graph: `b_g(P_0) = 0`. -/
@[simp, grind =]
theorem gameBalanceNumber_pathGraph_zero : gameBalanceNumber (pathGraph 0) = 0 := by
  rw [pathGraph_zero_eq_bot, gameBalanceNumber_bot]

/-- Game cordiality number of $P_1$: `c_g(P_1) = 0`. -/
@[simp, grind =]
theorem gameCordialityNumber_pathGraph_one : gameCordialityNumber (pathGraph 1) = 0 := by
  rw [pathGraph_one_eq_bot, gameCordialityNumber_bot]

/-- Impish-starts game cordiality number of $P_1$: `c'_g(P_1) = 0`. -/
@[simp, grind =]
theorem gameCordialityImpishNumber_pathGraph_one :
    gameCordialityImpishNumber (pathGraph 1) = 0 := by
  rw [pathGraph_one_eq_bot, gameCordialityImpishNumber_bot]

/-- Pass-once game cordiality number of $P_1$: `c^*_g(P_1) = 0`. -/
@[simp, grind =]
theorem gameCordialityPassNumber_pathGraph_one :
    gameCordialityPassNumber (pathGraph 1) = 0 := by
  rw [pathGraph_one_eq_bot, gameCordialityPassNumber_bot]

/-- Game balance number of $P_1$: `b_g(P_1) = 0`. -/
@[simp, grind =]
theorem gameBalanceNumber_pathGraph_one : gameBalanceNumber (pathGraph 1) = 0 := by
  rw [pathGraph_one_eq_bot, gameBalanceNumber_bot]

/-- Game cordiality number of $P_2$: `c_g(P_2) = 1`. -/
@[simp, grind =]
theorem gameCordialityNumber_pathGraph_two : gameCordialityNumber (pathGraph 2) = 1 := by
  have hle : gameCordialityNumber (pathGraph 2) ≤ 1 := by
    simpa [ncard_edgeSet_pathGraph] using gameCordialityNumber_le_ncard_edgeSet (pathGraph 2)
  have hge : 1 ≤ gameCordialityNumber (pathGraph 2) :=
    one_le_gameCordialityNumber_of_odd ⟨0, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-- Impish-starts game cordiality number of $P_2$: `c'_g(P_2) = 1`. -/
@[simp, grind =]
theorem gameCordialityImpishNumber_pathGraph_two :
    gameCordialityImpishNumber (pathGraph 2) = 1 := by
  have hle : gameCordialityImpishNumber (pathGraph 2) ≤ 1 := by
    simpa [ncard_edgeSet_pathGraph] using gameCordialityImpishNumber_le_ncard_edgeSet (pathGraph 2)
  have hge : 1 ≤ gameCordialityImpishNumber (pathGraph 2) :=
    one_le_gameCordialityImpishNumber_of_odd ⟨0, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-- Pass-once game cordiality number of $P_2$: `c^*_g(P_2) = 1`. -/
@[simp, grind =]
theorem gameCordialityPassNumber_pathGraph_two :
    gameCordialityPassNumber (pathGraph 2) = 1 := by
  have hle : gameCordialityPassNumber (pathGraph 2) ≤ 1 := by
    simpa [ncard_edgeSet_pathGraph] using gameCordialityPassNumber_le_ncard_edgeSet (pathGraph 2)
  have hge : 1 ≤ gameCordialityPassNumber (pathGraph 2) :=
    one_le_gameCordialityPassNumber_of_odd ⟨0, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-- Game balance number of $P_2$: `b_g(P_2) = 1`. -/
@[simp, grind =]
theorem gameBalanceNumber_pathGraph_two : gameBalanceNumber (pathGraph 2) = 1 := by
  have hle : gameBalanceNumber (pathGraph 2) ≤ 1 := by
    simpa [gameCordialityNumber_pathGraph_two] using
      gameBalanceNumber_le_gameCordialityNumber (pathGraph 2)
  have hge : 1 ≤ gameBalanceNumber (pathGraph 2) := by
    by_contra hlt
    have hM := gameBalanceNumber_le_iff_makerWins.mp
      (show gameBalanceNumber (pathGraph 2) ≤ 0 by omega)
    have hB : Combinatorics.TerminalBreakerWins (Finset.univ : Finset (Fin 2))
        (balanceWinningFamily (pathGraph 2) 0) := by
      refine Combinatorics.terminalBreakerWins_of_pairing ∅ (by simp) (by simp) (by simp)
        fun W hW _ ↦ ?_
      rw [mem_balanceWinningFamily_iff, isBisection_sdiff_univ_iff, Fintype.card_fin,
        signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset,
        edgeBoundaryCard_eq_card_edgeBoundaryFinset] at hW
      exact absurd hW (by revert W; decide)
    exact (Combinatorics.terminalBreakerWins_iff_not_makerWins _ _).mp hB hM
  omega

/-! ### 3. Reusable Strategy Combinators for Small Paths -/

section SmallPathCombinators

variable {X : Type*} [DecidableEq X]

private lemma card_sdiff_left_lt {B A C : Finset X} {m : X} (hm : m ∈ B \ (A ∪ C)) :
    #(B \ (insert m A ∪ C)) < #(B \ (A ∪ C)) := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1,
      fun h ↦ hx.2 ((Finset.mem_union.mp h).elim (Or.inl ∘ Or.inr) Or.inr)⟩
  · have hm' := hsub hm
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm'
    exact hm'.2 (Or.inl (Or.inl rfl))

private lemma card_sdiff_right_lt {B A C : Finset X} {r : X} (hr : r ∈ B \ (A ∪ C)) :
    #(B \ (A ∪ insert r C)) < #(B \ (A ∪ C)) := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1,
      fun h ↦ hx.2 ((Finset.mem_union.mp h).elim Or.inl (Or.inr ∘ Or.inr))⟩
  · have hr' := hsub hr
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hr'
    exact hr'.2 (Or.inr (Or.inl rfl))

private lemma makerWinsAnyPassFrom_of_disjoint (B D : Finset X) (ℱ : Set (Finset X))
    (hℱ : IsUpperSet ℱ) {makerTurn canPass : Bool} {A C : Finset X}
    (hAD : Disjoint A D) (hDC : D ⊆ C) (hA : A ∈ ℱ) :
    Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ}
      makerTurn canPass A C := by
  suffices ∀ n : ℕ, ∀ mt cp : Bool, ∀ A C : Finset X,
      2 * #(B \ (A ∪ C)) + cp.toNat = n →
      Disjoint A D → D ⊆ C → A ∈ ℱ →
      Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ} mt cp A C from
    this _ makerTurn canPass A C rfl hAD hDC hA
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro mt cp A C hn hAD hDC hA
    by_cases hEnd : B \ (A ∪ C) = ∅
    · exact Combinatorics.TerminalMakerWinsAnyPassFrom.terminal hEnd ⟨hAD, hA⟩
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      cases mt
      · cases cp
        · refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerNoPass hne fun r hr ↦ ?_
          have hlt : 2 * #(B \ (A ∪ insert r C)) + false.toNat < n := by
            have := card_sdiff_right_lt hr; simp only [Bool.toNat_false] at hn ⊢; omega
          exact ih _ hlt true false A (insert r C) rfl hAD
            (hDC.trans (Finset.subset_insert r C)) hA
        · refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerCanPass hne ?_ fun r hr ↦ ?_
          · have hlt : 2 * #(B \ (A ∪ C)) + false.toNat < n := by
              simp only [Bool.toNat_true, Bool.toNat_false] at hn ⊢; omega
            exact ih _ hlt true false A C rfl hAD hDC hA
          · have hlt : 2 * #(B \ (A ∪ insert r C)) + true.toNat < n := by
              have := card_sdiff_right_lt hr; simp only [Bool.toNat_true] at hn ⊢; omega
            exact ih _ hlt true true A (insert r C) rfl hAD
              (hDC.trans (Finset.subset_insert r C)) hA
      · obtain ⟨m, hm⟩ := hne
        have hmD : m ∉ D := fun hMem ↦
          (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (hDC hMem))
        have hlt : 2 * #(B \ (insert m A ∪ C)) + cp.toNat < n := by
          have := card_sdiff_left_lt hm; omega
        exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep m hm <|
          ih _ hlt false cp (insert m A) C rfl
            (Finset.disjoint_insert_left.mpr ⟨hmD, hAD⟩) hDC
            (hℱ (Finset.subset_insert m A) hA)

private lemma makerWinsAnyPassFrom_false_hit_pair (B D : Finset X) (ℱ : Set (Finset X))
    (hℱ : IsUpperSet ℱ) {canPass : Bool} {A C : Finset X} (a b : X)
    (hab : a ≠ b) (ha : a ∈ B \ (A ∪ C)) (hb : b ∈ B \ (A ∪ C))
    (hAD : Disjoint A D) (hDC : D ⊆ C)
    (haℱ : insert a A ∈ ℱ) (hbℱ : insert b A ∈ ℱ) :
    Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ} false canPass A C := by
  have haD : a ∉ D := fun h ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ (hDC h))
  have hbD : b ∉ D := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ (hDC h))
  have hStep : ∀ cp' : Bool, ∀ r ∈ B \ (A ∪ C),
      Combinatorics.TerminalMakerWinsAnyPassFrom B {S | Disjoint S D ∧ S ∈ ℱ}
        true cp' A (insert r C) := by
    intro cp' r _
    by_cases hra : r = a
    · subst hra
      have hb' : b ∈ B \ (A ∪ insert r C) := by
        obtain ⟨hbB, hbAC⟩ := Finset.mem_sdiff.mp hb
        exact Finset.mem_sdiff.mpr ⟨hbB, fun h ↦ (Finset.mem_union.mp h).elim
          (fun hA ↦ hbAC (Finset.mem_union_left _ hA))
          (fun hC ↦ (Finset.mem_insert.mp hC).elim (fun hEq ↦ hab.symm hEq)
            (fun hC₀ ↦ hbAC (Finset.mem_union_right _ hC₀)))⟩
      exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep b hb' <|
        makerWinsAnyPassFrom_of_disjoint B D ℱ hℱ
          (Finset.disjoint_insert_left.mpr ⟨hbD, hAD⟩)
          (hDC.trans (Finset.subset_insert r C)) hbℱ
    · have ha' : a ∈ B \ (A ∪ insert r C) := by
        obtain ⟨haB, haAC⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨haB, fun h ↦ (Finset.mem_union.mp h).elim
          (fun hA ↦ haAC (Finset.mem_union_left _ hA))
          (fun hC ↦ (Finset.mem_insert.mp hC).elim (fun hEq ↦ hra hEq.symm)
            (fun hC₀ ↦ haAC (Finset.mem_union_right _ hC₀)))⟩
      exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a ha' <|
        makerWinsAnyPassFrom_of_disjoint B D ℱ hℱ
          (Finset.disjoint_insert_left.mpr ⟨haD, hAD⟩)
          (hDC.trans (Finset.subset_insert r C)) haℱ
  cases canPass
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.breakerNoPass ⟨a, ha⟩ (hStep false)
  · refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerCanPass ⟨a, ha⟩ ?_ (hStep true)
    exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep a ha <|
      makerWinsAnyPassFrom_of_disjoint B D ℱ hℱ
        (Finset.disjoint_insert_left.mpr ⟨haD, hAD⟩) hDC haℱ

private lemma makerWinsAnyPassFrom_false_hit_empty (B : Finset X) (ℱ : Set (Finset X))
    (hℱ : IsUpperSet ℱ) {canPass : Bool} {A C : Finset X} (a b : X)
    (hab : a ≠ b) (ha : a ∈ B \ (A ∪ C)) (hb : b ∈ B \ (A ∪ C))
    (haℱ : insert a A ∈ ℱ) (hbℱ : insert b A ∈ ℱ) :
    Combinatorics.TerminalMakerWinsAnyPassFrom B ℱ false canPass A C :=
  (makerWinsAnyPassFrom_false_hit_pair B ∅ ℱ hℱ a b hab ha hb
    (Finset.disjoint_empty_right A) (Finset.empty_subset C) haℱ hbℱ).mono_family
    fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h; exact h.2

private lemma pathGraph_card_check_subset {n k : ℕ} {P : Finset (Fin n) → Prop}
    (Q : ℕ → Prop)
    (hCheck : ∀ A : Finset (Fin n), Q #A → P A →
      (2 * (#((pathGraph n).edgeBoundaryFinset A) : ℤ) -
        (#(pathGraph n).edgeFinset : ℤ)).natAbs ≤ k) :
    {A : Finset (Fin n) | A ⊆ Finset.univ ∧ Q #A ∧ P A} ⊆
      {A : Finset (Fin n) | A ⊆ Finset.univ ∧ Q #A ∧
        (pathGraph n).edgeBoundaryDiscrepancy A ≤ k} := by
  rintro A ⟨hSub, hCard, hA⟩
  refine ⟨hSub, hCard, ?_⟩
  rw [edgeBoundaryDiscrepancy_eq_natAbs_card]
  exact hCheck A hCard hA

private lemma makerWins_pathGraph_le_of_prop {n k : ℕ} {P : Finset (Fin n) → Prop}
    (hWin : Combinatorics.TerminalMakerWins Finset.univ {A | P A})
    (hCheck : ∀ A : Finset (Fin n), #A = (n + 1) / 2 → P A →
      (2 * (#((pathGraph n).edgeBoundaryFinset A) : ℤ) -
        (#(pathGraph n).edgeFinset : ℤ)).natAbs ≤ k) :
    Combinatorics.TerminalMakerWins Finset.univ
      {A : Finset (Fin n) | (pathGraph n).edgeBoundaryDiscrepancy A ≤ k} := by
  rw [Combinatorics.terminalMakerWins_iff_card] at hWin ⊢
  simp only [Finset.card_univ, Fintype.card_fin, Set.mem_ofPred_eq] at hWin ⊢
  exact hWin.mono_family (pathGraph_card_check_subset (fun c ↦ c = (n + 1) / 2) hCheck)

private lemma secondMakerWins_pathGraph_le_of_prop {n k : ℕ} {P : Finset (Fin n) → Prop}
    (hWin : Combinatorics.SecondTerminalMakerWins Finset.univ {A | P A})
    (hCheck : ∀ A : Finset (Fin n), #A = n / 2 → P A →
      (2 * (#((pathGraph n).edgeBoundaryFinset A) : ℤ) -
        (#(pathGraph n).edgeFinset : ℤ)).natAbs ≤ k) :
    Combinatorics.SecondTerminalMakerWins Finset.univ
      {A : Finset (Fin n) | (pathGraph n).edgeBoundaryDiscrepancy A ≤ k} := by
  rw [Combinatorics.secondTerminalMakerWins_iff_card] at hWin ⊢
  simp only [Finset.card_univ, Fintype.card_fin, Set.mem_ofPred_eq] at hWin ⊢
  exact hWin.mono_family (pathGraph_card_check_subset (fun c ↦ c = n / 2) hCheck)

private lemma secondMakerWinsPass_pathGraph_le_of_prop {n k : ℕ} {P : Finset (Fin n) → Prop}
    (hWin : Combinatorics.SecondTerminalMakerWinsPass Finset.univ {A | P A})
    (hCheck : ∀ A : Finset (Fin n), (#A = n / 2 ∨ #A = (n + 1) / 2) → P A →
      (2 * (#((pathGraph n).edgeBoundaryFinset A) : ℤ) -
        (#(pathGraph n).edgeFinset : ℤ)).natAbs ≤ k) :
    Combinatorics.SecondTerminalMakerWinsPass Finset.univ
      {A : Finset (Fin n) | (pathGraph n).edgeBoundaryDiscrepancy A ≤ k} := by
  rw [Combinatorics.secondTerminalMakerWinsPass_iff_card] at hWin ⊢
  simp only [Finset.card_univ, Fintype.card_fin, Set.mem_ofPred_eq] at hWin ⊢
  exact hWin.mono_family
    (pathGraph_card_check_subset (fun c ↦ c = n / 2 ∨ c = (n + 1) / 2) hCheck)

private lemma isUpperSet_two_pairs {X : Type*} (a₁ a₂ b₁ b₂ : X) :
    IsUpperSet {A : Finset X | (a₁ ∈ A ∨ a₂ ∈ A) ∧ (b₁ ∈ A ∨ b₂ ∈ A)} :=
  fun _ _ hSub ⟨h₁, h₂⟩ ↦
    ⟨h₁.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h)),
     h₂.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩

end SmallPathCombinators

/-! ### 4. Small Path Graphs $P_3, P_4, P_5, P_6$ -/

/-- Admirable-starts game cordiality number of $P_3$: `c_g(P_3) = 0`. -/
@[simp, grind =]
theorem gameCordialityNumber_pathGraph_three : gameCordialityNumber (pathGraph 3) = 0 := by
  rw [← Nat.le_zero, gameCordialityNumber_le_iff_makerWins_discrepancy]
  refine makerWins_pathGraph_le_of_prop (P := fun A : Finset (Fin 3) ↦ (1 : Fin 3) ∈ A)
    ?_ (by decide)
  rw [Combinatorics.terminalMakerWins_def]
  exact Combinatorics.TerminalMakerWinsFrom.makerStep 1 (by decide) <|
    Combinatorics.TerminalMakerWinsFrom.of_mem (fun _ _ hSub h ↦ hSub h) (by decide)

/-- Impish-starts game cordiality number of $P_3$: `c'_g(P_3) = 0`. -/
@[simp, grind =]
theorem gameCordialityImpishNumber_pathGraph_three :
    gameCordialityImpishNumber (pathGraph 3) = 0 := by
  rw [← Nat.le_zero, gameCordialityImpishNumber_le_iff_secondMakerWins_discrepancy]
  refine secondMakerWins_pathGraph_le_of_prop
    (P := fun A : Finset (Fin 3) ↦ (0 : Fin 3) ∈ A ∨ (2 : Fin 3) ∈ A) ?_ (by decide)
  rw [Combinatorics.secondTerminalMakerWins_def,
    ← Combinatorics.terminalMakerWinsAnyPassFrom_canPass_false_iff]
  exact makerWinsAnyPassFrom_false_hit_empty Finset.univ
    {A | (0 : Fin 3) ∈ A ∨ (2 : Fin 3) ∈ A}
    (fun _ _ hSub h ↦ h.elim (fun x ↦ Or.inl (hSub x)) (fun x ↦ Or.inr (hSub x)))
    0 2 (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inr (by decide))

/-- In the Impish-starts pass-once cordiality game on $P_3$, Impish can claim the center vertex
`1` and then pass, forcing positive cut discrepancy: `gameCordialityPassNumber (pathGraph 3) ≠ 0`.
-/
theorem not_gameCordialityPassNumber_pathGraph_three_eq_zero :
    gameCordialityPassNumber (pathGraph 3) ≠ 0 := by
  intro hZero
  have hPass : Combinatorics.SecondTerminalMakerWinsPass (Finset.univ : Finset (Fin 3))
      {A | (pathGraph 3).edgeBoundaryDiscrepancy A ≤ 0} :=
    gameCordialityPassNumber_le_iff_secondMakerWinsPass_discrepancy.mp (by omega)
  have h1 := (Combinatorics.secondTerminalMakerWinsPass_nonempty_iff ⟨0, Finset.mem_univ 0⟩).mp
    hPass 1 (Finset.mem_univ 1)
  have hne1 : ((Finset.univ : Finset (Fin 3)) \ (∅ ∪ {1})).Nonempty := ⟨0, by decide⟩
  obtain ⟨m, hm, hNext⟩ := (Combinatorics.terminalMakerWinsAnyPassFrom_true_step_iff hne1).mp h1
  have hFinish : ∀ a b : Fin 3,
      ((Finset.univ : Finset (Fin 3)) \ ({a} ∪ {1})).Nonempty →
      (∀ x ∈ (Finset.univ : Finset (Fin 3)) \ ({a} ∪ {1}), x = b) →
      (Finset.univ : Finset (Fin 3)) \ (insert b {a} ∪ {1}) = ∅ →
      ¬ (pathGraph 3).edgeBoundaryDiscrepancy (insert b {a}) ≤ 0 →
      ¬ Combinatorics.TerminalMakerWinsAnyPassFrom (Finset.univ : Finset (Fin 3))
        {A | (pathGraph 3).edgeBoundaryDiscrepancy A ≤ 0} false true {a} {1} := by
    intro a b hne2 hOnly hEnd hBad hW
    have hP := ((Combinatorics.terminalMakerWinsAnyPassFrom_false_true_step_iff hne2).mp hW).1
    obtain ⟨m₂, hm₂, hTerm⟩ := (Combinatorics.terminalMakerWinsAnyPassFrom_true_step_iff hne2).mp hP
    rw [hOnly m₂ hm₂] at hTerm
    exact hBad ((Combinatorics.terminalMakerWinsAnyPassFrom_terminal_iff hEnd).mp hTerm)
  fin_cases m
  · exact hFinish 0 2 ⟨2, by decide⟩ (by decide) (by decide)
      (by rw [edgeBoundaryDiscrepancy_eq_natAbs_card]; decide)
      (by simpa using hNext)
  · exact absurd hm (by decide)
  · exact hFinish 2 0 ⟨0, by decide⟩ (by decide) (by decide)
      (by rw [edgeBoundaryDiscrepancy_eq_natAbs_card]; decide)
      (by simpa using hNext)

/-- Pass-once game cordiality number of $P_3$: `c^*_g(P_3) = 2`. -/
@[simp, grind =]
theorem gameCordialityPassNumber_pathGraph_three :
    gameCordialityPassNumber (pathGraph 3) = 2 := by
  have hle : gameCordialityPassNumber (pathGraph 3) ≤ 2 := by
    simpa [ncard_edgeSet_pathGraph] using gameCordialityPassNumber_le_ncard_edgeSet (pathGraph 3)
  have hmod : gameCordialityPassNumber (pathGraph 3) % 2 = 0 := by
    simpa [ncard_edgeSet_pathGraph] using gameCordialityPassNumber_mod_two (pathGraph 3)
  have hne : gameCordialityPassNumber (pathGraph 3) ≠ 0 :=
    not_gameCordialityPassNumber_pathGraph_three_eq_zero
  omega

/-- Admirable wins the Maker-starts cordiality game on `pathGraph 4` at discrepancy threshold `1`.
-/
theorem makerWins_pathGraph_four_le_one :
    Combinatorics.TerminalMakerWins Finset.univ
      {A : Finset (Fin 4) | (pathGraph 4).edgeBoundaryDiscrepancy A ≤ 1} := by
  refine makerWins_pathGraph_le_of_prop
    (P := fun A : Finset (Fin 4) ↦ ((0 : Fin 4) ∈ A ∨ (2 : Fin 4) ∈ A) ∧
      ((1 : Fin 4) ∈ A ∨ (3 : Fin 4) ∈ A)) ?_ (by decide)
  rw [Combinatorics.terminalMakerWins_def,
    ← Combinatorics.terminalMakerWinsAnyPassFrom_canPass_false_iff]
  exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
    makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (isUpperSet_two_pairs 0 2 1 3) 1 3
      (by decide) (by decide) (by decide)
      ⟨Or.inl (by decide), Or.inl (by decide)⟩ ⟨Or.inl (by decide), Or.inr (by decide)⟩

/-- Admirable wins the Impish-starts pass-once cordiality game on `pathGraph 4` at discrepancy
threshold `1`. -/
theorem secondMakerWinsPass_pathGraph_four_le_one :
    Combinatorics.SecondTerminalMakerWinsPass Finset.univ
      {A : Finset (Fin 4) | (pathGraph 4).edgeBoundaryDiscrepancy A ≤ 1} := by
  let 𝒢 : Set (Finset (Fin 4)) :=
    {A | ((0 : Fin 4) ∈ A ∨ (2 : Fin 4) ∈ A) ∧ ((1 : Fin 4) ∈ A ∨ (3 : Fin 4) ∈ A)}
  refine secondMakerWinsPass_pathGraph_le_of_prop
    (P := fun A : Finset (Fin 4) ↦ ((0 : Fin 4) ∈ A ∨ (2 : Fin 4) ∈ A) ∧
      ((1 : Fin 4) ∈ A ∨ (3 : Fin 4) ∈ A)) ?_ (by decide)
  rw [Combinatorics.secondTerminalMakerWinsPass_nonempty_iff ⟨0, Finset.mem_univ 0⟩]
  intro r _
  fin_cases r
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 2 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 1 3
        (by decide) (by decide) (by decide)
        ⟨Or.inr (by decide), Or.inl (by decide)⟩ ⟨Or.inr (by decide), Or.inr (by decide)⟩
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 3 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 0 2
        (by decide) (by decide) (by decide)
        ⟨Or.inl (by decide), Or.inr (by decide)⟩ ⟨Or.inr (by decide), Or.inr (by decide)⟩
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 1 3
        (by decide) (by decide) (by decide)
        ⟨Or.inl (by decide), Or.inl (by decide)⟩ ⟨Or.inl (by decide), Or.inr (by decide)⟩
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 1 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 0 2
        (by decide) (by decide) (by decide)
        ⟨Or.inl (by decide), Or.inl (by decide)⟩ ⟨Or.inr (by decide), Or.inl (by decide)⟩

/-- Admirable-starts game cordiality number of $P_4$: `c_g(P_4) = 1`. -/
@[simp, grind =]
theorem gameCordialityNumber_pathGraph_four : gameCordialityNumber (pathGraph 4) = 1 := by
  have hle := gameCordialityNumber_le_iff_makerWins_discrepancy.mpr makerWins_pathGraph_four_le_one
  have hge := one_le_gameCordialityNumber_of_odd (G := pathGraph 4)
    ⟨1, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-- Pass-once game cordiality number of $P_4$: `c^*_g(P_4) = 1`. -/
@[simp, grind =]
theorem gameCordialityPassNumber_pathGraph_four :
    gameCordialityPassNumber (pathGraph 4) = 1 := by
  have hle := gameCordialityPassNumber_le_iff_secondMakerWinsPass_discrepancy.mpr
    secondMakerWinsPass_pathGraph_four_le_one
  have hge := one_le_gameCordialityPassNumber_of_odd (G := pathGraph 4)
    ⟨1, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-- Impish-starts game cordiality number of $P_4$: `c'_g(P_4) = 1`. -/
@[simp, grind =]
theorem gameCordialityImpishNumber_pathGraph_four :
    gameCordialityImpishNumber (pathGraph 4) = 1 := by
  have hle : gameCordialityImpishNumber (pathGraph 4) ≤ 1 :=
    (gameCordialityImpishNumber_le_gameCordialityPassNumber (pathGraph 4)).trans
      gameCordialityPassNumber_pathGraph_four.le
  have hge := one_le_gameCordialityImpishNumber_of_odd (G := pathGraph 4)
    ⟨1, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

private lemma makerWins_pathGraph_five_le_two :
    Combinatorics.TerminalMakerWins Finset.univ
      {A : Finset (Fin 5) | (pathGraph 5).edgeBoundaryDiscrepancy A ≤ 2} := by
  refine makerWins_pathGraph_le_of_prop
    (P := fun A : Finset (Fin 5) ↦ ((0 : Fin 5) ∈ A ∨ (2 : Fin 5) ∈ A) ∧
      ((1 : Fin 5) ∈ A ∨ (3 : Fin 5) ∈ A)) ?_ (by decide)
  rw [Combinatorics.terminalMakerWins_def,
    ← Combinatorics.terminalMakerWinsAnyPassFrom_canPass_false_iff]
  exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
    makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (isUpperSet_two_pairs 0 2 1 3) 1 3
      (by decide) (by decide) (by decide)
      ⟨Or.inl (by decide), Or.inl (by decide)⟩ ⟨Or.inl (by decide), Or.inr (by decide)⟩

private lemma secondMakerWinsPass_pathGraph_five_le_two :
    Combinatorics.SecondTerminalMakerWinsPass Finset.univ
      {A : Finset (Fin 5) | (pathGraph 5).edgeBoundaryDiscrepancy A ≤ 2} := by
  let 𝒢 : Set (Finset (Fin 5)) :=
    {A | ((0 : Fin 5) ∈ A ∨ (2 : Fin 5) ∈ A) ∧ ((1 : Fin 5) ∈ A ∨ (3 : Fin 5) ∈ A)}
  refine secondMakerWinsPass_pathGraph_le_of_prop
    (P := fun A : Finset (Fin 5) ↦ ((0 : Fin 5) ∈ A ∨ (2 : Fin 5) ∈ A) ∧
      ((1 : Fin 5) ∈ A ∨ (3 : Fin 5) ∈ A)) ?_ (by decide)
  rw [Combinatorics.secondTerminalMakerWinsPass_nonempty_iff ⟨0, Finset.mem_univ 0⟩]
  intro r _
  fin_cases r
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 2 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 1 3
        (by decide) (by decide) (by decide)
        ⟨Or.inr (by decide), Or.inl (by decide)⟩ ⟨Or.inr (by decide), Or.inr (by decide)⟩
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 3 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 0 2
        (by decide) (by decide) (by decide)
        ⟨Or.inl (by decide), Or.inr (by decide)⟩ ⟨Or.inr (by decide), Or.inr (by decide)⟩
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 1 3
        (by decide) (by decide) (by decide)
        ⟨Or.inl (by decide), Or.inl (by decide)⟩ ⟨Or.inl (by decide), Or.inr (by decide)⟩
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 1 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 0 2
        (by decide) (by decide) (by decide)
        ⟨Or.inl (by decide), Or.inl (by decide)⟩ ⟨Or.inr (by decide), Or.inl (by decide)⟩
  · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢 (isUpperSet_two_pairs 0 2 1 3) 1 3
        (by decide) (by decide) (by decide)
        ⟨Or.inl (by decide), Or.inl (by decide)⟩ ⟨Or.inl (by decide), Or.inr (by decide)⟩

private lemma not_gameCordialityImpishNumber_pathGraph_five_le_one :
    ¬ gameCordialityImpishNumber (pathGraph 5) ≤ 1 := by
  rw [gameCordialityImpishNumber_le_iff_secondMakerWins_discrepancy,
    Combinatorics.secondTerminalMakerWins_iff_card,
    ← Combinatorics.firstTerminalBreakerWins_iff_not_secondMakerWins,
    Combinatorics.firstTerminalBreakerWins_def]
  refine Combinatorics.TerminalBreakerWinsFrom.breakerStep 2 (by decide) ?_
  refine Combinatorics.terminalBreakerWinsFrom_of_pairing (by decide) {{0, 4}}
    (by decide) (by decide)
    (fun p₁ hp₁ p₂ hp₂ hne ↦ by revert hp₁ hp₂ hne; revert p₁ p₂; decide) ?_
  rintro W ⟨_, hCard, hDis⟩ hWSub
  rw [Finset.card_univ, Fintype.card_fin] at hCard
  rw [Set.mem_ofPred_eq, edgeBoundaryDiscrepancy_eq_natAbs_card] at hDis
  revert hCard hDis hWSub; revert W; decide

/-- Admirable-starts game cordiality number of $P_5$: `c_g(P_5) = 2`. -/
@[simp, grind =]
theorem gameCordialityNumber_pathGraph_five : gameCordialityNumber (pathGraph 5) = 2 := by
  have hle : gameCordialityNumber (pathGraph 5) ≤ 2 :=
    gameCordialityNumber_le_iff_makerWins_discrepancy.mpr makerWins_pathGraph_five_le_two
  have hgt : ¬ gameCordialityNumber (pathGraph 5) ≤ 1 := by
    rw [gameCordialityNumber_le_iff_makerWins_discrepancy, Combinatorics.terminalMakerWins_iff_card,
      ← Combinatorics.terminalBreakerWins_iff_not_makerWins]
    refine Combinatorics.terminalBreakerWins_of_pairing {{0, 4}, {1, 3}}
      (by decide) (by decide)
      (fun p₁ hp₁ p₂ hp₂ hne ↦ by revert hp₁ hp₂ hne; revert p₁ p₂; decide) ?_
    rintro W ⟨_, hCard, hDis⟩ _
    rw [Finset.card_univ, Fintype.card_fin] at hCard
    rw [Set.mem_ofPred_eq, edgeBoundaryDiscrepancy_eq_natAbs_card] at hDis
    revert hCard hDis; revert W; decide
  omega

/-- Pass-once game cordiality number of $P_5$: `c^*_g(P_5) = 2`. -/
@[simp, grind =]
theorem gameCordialityPassNumber_pathGraph_five :
    gameCordialityPassNumber (pathGraph 5) = 2 := by
  have hle : gameCordialityPassNumber (pathGraph 5) ≤ 2 :=
    gameCordialityPassNumber_le_iff_secondMakerWinsPass_discrepancy.mpr
      secondMakerWinsPass_pathGraph_five_le_two
  have hgtImp := not_gameCordialityImpishNumber_pathGraph_five_le_one
  have hleImp := gameCordialityImpishNumber_le_gameCordialityPassNumber (pathGraph 5)
  omega

/-- Impish-starts game cordiality number of $P_5$: `c'_g(P_5) = 2`. -/
@[simp, grind =]
theorem gameCordialityImpishNumber_pathGraph_five :
    gameCordialityImpishNumber (pathGraph 5) = 2 := by
  have hle : gameCordialityImpishNumber (pathGraph 5) ≤ 2 :=
    (gameCordialityImpishNumber_le_gameCordialityPassNumber (pathGraph 5)).trans
      gameCordialityPassNumber_pathGraph_five.le
  have hgt := not_gameCordialityImpishNumber_pathGraph_five_le_one
  omega

/-- Equality and upper bound across all three game variants on $P_5$:
`c_g(P_5) = c'_g(P_5) = c^*_g(P_5) ≤ 2`. -/
theorem gameCordiality_pathGraph_five_le_two :
    gameCordialityNumber (pathGraph 5) = gameCordialityImpishNumber (pathGraph 5) ∧
      gameCordialityImpishNumber (pathGraph 5) = gameCordialityPassNumber (pathGraph 5) ∧
      gameCordialityPassNumber (pathGraph 5) ≤ 2 := by
  simp

/-- Admirable wins the Maker-starts cordiality game on `pathGraph 6` at discrepancy threshold `1`.
-/
theorem makerWins_pathGraph_six_le_one :
    Combinatorics.TerminalMakerWins Finset.univ
      {A : Finset (Fin 6) | (pathGraph 6).edgeBoundaryDiscrepancy A ≤ 1} := by
  let 𝒢₁ : Set (Finset (Fin 6)) :=
    {A | (0 : Fin 6) ∈ A ∧ (4 : Fin 6) ∈ A ∧ ((3 : Fin 6) ∈ A ∨ (5 : Fin 6) ∈ A)}
  let 𝒢₂ : Set (Finset (Fin 6)) :=
    {A | (0 : Fin 6) ∈ A ∧ (1 : Fin 6) ∈ A ∧
      ((3 : Fin 6) ∈ A ∨ (4 : Fin 6) ∈ A ∨ (5 : Fin 6) ∈ A)}
  have hUp₁ : IsUpperSet 𝒢₁ := fun _ _ hSub ⟨h₀, h₄, h₃₅⟩ ↦
    ⟨hSub h₀, hSub h₄, h₃₅.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩
  have hUp₂ : IsUpperSet 𝒢₂ := fun _ _ hSub ⟨h₀, h₁, h₃₄₅⟩ ↦
    ⟨hSub h₀, hSub h₁, h₃₄₅.elim (fun h ↦ Or.inl (hSub h))
      (fun h ↦ Or.inr (h.elim (fun h4 ↦ Or.inl (hSub h4)) (fun h5 ↦ Or.inr (hSub h5))))⟩
  refine makerWins_pathGraph_le_of_prop
    (P := fun A : Finset (Fin 6) ↦
      ((0 : Fin 6) ∈ A ∧ (4 : Fin 6) ∈ A ∧ ((3 : Fin 6) ∈ A ∨ (5 : Fin 6) ∈ A)) ∨
      ((0 : Fin 6) ∈ A ∧ (1 : Fin 6) ∈ A ∧
        ((3 : Fin 6) ∈ A ∨ (4 : Fin 6) ∈ A ∨ (5 : Fin 6) ∈ A))) ?_ (by decide)
  rw [Combinatorics.terminalMakerWins_def]
  refine Combinatorics.TerminalMakerWinsFrom.makerStep 0 (by decide) ?_
  refine Combinatorics.TerminalMakerWinsFrom.breakerStep ⟨1, by decide⟩ fun r hr ↦ ?_
  rw [← Combinatorics.terminalMakerWinsAnyPassFrom_canPass_false_iff]
  by_cases hr1 : r = 1
  · subst hr1
    exact (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 4 (by decide) <|
      makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢₁ hUp₁ 3 5
        (by decide) (by decide) (by decide)
        ⟨by decide, by decide, Or.inl (by decide)⟩
        ⟨by decide, by decide, Or.inr (by decide)⟩).mono_family
      fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact Or.inl h
  · have h1Mem : (1 : Fin 6) ∈ Finset.univ \ ({0} ∪ insert r ∅) := by
      revert hr hr1; revert r; decide
    refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep (ℱ := 𝒢₂) 1 h1Mem ?_).mono_family
      fun _ h ↦ by
        simp only [𝒢₂, Set.mem_ofPred_eq] at h ⊢
        exact Or.inr h
    by_cases hr3 : r = 3
    · subst hr3
      exact makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢₂ hUp₂ 4 5
        (by decide) (by decide) (by decide)
        ⟨by decide, by decide, Or.inr (Or.inl (by decide))⟩
        ⟨by decide, by decide, Or.inr (Or.inr (by decide))⟩
    · by_cases hr4 : r = 4
      · subst hr4
        exact makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢₂ hUp₂ 3 5
          (by decide) (by decide) (by decide)
          ⟨by decide, by decide, Or.inl (by decide)⟩
          ⟨by decide, by decide, Or.inr (Or.inr (by decide))⟩
      · have h3Mem : (3 : Fin 6) ∈ Finset.univ \ (insert 1 {0} ∪ insert r ∅) := by
          revert hr hr1 hr3 hr4; revert r; decide
        have h4Mem : (4 : Fin 6) ∈ Finset.univ \ (insert 1 {0} ∪ insert r ∅) := by
          revert hr hr1 hr3 hr4; revert r; decide
        exact makerWinsAnyPassFrom_false_hit_empty Finset.univ 𝒢₂ hUp₂ 3 4
          (by decide) h3Mem h4Mem
          ⟨by decide, by decide, Or.inl (by decide)⟩
          ⟨by decide, by decide, Or.inr (Or.inl (by decide))⟩

private abbrev p6PassSafe (A : Finset (Fin 6)) : Prop :=
  (Disjoint A {0} ∧ (2 : Fin 6) ∈ A ∧ ((3 : Fin 6) ∈ A ∨ (5 : Fin 6) ∈ A)) ∨
  (Disjoint A {2} ∧ (0 : Fin 6) ∈ A ∧ ((1 : Fin 6) ∈ A ∨ (4 : Fin 6) ∈ A)) ∨
  ((4 : Fin 6) ∈ A ∧ ((0 : Fin 6) ∈ A ∨ (2 : Fin 6) ∈ A) ∧
    ((3 : Fin 6) ∈ A ∨ (5 : Fin 6) ∈ A)) ∨
  (Disjoint A {5} ∧ (3 : Fin 6) ∈ A ∧ ((0 : Fin 6) ∈ A ∨ (2 : Fin 6) ∈ A)) ∨
  (Disjoint A {3} ∧ (5 : Fin 6) ∈ A ∧ ((1 : Fin 6) ∈ A ∨ (4 : Fin 6) ∈ A)) ∨
  ((1 : Fin 6) ∈ A ∧ ((3 : Fin 6) ∈ A ∨ (5 : Fin 6) ∈ A) ∧
    ((0 : Fin 6) ∈ A ∨ (2 : Fin 6) ∈ A))

/-- Admirable wins the Impish-starts pass-once cordiality game on `pathGraph 6` at discrepancy
threshold `1`. -/
theorem secondMakerWinsPass_pathGraph_six_le_one :
    Combinatorics.SecondTerminalMakerWinsPass Finset.univ
      {A : Finset (Fin 6) | (pathGraph 6).edgeBoundaryDiscrepancy A ≤ 1} := by
  have hUpPair : ∀ u v w : Fin 6, IsUpperSet
      {A : Finset (Fin 6) | u ∈ A ∧ (v ∈ A ∨ w ∈ A)} := fun u v w _ _ hSub ⟨hu, hvw⟩ ↦
    ⟨hSub hu, hvw.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩
  have hUpTwoPair : ∀ u a₁ a₂ b₁ b₂ : Fin 6, IsUpperSet
      {A : Finset (Fin 6) | u ∈ A ∧ (a₁ ∈ A ∨ a₂ ∈ A) ∧ (b₁ ∈ A ∨ b₂ ∈ A)} :=
    fun u a₁ a₂ b₁ b₂ _ _ hSub ⟨hu, ha, hb⟩ ↦
      ⟨hSub hu,
       ha.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h)),
       hb.elim (fun h ↦ Or.inl (hSub h)) (fun h ↦ Or.inr (hSub h))⟩
  refine secondMakerWinsPass_pathGraph_le_of_prop (P := p6PassSafe) ?_ (by decide)
  rw [Combinatorics.secondTerminalMakerWinsPass_nonempty_iff ⟨0, Finset.mem_univ 0⟩]
  intro r _
  fin_cases r
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 2 (by decide) <|
      makerWinsAnyPassFrom_false_hit_pair Finset.univ {0} _ (hUpPair 2 3 5) 3 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inr (by decide)⟩).mono_family
      fun A hA ↦ by simp only [Set.mem_ofPred_eq] at hA ⊢; exact Or.inl ⟨hA.1, hA.2⟩
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep
      (ℱ := {S : Finset (Fin 6) | (4 : Fin 6) ∈ S ∧ ((0 : Fin 6) ∈ S ∨ (2 : Fin 6) ∈ S) ∧
        ((3 : Fin 6) ∈ S ∨ (5 : Fin 6) ∈ S)}) 4 (by decide) ?_).mono_family
      fun A hA ↦ by
        simp only [Set.mem_ofPred_eq] at hA ⊢
        exact Or.inr (Or.inr (Or.inl hA))
    refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerCanPass
      ⟨0, by decide⟩ ?_ fun r₂ hr₂ ↦ ?_
    · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
        makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 4 0 2 3 5) 3 5
          (by decide) (by decide) (by decide)
          ⟨by decide, Or.inl (by decide), Or.inl (by decide)⟩
          ⟨by decide, Or.inl (by decide), Or.inr (by decide)⟩
    · fin_cases r₂
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 2 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 4 0 2 3 5) 3 5
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inr (by decide), Or.inl (by decide)⟩
            ⟨by decide, Or.inr (by decide), Or.inr (by decide)⟩
      · exact absurd hr₂ (by decide)
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 4 0 2 3 5) 3 5
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inl (by decide), Or.inl (by decide)⟩
            ⟨by decide, Or.inl (by decide), Or.inr (by decide)⟩
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 5 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 4 0 2 3 5) 0 2
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inl (by decide), Or.inr (by decide)⟩
            ⟨by decide, Or.inr (by decide), Or.inr (by decide)⟩
      · exact absurd hr₂ (by decide)
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 3 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 4 0 2 3 5) 0 2
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inl (by decide), Or.inl (by decide)⟩
            ⟨by decide, Or.inr (by decide), Or.inl (by decide)⟩
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
      makerWinsAnyPassFrom_false_hit_pair Finset.univ {2} _ (hUpPair 0 1 4) 1 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inr (by decide)⟩).mono_family
      fun A hA ↦ by simp only [Set.mem_ofPred_eq] at hA ⊢; exact Or.inr (Or.inl ⟨hA.1, hA.2⟩)
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 5 (by decide) <|
      makerWinsAnyPassFrom_false_hit_pair Finset.univ {3} _ (hUpPair 5 1 4) 1 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inr (by decide)⟩).mono_family
      fun A hA ↦ by
        simp only [Set.mem_ofPred_eq] at hA ⊢
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA.1, hA.2⟩))))
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep
      (ℱ := {S : Finset (Fin 6) | (1 : Fin 6) ∈ S ∧ ((3 : Fin 6) ∈ S ∨ (5 : Fin 6) ∈ S) ∧
        ((0 : Fin 6) ∈ S ∨ (2 : Fin 6) ∈ S)}) 1 (by decide) ?_).mono_family
      fun A hA ↦ by
        simp only [Set.mem_ofPred_eq] at hA ⊢
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA))))
    refine Combinatorics.TerminalMakerWinsAnyPassFrom.breakerCanPass
      ⟨0, by decide⟩ ?_ fun r₂ hr₂ ↦ ?_
    · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 5 (by decide) <|
        makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 1 3 5 0 2) 0 2
          (by decide) (by decide) (by decide)
          ⟨by decide, Or.inr (by decide), Or.inl (by decide)⟩
          ⟨by decide, Or.inr (by decide), Or.inr (by decide)⟩
    · fin_cases r₂
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 2 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 1 3 5 0 2) 3 5
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inl (by decide), Or.inr (by decide)⟩
            ⟨by decide, Or.inr (by decide), Or.inr (by decide)⟩
      · exact absurd hr₂ (by decide)
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 0 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 1 3 5 0 2) 3 5
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inl (by decide), Or.inl (by decide)⟩
            ⟨by decide, Or.inr (by decide), Or.inl (by decide)⟩
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 5 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 1 3 5 0 2) 0 2
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inr (by decide), Or.inl (by decide)⟩
            ⟨by decide, Or.inr (by decide), Or.inr (by decide)⟩
      · exact absurd hr₂ (by decide)
      · exact Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 3 (by decide) <|
          makerWinsAnyPassFrom_false_hit_empty Finset.univ _ (hUpTwoPair 1 3 5 0 2) 0 2
            (by decide) (by decide) (by decide)
            ⟨by decide, Or.inl (by decide), Or.inl (by decide)⟩
            ⟨by decide, Or.inl (by decide), Or.inr (by decide)⟩
  · refine (Combinatorics.TerminalMakerWinsAnyPassFrom.makerStep 3 (by decide) <|
      makerWinsAnyPassFrom_false_hit_pair Finset.univ {5} _ (hUpPair 3 0 2) 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inr (by decide)⟩).mono_family
      fun A hA ↦ by
        simp only [Set.mem_ofPred_eq] at hA ⊢
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA.1, hA.2⟩)))

/-- Admirable-starts game cordiality number of $P_6$: `c_g(P_6) = 1`. -/
@[simp, grind =]
theorem gameCordialityNumber_pathGraph_six : gameCordialityNumber (pathGraph 6) = 1 := by
  have hle := gameCordialityNumber_le_iff_makerWins_discrepancy.mpr makerWins_pathGraph_six_le_one
  have hge := one_le_gameCordialityNumber_of_odd (G := pathGraph 6)
    ⟨2, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-- Pass-once game cordiality number of $P_6$: `c^*_g(P_6) = 1`. -/
@[simp, grind =]
theorem gameCordialityPassNumber_pathGraph_six :
    gameCordialityPassNumber (pathGraph 6) = 1 := by
  have hle := gameCordialityPassNumber_le_iff_secondMakerWinsPass_discrepancy.mpr
    secondMakerWinsPass_pathGraph_six_le_one
  have hge := one_le_gameCordialityPassNumber_of_odd (G := pathGraph 6)
    ⟨2, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-- Impish-starts game cordiality number of $P_6$: `c'_g(P_6) = 1`. -/
@[simp, grind =]
theorem gameCordialityImpishNumber_pathGraph_six :
    gameCordialityImpishNumber (pathGraph 6) = 1 := by
  have hle : gameCordialityImpishNumber (pathGraph 6) ≤ 1 :=
    (gameCordialityImpishNumber_le_gameCordialityPassNumber (pathGraph 6)).trans
      gameCordialityPassNumber_pathGraph_six.le
  have hge := one_le_gameCordialityImpishNumber_of_odd (G := pathGraph 6)
    ⟨2, by rw [ncard_edgeSet_pathGraph]; decide⟩
  omega

/-! ### 5. Upper Bounds for All Path Graphs and Open Question on $P_n$ -/

/-- Period-$6$ subgame reduction step for path graphs ($n \ge 7$):
`c_g(P_n) ≤ c_g(P_{n - 6}) + 2`. -/
theorem gameCordialityNumber_pathGraph_step {n : ℕ} (hn : 7 ≤ n) :
    gameCordialityNumber (pathGraph n) ≤ gameCordialityNumber (pathGraph (n - 6)) + 2 := by
  let S : Finset (Fin n) := pathSuffixFinset n 6
  have hne : (Finset.univ \ S).Nonempty :=
    ⟨⟨0, by omega⟩, by simp only [S, pathSuffixFinset, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_filter]; omega⟩
  have hEven : Even #S := by
    rw [card_pathSuffixFinset (by omega)]; exact ⟨3, rfl⟩
  have hStep := gameCordialityNumber_le_induce_sdiff_add_induce (G := pathGraph n) hne hEven
  rw [iso_gameCordialityNumber_eq (pathInducePrefixIso (n := n) (k := 6) (by omega)),
    iso_gameCordialityNumber_eq (pathInduceSuffixIso (n := n) (k := 6) (by omega)),
    iso_gameCordialityPassNumber_eq (pathInduceSuffixIso (n := n) (k := 6) (by omega)),
    edgeBoundaryCard_pathSuffixFinset (n := n) (k := 6) (by omega) (by omega),
    gameCordialityNumber_pathGraph_six, gameCordialityPassNumber_pathGraph_six] at hStep
  omega

/-- Modulo-$6$ floor upper bound on `gameCordialityNumber (pathGraph n)` for $n \ge 1$. -/
theorem gameCordialityNumber_pathGraph_le_mod_six {n : ℕ} (hn : 1 ≤ n) :
    (gameCordialityNumber (pathGraph n) : ℤ) ≤
      if n % 6 = 0 then 2 * (n / 6 : ℤ) - 1
      else if n % 6 = 1 ∨ n % 6 = 3 then 2 * (n / 6 : ℤ)
      else if n % 6 = 2 ∨ n % 6 = 4 then 2 * (n / 6 : ℤ) + 1
      else 2 * (n / 6 : ℤ) + 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hle : n ≤ 6
    · interval_cases n <;> simp
    · have hStep := gameCordialityNumber_pathGraph_step (n := n) (by omega)
      have ih' := ih (n - 6) (by omega) (by omega)
      split_ifs at ih' ⊢ <;> omega

/-- Integer-multiplied modulo-$3$ upper bound on `gameCordialityNumber (pathGraph n)` for
$n \ge 3$. -/
theorem three_mul_gameCordialityNumber_pathGraph_le {n : ℕ} (hn : 3 ≤ n) :
    3 * (gameCordialityNumber (pathGraph n) : ℤ) ≤
      if n % 3 = 0 then (n : ℤ) - 3
      else if n % 3 = 1 then (n : ℤ) - 1
      else (n : ℤ) + 1 := by
  have h6 := gameCordialityNumber_pathGraph_le_mod_six (n := n) (by omega)
  split_ifs at h6 ⊢ <;> omega

/-- Upper bound on the game cordiality number of `pathGraph n` for any integer $n \ge 3$:
$c_g(P_n) \le (n - 3)/3$ if $n \equiv 0 \pmod 3$, $(n - 1)/3$ if $n \equiv 1 \pmod 3$, and
$(n + 1)/3$ if $n \equiv 2 \pmod 3$. -/
theorem gameCordialityNumber_pathGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (gameCordialityNumber (pathGraph n) : ℝ) ≤
      if n % 3 = 0 then ((n : ℝ) - 3) / 3
      else if n % 3 = 1 then ((n : ℝ) - 1) / 3
      else ((n : ℝ) + 1) / 3 := by
  have h3 := three_mul_gameCordialityNumber_pathGraph_le hn
  have hReal : (3 : ℝ) * (gameCordialityNumber (pathGraph n) : ℝ) ≤
      ((if n % 3 = 0 then (n : ℤ) - 3
        else if n % 3 = 1 then (n : ℤ) - 1
        else (n : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast h3
  split_ifs at hReal ⊢ <;> push_cast at hReal <;> linarith

/-- When $n \ge 3$ and $n \equiv 0 \pmod 3$, $c_g(P_n) \le (n - 3) / 3$. -/
theorem gameCordialityNumber_pathGraph_le_of_mod_three_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 0) :
    (gameCordialityNumber (pathGraph n) : ℝ) ≤ ((n : ℝ) - 3) / 3 := by
  simpa [hmod] using gameCordialityNumber_pathGraph_le hn

/-- When $n \ge 3$ and $n \equiv 1 \pmod 3$, $c_g(P_n) \le (n - 1) / 3$. -/
theorem gameCordialityNumber_pathGraph_le_of_mod_three_eq_one {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 1) :
    (gameCordialityNumber (pathGraph n) : ℝ) ≤ ((n : ℝ) - 1) / 3 := by
  have h0 : n % 3 ≠ 0 := by omega
  simpa [h0, hmod] using gameCordialityNumber_pathGraph_le hn

/-- When $n \ge 3$ and $n \equiv 2 \pmod 3$, $c_g(P_n) \le (n + 1) / 3$. -/
theorem gameCordialityNumber_pathGraph_le_of_mod_three_eq_two {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 2) :
    (gameCordialityNumber (pathGraph n) : ℝ) ≤ ((n : ℝ) + 1) / 3 := by
  have h0 : n % 3 ≠ 0 := by omega
  have h1 : n % 3 ≠ 1 := by omega
  simpa [h0, h1] using gameCordialityNumber_pathGraph_le hn

/-- Universal half-order upper bound `2 * gameCordialityNumber (pathGraph n) ≤ n` valid for every
natural number `n`. -/
theorem two_mul_gameCordialityNumber_pathGraph_le (n : ℕ) :
    2 * gameCordialityNumber (pathGraph n) ≤ n := by
  by_cases hn : n < 6
  · interval_cases n <;> simp
  · have h3 := three_mul_gameCordialityNumber_pathGraph_le (n := n) (by omega)
    split_ifs at h3 <;> omega

/-- Open problem asking whether `gameCordialityNumber (pathGraph n)` assumes each of the values `0`
and `1` for infinitely many natural numbers `n`. -/
def PathGameCordialityZeroOneInfinitelyOften : Prop :=
  {n : ℕ | gameCordialityNumber (pathGraph n) = 0}.Infinite ∧
    {n : ℕ | gameCordialityNumber (pathGraph n) = 1}.Infinite

/-- Definitional expansion of `Papers.arxiv_2403_18060.PathGameCordialityZeroOneInfinitelyOften`.
-/
theorem pathGameCordialityZeroOneInfinitelyOften_def :
    PathGameCordialityZeroOneInfinitelyOften =
      ({n : ℕ | gameCordialityNumber (pathGraph n) = 0}.Infinite ∧
        {n : ℕ | gameCordialityNumber (pathGraph n) = 1}.Infinite) := rfl

@[simp, grind =]
theorem pathGameCordialityZeroOneInfinitelyOften_iff :
    PathGameCordialityZeroOneInfinitelyOften ↔
      {n : ℕ | gameCordialityNumber (pathGraph n) = 0}.Infinite ∧
        {n : ℕ | gameCordialityNumber (pathGraph n) = 1}.Infinite := Iff.rfl

/-! ### 6. Game Balance Number of Path Graphs and Open Question on $b_g(G) \ge 0$ -/

private lemma map_univ_subtype_fin {n : ℕ} (U : Finset (Fin n)) :
    (Finset.univ : Finset ↥U).map (Function.Embedding.subtype _) = U := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype,
    Subtype.exists, exists_prop, exists_eq_right]

private lemma subtype_map_subtype_fin {n : ℕ} {U : Finset (Fin n)} (T : Finset ↥U) :
    (T.map (Function.Embedding.subtype _)).subtype (· ∈ U) = T := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hT, hEq⟩ ↦ by subst hEq; exact hT, fun hT ↦ ⟨x, hx, hT, rfl⟩⟩

/-- Period-$2$ Impish follow-the-leader step for the balance game on path graphs ($n \ge 3$):
`b_g(P_{n - 2}) ≤ b_g(P_n)`. -/
theorem gameBalanceNumber_pathGraph_step {n : ℕ} (hn : 3 ≤ n) :
    gameBalanceNumber (pathGraph (n - 2)) ≤ gameBalanceNumber (pathGraph n) := by
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := by intro h; have := Fin.mk.inj h; omega
  have hSuf : pathSuffixFinset n 2 = {u, v} := by
    ext x
    simp only [pathSuffixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, u, v]
    omega
  let B₁ : Finset (Fin n) := Finset.univ \ {u, v}
  have hB₁_eq : B₁ = Finset.univ \ pathSuffixFinset n 2 := by rw [hSuf]
  have hDisj : Disjoint B₁ {u, v} := Finset.sdiff_disjoint
  have hne : B₁.Nonempty := ⟨⟨0, by omega⟩, by
    simp only [B₁, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, u, v]; omega⟩
  have hUnion : B₁ ∪ {u, v} = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  let k : ℤ := gameBalanceNumber (pathGraph (n - 2)) - 1
  suffices hNotLe : ¬ gameBalanceNumber (pathGraph n) ≤ k by omega
  rw [gameBalanceNumber_le_iff_makerWins_discrepancy,
    ← Combinatorics.terminalBreakerWins_iff_not_makerWins]
  have hIsoBal : gameBalanceNumber ((pathGraph n).induce ((B₁ : Finset (Fin n)) : Set (Fin n))) =
      gameBalanceNumber (pathGraph (n - 2)) := by
    rw [hB₁_eq]
    exact iso_gameBalanceNumber_eq (pathInducePrefixIso (n := n) (k := 2) (by omega))
  have hB₁_sub : Combinatorics.TerminalBreakerWins (Finset.univ : Finset ↥B₁)
      {T | ((pathGraph n).induce
        ((B₁ : Finset (Fin n)) : Set (Fin n))).signedEdgeBoundaryDiscrepancy T ≤ k} := by
    rw [Combinatorics.terminalBreakerWins_iff_not_makerWins,
      ← gameBalanceNumber_le_iff_makerWins_discrepancy, hIsoBal]
    omega
  let ℱ₁ : Set (Finset (Fin n)) :=
    {A₁ | ((pathGraph n).induce
      ((B₁ : Finset (Fin n)) : Set (Fin n))).signedEdgeBoundaryDiscrepancy
        (A₁.subtype (· ∈ B₁)) ≤ k}
  have hB₁_win : Combinatorics.TerminalBreakerWins B₁ ℱ₁ := by
    rw [Combinatorics.terminalBreakerWins_def, ← map_univ_subtype_fin B₁]
    simpa [Finset.map_empty] using
      (Combinatorics.terminalBreakerWinsFrom_map_iff_of_subset (Function.Embedding.subtype _)
        (fun T _ ↦ by simp [ℱ₁, subtype_map_subtype_fin])
        (makerTurn := true) (Finset.empty_subset _) (Finset.empty_subset _)).mpr hB₁_sub
  rw [← hUnion]
  refine Combinatorics.terminalBreakerWins_union_pair hDisj hne huv hB₁_win ?_
  intro A _ hLose₁ hCard₂
  have hSub₁ : (A ∩ B₁).subtype (· ∈ B₁) = A.subtype (· ∈ B₁) := by
    ext ⟨x, hx⟩; simp [hx]
  have hk₁ : k + 1 ≤
      ((pathGraph n).induce ((B₁ : Finset (Fin n)) : Set (Fin n))).signedEdgeBoundaryDiscrepancy
        (A.subtype (· ∈ B₁)) := by
    simp only [ℱ₁, Set.mem_ofPred_eq, hSub₁] at hLose₁
    omega
  have hPairSdis :
      ((pathGraph n).induce (({u, v} : Finset (Fin n)) : Set (Fin n))).signedEdgeBoundaryDiscrepancy
        (A.subtype (· ∈ ({u, v} : Finset (Fin n)))) = 1 := by
    let eIso : (pathGraph n).induce (({u, v} : Finset (Fin n)) : Set (Fin n)) ≃g pathGraph 2 :=
      { toFun := fun x ↦ if x.1 = u then 0 else 1
        invFun := fun j ↦ if j = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩
        left_inv := fun x ↦ by
          have hx : x.1 = u ∨ x.1 = v := by simpa using x.2
          rcases hx with hxu | hxv
          · ext; simp [hxu]
          · ext; simp [hxv, huv.symm]
        right_inv := fun j ↦ by
          fin_cases j
          · simp
          · simp [huv.symm]
        map_rel_iff' := fun {x y} ↦ by
          have hx : x.1 = u ∨ x.1 = v := by simpa using x.2
          have hy : y.1 = u ∨ y.1 = v := by simpa using y.2
          have huvAdj : (pathGraph n).Adj u v :=
            pathGraph_adj.mpr (Or.inl (by change (n - 2) + 1 = n - 1; omega))
          have h01 : (pathGraph 2).Adj 0 1 := by decide
          rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
          · simp [hxu, hyu]
          · simp [hxu, hyv, huv.symm, huvAdj, h01]
          · simp [hxv, hyu, huv.symm, huvAdj.symm, h01.symm]
          · simp [hxv, hyv] }
    rw [← eIso.signedEdgeBoundaryDiscrepancy_map,
      signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset,
      card_edgeFinset_pathGraph 2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hCard₂
    have hwMem : w ∈ A ∩ {u, v} := hw ▸ Finset.mem_singleton_self w
    obtain ⟨hwA, hwUV⟩ := Finset.mem_inter.mp hwMem
    have hCut : (pathGraph 2).edgeBoundaryCard
        ((A.subtype (· ∈ ({u, v} : Finset (Fin n)))).map eIso.toEquiv.toEmbedding) = 1 := by
      rcases Finset.mem_insert.mp hwUV with rfl | hwV
      · have hvA : v ∉ A := fun hvMem ↦
          huv (Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨hvMem, by simp⟩)).symm
        have hMapEq : (A.subtype (· ∈ ({u, v} : Finset (Fin n)))).map eIso.toEquiv.toEmbedding =
            {0} := by
          ext j; simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists,
            Finset.mem_singleton]
          constructor
          · rintro ⟨x, hxUV, hxA, rfl⟩
            rcases Finset.mem_insert.mp hxUV with rfl | hxV
            · simp [eIso]
            · exact absurd (Finset.mem_singleton.mp hxV ▸ hxA) hvA
          · rintro rfl
            exact ⟨u, by simp, hwA, by simp [eIso]⟩
        rw [hMapEq, edgeBoundaryCard_eq_card_edgeBoundaryFinset]; decide
      · rw [Finset.mem_singleton] at hwV; subst hwV
        have huA : u ∉ A := fun huMem ↦
          huv (Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨huMem, by simp⟩))
        have hMapEq : (A.subtype (· ∈ ({u, v} : Finset (Fin n)))).map eIso.toEquiv.toEmbedding =
            {1} := by
          ext j; simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists,
            Finset.mem_singleton]
          constructor
          · rintro ⟨x, hxUV, hxA, rfl⟩
            rcases Finset.mem_insert.mp hxUV with rfl | hxV
            · exact absurd hxA huA
            · rw [Finset.mem_singleton] at hxV; subst hxV
              simp [eIso, huv.symm]
          · rintro rfl
            exact ⟨v, by simp, hwA, by simp [eIso, huv.symm]⟩
        rw [hMapEq, edgeBoundaryCard_eq_card_edgeBoundaryFinset]; decide
    rw [hCut]; omega
  have hDecomp := (pathGraph n).signedEdgeBoundaryDiscrepancy_eq_induce_add_induce_sdiff_add
    {u, v} A
  have hBridge : (pathGraph n).edgeBoundaryCard {u, v} = 1 := by
    rw [← hSuf]; exact edgeBoundaryCard_pathSuffixFinset (n := n) (k := 2) (by omega) (by omega)
  rw [hPairSdis, hBridge] at hDecomp
  change ¬ (pathGraph n).signedEdgeBoundaryDiscrepancy A ≤ k
  change k + 1 ≤ ((pathGraph n).induce
      ((Finset.univ \ {u, v} : Finset (Fin n)) : Set (Fin n))).signedEdgeBoundaryDiscrepancy
    (A.subtype (· ∈ Finset.univ \ {u, v})) at hk₁
  omega

/-- For any integer $n \ge 2$, the game balance number of `pathGraph n` is nonnegative:
`0 ≤ b_g(P_n)`. -/
theorem gameBalanceNumber_pathGraph_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ gameBalanceNumber (pathGraph n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn2 : n = 2
    · subst hn2; simp
    · by_cases hn3 : n = 3
      · subst hn3
        have hStep := gameBalanceNumber_pathGraph_step (n := 3) (by omega)
        simpa using hStep
      · have hStep := gameBalanceNumber_pathGraph_step (n := n) (by omega)
        have ih' := ih (n - 2) (by omega) (by omega)
        omega

/-- Unconditional nonnegativity `0 ≤ gameBalanceNumber (pathGraph n)` for every natural number `n`.
-/
theorem gameBalanceNumber_pathGraph_nonneg_all (n : ℕ) :
    0 ≤ gameBalanceNumber (pathGraph n) := by
  by_cases hn : 2 ≤ n
  · exact gameBalanceNumber_pathGraph_nonneg hn
  · interval_cases n <;> simp

/-- Open question asking whether `0 ≤ gameBalanceNumber G` holds for every finite simple graph `G`
on `Fin n`. -/
def GameBalanceNonnegQuestion : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 ≤ gameBalanceNumber G

/-- Definitional expansion of `Papers.arxiv_2403_18060.GameBalanceNonnegQuestion`. -/
theorem gameBalanceNonnegQuestion_def :
    GameBalanceNonnegQuestion =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 ≤ gameBalanceNumber G := rfl

@[simp, grind =]
theorem gameBalanceNonnegQuestion_iff :
    GameBalanceNonnegQuestion ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 ≤ gameBalanceNumber G := Iff.rfl

/-- Universe-polymorphic equivalence between `Papers.arxiv_2403_18060.GameBalanceNonnegQuestion`
on `Fin n` and
nonnegativity of `gameBalanceNumber G` for all finite simple graphs over `V : Type u`. -/
theorem gameBalanceNonnegQuestion_iff_forall.{u} :
    GameBalanceNonnegQuestion ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 0 ≤ gameBalanceNumber G := by
  constructor
  · intro h V _ G
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    rw [← iso_gameBalanceNumber_eq iso]
    exact h (Fintype.card V) (G.comap e)
  · intro h n G
    let iso : G.comap (ULift.down : ULift.{u} (Fin n) → Fin n) ≃g G :=
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    rw [← iso_gameBalanceNumber_eq iso]
    exact h (G.comap ULift.down)

end Papers.arxiv_2403_18060
