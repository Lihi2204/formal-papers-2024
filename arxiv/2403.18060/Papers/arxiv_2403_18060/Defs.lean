module

/- Source paper attribution (adapted work):
   Adapted from: Elliot Krop, Aryan Mittal, and Michael C. Wigal,
   "The Cordiality Game and the Game Cordiality Number", arXiv:2403.18060 (v1),
   https://arxiv.org/abs/2403.18060v1 (DOI: 10.1007/s00373-024-02798-1).
   Copyright (c) 2024 Elliot Krop, Aryan Mittal, and Michael C. Wigal; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.CordialLabeling
public import PaperLib.Combinatorics.PositionalGame.PassMakerBreaker
public import PaperLib.Combinatorics.PositionalGame.MakerBreakerMinimax

/-!
# The Cordiality Game, Game Cordiality Numbers, and the Balance Game

This module formalizes the positional game invariants and general structural properties introduced
in Sections 1 and 4 of Elliot Krop, Aryan Mittal, and Michael C. Wigal, *The Cordiality Game and
the Game Cordiality Number* (`arXiv:2403.18060v1`), on finite simple graphs `SimpleGraph V` under
standard Lean axioms.

Two players, Admirable (labeling claimed vertices by `0`, playing as Maker) and Impish (labeling
claimed vertices by `1`, playing as Breaker), alternate claiming previously unlabeled vertices of a
finite graph `G` until all vertices are labeled. Writing `A` for the set of vertices claimed by
Admirable, the induced edge labeling assigns `1` to edges crossing the cut `(A, V \ A)` and `0` to
monochromatic edges:
- In the **cordiality game** (`Papers.arxiv_2403_18060.gameCordialityNumber`, $c_g(G)$), Admirable
  starts and
  minimizes the unsigned cut discrepancy $\mathrm{dis}_G(A) = |2\phi_G(A) - |E(G)||$ while Impish
  maximizes it.
- In the **Impish-starts cordiality game** (`Papers.arxiv_2403_18060.gameCordialityImpishNumber`,
  $c'_g(G)$),
  Impish moves first without passing.
- In the **pass-once cordiality game** (`Papers.arxiv_2403_18060.gameCordialityPassNumber`,
  $c^*_g(G)$), Impish
  moves first and may pass at most once on a subsequent turn while unlabeled vertices remain, so
  that Admirable moves twice consecutively.
- In the **balance game** (`Papers.arxiv_2403_18060.gameBalanceNumber`, $b_g(G)$, Section 4),
  Admirable starts
  and minimizes the signed cut discrepancy $2\phi_G(A) - |E(G)| = e_1 - e_0$ while Impish maximizes
  it.

## Main declarations

- `Papers.arxiv_2403_18060.gameCordialityNumber`,
  `Papers.arxiv_2403_18060.gameCordialityImpishNumber`,
  `Papers.arxiv_2403_18060.gameCordialityPassNumber`,
  `Papers.arxiv_2403_18060.gameBalanceNumber`: the game cordiality
  numbers $c_g(G), c'_g(G), c^*_g(G) \in \mathbb{N}$ and the game balance number
  $b_g(G) \in \mathbb{Z}$, defined without decidability assumptions on `V` or `G.Adj`.
- `Papers.arxiv_2403_18060.cordialityWinningFamily`,
  `Papers.arxiv_2403_18060.balanceWinningFamily`,
  `SimpleGraph.gameCordialityNumber_le_iff_makerWins`,
  `SimpleGraph.makerWins_cordialityWinningFamily_self`,
  `SimpleGraph.gameBalanceNumber_le_iff_makerWins`,
  `SimpleGraph.makerWins_balanceWinningFamily_self`: exact Maker–Breaker translations with balanced
  bipartition target families $\mathcal{F}_k$.
- `Papers.arxiv_2403_18060.gameCordialityImpishNumber_le_gameCordialityPassNumber`,
  `Papers.arxiv_2403_18060.gameBalanceNumber_le_gameCordialityNumber`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_le_ncard_edgeSet`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_mod_two`,
  `SimpleGraph.one_le_gameCordialityNumber_of_odd`,
  `Papers.arxiv_2403_18060.iso_gameCordialityNumber_eq`: general monotonicity, edge-count upper
  bounds,
  modulo-$2$ parity identities, odd-edge lower bounds, and graph isomorphism invariance.
- `Papers.arxiv_2403_18060.incidentSpanningSubgraph`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_le_induce_sdiff_add`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_le_induce_sdiff_add_induce`: spanning subgraph of
  edges
  incident to an even-sized vertex set `S` and the follow-the-leader subgame reduction used for
  both paths and trees.

## Source correspondence

- Section 1 (`arXiv:2403.18060v1`, pp. 1–3): cordial and $3$-cordial graphs and Hovey's conjecture
  (`SimpleGraph.IsCordial`, `SimpleGraph.IsKCordial`, `SimpleGraph.HoveyThreeCordialConjecture`),
  $c_g(G)$ (`Papers.arxiv_2403_18060.gameCordialityNumber`), $c'_g(G)$
  (`Papers.arxiv_2403_18060.gameCordialityImpishNumber`), $c^*_g(G)$
  (`Papers.arxiv_2403_18060.gameCordialityPassNumber`),
  pass inequality $c'_g(G) \le c^*_g(G)$
  (`Papers.arxiv_2403_18060.gameCordialityImpishNumber_le_gameCordialityPassNumber`),
  Maker–Breaker family
  $\mathcal{F}_k$ (`Papers.arxiv_2403_18060.cordialityWinningFamily`,
  `SimpleGraph.gameCordialityNumber_le_iff_makerWins`), and discrepancy parity with $|E(G)|$
  (`Papers.arxiv_2403_18060.gameCordialityNumber_mod_two`).
- Section 3 (`arXiv:2403.18060v1`, p. 5): Admirable's even-order follow-the-leader decomposition
  across $T'$ and $S$ (`Papers.arxiv_2403_18060.gameCordialityNumber_le_induce_sdiff_add`).
- Section 4 (`arXiv:2403.18060v1`, p. 11): balance game and $b_g(G)$
  (`Papers.arxiv_2403_18060.gameBalanceNumber`), Maker–Breaker family $\mathcal{F}_k$
  (`Papers.arxiv_2403_18060.balanceWinningFamily`,
  `SimpleGraph.gameBalanceNumber_le_iff_makerWins`), and the
  inequality $b_g(G) \le c_g(G)$
  (`Papers.arxiv_2403_18060.gameBalanceNumber_le_gameCordialityNumber`).

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph
export PaperLib.SimpleGraph.CordialLabeling (
  edgeBoundaryCard signedEdgeBoundaryDiscrepancy signedEdgeBoundaryDiscrepancy_def
  edgeBoundaryDiscrepancy edgeBoundaryDiscrepancy_def edgeBoundaryCard_eq_card_edgeBoundaryFinset
  signedEdgeBoundaryDiscrepancy_eq_sub_card_edgeFinset coe_edgeBoundaryDiscrepancy
  signedEdgeBoundaryDiscrepancy_le_edgeBoundaryDiscrepancy edgeBoundaryDiscrepancy_le_ncard_edgeSet
  signedEdgeBoundaryDiscrepancy_emod_two edgeBoundaryDiscrepancy_mod_two
  signedEdgeBoundaryDiscrepancy_sup_of_disjoint edgeBoundaryDiscrepancy_sup_le_of_disjoint
  signedEdgeBoundaryDiscrepancy_eq_induce_add_induce_sdiff_add
  IsCordial isCordial_iff_exists_isBisection_edgeBoundaryDiscrepancy_le_one)
namespace Iso
export PaperLib.SimpleGraph.CordialLabeling.Iso (
  signedEdgeBoundaryDiscrepancy_map edgeBoundaryDiscrepancy_map)
end Iso
end SimpleGraph

open Finset SimpleGraph

namespace Papers.arxiv_2403_18060

/-! ### 1. Minimax Attainment Helpers -/

section MinimaxAttainment

variable {X : Type*} [DecidableEq X]

private lemma card_sdiff_insert_left_lt {B A C : Finset X} {m : X} (hm : m ∈ B \ (A ∪ C)) :
    #(B \ (insert m A ∪ C)) < #(B \ (A ∪ C)) := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1,
      fun h ↦ hx.2 ((Finset.mem_union.mp h).elim (Or.inl ∘ Or.inr) Or.inr)⟩
  · have hm' := hsub hm
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm'
    exact hm'.2 (Or.inl (Or.inl rfl))

private lemma card_sdiff_insert_right_lt {B A C : Finset X} {r : X} (hr : r ∈ B \ (A ∪ C)) :
    #(B \ (A ∪ insert r C)) < #(B \ (A ∪ C)) := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1,
      fun h ↦ hx.2 ((Finset.mem_union.mp h).elim Or.inl (Or.inr ∘ Or.inr))⟩
  · have hr' := hsub hr
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hr'
    exact hr'.2 (Or.inr (Or.inl rfl))

private lemma exists_mbMinimaxVal_eq_cost (B : Finset X) (cost : Finset X → ℤ)
    (makerTurn : Bool) (A C : Finset X) :
    ∃ S : Finset X, Combinatorics.terminalMbMinimaxVal B cost makerTurn A C = cost S := by
  suffices ∀ n : ℕ, ∀ mt : Bool, ∀ A C : Finset X, #(B \ (A ∪ C)) = n →
      ∃ S : Finset X, Combinatorics.terminalMbMinimaxVal B cost mt A C = cost S from
    this _ makerTurn A C rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro mt A C hn
    by_cases hEnd : B \ (A ∪ C) = ∅
    · exact ⟨A, Combinatorics.terminalMbMinimaxVal_terminal B cost mt hEnd⟩
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      cases mt
      · rw [Combinatorics.terminalMbMinimaxVal_false_step B cost hne]
        obtain ⟨r, hr, hEq⟩ := Finset.exists_mem_eq_sup' hne
          (fun r ↦ Combinatorics.terminalMbMinimaxVal B cost true A (insert r C))
        obtain ⟨S, hS⟩ := ih _ (hn ▸ card_sdiff_insert_right_lt hr) true A (insert r C) rfl
        exact ⟨S, hEq.trans hS⟩
      · rw [Combinatorics.terminalMbMinimaxVal_true_step B cost hne]
        obtain ⟨m, hm, hEq⟩ := Finset.exists_mem_eq_inf' hne
          (fun m ↦ Combinatorics.terminalMbMinimaxVal B cost false (insert m A) C)
        obtain ⟨S, hS⟩ := ih _ (hn ▸ card_sdiff_insert_left_lt hm) false (insert m A) C rfl
        exact ⟨S, hEq.trans hS⟩

private lemma exists_mbMinimaxPassFrom_eq_cost (B : Finset X) (cost : Finset X → ℤ)
    (makerTurn canPass : Bool) (A C : Finset X) :
    ∃ S : Finset X,
      Combinatorics.terminalMbMinimaxPassFrom B cost makerTurn canPass A C = cost S := by
  suffices ∀ n : ℕ, ∀ mt cp : Bool, ∀ A C : Finset X,
      2 * #(B \ (A ∪ C)) + cp.toNat = n →
      ∃ S : Finset X, Combinatorics.terminalMbMinimaxPassFrom B cost mt cp A C = cost S from
    this _ makerTurn canPass A C rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro mt cp A C hn
    by_cases hEnd : B \ (A ∪ C) = ∅
    · exact ⟨A, Combinatorics.terminalMbMinimaxPassFrom_terminal B cost mt cp hEnd⟩
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      cases mt
      · cases cp
        · rw [Combinatorics.terminalMbMinimaxPassFrom_false_false_step B cost hne]
          obtain ⟨r, hr, hEq⟩ := Finset.exists_mem_eq_sup' hne
            (fun r ↦ Combinatorics.terminalMbMinimaxPassFrom B cost true false A (insert r C))
          have hlt : 2 * #(B \ (A ∪ insert r C)) + false.toNat < n := by
            have := card_sdiff_insert_right_lt hr; simp only [Bool.toNat_false] at hn ⊢; omega
          obtain ⟨S, hS⟩ := ih _ hlt true false A (insert r C) rfl
          exact ⟨S, hEq.trans hS⟩
        · rw [Combinatorics.terminalMbMinimaxPassFrom_false_true_step B cost hne]
          rcases max_choice (Combinatorics.terminalMbMinimaxPassFrom B cost true false A C)
              ((B \ (A ∪ C)).sup' hne fun r ↦
                Combinatorics.terminalMbMinimaxPassFrom B cost true true A (insert r C)) with
            hMax | hMax
          · have hlt : 2 * #(B \ (A ∪ C)) + false.toNat < n := by
              simp only [Bool.toNat_true, Bool.toNat_false] at hn ⊢; omega
            obtain ⟨S, hS⟩ := ih _ hlt true false A C rfl
            exact ⟨S, hMax.trans hS⟩
          · obtain ⟨r, hr, hEq⟩ := Finset.exists_mem_eq_sup' hne
              (fun r ↦ Combinatorics.terminalMbMinimaxPassFrom B cost true true A (insert r C))
            have hlt : 2 * #(B \ (A ∪ insert r C)) + true.toNat < n := by
              have := card_sdiff_insert_right_lt hr; simp only [Bool.toNat_true] at hn ⊢; omega
            obtain ⟨S, hS⟩ := ih _ hlt true true A (insert r C) rfl
            exact ⟨S, hMax.trans (hEq.trans hS)⟩
      · rw [Combinatorics.terminalMbMinimaxPassFrom_true_step B cost cp hne]
        obtain ⟨m, hm, hEq⟩ := Finset.exists_mem_eq_inf' hne
          (fun m ↦ Combinatorics.terminalMbMinimaxPassFrom B cost false cp (insert m A) C)
        have hlt : 2 * #(B \ (insert m A ∪ C)) + cp.toNat < n := by
          have := card_sdiff_insert_left_lt hm; omega
        obtain ⟨S, hS⟩ := ih _ hlt false cp (insert m A) C rfl
        exact ⟨S, hEq.trans hS⟩

private lemma exists_mbMinimaxPassVal_eq_cost (B : Finset X) (cost : Finset X → ℤ) :
    ∃ S : Finset X, Combinatorics.terminalMbMinimaxPassVal B cost = cost S := by
  by_cases hB : B = ∅
  · subst hB; exact ⟨∅, Combinatorics.terminalMbMinimaxPassVal_empty cost⟩
  · have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    rw [Combinatorics.terminalMbMinimaxPassVal_nonempty hne]
    obtain ⟨r, _, hEq⟩ := Finset.exists_mem_eq_sup' hne
      (fun r ↦ Combinatorics.terminalMbMinimaxPassFrom B cost true true ∅ {r})
    obtain ⟨S, hS⟩ := exists_mbMinimaxPassFrom_eq_cost B cost true true ∅ {r}
    exact ⟨S, hEq.trans hS⟩

end MinimaxAttainment

/-! ### 2. Core Game Invariants and Winning Families -/

section CoreInvariants

variable {V W : Type*}

/-- The *game cordiality number* $c_g(G)$ of a finite simple graph `G`: the optimal unsigned cut
discrepancy $|2\phi_G(A) - |E(G)||$ in the cordiality game when Admirable moves first. -/
noncomputable def gameCordialityNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact (Combinatorics.terminalMbMinimaxVal Finset.univ
      (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) true ∅ ∅).toNat

/-- Definitional expansion of `Papers.arxiv_2403_18060.gameCordialityNumber`. -/
theorem gameCordialityNumber_def [Fintype V] (G : SimpleGraph V) :
    gameCordialityNumber G =
      by
        classical
        exact (Combinatorics.terminalMbMinimaxVal Finset.univ
          (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) true ∅ ∅).toNat := rfl

/-- The *Impish-starts game cordiality number* $c'_g(G)$ of a finite simple graph `G`: the optimal
unsigned cut discrepancy in the cordiality game when Impish moves first without passing. -/
noncomputable def gameCordialityImpishNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact (Combinatorics.terminalMbMinimaxVal Finset.univ
      (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) false ∅ ∅).toNat

/-- Definitional expansion of `Papers.arxiv_2403_18060.gameCordialityImpishNumber`. -/
theorem gameCordialityImpishNumber_def [Fintype V] (G : SimpleGraph V) :
    gameCordialityImpishNumber G =
      by
        classical
        exact (Combinatorics.terminalMbMinimaxVal Finset.univ
          (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) false ∅ ∅).toNat := rfl

/-- The *pass-once game cordiality number* $c^*_g(G)$ of a finite simple graph `G`: the optimal
unsigned cut discrepancy when Impish moves first and may pass at most once on a subsequent turn
while unlabeled vertices remain, handing Admirable two consecutive moves. -/
noncomputable def gameCordialityPassNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact (Combinatorics.terminalMbMinimaxPassVal Finset.univ
      (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ))).toNat

/-- Definitional expansion of `Papers.arxiv_2403_18060.gameCordialityPassNumber`. -/
theorem gameCordialityPassNumber_def [Fintype V] (G : SimpleGraph V) :
    gameCordialityPassNumber G =
      by
        classical
        exact (Combinatorics.terminalMbMinimaxPassVal Finset.univ
          (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ))).toNat := rfl

/-- The *game balance number* $b_g(G) \in \mathbb{Z}$ of a finite simple graph `G`: the optimal
signed cut discrepancy $2\phi_G(A) - |E(G)| = e_1 - e_0$ in the balance game when Admirable moves
first. -/
noncomputable def gameBalanceNumber [Fintype V] (G : SimpleGraph V) : ℤ :=
  by
    classical
    exact Combinatorics.terminalMbMinimaxVal Finset.univ G.signedEdgeBoundaryDiscrepancy true ∅ ∅

/-- Definitional expansion of `Papers.arxiv_2403_18060.gameBalanceNumber`. -/
theorem gameBalanceNumber_def [Fintype V] (G : SimpleGraph V) :
    gameBalanceNumber G =
      by
        classical
        exact Combinatorics.terminalMbMinimaxVal Finset.univ
          G.signedEdgeBoundaryDiscrepancy true ∅ ∅ := rfl

/-- Maker–Breaker target family $\mathcal{F}_k$ for the cordiality game on `G` at threshold
`k : ℕ`: vertex subsets `A` forming a balanced bipartition `(A, V \ A)` of unsigned cut discrepancy
at most `k`. -/
noncomputable def cordialityWinningFamily [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Set (Finset V) :=
  by
    classical
    exact {A : Finset V | IsBisection A (Finset.univ \ A) ∧ G.edgeBoundaryDiscrepancy A ≤ k}

/-- Definitional expansion of `Papers.arxiv_2403_18060.cordialityWinningFamily`. -/
theorem cordialityWinningFamily_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    cordialityWinningFamily G k =
      by
        classical
        exact {A : Finset V | IsBisection A (Finset.univ \ A) ∧
          G.edgeBoundaryDiscrepancy A ≤ k} := rfl

/-- Maker–Breaker target family $\mathcal{F}_k$ for the balance game on `G` at threshold `k : ℤ`:
vertex subsets `A` forming a balanced bipartition `(A, V \ A)` of signed cut discrepancy at most
`k`. -/
noncomputable def balanceWinningFamily [Fintype V] (G : SimpleGraph V) (k : ℤ) :
    Set (Finset V) :=
  by
    classical
    exact {A : Finset V | IsBisection A (Finset.univ \ A) ∧ G.signedEdgeBoundaryDiscrepancy A ≤ k}

/-- Definitional expansion of `Papers.arxiv_2403_18060.balanceWinningFamily`. -/
theorem balanceWinningFamily_def [Fintype V] (G : SimpleGraph V) (k : ℤ) :
    balanceWinningFamily G k =
      by
        classical
        exact {A : Finset V | IsBisection A (Finset.univ \ A) ∧
          G.signedEdgeBoundaryDiscrepancy A ≤ k} := rfl

@[simp, grind =]
theorem mem_cordialityWinningFamily_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {A : Finset V} :
    A ∈ cordialityWinningFamily G k ↔
      IsBisection A (Finset.univ \ A) ∧ G.edgeBoundaryDiscrepancy A ≤ k := by
  have hEq : cordialityWinningFamily G k =
      {A : Finset V | IsBisection A (Finset.univ \ A) ∧ G.edgeBoundaryDiscrepancy A ≤ k} := by
    rw [cordialityWinningFamily_def]; congr!
  rw [hEq, Set.mem_ofPred_eq]

@[simp, grind =]
theorem mem_balanceWinningFamily_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℤ}
    {A : Finset V} :
    A ∈ balanceWinningFamily G k ↔
      IsBisection A (Finset.univ \ A) ∧ G.signedEdgeBoundaryDiscrepancy A ≤ k := by
  have hEq : balanceWinningFamily G k =
      {A : Finset V | IsBisection A (Finset.univ \ A) ∧ G.signedEdgeBoundaryDiscrepancy A ≤ k} := by
    rw [balanceWinningFamily_def]; congr!
  rw [hEq, Set.mem_ofPred_eq]

/-- Exact integer-cast identity for `Papers.arxiv_2403_18060.gameCordialityNumber` under
`[DecidableEq V]`. -/
theorem coe_gameCordialityNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (gameCordialityNumber G : ℤ) =
      Combinatorics.terminalMbMinimaxVal Finset.univ
        (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) true ∅ ∅ := by
  have hEq : gameCordialityNumber G =
      (Combinatorics.terminalMbMinimaxVal Finset.univ
        (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) true ∅ ∅).toNat := by
    rw [gameCordialityNumber_def]; congr!
  rw [hEq]
  obtain ⟨S, hS⟩ := exists_mbMinimaxVal_eq_cost Finset.univ
    (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) true ∅ ∅
  exact Int.toNat_of_nonneg (by rw [hS]; exact Nat.cast_nonneg _)

/-- Decidability-free integer-cast identity for `Papers.arxiv_2403_18060.gameCordialityNumber`. -/
theorem coe_gameCordialityNumber_classical [Fintype V] (G : SimpleGraph V) :
    (gameCordialityNumber G : ℤ) =
      by
        classical
        exact Combinatorics.terminalMbMinimaxVal Finset.univ
          (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) true ∅ ∅ := by
  classical exact coe_gameCordialityNumber G

/-- Exact integer-cast identity for `Papers.arxiv_2403_18060.gameCordialityImpishNumber` under
`[DecidableEq V]`. -/
theorem coe_gameCordialityImpishNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (gameCordialityImpishNumber G : ℤ) =
      Combinatorics.terminalMbMinimaxVal Finset.univ
        (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) false ∅ ∅ := by
  have hEq : gameCordialityImpishNumber G =
      (Combinatorics.terminalMbMinimaxVal Finset.univ
        (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) false ∅ ∅).toNat := by
    rw [gameCordialityImpishNumber_def]; congr!
  rw [hEq]
  obtain ⟨S, hS⟩ := exists_mbMinimaxVal_eq_cost Finset.univ
    (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) false ∅ ∅
  exact Int.toNat_of_nonneg (by rw [hS]; exact Nat.cast_nonneg _)

/-- Decidability-free integer-cast identity for
`Papers.arxiv_2403_18060.gameCordialityImpishNumber`. -/
theorem coe_gameCordialityImpishNumber_classical [Fintype V] (G : SimpleGraph V) :
    (gameCordialityImpishNumber G : ℤ) =
      by
        classical
        exact Combinatorics.terminalMbMinimaxVal Finset.univ
          (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) false ∅ ∅ := by
  classical exact coe_gameCordialityImpishNumber G

/-- Exact integer-cast identity for `Papers.arxiv_2403_18060.gameCordialityPassNumber` under
`[DecidableEq V]`. -/
theorem coe_gameCordialityPassNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (gameCordialityPassNumber G : ℤ) =
      Combinatorics.terminalMbMinimaxPassVal Finset.univ
        (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) := by
  have hEq : gameCordialityPassNumber G =
      (Combinatorics.terminalMbMinimaxPassVal Finset.univ
        (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ))).toNat := by
    rw [gameCordialityPassNumber_def]; congr!
  rw [hEq]
  obtain ⟨S, hS⟩ := exists_mbMinimaxPassVal_eq_cost Finset.univ
    (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ))
  exact Int.toNat_of_nonneg (by rw [hS]; exact Nat.cast_nonneg _)

/-- Decidability-free integer-cast identity for
`Papers.arxiv_2403_18060.gameCordialityPassNumber`. -/
theorem coe_gameCordialityPassNumber_classical [Fintype V] (G : SimpleGraph V) :
    (gameCordialityPassNumber G : ℤ) =
      by
        classical
        exact Combinatorics.terminalMbMinimaxPassVal Finset.univ
          (fun A ↦ (G.edgeBoundaryDiscrepancy A : ℤ)) := by
  classical exact coe_gameCordialityPassNumber G

/-- Characterization of `Papers.arxiv_2403_18060.gameBalanceNumber` via
`Combinatorics.terminalMbMinimaxVal` under
`[DecidableEq V]`. -/
theorem gameBalanceNumber_eq_mbMinimaxVal [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    gameBalanceNumber G =
      Combinatorics.terminalMbMinimaxVal Finset.univ G.signedEdgeBoundaryDiscrepancy true ∅ ∅ := by
  rw [gameBalanceNumber_def]; congr!

/-! ### 3. Threshold Equivalences and Maker–Breaker Balanced-Bipartition Translations -/

/-- Exact Maker-starts discrepancy threshold equivalence for
`Papers.arxiv_2403_18060.gameCordialityNumber`. -/
theorem gameCordialityNumber_le_iff_makerWins_discrepancy [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} :
    gameCordialityNumber G ≤ k ↔
      Combinatorics.TerminalMakerWins Finset.univ {A | G.edgeBoundaryDiscrepancy A ≤ k} := by
  rw [← Nat.cast_le (α := ℤ), coe_gameCordialityNumber G,
    Combinatorics.terminalMbMinimaxVal_true_empty_le_iff]
  simp only [Nat.cast_le]

/-- Exact Impish-starts discrepancy threshold equivalence for
`Papers.arxiv_2403_18060.gameCordialityImpishNumber`. -/
theorem gameCordialityImpishNumber_le_iff_secondMakerWins_discrepancy [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} :
    gameCordialityImpishNumber G ≤ k ↔
      Combinatorics.SecondTerminalMakerWins Finset.univ {A | G.edgeBoundaryDiscrepancy A ≤ k} := by
  rw [← Nat.cast_le (α := ℤ), coe_gameCordialityImpishNumber G,
    Combinatorics.terminalMbMinimaxVal_false_empty_le_iff]
  simp only [Nat.cast_le]

/-- Exact pass-once discrepancy threshold equivalence for
`Papers.arxiv_2403_18060.gameCordialityPassNumber`. -/
theorem gameCordialityPassNumber_le_iff_secondMakerWinsPass_discrepancy [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} :
    gameCordialityPassNumber G ≤ k ↔
      Combinatorics.SecondTerminalMakerWinsPass Finset.univ
        {A | G.edgeBoundaryDiscrepancy A ≤ k} := by
  rw [← Nat.cast_le (α := ℤ), coe_gameCordialityPassNumber G,
    Combinatorics.terminalMbMinimaxPassVal_le_iff]
  simp only [Nat.cast_le]

/-- Exact Maker-starts signed discrepancy threshold equivalence for
`Papers.arxiv_2403_18060.gameBalanceNumber`.
-/
theorem gameBalanceNumber_le_iff_makerWins_discrepancy [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℤ} :
    gameBalanceNumber G ≤ k ↔
      Combinatorics.TerminalMakerWins Finset.univ {A | G.signedEdgeBoundaryDiscrepancy A ≤ k} := by
  rw [gameBalanceNumber_eq_mbMinimaxVal G, Combinatorics.terminalMbMinimaxVal_true_empty_le_iff]

/-- Cardinality characterization of balanced bipartitions `(A, Finset.univ \ A)`. -/
@[grind =]
theorem isBisection_sdiff_univ_iff [Fintype V] [DecidableEq V] {A : Finset V} :
    IsBisection A (Finset.univ \ A) ↔
      #A = Fintype.card V / 2 ∨ #A = (Fintype.card V + 1) / 2 := by
  rw [isBisection_iff]
  have hdisj : Disjoint A (Finset.univ \ A) := Finset.disjoint_sdiff
  have hcov : ∀ v : V, v ∈ A ∨ v ∈ Finset.univ \ A := fun v ↦
    if hv : v ∈ A then Or.inl hv else Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hcard : #(Finset.univ \ A) = Fintype.card V - #A := by
    rw [← compl_eq_univ_sdiff, Finset.card_compl]
  have hle : #A ≤ Fintype.card V := Finset.card_le_univ A
  refine ⟨fun ⟨_, _, h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨hdisj, hcov, ?_, ?_⟩⟩
  · rw [hcard] at h₁ h₂; omega
  · rw [hcard]; omega
  · rw [hcard]; omega

/-- Maker–Breaker translation of the cordiality game with balanced bipartition target family
`cordialityWinningFamily G k`. -/
theorem gameCordialityNumber_le_iff_makerWins [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} :
    gameCordialityNumber G ≤ k ↔
      Combinatorics.TerminalMakerWins Finset.univ (cordialityWinningFamily G k) := by
  rw [gameCordialityNumber_le_iff_makerWins_discrepancy]
  constructor
  · intro h
    rw [Combinatorics.terminalMakerWins_iff_card] at h
    refine h.mono_family ?_
    rintro A ⟨_, hcard, hdis⟩
    rw [Finset.card_univ] at hcard
    exact mem_cordialityWinningFamily_iff.mpr ⟨isBisection_sdiff_univ_iff.mpr (Or.inr hcard), hdis⟩
  · exact fun h ↦ h.mono_family fun A hA ↦ (mem_cordialityWinningFamily_iff.mp hA).2

/-- At threshold `k = gameCordialityNumber G`, Maker has a winning strategy for
`cordialityWinningFamily G (gameCordialityNumber G)`. -/
theorem makerWins_cordialityWinningFamily_self [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Combinatorics.TerminalMakerWins Finset.univ
      (cordialityWinningFamily G (gameCordialityNumber G)) :=
  gameCordialityNumber_le_iff_makerWins.mp le_rfl

/-- Maker–Breaker translation of the Impish-starts cordiality game with balanced bipartition target
family `cordialityWinningFamily G k`. -/
theorem gameCordialityImpishNumber_le_iff_secondMakerWins [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} :
    gameCordialityImpishNumber G ≤ k ↔
      Combinatorics.SecondTerminalMakerWins Finset.univ (cordialityWinningFamily G k) := by
  rw [gameCordialityImpishNumber_le_iff_secondMakerWins_discrepancy]
  constructor
  · intro h
    rw [Combinatorics.secondTerminalMakerWins_iff_card] at h
    refine h.mono_family ?_
    rintro A ⟨_, hcard, hdis⟩
    rw [Finset.card_univ] at hcard
    exact mem_cordialityWinningFamily_iff.mpr ⟨isBisection_sdiff_univ_iff.mpr (Or.inl hcard), hdis⟩
  · exact fun h ↦ h.mono_family fun A hA ↦ (mem_cordialityWinningFamily_iff.mp hA).2

/-- Maker–Breaker translation of the pass-once cordiality game with balanced bipartition target
family `cordialityWinningFamily G k`. -/
theorem gameCordialityPassNumber_le_iff_secondMakerWinsPass [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} :
    gameCordialityPassNumber G ≤ k ↔
      Combinatorics.SecondTerminalMakerWinsPass Finset.univ (cordialityWinningFamily G k) := by
  rw [gameCordialityPassNumber_le_iff_secondMakerWinsPass_discrepancy]
  constructor
  · intro h
    rw [Combinatorics.secondTerminalMakerWinsPass_iff_card] at h
    refine h.mono_family ?_
    rintro A ⟨_, hcard, hdis⟩
    rw [Finset.card_univ] at hcard
    exact mem_cordialityWinningFamily_iff.mpr ⟨isBisection_sdiff_univ_iff.mpr hcard, hdis⟩
  · exact fun h ↦ h.mono_family fun A hA ↦ (mem_cordialityWinningFamily_iff.mp hA).2

/-- Maker–Breaker translation of the balance game with balanced bipartition target family
`balanceWinningFamily G k`. -/
theorem gameBalanceNumber_le_iff_makerWins [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℤ} :
    gameBalanceNumber G ≤ k ↔
      Combinatorics.TerminalMakerWins Finset.univ (balanceWinningFamily G k) := by
  rw [gameBalanceNumber_le_iff_makerWins_discrepancy]
  constructor
  · intro h
    rw [Combinatorics.terminalMakerWins_iff_card] at h
    refine h.mono_family ?_
    rintro A ⟨_, hcard, hdis⟩
    rw [Finset.card_univ] at hcard
    exact mem_balanceWinningFamily_iff.mpr ⟨isBisection_sdiff_univ_iff.mpr (Or.inr hcard), hdis⟩
  · exact fun h ↦ h.mono_family fun A hA ↦ (mem_balanceWinningFamily_iff.mp hA).2

/-- At threshold `k = gameBalanceNumber G`, Maker has a winning strategy for
`balanceWinningFamily G (gameBalanceNumber G)`. -/
theorem makerWins_balanceWinningFamily_self [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Combinatorics.TerminalMakerWins Finset.univ (balanceWinningFamily G (gameBalanceNumber G)) :=
  gameBalanceNumber_le_iff_makerWins.mp le_rfl

private lemma nonempty_of_makerWins {X : Type*} [DecidableEq X] {B : Finset X}
    {ℱ : Set (Finset X)} (h : Combinatorics.TerminalMakerWins B ℱ) : ℱ.Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  subst hEmpty
  have hB : Combinatorics.TerminalBreakerWins B ∅ :=
    Combinatorics.terminalBreakerWins_of_pairing ∅ (by simp) (by simp) (by simp) (by simp)
  exact (Combinatorics.terminalBreakerWins_iff_not_makerWins B ∅).mp hB h

/-- Every finite simple graph `G` with `gameCordialityNumber G ≤ 1` is cordial (`G.IsCordial`),
since Admirable's optimal strategy produces a balanced bipartition of cut discrepancy at most `1`.
-/
theorem isCordial_of_gameCordialityNumber_le_one [Fintype V] {G : SimpleGraph V}
    (h : gameCordialityNumber G ≤ 1) : G.IsCordial := by
  classical
  obtain ⟨A, hA⟩ := nonempty_of_makerWins (gameCordialityNumber_le_iff_makerWins.mp h)
  obtain ⟨hbis, hdis⟩ := mem_cordialityWinningFamily_iff.mp hA
  exact isCordial_iff_exists_isBisection_edgeBoundaryDiscrepancy_le_one.mpr
    ⟨A, Finset.univ \ A, hbis, hdis⟩

/-! ### 4. General Inequalities, Edge Bounds, Parity, and Isomorphism Invariance -/

/-- Allowing Impish to pass at most once cannot decrease the Impish-starts game cordiality number:
$c'_g(G) \le c^*_g(G)$. -/
theorem gameCordialityImpishNumber_le_gameCordialityPassNumber [Fintype V] (G : SimpleGraph V) :
    gameCordialityImpishNumber G ≤ gameCordialityPassNumber G := by
  classical
  rw [← Nat.cast_le (α := ℤ), coe_gameCordialityImpishNumber G, coe_gameCordialityPassNumber G]
  exact Combinatorics.terminalMbMinimaxVal_false_le_terminalMbMinimaxPassVal
    Finset.univ _

/-- The game balance number never exceeds the game cordiality number: $b_g(G) \le c_g(G)$. -/
theorem gameBalanceNumber_le_gameCordialityNumber [Fintype V] (G : SimpleGraph V) :
    gameBalanceNumber G ≤ (gameCordialityNumber G : ℤ) := by
  classical
  rw [gameBalanceNumber_eq_mbMinimaxVal G, coe_gameCordialityNumber G]
  exact Combinatorics.terminalMbMinimaxVal_mono Finset.univ
    (fun A ↦ G.signedEdgeBoundaryDiscrepancy_le_edgeBoundaryDiscrepancy A) true ∅ ∅

/-- There exists a vertex subset `A` whose unsigned cut discrepancy equals
`gameCordialityNumber G`. -/
theorem exists_edgeBoundaryDiscrepancy_eq_gameCordialityNumber [Fintype V] (G : SimpleGraph V) :
    ∃ A : Finset V, G.edgeBoundaryDiscrepancy A = gameCordialityNumber G := by
  classical
  obtain ⟨A, hA⟩ := exists_mbMinimaxVal_eq_cost Finset.univ
    (fun S ↦ (G.edgeBoundaryDiscrepancy S : ℤ)) true ∅ ∅
  exact ⟨A, Nat.cast_injective (R := ℤ) (hA.symm.trans (coe_gameCordialityNumber G).symm)⟩

/-- There exists a vertex subset `A` whose unsigned cut discrepancy equals
`gameCordialityImpishNumber G`. -/
theorem exists_edgeBoundaryDiscrepancy_eq_gameCordialityImpishNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ A : Finset V, G.edgeBoundaryDiscrepancy A = gameCordialityImpishNumber G := by
  classical
  obtain ⟨A, hA⟩ := exists_mbMinimaxVal_eq_cost Finset.univ
    (fun S ↦ (G.edgeBoundaryDiscrepancy S : ℤ)) false ∅ ∅
  exact ⟨A, Nat.cast_injective (R := ℤ) (hA.symm.trans (coe_gameCordialityImpishNumber G).symm)⟩

/-- There exists a vertex subset `A` whose unsigned cut discrepancy equals
`gameCordialityPassNumber G`. -/
theorem exists_edgeBoundaryDiscrepancy_eq_gameCordialityPassNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ A : Finset V, G.edgeBoundaryDiscrepancy A = gameCordialityPassNumber G := by
  classical
  obtain ⟨A, hA⟩ := exists_mbMinimaxPassVal_eq_cost Finset.univ
    (fun S ↦ (G.edgeBoundaryDiscrepancy S : ℤ))
  exact ⟨A, Nat.cast_injective (R := ℤ) (hA.symm.trans (coe_gameCordialityPassNumber G).symm)⟩

/-- There exists a vertex subset `A` whose signed cut discrepancy equals `gameBalanceNumber G`. -/
theorem exists_signedEdgeBoundaryDiscrepancy_eq_gameBalanceNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ A : Finset V, G.signedEdgeBoundaryDiscrepancy A = gameBalanceNumber G := by
  classical
  obtain ⟨A, hA⟩ := exists_mbMinimaxVal_eq_cost Finset.univ
    G.signedEdgeBoundaryDiscrepancy true ∅ ∅
  exact ⟨A, hA.symm.trans (gameBalanceNumber_eq_mbMinimaxVal G).symm⟩

/-- `gameCordialityNumber G` is bounded above by the number of edges `G.edgeSet.ncard`. -/
theorem gameCordialityNumber_le_ncard_edgeSet [Fintype V] (G : SimpleGraph V) :
    gameCordialityNumber G ≤ G.edgeSet.ncard := by
  obtain ⟨A, hA⟩ := exists_edgeBoundaryDiscrepancy_eq_gameCordialityNumber G
  exact hA ▸ G.edgeBoundaryDiscrepancy_le_ncard_edgeSet A

/-- `gameCordialityImpishNumber G` is bounded above by the number of edges `G.edgeSet.ncard`. -/
theorem gameCordialityImpishNumber_le_ncard_edgeSet [Fintype V] (G : SimpleGraph V) :
    gameCordialityImpishNumber G ≤ G.edgeSet.ncard := by
  obtain ⟨A, hA⟩ := exists_edgeBoundaryDiscrepancy_eq_gameCordialityImpishNumber G
  exact hA ▸ G.edgeBoundaryDiscrepancy_le_ncard_edgeSet A

/-- `gameCordialityPassNumber G` is bounded above by the number of edges `G.edgeSet.ncard`. -/
theorem gameCordialityPassNumber_le_ncard_edgeSet [Fintype V] (G : SimpleGraph V) :
    gameCordialityPassNumber G ≤ G.edgeSet.ncard := by
  obtain ⟨A, hA⟩ := exists_edgeBoundaryDiscrepancy_eq_gameCordialityPassNumber G
  exact hA ▸ G.edgeBoundaryDiscrepancy_le_ncard_edgeSet A

/-- `|gameBalanceNumber G|` is bounded above by `(G.edgeSet.ncard : ℤ)`. -/
theorem abs_gameBalanceNumber_le_ncard_edgeSet [Fintype V] (G : SimpleGraph V) :
    |gameBalanceNumber G| ≤ (G.edgeSet.ncard : ℤ) := by
  obtain ⟨A, hA⟩ := exists_signedEdgeBoundaryDiscrepancy_eq_gameBalanceNumber G
  rw [← hA, ← G.coe_edgeBoundaryDiscrepancy A]
  exact Nat.cast_le.mpr (G.edgeBoundaryDiscrepancy_le_ncard_edgeSet A)

@[simp, grind =]
theorem gameCordialityNumber_bot [Fintype V] :
    gameCordialityNumber (⊥ : SimpleGraph V) = 0 := by
  have h := gameCordialityNumber_le_ncard_edgeSet (⊥ : SimpleGraph V)
  simp only [edgeSet_bot, Set.ncard_empty, nonpos_iff_eq_zero] at h
  exact h

@[simp, grind =]
theorem gameCordialityImpishNumber_bot [Fintype V] :
    gameCordialityImpishNumber (⊥ : SimpleGraph V) = 0 := by
  have h := gameCordialityImpishNumber_le_ncard_edgeSet (⊥ : SimpleGraph V)
  simp only [edgeSet_bot, Set.ncard_empty, nonpos_iff_eq_zero] at h
  exact h

@[simp, grind =]
theorem gameCordialityPassNumber_bot [Fintype V] :
    gameCordialityPassNumber (⊥ : SimpleGraph V) = 0 := by
  have h := gameCordialityPassNumber_le_ncard_edgeSet (⊥ : SimpleGraph V)
  simp only [edgeSet_bot, Set.ncard_empty, nonpos_iff_eq_zero] at h
  exact h

@[simp, grind =]
theorem gameBalanceNumber_bot [Fintype V] :
    gameBalanceNumber (⊥ : SimpleGraph V) = 0 := by
  have h := abs_gameBalanceNumber_le_ncard_edgeSet (⊥ : SimpleGraph V)
  simp only [edgeSet_bot, Set.ncard_empty, CharP.cast_eq_zero, abs_nonpos_iff] at h
  exact h

/-- Parity of `gameCordialityNumber G` matches the parity of `G.edgeSet.ncard`. -/
theorem gameCordialityNumber_mod_two [Fintype V] (G : SimpleGraph V) :
    gameCordialityNumber G % 2 = G.edgeSet.ncard % 2 := by
  obtain ⟨A, hA⟩ := exists_edgeBoundaryDiscrepancy_eq_gameCordialityNumber G
  rw [← hA, G.edgeBoundaryDiscrepancy_mod_two A]

/-- Parity of `gameCordialityImpishNumber G` matches the parity of `G.edgeSet.ncard`. -/
theorem gameCordialityImpishNumber_mod_two [Fintype V] (G : SimpleGraph V) :
    gameCordialityImpishNumber G % 2 = G.edgeSet.ncard % 2 := by
  obtain ⟨A, hA⟩ := exists_edgeBoundaryDiscrepancy_eq_gameCordialityImpishNumber G
  rw [← hA, G.edgeBoundaryDiscrepancy_mod_two A]

/-- Parity of `gameCordialityPassNumber G` matches the parity of `G.edgeSet.ncard`. -/
theorem gameCordialityPassNumber_mod_two [Fintype V] (G : SimpleGraph V) :
    gameCordialityPassNumber G % 2 = G.edgeSet.ncard % 2 := by
  obtain ⟨A, hA⟩ := exists_edgeBoundaryDiscrepancy_eq_gameCordialityPassNumber G
  rw [← hA, G.edgeBoundaryDiscrepancy_mod_two A]

/-- Parity of `gameBalanceNumber G` modulo `2` matches `(G.edgeSet.ncard : ℤ) % 2`. -/
theorem gameBalanceNumber_emod_two [Fintype V] (G : SimpleGraph V) :
    gameBalanceNumber G % 2 = (G.edgeSet.ncard : ℤ) % 2 := by
  obtain ⟨A, hA⟩ := exists_signedEdgeBoundaryDiscrepancy_eq_gameBalanceNumber G
  rw [← hA, G.signedEdgeBoundaryDiscrepancy_emod_two A]

/-- On any finite graph with an odd number of edges, `1 ≤ gameCordialityNumber G`. -/
theorem one_le_gameCordialityNumber_of_odd [Fintype V] {G : SimpleGraph V}
    (h : Odd G.edgeSet.ncard) : 1 ≤ gameCordialityNumber G := by
  have hmod := gameCordialityNumber_mod_two G; rcases h with ⟨k, hk⟩; omega

/-- On any finite graph with an odd number of edges, `1 ≤ gameCordialityImpishNumber G`. -/
theorem one_le_gameCordialityImpishNumber_of_odd [Fintype V] {G : SimpleGraph V}
    (h : Odd G.edgeSet.ncard) : 1 ≤ gameCordialityImpishNumber G := by
  have hmod := gameCordialityImpishNumber_mod_two G; rcases h with ⟨k, hk⟩; omega

/-- On any finite graph with an odd number of edges, `1 ≤ gameCordialityPassNumber G`. -/
theorem one_le_gameCordialityPassNumber_of_odd [Fintype V] {G : SimpleGraph V}
    (h : Odd G.edgeSet.ncard) : 1 ≤ gameCordialityPassNumber G := by
  have hmod := gameCordialityPassNumber_mod_two G; rcases h with ⟨k, hk⟩; omega

private lemma map_univ_equiv [Fintype V] [Fintype W] (e : V ≃ W) :
    (Finset.univ : Finset V).map e.toEmbedding = Finset.univ := by
  ext w; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm w, e.apply_symm_apply w⟩⟩

/-- Graph isomorphisms preserve `Papers.arxiv_2403_18060.gameCordialityNumber`. -/
theorem iso_gameCordialityNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : gameCordialityNumber G = gameCordialityNumber H := by
  classical
  apply Nat.cast_injective (R := ℤ)
  rw [coe_gameCordialityNumber G, coe_gameCordialityNumber H, ← map_univ_equiv e.toEquiv]
  exact (Combinatorics.terminalMbMinimaxVal_map e.toEquiv
    (fun S _ ↦ by simp [e.edgeBoundaryDiscrepancy_map S]) true).symm

/-- Graph isomorphisms preserve `Papers.arxiv_2403_18060.gameCordialityImpishNumber`. -/
theorem iso_gameCordialityImpishNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    gameCordialityImpishNumber G = gameCordialityImpishNumber H := by
  classical
  apply Nat.cast_injective (R := ℤ)
  rw [coe_gameCordialityImpishNumber G, coe_gameCordialityImpishNumber H,
    ← map_univ_equiv e.toEquiv]
  exact (Combinatorics.terminalMbMinimaxVal_map e.toEquiv
    (fun S _ ↦ by simp [e.edgeBoundaryDiscrepancy_map S]) false).symm

/-- Graph isomorphisms preserve `Papers.arxiv_2403_18060.gameCordialityPassNumber`. -/
theorem iso_gameCordialityPassNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    gameCordialityPassNumber G = gameCordialityPassNumber H := by
  classical
  apply Nat.cast_injective (R := ℤ)
  rw [coe_gameCordialityPassNumber G, coe_gameCordialityPassNumber H,
    ← map_univ_equiv e.toEquiv]
  exact (Combinatorics.terminalMbMinimaxPassVal_map e.toEquiv
    (fun S _ ↦ by simp [e.edgeBoundaryDiscrepancy_map S])).symm

/-- Graph isomorphisms preserve `Papers.arxiv_2403_18060.gameBalanceNumber`. -/
theorem iso_gameBalanceNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : gameBalanceNumber G = gameBalanceNumber H := by
  classical
  rw [gameBalanceNumber_eq_mbMinimaxVal G, gameBalanceNumber_eq_mbMinimaxVal H,
    ← map_univ_equiv e.toEquiv]
  exact (Combinatorics.terminalMbMinimaxVal_map e.toEquiv
    (fun S _ ↦ e.signedEdgeBoundaryDiscrepancy_map S) true).symm

end CoreInvariants

/-! ### 5. Incident Spanning Subgraphs and Even-Subgame Follow-the-Leader Reduction -/

section SubgameReduction

variable {V : Type*}

/-- Spanning subgraph of `G` retaining precisely those edges incident to at least one vertex in
`S`. -/
def incidentSpanningSubgraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- Definitional expansion of `Papers.arxiv_2403_18060.incidentSpanningSubgraph`. -/
theorem incidentSpanningSubgraph_def (G : SimpleGraph V) (S : Finset V) :
    incidentSpanningSubgraph G S =
      { Adj := fun u v ↦ G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩ } := rfl

@[simp, grind =]
theorem incidentSpanningSubgraph_adj (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (incidentSpanningSubgraph G S).Adj u v ↔ G.Adj u v ∧ (u ∈ S ∨ v ∈ S) := Iff.rfl

/-- Edge-disjointness of the lifted induced subgraph on `Finset.univ \ S` and
`incidentSpanningSubgraph G S`. -/
theorem disjoint_edgeSet_map_induce_sdiff_incidentSpanningSubgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    Disjoint
      ((G.induce ((Finset.univ \ S : Finset V) : Set V)).map
        (Function.Embedding.subtype _)).edgeSet
      (incidentSpanningSubgraph G S).edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, map_adj] at he₁
  rw [mem_edgeSet, incidentSpanningSubgraph_adj] at he₂
  obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩, _, rfl, rfl⟩ := he₁
  simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu' hv'
  exact he₂.2.elim hu' hv'

/-- Spanning edge decomposition `G = (G.induce ↑(Finset.univ \ S)).map Subtype.val ⊔
incidentSpanningSubgraph G S`. -/
theorem map_induce_sdiff_sup_incidentSpanningSubgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.induce ((Finset.univ \ S : Finset V) : Set V)).map (Function.Embedding.subtype _) ⊔
      incidentSpanningSubgraph G S = G := by
  ext u v
  rw [sup_adj, map_adj, incidentSpanningSubgraph_adj]
  constructor
  · rintro (⟨⟨u', _⟩, ⟨v', _⟩, hadj, rfl, rfl⟩ | ⟨hadj, _⟩)
    · exact hadj
    · exact hadj
  · intro hadj
    by_cases hS : u ∈ S ∨ v ∈ S
    · exact Or.inr ⟨hadj, hS⟩
    · push Not at hS
      exact Or.inl ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hS.1⟩⟩,
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hS.2⟩⟩, hadj, rfl, rfl⟩

private lemma ncard_edgeSet_map_induce [Finite V] (G : SimpleGraph V) (U : Finset V) :
    ((G.induce (U : Set V)).map (Function.Embedding.subtype _)).edgeSet.ncard =
      (G.induce (U : Set V)).edgeSet.ncard := by
  have := Fintype.ofFinite V
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset] at he ⊢
    rw [Sym2.map_mk, mem_edgeSet, map_adj]
    exact ⟨u, v, he, rfl, rfl⟩
  · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, map_adj] at he
    obtain ⟨u', v', hadj, rfl, rfl⟩ := he
    exact ⟨s(u', v'), mem_edgeFinset.mpr hadj, rfl⟩

private lemma edgeBoundaryCard_map_induce [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U A : Finset V) :
    ((G.induce (U : Set V)).map (Function.Embedding.subtype _)).edgeBoundaryCard A =
      (G.induce (U : Set V)).edgeBoundaryCard (A.subtype (· ∈ (U : Set V))) := by
  classical
  rw [edgeBoundaryCard_eq_card_edgeBoundaryFinset, edgeBoundaryCard_eq_card_edgeBoundaryFinset]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [sym2_mem_edgeBoundaryFinset_iff] at he
    simp only [Finset.mem_subtype] at he
    rw [Sym2.map_mk, sym2_mem_edgeBoundaryFinset_iff, map_adj]
    exact ⟨⟨u, v, he.1, rfl, rfl⟩, he.2⟩
  · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [sym2_mem_edgeBoundaryFinset_iff, map_adj] at he
    obtain ⟨⟨u', v', hadj, rfl, rfl⟩, hbd⟩ := he
    refine ⟨s(u', v'), ?_, rfl⟩
    rw [sym2_mem_edgeBoundaryFinset_iff]; simp only [Finset.mem_subtype]; exact ⟨hadj, hbd⟩

/-- Signed cut discrepancy of the lifted induced subgraph `(G.induce ↑U).map Subtype.val` equals
the signed cut discrepancy on `G.induce ↑U`. -/
theorem signedEdgeBoundaryDiscrepancy_map_induce [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U A : Finset V) :
    ((G.induce (U : Set V)).map (Function.Embedding.subtype _)).signedEdgeBoundaryDiscrepancy A =
      (G.induce (U : Set V)).signedEdgeBoundaryDiscrepancy (A.subtype (· ∈ U)) := by
  rw [signedEdgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_def,
    edgeBoundaryCard_map_induce, ncard_edgeSet_map_induce]
  rfl

/-- Unsigned cut discrepancy of the lifted induced subgraph `(G.induce ↑U).map Subtype.val` equals
the unsigned cut discrepancy on `G.induce ↑U`. -/
theorem edgeBoundaryDiscrepancy_map_induce [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U A : Finset V) :
    ((G.induce (U : Set V)).map (Function.Embedding.subtype _)).edgeBoundaryDiscrepancy A =
      (G.induce (U : Set V)).edgeBoundaryDiscrepancy (A.subtype (· ∈ U)) := by
  rw [edgeBoundaryDiscrepancy_def, edgeBoundaryDiscrepancy_def,
    signedEdgeBoundaryDiscrepancy_map_induce]

/-- Signed cut discrepancy of `incidentSpanningSubgraph G S` decomposes into the internal signed
discrepancy on `G.induce ↑S` plus the signed contribution of boundary edges crossing `S`. -/
theorem signedEdgeBoundaryDiscrepancy_incidentSpanningSubgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) :
    (incidentSpanningSubgraph G S).signedEdgeBoundaryDiscrepancy A =
      (G.induce (S : Set V)).signedEdgeBoundaryDiscrepancy (A.subtype (· ∈ S)) +
        (2 * (#(G.edgeBoundaryFinset S ∩ G.edgeBoundaryFinset A) : ℤ) -
          (G.edgeBoundaryCard S : ℤ)) := by
  have hsup := signedEdgeBoundaryDiscrepancy_sup_of_disjoint
    (disjoint_edgeSet_map_induce_sdiff_incidentSpanningSubgraph G S) A
  rw [map_induce_sdiff_sup_incidentSpanningSubgraph G S,
    signedEdgeBoundaryDiscrepancy_map_induce G (Finset.univ \ S) A,
    G.signedEdgeBoundaryDiscrepancy_eq_induce_add_induce_sdiff_add S A] at hsup
  omega

/-- Unsigned cut discrepancy of `incidentSpanningSubgraph G S` is bounded above by the internal
unsigned discrepancy on `G.induce ↑S` plus `G.edgeBoundaryCard S`. -/
theorem edgeBoundaryDiscrepancy_incidentSpanningSubgraph_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S A : Finset V) :
    (incidentSpanningSubgraph G S).edgeBoundaryDiscrepancy A ≤
      (G.induce (S : Set V)).edgeBoundaryDiscrepancy (A.subtype (· ∈ S)) +
        G.edgeBoundaryCard S := by
  classical
  have hle : #(G.edgeBoundaryFinset S ∩ G.edgeBoundaryFinset A) ≤ G.edgeBoundaryCard S := by
    rw [G.edgeBoundaryCard_eq_card_edgeBoundaryFinset S]
    exact Finset.card_le_card Finset.inter_subset_left
  rw [edgeBoundaryDiscrepancy_def, signedEdgeBoundaryDiscrepancy_incidentSpanningSubgraph G S A,
    edgeBoundaryDiscrepancy_def]
  have habs := Int.natAbs_add_le
    ((G.induce (S : Set V)).signedEdgeBoundaryDiscrepancy (A.subtype (· ∈ S)))
    (2 * (#(G.edgeBoundaryFinset S ∩ G.edgeBoundaryFinset A) : ℤ) - (G.edgeBoundaryCard S : ℤ))
  omega

/-- When every edge of `G` between `S` and `Finset.univ \ S` has its outside endpoint equal to `v`,
the incident spanning subgraph `incidentSpanningSubgraph G S` has the exact same cut discrepancy as
the branch `G.induce ↑(insert v S)`. -/
theorem edgeBoundaryDiscrepancy_incidentSpanningSubgraph_eq_induce_insert [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {v : V}
    (hAttach : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∉ S → w = v) (A : Finset V) :
    (incidentSpanningSubgraph G S).edgeBoundaryDiscrepancy A =
      (G.induce ((insert v S : Finset V) : Set V)).edgeBoundaryDiscrepancy
        (A.subtype (· ∈ insert v S)) := by
  have hEq : incidentSpanningSubgraph G S =
      (G.induce ((insert v S : Finset V) : Set V)).map (Function.Embedding.subtype _) := by
    ext x y
    rw [incidentSpanningSubgraph_adj, map_adj]
    constructor
    · rintro ⟨hadj, hx | hy⟩
      · have hy' : y ∈ insert v S := by
          by_cases hyS : y ∈ S
          · exact Finset.mem_insert_of_mem hyS
          · exact hAttach x hx y hadj hyS ▸ Finset.mem_insert_self v S
        exact ⟨⟨x, Finset.mem_insert_of_mem hx⟩, ⟨y, hy'⟩, hadj, rfl, rfl⟩
      · have hx' : x ∈ insert v S := by
          by_cases hxS : x ∈ S
          · exact Finset.mem_insert_of_mem hxS
          · exact hAttach y hy x hadj.symm hxS ▸ Finset.mem_insert_self v S
        exact ⟨⟨x, hx'⟩, ⟨y, Finset.mem_insert_of_mem hy⟩, hadj, rfl, rfl⟩
    · rintro ⟨⟨x', hx'⟩, ⟨y', hy'⟩, hadj, rfl, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert] at hx' hy'
      refine ⟨hadj, ?_⟩
      rcases hx' with rfl | hxS
      · rcases hy' with rfl | hyS
        · exact (G.loopless.irrefl _ hadj).elim
        · exact Or.inr hyS
      · exact Or.inl hxS
  rw [hEq, edgeBoundaryDiscrepancy_map_induce G (insert v S) A]

private lemma map_univ_subtype (U : Finset V) :
    (Finset.univ : Finset ↥U).map (Function.Embedding.subtype _) = U := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype,
    Subtype.exists, exists_prop, exists_eq_right]

private lemma subtype_map_subtype [DecidableEq V] {U : Finset V} (T : Finset ↥U) :
    (T.map (Function.Embedding.subtype _)).subtype (· ∈ U) = T := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hT, hEq⟩ ↦ by subst hEq; exact hT, fun hT ↦ ⟨x, hx, hT, rfl⟩⟩

private lemma subtype_union_left_of_disjoint [DecidableEq V] {B₁ B₂ A₁ A₂ : Finset V}
    (hDisj : Disjoint B₁ B₂) (hA₂ : A₂ ⊆ B₂) :
    (A₁ ∪ A₂).subtype (· ∈ B₁) = A₁.subtype (· ∈ B₁) := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, Finset.mem_union, or_iff_left_iff_imp]
  intro hx₂
  exact (Finset.disjoint_left.mp hDisj hx (hA₂ hx₂)).elim

/-- **Even-Subgame Follow-the-Leader Reduction for the Cordiality Game**: if `S : Finset V` has
even cardinality with `(Finset.univ \ S).Nonempty`, and Admirable has a strategy on `↥S` achieving
`ℱ_S` both when moving first (`MakerWins`) and in the Impish-starts pass-once game
(`SecondMakerWinsPass`) such that `A.subtype (· ∈ S) ∈ ℱ_S` bounds the discrepancy of
`incidentSpanningSubgraph G S` by `k`, then
`gameCordialityNumber G ≤ gameCordialityNumber (G.induce ↑(Finset.univ \ S)) + k`. -/
theorem gameCordialityNumber_le_induce_sdiff_add [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hne : (Finset.univ \ S).Nonempty) (hEven : Even #S)
    {ℱ_S : Set (Finset ↥S)}
    (hM : Combinatorics.TerminalMakerWins Finset.univ ℱ_S)
    (hP : Combinatorics.SecondTerminalMakerWinsPass Finset.univ ℱ_S)
    (hBound : ∀ A : Finset V, A.subtype (· ∈ S) ∈ ℱ_S →
      (incidentSpanningSubgraph G S).edgeBoundaryDiscrepancy A ≤ k) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) + k := by
  let B₁ : Finset V := Finset.univ \ S
  let k₁ : ℕ := gameCordialityNumber (G.induce ((B₁ : Finset V) : Set V))
  let ℱ₁ : Set (Finset V) :=
    {A₁ | (G.induce ((B₁ : Finset V) : Set V)).edgeBoundaryDiscrepancy (A₁.subtype (· ∈ B₁)) ≤ k₁}
  let ℱ₂ : Set (Finset V) := {A₂ | A₂.subtype (· ∈ S) ∈ ℱ_S}
  have hM₁_sub : Combinatorics.TerminalMakerWins (Finset.univ : Finset ↥B₁)
      {T | (G.induce ((B₁ : Finset V) : Set V)).edgeBoundaryDiscrepancy T ≤ k₁} :=
    gameCordialityNumber_le_iff_makerWins_discrepancy.mp le_rfl
  have hM₁ : Combinatorics.TerminalMakerWins B₁ ℱ₁ := by
    rw [← map_univ_subtype B₁]
    exact (Combinatorics.terminalMakerWins_map_iff (Function.Embedding.subtype _)
      fun T _ ↦ by simp [ℱ₁, subtype_map_subtype]).mpr hM₁_sub
  have hM₂ : Combinatorics.TerminalMakerWins S ℱ₂ := by
    rw [← map_univ_subtype S]
    exact (Combinatorics.terminalMakerWins_map_iff (Function.Embedding.subtype _)
      fun T _ ↦ by simp [ℱ₂, subtype_map_subtype]).mpr hM
  have hP₂ : Combinatorics.SecondTerminalMakerWinsPass S ℱ₂ := by
    rw [← map_univ_subtype S]
    exact (Combinatorics.secondTerminalMakerWinsPass_map_iff_of_subset
      (Function.Embedding.subtype _) fun T _ ↦ by simp [ℱ₂, subtype_map_subtype]).mpr hP
  have hDisj : Disjoint B₁ S := Finset.sdiff_disjoint
  have hUnion : B₁ ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
  have hWinUniv : Combinatorics.TerminalMakerWins (Finset.univ : Finset V)
      {A | G.edgeBoundaryDiscrepancy A ≤ k₁ + k} := by
    rw [← hUnion]
    refine Combinatorics.terminalMakerWins_union_of_even_card hDisj hne hEven hM₁ hM₂ hP₂ ?_
    intro A₁ hA₁ A₂ hA₂ hWin₁ hWin₂
    have hSub₁ : (A₁ ∪ A₂).subtype (· ∈ B₁) = A₁.subtype (· ∈ B₁) :=
      subtype_union_left_of_disjoint hDisj hA₂
    have hSub₂ : (A₁ ∪ A₂).subtype (· ∈ S) = A₂.subtype (· ∈ S) := by
      rw [Finset.union_comm]; exact subtype_union_left_of_disjoint hDisj.symm hA₁
    have hSup := edgeBoundaryDiscrepancy_sup_le_of_disjoint
      (disjoint_edgeSet_map_induce_sdiff_incidentSpanningSubgraph G S) (A₁ ∪ A₂)
    rw [map_induce_sdiff_sup_incidentSpanningSubgraph G S,
      edgeBoundaryDiscrepancy_map_induce G B₁ (A₁ ∪ A₂), hSub₁] at hSup
    have hk₁ : (G.induce ((B₁ : Finset V) : Set V)).edgeBoundaryDiscrepancy
        (A₁.subtype (· ∈ B₁)) ≤ k₁ := hWin₁
    have hk₂ : (incidentSpanningSubgraph G S).edgeBoundaryDiscrepancy (A₁ ∪ A₂) ≤ k :=
      hBound (A₁ ∪ A₂) (hSub₂.symm ▸ hWin₂)
    exact hSup.trans (Nat.add_le_add hk₁ hk₂)
  exact gameCordialityNumber_le_iff_makerWins_discrepancy.mpr hWinUniv

/-- Induced-subgraph specialization of
`Papers.arxiv_2403_18060.gameCordialityNumber_le_induce_sdiff_add`
bounding the cross edges between `S` and `Finset.univ \ S` by `G.edgeBoundaryCard S`. -/
theorem gameCordialityNumber_le_induce_sdiff_add_induce [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V}
    (hne : (Finset.univ \ S).Nonempty) (hEven : Even #S) :
    gameCordialityNumber G ≤
      gameCordialityNumber (G.induce ((Finset.univ \ S : Finset V) : Set V)) +
        max (gameCordialityNumber (G.induce (S : Set V)))
          (gameCordialityPassNumber (G.induce (S : Set V))) +
        G.edgeBoundaryCard S := by
  let m := max (gameCordialityNumber (G.induce (S : Set V)))
    (gameCordialityPassNumber (G.induce (S : Set V)))
  have hM : Combinatorics.TerminalMakerWins (Finset.univ : Finset ↥S)
      {T | (G.induce (S : Set V)).edgeBoundaryDiscrepancy T ≤ m} :=
    gameCordialityNumber_le_iff_makerWins_discrepancy.mp (le_max_left _ _)
  have hP : Combinatorics.SecondTerminalMakerWinsPass (Finset.univ : Finset ↥S)
      {T | (G.induce (S : Set V)).edgeBoundaryDiscrepancy T ≤ m} :=
    gameCordialityPassNumber_le_iff_secondMakerWinsPass_discrepancy.mp (le_max_right _ _)
  rw [Nat.add_assoc]
  refine gameCordialityNumber_le_induce_sdiff_add hne hEven hM hP fun A hA ↦ ?_
  exact (edgeBoundaryDiscrepancy_incidentSpanningSubgraph_le G S A).trans
    (Nat.add_le_add_right hA _)

end SubgameReduction

end Papers.arxiv_2403_18060
