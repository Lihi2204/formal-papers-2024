module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Rasmus Ibsen-Jensen, David
   Purser, Patrick Totzke, Pierre Vandenhove, "The Power of Counting Steps in Quantitative
   Games", arXiv:2406.17482, https://arxiv.org/abs/2406.17482. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17482.Defs
import Papers.arxiv_2406_17482.Payoffs
import Papers.arxiv_2406_17482.OpenAndUniform
import Papers.arxiv_2406_17482.PiTwoStepCounter
import Papers.arxiv_2406_17482.AcyclicMemoryless
import Papers.arxiv_2406_17482.TotalPayoffOneBit
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound for `liminf` Total Payoff (`lem:sameLengthG4`, `thm:insufficientTPinf`)

This module formalizes the arena $\mathcal{G}_4$ (`main.tex:335-336, 368, 645-656`) and proves:
- **Lemma `lem:sameLengthG4`** (`g4_sameLength`): every history in `g4Arena` from `s 0` to any
  vertex `v` has length `g4Dist v`, and in particular every path from `s 0` to `t k` has length
  `3 * (k + 1)`.
- **Theorem `thm:insufficientTPinf`** (`stepCounterFinMem_insufficient_tpInf`): `g4Arena` is an
  acyclic, finitely branching arena with weights in `{-1, 0, 1}` in which Player 1 wins both
  `TPinfg` and `TPinfge` from `s 0`, yet no strategy using a step counter and arbitrary finite
  memory wins `TPinfge` (or `TPinfg`). The proof reduces step-counter + finite memory to pure
  finite memory via `encoding_the_step_finMem` (`lem:encodingTheStep`) and applies the infinite
  Ramsey theorem (`Cslib.infinite_graph_ramsey`) and infinite pigeonhole principle
  (`Cslib.infinite_pigeonhole_principle`).
- Joint non-vacuity witnesses (`witness_upperBounds_acyclic_twoPlayer`) showing that all main
  upper-bound theorems are jointly inhabited on concrete non-degenerate two-player finitely
  branching arenas.

## Main definitions

- `Papers.arxiv_2406_17482.g4Arena`: the acyclic finitely branching arena $\mathcal{G}_4$ with
  weights in `{-1, 0, 1}`.
- `Papers.arxiv_2406_17482.g4Dist`: exact step-distance function from `s 0` in `g4Arena`.

## Main results

- `Papers.arxiv_2406_17482.g4_sameLength` (`lem:sameLengthG4`)
- `Papers.arxiv_2406_17482.stepCounterFinMem_insufficient_tpInf` (`thm:insufficientTPinf`)
- `Papers.arxiv_2406_17482.witness_upperBounds_acyclic_twoPlayer`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib

/-! ### Private Objective and Strategy Helpers -/

private theorem tpWord_singleton_g4 (q : ℚ) : tpWord [q] = q := by
  simp [tpWord_eq_sum]

private theorem tpPrefix_succ_g4 (w : ωSequence ℚ) (n : ℕ) :
    tpPrefix w (n + 1) = tpPrefix w n + w n := by
  rw [tpPrefix_eq_tpWord_take, tpPrefix_eq_tpWord_take, ωSequence.take_succ', tpWord_append,
    tpWord_singleton_g4]

private theorem mem_objTPinfGt_of_eventually_ge_g4 {w : ωSequence ℚ} {N : ℕ} {c : ℚ}
    (hc : 0 < c) (hge : ∀ j ≥ N, c ≤ tpPrefix w j) : w ∈ objTPinfGt := by
  rw [mem_objTPinfGt_iff]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  refine ⟨max m 1, le_max_right _ _, max N 1, le_max_right _ _, fun j hj => ?_⟩
  have hjN : N ≤ j := le_trans (le_max_left _ _) hj
  have h1 : c ≤ tpPrefix w j := hge j hjN
  have hm_pos : (0 : ℚ) < ((max m 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < max m 1 by omega)
  have hdiv : (1 : ℚ) / ((max m 1 : ℕ) : ℚ) ≤ c := by
    rw [div_le_iff₀ hm_pos]
    have hmle : (m : ℚ) ≤ ((max m 1 : ℕ) : ℚ) := by exact_mod_cast (le_max_left m 1)
    have h1c : (1 : ℚ) < (m : ℚ) * c := by rwa [div_lt_iff₀ hc] at hm
    nlinarith
  exact le_trans hdiv h1

private theorem mem_objTPinfGe_of_mem_objTPinfGt_g4 {w : ωSequence ℚ} (h : w ∈ objTPinfGt) :
    w ∈ objTPinfGe := by
  rw [mem_objTPinfGt] at h
  rw [mem_objTPinfGe]
  exact le_of_lt h

private theorem not_mem_objTPinfGe_of_frequently_le_neg_one {w : ωSequence ℚ}
    (hfreq : ∀ i : ℕ, ∃ j ≥ i, tpPrefix w j ≤ -1) : w ∉ objTPinfGe := by
  intro hw
  rw [mem_objTPinfGe_iff] at hw
  rcases hw 2 (by omega) with ⟨i, _, hi⟩
  rcases hfreq i with ⟨j, hji, hjle⟩
  have hge := hi j hji
  norm_num at hge
  linarith

private theorem play_take_zero_nil_g4 {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (ρ : Play A v₀) : ρ.take 0 = History.nil A v₀ :=
  History.ext (by rw [Play.edges_take, History.edges_nil, ωSequence.take_zero])

private theorem memStrategy_choose_congr_g4 {V E C M : Type*} {A : Arena V E C}
    (σ : MemoryStrategy A M) {v₁ v₂ : V} (hv : v₁ = v₂)
    (h₁ : A.owner v₁ = .p1) (h₂ : A.owner v₂ = .p1) (m : M) :
    σ.choose v₁ h₁ m = σ.choose v₂ h₂ m := by
  subst hv; rfl

private theorem exists_gt_of_infinite_nat {J : Set ℕ} (hJ : J.Infinite) (N : ℕ) :
    ∃ k ∈ J, N < k := by
  obtain ⟨k, hk⟩ := (hJ.sdiff (Set.finite_le_nat N)).nonempty
  exact ⟨k, hk.1, not_le.1 hk.2⟩

/-! ### Arena `𝒢₄` Definition and Basic Structural Properties -/

/-- Vertices of the arena $\mathcal{G}_4$ (`lem:sameLengthG4`, `thm:insufficientTPinf`). -/
inductive G4V where
  | s (k : ℕ)
  | sDropV (k : ℕ) (step : Fin (2 * k + 2))
  | t (j : ℕ)
  | sink (j m : ℕ)
  | dSpine (j d' : ℕ)
  | dDropV (j d' : ℕ) (step : Fin (2 * d' + 1))
  deriving DecidableEq

/-- Edges of the arena $\mathcal{G}_4$. -/
inductive G4E where
  | sNext (k : ℕ)
  | sDrop (k : ℕ)
  | sDropStep (k : ℕ) (step : Fin (2 * k + 2))
  | tStop (j : ℕ)
  | tGo (j : ℕ)
  | sinkStep (j m : ℕ)
  | dNext (j d' : ℕ)
  | dDrop (j d' : ℕ)
  | dDropStep (j d' : ℕ) (step : Fin (2 * d' + 1))
  deriving DecidableEq

/-- The acyclic, finitely branching arena $\mathcal{G}_4$ with weights in `{-1, 0, 1}`.
Player 2 enters `t k` via `s 0 → ... → s k →* t k` with length `3 * (k + 1)` and total weight
`-(k + 3)`. At each `t j`, Player 1 chooses either to stop (`tStop j`, entering a 0-weight sink)
or to continue (`tGo j`) into a Player 2 delay gadget `dSpine j d'` that hops to `t (j + d' + 1)`
in `3 * (d' + 1)` steps, with net weight `1` or `2` and intermediate dip `-(d' / 2)`. -/
def g4Arena : Arena G4V G4E ℚ where
  owner := fun
    | .s _ | .dSpine _ _ => .p2
    | .sDropV _ _ | .t _ | .sink _ _ | .dDropV _ _ _ => .p1
  fromVertex := fun
    | .sNext k => .s k
    | .sDrop k => .s k
    | .sDropStep k step => .sDropV k step
    | .tStop j => .t j
    | .tGo j => .t j
    | .sinkStep j m => .sink j m
    | .dNext j d' => .dSpine j d'
    | .dDrop j d' => .dSpine j d'
    | .dDropStep j d' step => .dDropV j d' step
  toVertex := fun
    | .sNext k => .s (k + 1)
    | .sDrop k => .sDropV k ⟨0, by omega⟩
    | .sDropStep k step =>
      if h : step.1 + 1 < 2 * k + 2 then .sDropV k ⟨step.1 + 1, h⟩ else .t k
    | .tStop j => .sink j 0
    | .tGo j => .dSpine j 0
    | .sinkStep j m => .sink j (m + 1)
    | .dNext j d' => .dSpine j (d' + 1)
    | .dDrop j d' => .dDropV j d' ⟨0, by omega⟩
    | .dDropStep j d' step =>
      if h : step.1 + 1 < 2 * d' + 1 then .dDropV j d' ⟨step.1 + 1, h⟩ else .t (j + d' + 1)
  col := fun
    | .sNext _ => 1
    | .sDrop _ => -1
    | .sDropStep _ _ => -1
    | .tStop _ => 0
    | .tGo _ => 1
    | .sinkStep _ _ => 0
    | .dNext _ _ => 1
    | .dDrop _ _ => -1
    | .dDropStep _ d' step => if step.1 + 1 < d' + 1 + d' / 2 then -1 else 1
  nonblocking := fun
    | .s k => ⟨.sNext k, rfl⟩
    | .sDropV k step => ⟨.sDropStep k step, rfl⟩
    | .t j => ⟨.tStop j, rfl⟩
    | .sink j m => ⟨.sinkStep j m, rfl⟩
    | .dSpine j d' => ⟨.dNext j d', rfl⟩
    | .dDropV j d' step => ⟨.dDropStep j d' step, rfl⟩

/-- Exact distance from `s 0` to each vertex of `g4Arena`. -/
def g4Dist : G4V → ℕ
  | .s k => k
  | .sDropV k step => k + 1 + step.1
  | .t j => 3 * (j + 1)
  | .sink j m => 3 * (j + 1) + 1 + m
  | .dSpine j d' => 3 * (j + 1) + 1 + d'
  | .dDropV j d' step => 3 * (j + 1) + 2 + d' + step.1

theorem g4Dist_step (e : G4E) :
    g4Dist (g4Arena.toVertex e) = g4Dist (g4Arena.fromVertex e) + 1 := by
  cases e with
  | sNext k => simp [g4Arena, g4Dist]
  | sDrop k => simp [g4Arena, g4Dist]
  | sDropStep k step =>
    dsimp only [g4Arena, g4Dist]
    split_ifs with h
    · dsimp only [g4Dist]; omega
    · dsimp only [g4Dist]; omega
  | tStop j => simp [g4Arena, g4Dist]
  | tGo j => simp [g4Arena, g4Dist]
  | sinkStep j m => simp [g4Arena, g4Dist]; omega
  | dNext j d' => simp [g4Arena, g4Dist]; omega
  | dDrop j d' => simp [g4Arena, g4Dist]; omega
  | dDropStep j d' step =>
    dsimp only [g4Arena, g4Dist]
    split_ifs with h
    · dsimp only [g4Dist]; omega
    · dsimp only [g4Dist]; omega

/-- **Lemma `lem:sameLengthG4`** (`main.tex:645-656`): every history from `s 0` to any vertex `v`
in `g4Arena` has length `g4Dist v`; in particular, every history from `s 0` to `t k` has length
`3 * (k + 1)`. -/
theorem g4_sameLength (h : History g4Arena (.s 0)) : h.length = g4Dist h.target := by
  induction h using History.recSnoc with
  | hnil => simp [g4Dist]
  | hsnoc h e he ih =>
    rw [History.length_snoc, History.target_snoc, g4Dist_step e, he, ih]

theorem g4_sameLength_t (k : ℕ) (h : History g4Arena (.s 0)) (ht : h.target = .t k) :
    h.length = 3 * (k + 1) := by
  rw [g4_sameLength h, ht]; rfl

theorem g4Arena_isAcyclic : g4Arena.IsAcyclic := by
  have haux : ∀ (v : G4V) (es : List G4E), g4Arena.IsValidHistory v es →
      g4Dist (g4Arena.lastVertex v es) = g4Dist v + es.length := by
    intro v es hval
    induction es generalizing v with
    | nil => simp [Arena.lastVertex_nil]
    | cons e rest ih =>
      rw [Arena.isValidHistory_cons_iff] at hval
      rw [Arena.lastVertex_cons, ih _ hval.2, g4Dist_step e, hval.1]
      simp; omega
  rw [Arena.isAcyclic_iff]
  intro v es hval hne heq
  have hlen := haux v es hval
  rw [heq] at hlen
  have hpos : 0 < es.length := List.length_pos_iff.2 hne
  omega

theorem g4Arena_isFinitelyBranching : g4Arena.IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  intro v
  cases v with
  | s k =>
    refine Set.Finite.subset (Set.Finite.insert (.sNext k) (Set.finite_singleton (.sDrop k))) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | sNext j =>
      have h : G4V.s j = .s k := he
      cases h; exact Set.mem_insert _ _
    | sDrop j =>
      have h : G4V.s j = .s k := he
      cases h; exact Set.mem_insert_of_mem _ rfl
    | sDropStep _ _ | tStop _ | tGo _ | sinkStep _ _ | dNext _ _ | dDrop _ _ | dDropStep _ _ _ =>
      cases he
  | sDropV k step =>
    refine Set.Finite.subset (Set.finite_singleton (.sDropStep k step)) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | sDropStep j s =>
      have h : G4V.sDropV j s = .sDropV k step := he
      cases h; rfl
    | sNext _ | sDrop _ | tStop _ | tGo _ | sinkStep _ _ | dNext _ _ | dDrop _ _ => cases he
    | dDropStep _ _ _ => cases he
  | t j =>
    refine Set.Finite.subset (Set.Finite.insert (.tStop j) (Set.finite_singleton (.tGo j))) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | tStop j' =>
      have h : G4V.t j' = .t j := he
      cases h; exact Set.mem_insert _ _
    | tGo j' =>
      have h : G4V.t j' = .t j := he
      cases h; exact Set.mem_insert_of_mem _ rfl
    | sNext _ | sDrop _ | sDropStep _ _ | sinkStep _ _ | dNext _ _ | dDrop _ _ => cases he
    | dDropStep _ _ _ => cases he
  | sink j m =>
    refine Set.Finite.subset (Set.finite_singleton (.sinkStep j m)) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | sinkStep j' m' =>
      have h : G4V.sink j' m' = .sink j m := he
      cases h; rfl
    | sNext _ | sDrop _ | sDropStep _ _ | tStop _ | tGo _ | dNext _ _ | dDrop _ _ => cases he
    | dDropStep _ _ _ => cases he
  | dSpine j d' =>
    refine Set.Finite.subset
      (Set.Finite.insert (.dNext j d') (Set.finite_singleton (.dDrop j d'))) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | dNext j1 d1 =>
      have h : G4V.dSpine j1 d1 = .dSpine j d' := he
      cases h; exact Set.mem_insert _ _
    | dDrop j1 d1 =>
      have h : G4V.dSpine j1 d1 = .dSpine j d' := he
      cases h; exact Set.mem_insert_of_mem _ rfl
    | sNext _ | sDrop _ | sDropStep _ _ | tStop _ | tGo _ | sinkStep _ _ | dDropStep _ _ _ =>
      cases he
  | dDropV j d' step =>
    refine Set.Finite.subset (Set.finite_singleton (.dDropStep j d' step)) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | dDropStep j1 d1 s1 =>
      have h : G4V.dDropV j1 d1 s1 = .dDropV j d' step := he
      cases h; rfl
    | sNext _ | sDrop _ | sDropStep _ _ | tStop _ | tGo _ | sinkStep _ _ | dNext _ _ | dDrop _ _ =>
      cases he

theorem g4Arena_weights_small (e : G4E) :
    g4Arena.col e = -1 ∨ g4Arena.col e = 0 ∨ g4Arena.col e = 1 := by
  cases e with
  | sNext _ | tGo _ | dNext _ _ => exact Or.inr (Or.inr rfl)
  | sDrop _ | sDropStep _ _ | dDrop _ _ => exact Or.inl rfl
  | tStop _ | sinkStep _ _ => exact Or.inr (Or.inl rfl)
  | dDropStep _ d' step =>
    dsimp only [g4Arena]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

/-! ### Edge Classification and Forced Gadget Walks -/

private theorem g4_out_sDropV {e : G4E} {k : ℕ} {step : Fin (2 * k + 2)}
    (h : g4Arena.fromVertex e = .sDropV k step) : e = .sDropStep k step := by
  cases e with
  | sDropStep k' s' =>
    have h' : G4V.sDropV k' s' = .sDropV k step := h
    cases h'; rfl
  | sNext _ | sDrop _ | tStop _ | tGo _ | sinkStep _ _ | dNext _ _ | dDrop _ _ => cases h
  | dDropStep _ _ _ => cases h

private theorem g4_out_sink {e : G4E} {j m : ℕ}
    (h : g4Arena.fromVertex e = .sink j m) : e = .sinkStep j m := by
  cases e with
  | sinkStep j' m' =>
    have h' : G4V.sink j' m' = .sink j m := h
    cases h'; rfl
  | sNext _ | sDrop _ | sDropStep _ _ | tStop _ | tGo _ | dNext _ _ | dDrop _ _ => cases h
  | dDropStep _ _ _ => cases h

private theorem g4_out_dDropV {e : G4E} {j d' : ℕ} {step : Fin (2 * d' + 1)}
    (h : g4Arena.fromVertex e = .dDropV j d' step) : e = .dDropStep j d' step := by
  cases e with
  | dDropStep j1 d1 s1 =>
    have h' : G4V.dDropV j1 d1 s1 = .dDropV j d' step := h
    cases h'; rfl
  | sNext _ | sDrop _ | sDropStep _ _ | tStop _ | tGo _ | sinkStep _ _ | dNext _ _ | dDrop _ _ =>
    cases h

private theorem g4_out_t {e : G4E} {j : ℕ}
    (h : g4Arena.fromVertex e = .t j) : e = .tStop j ∨ e = .tGo j := by
  cases e with
  | tStop j' =>
    have h' : G4V.t j' = .t j := h
    cases h'; exact Or.inl rfl
  | tGo j' =>
    have h' : G4V.t j' = .t j := h
    cases h'; exact Or.inr rfl
  | sNext _ | sDrop _ | sDropStep _ _ | sinkStep _ _ | dNext _ _ | dDrop _ _ | dDropStep _ _ _ =>
    cases h

private theorem g4_out_dSpine {e : G4E} {j d' : ℕ}
    (h : g4Arena.fromVertex e = .dSpine j d') : e = .dNext j d' ∨ e = .dDrop j d' := by
  cases e with
  | dNext j1 d1 =>
    have h' : G4V.dSpine j1 d1 = .dSpine j d' := h
    cases h'; exact Or.inl rfl
  | dDrop j1 d1 =>
    have h' : G4V.dSpine j1 d1 = .dSpine j d' := h
    cases h'; exact Or.inr rfl
  | sNext _ | sDrop _ | sDropStep _ _ | tStop _ | tGo _ | sinkStep _ _ | dDropStep _ _ _ =>
    cases h

private theorem g4_sDropWalk (ρ : Play g4Arena (.s 0)) {n k : ℕ}
    (hv : ρ.vertex n = .sDropV k ⟨0, by omega⟩) :
    ρ.vertex (n + (2 * k + 2)) = .t k ∧
    tpPrefix ρ.col (n + (2 * k + 2)) = tpPrefix ρ.col n - ((2 * k + 2 : ℕ) : ℚ) ∧
    (∀ (r : ℕ) (hr : r < 2 * k + 2), ρ.edges (n + r) = .sDropStep k ⟨r, hr⟩) := by
  have hstep : ∀ (r : ℕ) (hr : r < 2 * k + 2),
      ρ.vertex (n + r) = .sDropV k ⟨r, hr⟩ ∧
      tpPrefix ρ.col (n + r) = tpPrefix ρ.col n - (r : ℚ) ∧
      (∀ (i : ℕ) (hi : i < r), ρ.edges (n + i) = .sDropStep k ⟨i, by omega⟩) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨by simpa using hv, by simp, fun i hi => by omega⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨hvr, htpr, hir⟩
      have her : ρ.edges (n + r) = .sDropStep k ⟨r, by omega⟩ :=
        g4_out_sDropV (by rw [ρ.fromVertex_edges, hvr])
      refine ⟨?_, ?_, ?_⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, her]
        dsimp only [g4Arena]
        simp [hr]
      · rw [← Nat.add_assoc, tpPrefix_succ_g4, Play.col_apply, her, htpr]
        change tpPrefix ρ.col n - (r : ℚ) + (-1 : ℚ) = tpPrefix ρ.col n - ((r + 1 : ℕ) : ℚ)
        push_cast; ring
      · intro i hi
        by_cases hi' : i = r
        · subst hi'; exact her
        · exact hir i (by omega)
  rcases hstep (2 * k + 1) (by omega) with ⟨hvlast, htplast, hprev⟩
  have helast : ρ.edges (n + (2 * k + 1)) = .sDropStep k ⟨2 * k + 1, by omega⟩ :=
    g4_out_sDropV (by rw [ρ.fromVertex_edges, hvlast])
  have hidx : n + (2 * k + 2) = n + (2 * k + 1) + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hidx, Play.vertex_succ, helast]; simp [g4Arena]
  · rw [hidx, tpPrefix_succ_g4, Play.col_apply, helast, htplast]
    change tpPrefix ρ.col n - ((2 * k + 1 : ℕ) : ℚ) + (-1 : ℚ) =
      tpPrefix ρ.col n - ((2 * k + 2 : ℕ) : ℚ)
    push_cast; ring
  · intro r hr
    by_cases hr' : r = 2 * k + 1
    · subst hr'; exact helast
    · exact hprev r (by omega)

private theorem g4_sinkWalk (ρ : Play g4Arena (.s 0)) {n j : ℕ}
    (hv : ρ.vertex n = .sink j 0) :
    ∀ m : ℕ, ρ.vertex (n + m) = .sink j m ∧ tpPrefix ρ.col (n + m) = tpPrefix ρ.col n := by
  intro m
  induction m with
  | zero => exact ⟨by simpa using hv, by simp⟩
  | succ m ih =>
    rcases ih with ⟨hvm, htpm⟩
    have hem : ρ.edges (n + m) = .sinkStep j m := g4_out_sink (by rw [ρ.fromVertex_edges, hvm])
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, Play.vertex_succ, hem]; rfl
    · rw [← Nat.add_assoc, tpPrefix_succ_g4, Play.col_apply, hem, htpm]
      change tpPrefix ρ.col n + 0 = tpPrefix ρ.col n; ring

private theorem g4_dDropWalk (ρ : Play g4Arena (.s 0)) {n j d' : ℕ}
    (hv : ρ.vertex n = .dDropV j d' ⟨0, by omega⟩) :
    ρ.vertex (n + (2 * d' + 1)) = .t (j + d' + 1) ∧
    tpPrefix ρ.col (n + (d' + d' / 2)) = tpPrefix ρ.col n - ((d' + d' / 2 : ℕ) : ℚ) ∧
    tpPrefix ρ.col (n + (2 * d' + 1)) =
      tpPrefix ρ.col n + (1 - 2 * ((d' / 2 : ℕ) : ℚ)) ∧
    (∀ (r : ℕ) (hr : r < 2 * d' + 1), ρ.edges (n + r) = .dDropStep j d' ⟨r, hr⟩) := by
  let cut := d' + d' / 2
  have hcut_lt : cut < 2 * d' + 1 := by omega
  have hstep : ∀ (r : ℕ) (hr : r < 2 * d' + 1),
      ρ.vertex (n + r) = .dDropV j d' ⟨r, hr⟩ ∧
      tpPrefix ρ.col (n + r) =
        tpPrefix ρ.col n +
          (if r ≤ cut then -(r : ℚ) else (r : ℚ) - 2 * (cut : ℚ)) ∧
      (∀ (i : ℕ) (hi : i < r), ρ.edges (n + i) = .dDropStep j d' ⟨i, by omega⟩) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨by simpa using hv, by simp, fun i hi => by omega⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨hvr, htpr, hir⟩
      have her : ρ.edges (n + r) = .dDropStep j d' ⟨r, by omega⟩ :=
        g4_out_dDropV (by rw [ρ.fromVertex_edges, hvr])
      refine ⟨?_, ?_, ?_⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, her]
        dsimp only [g4Arena]; simp [hr]
      · rw [← Nat.add_assoc, tpPrefix_succ_g4, Play.col_apply, her, htpr]
        change tpPrefix ρ.col n + (if r ≤ cut then -(r : ℚ) else (r : ℚ) - 2 * (cut : ℚ)) +
            (if r + 1 < d' + 1 + d' / 2 then (-1 : ℚ) else 1) =
          tpPrefix ρ.col n + (if r + 1 ≤ cut then -((r + 1 : ℕ) : ℚ)
            else ((r + 1 : ℕ) : ℚ) - 2 * (cut : ℚ))
        by_cases h1 : r + 1 ≤ cut
        · have h2 : r ≤ cut := by omega
          have h3 : r + 1 < d' + 1 + d' / 2 := by omega
          simp only [h1, h2, h3, ↓reduceIte]; push_cast; ring
        · have h3 : ¬ r + 1 < d' + 1 + d' / 2 := by omega
          by_cases h2 : r ≤ cut
          · have hrc : r = cut := by omega
            subst hrc
            simp only [h1, h2, h3, ↓reduceIte]; push_cast; ring
          · simp only [h1, h2, h3, ↓reduceIte]; push_cast; ring
      · intro i hi
        by_cases hi' : i = r
        · subst hi'; exact her
        · exact hir i (by omega)
  rcases hstep cut hcut_lt with ⟨_, htp_cut, _⟩
  simp only [le_refl, ↓reduceIte] at htp_cut
  rcases hstep (2 * d') (by omega) with ⟨hvlast, htplast, hprev⟩
  have helast : ρ.edges (n + 2 * d') = .dDropStep j d' ⟨2 * d', by omega⟩ :=
    g4_out_dDropV (by rw [ρ.fromVertex_edges, hvlast])
  have hidx : n + (2 * d' + 1) = n + 2 * d' + 1 := by omega
  have hnot_lt : ¬ (2 * d' + 1 < d' + 1 + d' / 2) := by omega
  have hcol_last : g4Arena.col (.dDropStep j d' ⟨2 * d', by omega⟩) = 1 := by
    dsimp only [g4Arena]; simp [hnot_lt]
  refine ⟨?_, by rw [htp_cut]; ring, ?_, ?_⟩
  · rw [hidx, Play.vertex_succ, helast]; simp [g4Arena]
  · rw [hidx, tpPrefix_succ_g4, Play.col_apply, helast, hcol_last, htplast]
    by_cases hle : 2 * d' ≤ cut
    · have hd0 : d' = 0 := by omega
      subst hd0; simp [cut]
    · simp only [hle, ↓reduceIte, cut]; push_cast; ring
  · intro r hr
    by_cases hr' : r = 2 * d'
    · subst hr'; exact helast
    · exact hprev r (by omega)

/-! ### Part 1: Player 1 Wins `TPinfg` (and `TPinfge`) in `𝒢₄` -/

theorem g4_p1_wins_tpInfGt : G4V.s 0 ∈ g4Arena.WinningRegion objTPinfGt := by
  rw [Arena.mem_winningRegion_iff]
  let σ : Strategy g4Arena (.s 0) :=
    { choose := fun h _ =>
        match h.target with
        | .s k => .sNext k
        | .sDropV k step => .sDropStep k step
        | .t j => if (1 : ℚ) ≤ tpWord h.cols then .tStop j else .tGo j
        | .sink j m => .sinkStep j m
        | .dSpine j d' => .dNext j d'
        | .dDropV j d' step => .dDropStep j d' step
      choose_valid := fun h _ => by
        cases ht : h.target with
        | s k => rfl
        | sDropV k step => rfl
        | t j => dsimp only; split_ifs <;> rfl
        | sink j m => rfl
        | dSpine j d' => rfl
        | dDropV j d' step => rfl }
  refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
  have hρ' := (Strategy.playConsistent_iff σ ρ).1 hρ
  have hfrom_t : ∀ (budget : ℕ) (j : ℕ),
      ρ.vertex (3 * (j + 1)) = .t j →
      1 - (budget : ℚ) ≤ tpPrefix ρ.col (3 * (j + 1)) →
      ρ.col ∈ objTPinfGt := by
    intro budget
    induction budget with
    | zero =>
      intro j hvj htpj
      have hge1 : (1 : ℚ) ≤ tpWord (ρ.take (3 * (j + 1))).cols := by
        rw [Play.cols_take, ← tpPrefix_eq_tpWord_take]; simpa using htpj
      have htgt : (ρ.take (3 * (j + 1))).target = .t j := by rw [Play.target_take, hvj]
      have he : ρ.edges (3 * (j + 1)) = .tStop j := by
        have hc := hρ' (3 * (j + 1)) (by rw [hvj]; rfl)
        rw [hc]; dsimp only [σ]; rw [htgt]; dsimp only; split_ifs; rfl
      have hv_sink : ρ.vertex (3 * (j + 1) + 1) = .sink j 0 := by rw [Play.vertex_succ, he]; rfl
      have htp_sink : tpPrefix ρ.col (3 * (j + 1) + 1) = tpPrefix ρ.col (3 * (j + 1)) := by
        rw [tpPrefix_succ_g4, Play.col_apply, he]
        change tpPrefix ρ.col (3 * (j + 1)) + 0 = _; ring
      have hsw := g4_sinkWalk ρ hv_sink
      exact mem_objTPinfGt_of_eventually_ge_g4 (N := 3 * (j + 1) + 1) (c := 1) (by norm_num)
        fun n hn => by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
          rw [(hsw m).2, htp_sink]; simpa using htpj
    | succ budget ih =>
      intro j hvj htpj
      by_cases hge1 : (1 : ℚ) ≤ tpPrefix ρ.col (3 * (j + 1))
      · have hge1' : (1 : ℚ) ≤ tpWord (ρ.take (3 * (j + 1))).cols := by
          rw [Play.cols_take, ← tpPrefix_eq_tpWord_take]; exact hge1
        have htgt : (ρ.take (3 * (j + 1))).target = .t j := by rw [Play.target_take, hvj]
        have he : ρ.edges (3 * (j + 1)) = .tStop j := by
          have hc := hρ' (3 * (j + 1)) (by rw [hvj]; rfl)
          rw [hc]; dsimp only [σ]; rw [htgt]; dsimp only; split_ifs; rfl
        have hv_sink : ρ.vertex (3 * (j + 1) + 1) = .sink j 0 := by rw [Play.vertex_succ, he]; rfl
        have htp_sink : tpPrefix ρ.col (3 * (j + 1) + 1) = tpPrefix ρ.col (3 * (j + 1)) := by
          rw [tpPrefix_succ_g4, Play.col_apply, he]
          change tpPrefix ρ.col (3 * (j + 1)) + 0 = _; ring
        have hsw := g4_sinkWalk ρ hv_sink
        exact mem_objTPinfGt_of_eventually_ge_g4 (N := 3 * (j + 1) + 1) (c := 1) (by norm_num)
          fun n hn => by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
            rw [(hsw m).2, htp_sink]; exact hge1
      · have hnot1 : ¬ (1 : ℚ) ≤ tpWord (ρ.take (3 * (j + 1))).cols := by
          rw [Play.cols_take, ← tpPrefix_eq_tpWord_take]; exact hge1
        have htgt : (ρ.take (3 * (j + 1))).target = .t j := by rw [Play.target_take, hvj]
        have he_go : ρ.edges (3 * (j + 1)) = .tGo j := by
          have hc := hρ' (3 * (j + 1)) (by rw [hvj]; rfl)
          rw [hc]; dsimp only [σ]; rw [htgt]; dsimp only; split_ifs; rfl
        have hv_sp0 : ρ.vertex (3 * (j + 1) + 1) = .dSpine j 0 := by
          rw [Play.vertex_succ, he_go]; rfl
        have htp_sp0 : tpPrefix ρ.col (3 * (j + 1) + 1) = tpPrefix ρ.col (3 * (j + 1)) + 1 := by
          rw [tpPrefix_succ_g4, Play.col_apply, he_go]; rfl
        by_cases hall_sp : ∀ d' : ℕ, ρ.edges (3 * (j + 1) + 1 + d') = .dNext j d'
        · have hsp : ∀ m : ℕ,
              tpPrefix ρ.col (3 * (j + 1) + 1 + m) =
                tpPrefix ρ.col (3 * (j + 1)) + 1 + (m : ℚ) := by
            intro m
            induction m with
            | zero => simpa using htp_sp0
            | succ m ihm =>
              rw [← Nat.add_assoc, tpPrefix_succ_g4, Play.col_apply, hall_sp m, ihm]
              change tpPrefix ρ.col (3 * (j + 1)) + 1 + (m : ℚ) + 1 =
                tpPrefix ρ.col (3 * (j + 1)) + 1 + ((m + 1 : ℕ) : ℚ)
              push_cast; ring
          obtain ⟨M, hM⟩ := exists_nat_gt (-tpPrefix ρ.col (3 * (j + 1)))
          exact mem_objTPinfGt_of_eventually_ge_g4
            (N := 3 * (j + 1) + 1 + M) (c := 1) (by norm_num) fun n hn => by
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
              have hidx : 3 * (j + 1) + 1 + M + r = 3 * (j + 1) + 1 + (M + r) := by omega
              rw [hidx, hsp (M + r)]
              have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
              push_cast; linarith
        · push Not at hall_sp
          classical
          let d' := Nat.find hall_sp
          have hd'_ne : ρ.edges (3 * (j + 1) + 1 + d') ≠ .dNext j d' := Nat.find_spec hall_sp
          have hd'_lt : ∀ i < d', ρ.edges (3 * (j + 1) + 1 + i) = .dNext j i := fun i hi => by
            by_contra hne; exact Nat.find_min hall_sp hi hne
          have hsp_pref : ∀ i ≤ d',
              ρ.vertex (3 * (j + 1) + 1 + i) = .dSpine j i ∧
              tpPrefix ρ.col (3 * (j + 1) + 1 + i) =
                tpPrefix ρ.col (3 * (j + 1)) + 1 + (i : ℚ) := by
            intro i hi
            induction i with
            | zero => exact ⟨by simpa using hv_sp0, by simpa using htp_sp0⟩
            | succ i ihi =>
              rcases ihi (by omega) with ⟨_, htpi⟩
              have hei : ρ.edges (3 * (j + 1) + 1 + i) = .dNext j i := hd'_lt i (by omega)
              refine ⟨?_, ?_⟩
              · rw [← Nat.add_assoc, Play.vertex_succ, hei]; rfl
              · rw [← Nat.add_assoc, tpPrefix_succ_g4, Play.col_apply, hei, htpi]
                change tpPrefix ρ.col (3 * (j + 1)) + 1 + (i : ℚ) + 1 =
                  tpPrefix ρ.col (3 * (j + 1)) + 1 + ((i + 1 : ℕ) : ℚ)
                push_cast; ring
          rcases hsp_pref d' le_rfl with ⟨hv_d', htp_d'⟩
          have he_drop : ρ.edges (3 * (j + 1) + 1 + d') = .dDrop j d' :=
            (g4_out_dSpine (by rw [ρ.fromVertex_edges, hv_d'])).resolve_left hd'_ne
          have hv_dv0 : ρ.vertex (3 * (j + 1) + 1 + d' + 1) = .dDropV j d' ⟨0, by omega⟩ := by
            rw [Play.vertex_succ, he_drop]; rfl
          have htp_dv0 : tpPrefix ρ.col (3 * (j + 1) + 1 + d' + 1) =
              tpPrefix ρ.col (3 * (j + 1)) + (d' : ℚ) := by
            rw [tpPrefix_succ_g4, Play.col_apply, he_drop, htp_d']
            change tpPrefix ρ.col (3 * (j + 1)) + 1 + (d' : ℚ) + (-1 : ℚ) = _; ring
          rcases g4_dDropWalk ρ hv_dv0 with ⟨hv_next, _, htp_next, _⟩
          have hnext_idx : 3 * (j + 1) + 1 + d' + 1 + (2 * d' + 1) =
              3 * (j + d' + 1 + 1) := by omega
          rw [hnext_idx] at hv_next htp_next
          have hgain : (1 : ℚ) ≤ (d' : ℚ) + (1 - 2 * ((d' / 2 : ℕ) : ℚ)) := by
            have hdiv : 2 * (d' / 2) ≤ d' := Nat.mul_div_le d' 2
            have hdivq : (2 : ℚ) * ((d' / 2 : ℕ) : ℚ) ≤ (d' : ℚ) := by exact_mod_cast hdiv
            linarith
          have htp_next_ge : 1 - (budget : ℚ) ≤ tpPrefix ρ.col (3 * (j + d' + 1 + 1)) := by
            rw [htp_next, htp_dv0]
            push_cast at htpj
            linarith
          exact ih (j + d' + 1) hv_next htp_next_ge
  by_cases hall_s : ∀ n : ℕ, ρ.edges n = .sNext n
  · have htp : ∀ n : ℕ, tpPrefix ρ.col n = (n : ℚ) := by
      intro n
      induction n with
      | zero => simp [tpPrefix_zero]
      | succ n ih =>
        rw [tpPrefix_succ_g4, Play.col_apply, hall_s n, ih]
        change (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ); push_cast; ring
    exact mem_objTPinfGt_of_eventually_ge_g4 (N := 1) (c := 1) (by norm_num) fun j hj => by
      rw [htp j]; exact_mod_cast hj
  · push Not at hall_s
    classical
    let k := Nat.find hall_s
    have hk_ne : ρ.edges k ≠ .sNext k := Nat.find_spec hall_s
    have hk_lt : ∀ i < k, ρ.edges i = .sNext i := fun i hi => by
      by_contra hne; exact Nat.find_min hall_s hi hne
    have hs_pref : ∀ i ≤ k, ρ.vertex i = .s i ∧ tpPrefix ρ.col i = (i : ℚ) := by
      intro i hi
      induction i with
      | zero => exact ⟨Play.vertex_zero ρ, by simp [tpPrefix_zero]⟩
      | succ i ih =>
        rcases ih (by omega) with ⟨_, htpi⟩
        have hei : ρ.edges i = .sNext i := hk_lt i (by omega)
        refine ⟨?_, ?_⟩
        · rw [Play.vertex_succ, hei]; rfl
        · rw [tpPrefix_succ_g4, Play.col_apply, hei, htpi]
          change (i : ℚ) + 1 = ((i + 1 : ℕ) : ℚ); push_cast; ring
    rcases hs_pref k le_rfl with ⟨hvk, htpk⟩
    have hek : ρ.edges k = .sDrop k := by
      have hfv := ρ.fromVertex_edges k
      rw [hvk] at hfv
      cases he : ρ.edges k with
      | sNext j =>
        rw [he] at hfv
        have hj : G4V.s j = .s k := hfv
        cases hj; exact (hk_ne he).elim
      | sDrop j =>
        rw [he] at hfv
        have hj : G4V.s j = .s k := hfv
        cases hj; rfl
      | sDropStep _ _ | tStop _ | tGo _ | sinkStep _ _ | dNext _ _ | dDrop _ _ =>
        rw [he] at hfv; cases hfv
      | dDropStep _ _ _ => rw [he] at hfv; cases hfv
    have hv_k1 : ρ.vertex (k + 1) = .sDropV k ⟨0, by omega⟩ := by rw [Play.vertex_succ, hek]; rfl
    have htp_k1 : tpPrefix ρ.col (k + 1) = (k : ℚ) - 1 := by
      rw [tpPrefix_succ_g4, Play.col_apply, hek, htpk]
      change (k : ℚ) + (-1 : ℚ) = (k : ℚ) - 1; ring
    rcases g4_sDropWalk ρ hv_k1 with ⟨hv_tk, htp_tk, _⟩
    have hidx : k + 1 + (2 * k + 2) = 3 * (k + 1) := by omega
    rw [hidx] at hv_tk htp_tk
    have htp_tk' : 1 - ((k + 4 : ℕ) : ℚ) ≤ tpPrefix ρ.col (3 * (k + 1)) := by
      rw [htp_tk, htp_k1]; push_cast; linarith
    exact hfrom_t (k + 4) k hv_tk htp_tk'

/-! ### Part 2: Finite-Memory Path Lists, Play Builder, and Infinite Ramsey Lower Bound -/

private def g4DirectList (k : ℕ) : List G4E :=
  (List.range k).map G4E.sNext ++ [.sDrop k] ++
    (List.finRange (2 * k + 2)).map (G4E.sDropStep k)

private def g4HopList (j d' : ℕ) : List G4E :=
  [.tGo j] ++ (List.range d').map (G4E.dNext j) ++ [.dDrop j d'] ++
    (List.finRange (2 * d' + 1)).map (G4E.dDropStep j d')

private def g4P2Edge {M : Type*} (start : ℕ) (nextTarget : ℕ → ℕ)
    (τ : MemoryStrategy g4Arena M) (v : G4V) (m : M) : G4E :=
  match v with
  | .s k => if k < start then .sNext k else .sDrop k
  | .sDropV k step => .sDropStep k step
  | .t j => τ.choose (.t j) rfl m
  | .sink j m' => .sinkStep j m'
  | .dSpine j d' => if j + d' + 1 < nextTarget j then .dNext j d' else .dDrop j d'
  | .dDropV j d' step => .dDropStep j d' step

private def g4P2State {M : Type*} (start : ℕ) (nextTarget : ℕ → ℕ)
    (τ : MemoryStrategy g4Arena M) : ℕ → G4V × M
  | 0 => (.s 0, τ.mem.init)
  | n + 1 =>
    let st := g4P2State start nextTarget τ n
    let e := g4P2Edge start nextTarget τ st.1 st.2
    (g4Arena.toVertex e, τ.mem.update st.2 e)

private theorem memory_eval_append_window {V E C M : Type*} {A : Arena V E C} {v₀ : V}
    (mem : MemoryStructure A M) (ρ : Play A v₀) (n : ℕ) (es : List E)
    (hmatch : ∀ (i : ℕ) (hi : i < es.length), ρ.edges (n + i) = es[i]'hi) :
    mem.eval (ρ.take (n + es.length)) = mem.updateList (mem.eval (ρ.take n)) es := by
  induction es generalizing n with
  | nil => simp
  | cons e rest ih =>
    have he : ρ.edges n = e := by
      have h0 := hmatch 0 (by simp)
      rw [Nat.add_zero] at h0
      exact h0
    have hrest : ∀ (i : ℕ) (hi : i < rest.length), ρ.edges ((n + 1) + i) = rest[i]'hi := by
      intro i hi
      have h1 := hmatch (i + 1) (by simp; omega)
      have hidx : n + (i + 1) = n + 1 + i := by omega
      rw [← hidx]
      simpa using h1
    have hlen : n + (e :: rest).length = (n + 1) + rest.length := by simp; omega
    rw [hlen, ih (n + 1) hrest, Play.take_succ, MemoryStructure.eval_snoc, he,
      MemoryStructure.updateList_cons]

private theorem g4_build_play {M : Type*} (start : ℕ) (nextTarget : ℕ → ℕ)
    (hnt : ∀ j, j < nextTarget j) (τ : MemoryStrategy g4Arena M) :
    ∃ ρ : Play g4Arena (.s 0),
      (τ.toStrategy (.s 0)).PlayConsistent ρ ∧
      ρ.vertex (3 * (start + 1)) = .t start ∧
      tpPrefix ρ.col (3 * (start + 1)) = -((start + 3 : ℕ) : ℚ) ∧
      τ.mem.eval (ρ.take (3 * (start + 1))) = τ.mem.updateList τ.mem.init (g4DirectList start) ∧
      (∀ j : ℕ, ρ.vertex (3 * (j + 1)) = .t j →
        (τ.choose (.t j) rfl (τ.mem.eval (ρ.take (3 * (j + 1)))) = .tStop j →
          ∀ n ≥ 3 * (j + 1), tpPrefix ρ.col n = tpPrefix ρ.col (3 * (j + 1))) ∧
        (τ.choose (.t j) rfl (τ.mem.eval (ρ.take (3 * (j + 1)))) = .tGo j →
          let k := nextTarget j
          let d' := k - j - 1
          ρ.vertex (3 * (k + 1)) = .t k ∧
          τ.mem.eval (ρ.take (3 * (k + 1))) =
            τ.mem.updateList (τ.mem.eval (ρ.take (3 * (j + 1)))) (g4HopList j d') ∧
          tpPrefix ρ.col (3 * (k + 1)) ≤ tpPrefix ρ.col (3 * (j + 1)) + 2 ∧
          tpPrefix ρ.col (3 * (j + 1) + 1 + d' + 1 + (d' + d' / 2)) =
            tpPrefix ρ.col (3 * (j + 1)) - ((d' / 2 : ℕ) : ℚ))) := by
  let edgeAt (n : ℕ) : G4E :=
    g4P2Edge start nextTarget τ (g4P2State start nextTarget τ n).1
      (g4P2State start nextTarget τ n).2
  have hedge_from : ∀ n, g4Arena.fromVertex (edgeAt n) = (g4P2State start nextTarget τ n).1 := by
    intro n
    dsimp only [edgeAt, g4P2Edge]
    cases (g4P2State start nextTarget τ n).1 with
    | s k => dsimp only; split_ifs <;> rfl
    | sDropV k step => rfl
    | t j => exact τ.choose_valid (.t j) rfl (g4P2State start nextTarget τ n).2
    | sink j m => rfl
    | dSpine j d' => dsimp only; split_ifs <;> rfl
    | dDropV j d' step => rfl
  let ρ : Play g4Arena (.s 0) :=
    { edges := ωSequence.mk edgeAt
      valid_zero := hedge_from 0
      valid_step := fun n => hedge_from (n + 1) }
  have hv_eq : ∀ n, ρ.vertex n = (g4P2State start nextTarget τ n).1 := by
    intro n
    induction n with
    | zero => exact Play.vertex_zero ρ
    | succ n _ => rw [Play.vertex_succ]; rfl
  have hm_eq : ∀ n, τ.mem.eval (ρ.take n) = (g4P2State start nextTarget τ n).2 := by
    intro n
    induction n with
    | zero => rw [play_take_zero_nil_g4]; exact MemoryStructure.eval_nil τ.mem (.s 0)
    | succ n ih => rw [Play.take_succ, MemoryStructure.eval_snoc, ih]; rfl
  have hcons : (τ.toStrategy (.s 0)).PlayConsistent ρ := by
    rw [Strategy.playConsistent_iff]
    intro n hp1
    rw [hv_eq] at hp1
    rw [MemoryStrategy.toStrategy_choose, hm_eq n]
    have htgt : (ρ.take n).target = (g4P2State start nextTarget τ n).1 := by
      rw [Play.target_take, hv_eq]
    generalize_proofs hpf
    change edgeAt n = τ.choose (ρ.take n).target hpf (g4P2State start nextTarget τ n).2
    dsimp only [edgeAt, g4P2Edge]
    cases hv : (g4P2State start nextTarget τ n).1 with
    | s k => simp [g4Arena, hv] at hp1
    | sDropV k step =>
      have hvalid := (τ.choose_valid (ρ.take n).target hpf
        (g4P2State start nextTarget τ n).2).trans (htgt.trans hv)
      exact (g4_out_sDropV hvalid).symm
    | t j => exact (memStrategy_choose_congr_g4 τ (htgt.trans hv) hpf rfl _).symm
    | sink j m =>
      have hvalid := (τ.choose_valid (ρ.take n).target hpf
        (g4P2State start nextTarget τ n).2).trans (htgt.trans hv)
      exact (g4_out_sink hvalid).symm
    | dSpine j d' => simp [g4Arena, hv] at hp1
    | dDropV j d' step =>
      have hvalid := (τ.choose_valid (ρ.take n).target hpf
        (g4P2State start nextTarget τ n).2).trans (htgt.trans hv)
      exact (g4_out_dDropV hvalid).symm
  have hs_pref : ∀ i ≤ start, ρ.vertex i = .s i ∧ tpPrefix ρ.col i = (i : ℚ) ∧
      (∀ r < i, ρ.edges r = .sNext r) := by
    intro i hi
    induction i with
    | zero => exact ⟨Play.vertex_zero ρ, by simp [tpPrefix_zero], fun r hr => by omega⟩
    | succ i ih =>
      rcases ih (by omega) with ⟨hvi, htpi, hri⟩
      have hei : ρ.edges i = .sNext i := by
        change edgeAt i = _
        dsimp only [edgeAt, g4P2Edge]
        rw [← hv_eq i, hvi]
        dsimp only
        have hlt : i < start := by omega
        simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [Play.vertex_succ, hei]; rfl
      · rw [tpPrefix_succ_g4, Play.col_apply, hei, htpi]
        change (i : ℚ) + 1 = ((i + 1 : ℕ) : ℚ); push_cast; ring
      · intro r hr
        by_cases hr' : r = i
        · subst hr'; exact hei
        · exact hri r (by omega)
  rcases hs_pref start le_rfl with ⟨hv_st, htp_st, hs_edges⟩
  have he_st : ρ.edges start = .sDrop start := by
    change edgeAt start = _; dsimp only [edgeAt, g4P2Edge]
    rw [← hv_eq start, hv_st]; simp
  have hv_st1 : ρ.vertex (start + 1) = .sDropV start ⟨0, by omega⟩ := by
    rw [Play.vertex_succ, he_st]; rfl
  have htp_st1 : tpPrefix ρ.col (start + 1) = (start : ℚ) - 1 := by
    rw [tpPrefix_succ_g4, Play.col_apply, he_st, htp_st]
    change (start : ℚ) + (-1 : ℚ) = (start : ℚ) - 1; ring
  rcases g4_sDropWalk ρ hv_st1 with ⟨hv_t0, htp_t0, hsdrop_edges⟩
  have hidx0 : start + 1 + (2 * start + 2) = 3 * (start + 1) := by omega
  rw [hidx0] at hv_t0 htp_t0
  have htp_t0' : tpPrefix ρ.col (3 * (start + 1)) = -((start + 3 : ℕ) : ℚ) := by
    rw [htp_t0, htp_st1]; push_cast; ring
  have hlen_dir : (g4DirectList start).length = 3 * (start + 1) := by
    simp [g4DirectList]; omega
  have hmem_t0 : τ.mem.eval (ρ.take (3 * (start + 1))) =
      τ.mem.updateList τ.mem.init (g4DirectList start) := by
    have hwin := memory_eval_append_window τ.mem ρ 0 (g4DirectList start) (fun i hi => by
      rw [Nat.zero_add]
      dsimp only [g4DirectList] at hi ⊢
      have hi_lt : i < 3 * (start + 1) := by simp at hi; omega
      by_cases h1 : i < start
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
        exact hs_edges i h1
      · by_cases h2 : i = start
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp [he_st]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          have hde := hsdrop_edges (i - (start + 1)) (by omega)
          have hsum : start + 1 + (i - (start + 1)) = i := by omega
          rw [hsum] at hde
          rw [hde]
          congr 1; apply Fin.ext; simp)
    rw [Nat.zero_add, hlen_dir, play_take_zero_nil_g4, MemoryStructure.eval_nil] at hwin
    exact hwin
  refine ⟨ρ, hcons, hv_t0, htp_t0', hmem_t0, fun j hvj => ⟨?_, ?_⟩⟩
  · intro hstop n hn
    have hej : ρ.edges (3 * (j + 1)) = .tStop j := by
      change edgeAt (3 * (j + 1)) = _; dsimp only [edgeAt, g4P2Edge]
      rw [← hv_eq (3 * (j + 1)), hvj, ← hm_eq (3 * (j + 1))]; exact hstop
    have hv_sink : ρ.vertex (3 * (j + 1) + 1) = .sink j 0 := by rw [Play.vertex_succ, hej]; rfl
    have htp_sink : tpPrefix ρ.col (3 * (j + 1) + 1) = tpPrefix ρ.col (3 * (j + 1)) := by
      rw [tpPrefix_succ_g4, Play.col_apply, hej]
      change tpPrefix ρ.col (3 * (j + 1)) + 0 = _; ring
    by_cases hne : n = 3 * (j + 1)
    · rw [hne]
    · have hn1 : 3 * (j + 1) + 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
      rw [(g4_sinkWalk ρ hv_sink m).2, htp_sink]
  · intro hgo
    dsimp only
    let k := nextTarget j
    have hjk : j < k := hnt j
    let d' := k - j - 1
    have he_go : ρ.edges (3 * (j + 1)) = .tGo j := by
      change edgeAt (3 * (j + 1)) = _; dsimp only [edgeAt, g4P2Edge]
      rw [← hv_eq (3 * (j + 1)), hvj, ← hm_eq (3 * (j + 1))]; exact hgo
    have hv_sp0 : ρ.vertex (3 * (j + 1) + 1) = .dSpine j 0 := by
      rw [Play.vertex_succ, he_go]; rfl
    have htp_sp0 : tpPrefix ρ.col (3 * (j + 1) + 1) = tpPrefix ρ.col (3 * (j + 1)) + 1 := by
      rw [tpPrefix_succ_g4, Play.col_apply, he_go]; rfl
    have hsp_walk : ∀ i ≤ d',
        ρ.vertex (3 * (j + 1) + 1 + i) = .dSpine j i ∧
        tpPrefix ρ.col (3 * (j + 1) + 1 + i) = tpPrefix ρ.col (3 * (j + 1)) + 1 + (i : ℚ) ∧
        (∀ r < i, ρ.edges (3 * (j + 1) + 1 + r) = .dNext j r) := by
      intro i hi
      induction i with
      | zero => exact ⟨by simpa using hv_sp0, by simpa using htp_sp0, fun r hr => by omega⟩
      | succ i ih =>
        rcases ih (by omega) with ⟨hvi, htpi, hri⟩
        have hei : ρ.edges (3 * (j + 1) + 1 + i) = .dNext j i := by
          change edgeAt (3 * (j + 1) + 1 + i) = _; dsimp only [edgeAt, g4P2Edge]
          rw [← hv_eq (3 * (j + 1) + 1 + i), hvi]
          have hlt : j + i + 1 < nextTarget j := by change j + i + 1 < k; omega
          simp [hlt]
        refine ⟨?_, ?_, ?_⟩
        · rw [← Nat.add_assoc, Play.vertex_succ, hei]; rfl
        · rw [← Nat.add_assoc, tpPrefix_succ_g4, Play.col_apply, hei, htpi]
          change tpPrefix ρ.col (3 * (j + 1)) + 1 + (i : ℚ) + 1 =
            tpPrefix ρ.col (3 * (j + 1)) + 1 + ((i + 1 : ℕ) : ℚ)
          push_cast; ring
        · intro r hr
          by_cases hr' : r = i
          · subst hr'; exact hei
          · exact hri r (by omega)
    rcases hsp_walk d' le_rfl with ⟨hv_d', htp_d', hsp_edges⟩
    have he_drop : ρ.edges (3 * (j + 1) + 1 + d') = .dDrop j d' := by
      change edgeAt (3 * (j + 1) + 1 + d') = _; dsimp only [edgeAt, g4P2Edge]
      rw [← hv_eq (3 * (j + 1) + 1 + d'), hv_d']
      have hnot : ¬ j + d' + 1 < nextTarget j := by change ¬ j + d' + 1 < k; omega
      simp [hnot]
    have hv_dv0 : ρ.vertex (3 * (j + 1) + 1 + d' + 1) = .dDropV j d' ⟨0, by omega⟩ := by
      rw [Play.vertex_succ, he_drop]; rfl
    have htp_dv0 : tpPrefix ρ.col (3 * (j + 1) + 1 + d' + 1) =
        tpPrefix ρ.col (3 * (j + 1)) + (d' : ℚ) := by
      rw [tpPrefix_succ_g4, Play.col_apply, he_drop, htp_d']
      change tpPrefix ρ.col (3 * (j + 1)) + 1 + (d' : ℚ) + (-1 : ℚ) = _; ring
    rcases g4_dDropWalk ρ hv_dv0 with ⟨hv_tk, htp_dip, htp_tk, hddrop_edges⟩
    have hjdk : j + d' + 1 = k := by omega
    have hidx_k : 3 * (j + 1) + 1 + d' + 1 + (2 * d' + 1) = 3 * (k + 1) := by omega
    rw [hjdk, hidx_k] at hv_tk
    rw [hidx_k] at htp_tk
    have hlen_hop : (g4HopList j d').length = 3 * (d' + 1) := by simp [g4HopList]; omega
    have hmem_k : τ.mem.eval (ρ.take (3 * (k + 1))) =
        τ.mem.updateList (τ.mem.eval (ρ.take (3 * (j + 1)))) (g4HopList j d') := by
      have hwin := memory_eval_append_window τ.mem ρ (3 * (j + 1)) (g4HopList j d')
        (fun i hi => by
          dsimp only [g4HopList] at hi ⊢
          have hi_lt : i < 3 * (d' + 1) := by simp at hi; omega
          by_cases h0 : i = 0
          · subst h0
            rw [Nat.add_zero, List.getElem_append_left (by simp),
              List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
            exact he_go
          · by_cases h1 : i < d' + 1
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_singleton, List.getElem_map, List.getElem_range]
              have hsp := hsp_edges (i - 1) (by omega)
              have hsum : 3 * (j + 1) + 1 + (i - 1) = 3 * (j + 1) + i := by omega
              rwa [hsum] at hsp
            · by_cases h2 : i = d' + 1
              · subst h2
                rw [List.getElem_append_left (by simp),
                  List.getElem_append_right (by simp)]
                have hsub : d' + 1 - ([G4E.tGo j] ++ (List.range d').map (G4E.dNext j)).length =
                    0 := by simp
                simp only [hsub, List.getElem_singleton]
                have hsum : 3 * (j + 1) + (d' + 1) = 3 * (j + 1) + 1 + d' := by omega
                rw [hsum]; exact he_drop
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
                have hdd := hddrop_edges (i - (d' + 2)) (by omega)
                have hsum : 3 * (j + 1) + 1 + d' + 1 + (i - (d' + 2)) = 3 * (j + 1) + i := by omega
                rw [hsum] at hdd
                rw [hdd]
                congr 1; apply Fin.ext; simp)
      have hsum_k : 3 * (j + 1) + (g4HopList j d').length = 3 * (k + 1) := by
        rw [hlen_hop]; omega
      rwa [hsum_k] at hwin
    have htp_k_le : tpPrefix ρ.col (3 * (k + 1)) ≤ tpPrefix ρ.col (3 * (j + 1)) + 2 := by
      rw [htp_tk, htp_dv0]
      have hdiv : d' ≤ 2 * (d' / 2) + 1 := by omega
      have hdivq : (d' : ℚ) ≤ 2 * ((d' / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast hdiv
      linarith
    have htp_dip' : tpPrefix ρ.col (3 * (j + 1) + 1 + d' + 1 + (d' + d' / 2)) =
        tpPrefix ρ.col (3 * (j + 1)) - ((d' / 2 : ℕ) : ℚ) := by
      rw [htp_dip, htp_dv0]; push_cast; ring
    exact ⟨hv_tk, hmem_k, htp_k_le, htp_dip'⟩

private noncomputable def g4SeqA {J : Set ℕ} (hJ : J.Infinite) (R₀ : ℕ) : ℕ → ℕ
  | 0 => Classical.choose (exists_gt_of_infinite_nat hJ (2 * R₀))
  | r + 1 => Classical.choose (exists_gt_of_infinite_nat hJ (g4SeqA hJ R₀ r))

private noncomputable def g4SeqB {J : Set ℕ} (hJ : J.Infinite) : ℕ → ℕ
  | 0 => Classical.choose hJ.nonempty
  | r + 1 => Classical.choose (exists_gt_of_infinite_nat hJ (g4SeqB hJ r + 4 * r + 10))

private theorem g4_no_finMem_wins_tpInfGe {M : Type*} [Finite M] (τ : MemoryStrategy g4Arena M) :
    ¬ (τ.toStrategy (.s 0)).IsWinning objTPinfGe := by
  intro hwin
  classical
  let transF (j k : ℕ) : M → M := fun m => τ.mem.updateList m (g4HopList j (k - j - 1))
  let color (e : Finset ℕ) : M → M :=
    if h : e.Nonempty then transF (e.min' h) (e.max' h) else id
  obtain ⟨f, I, hI_inf, hI_col⟩ := infinite_graph_ramsey color
  have hI_trans : ∀ j ∈ I, ∀ k ∈ I, j < k → transF j k = f := by
    intro j hj k hk hjk
    let e : Finset ℕ := {j, k}
    have hcard : e.card = 2 := Finset.card_pair (Nat.ne_of_lt hjk)
    have hsub : (e : Set ℕ) ⊆ I := by
      intro x hx
      simp only [e, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hj
      · exact hk
    have hne : e.Nonempty := ⟨j, Finset.mem_insert_self j {k}⟩
    have hmin : e.min' hne = j := by
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      apply Finset.le_min'
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hjk
    have hmax : e.max' hne = k := by
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact le_of_lt hjk
        · exact le_rfl
      · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
    have hce := hI_col e hcard hsub
    dsimp only [color] at hce
    rw [dite_eq_left hne, hmin, hmax] at hce
    exact hce
  let tag (k : ℕ) : M × (M → Bool) :=
    (τ.mem.updateList τ.mem.init (g4DirectList k),
      fun m => decide (τ.choose (.t k) rfl m = .tStop k))
  obtain ⟨⟨m₀, D⟩, J, hJ_inf, hJ_sub, hJ_tag⟩ := infinite_pigeonhole_principle tag hI_inf
  have hJ_dir : ∀ k ∈ J, τ.mem.updateList τ.mem.init (g4DirectList k) = m₀ := fun k hk =>
    congrArg Prod.fst (hJ_tag k hk)
  have hJ_dec : ∀ k ∈ J, ∀ m : M, decide (τ.choose (.t k) rfl m = .tStop k) = D m := fun k hk m =>
    congrFun (congrArg Prod.snd (hJ_tag k hk)) m
  have hJ_trans : ∀ j ∈ J, ∀ k ∈ J, j < k → transF j k = f := fun j hj k hk hjk =>
    hI_trans j (hJ_sub hj) k (hJ_sub hk) hjk
  by_cases hex : ∃ R : ℕ, D (f^[R] m₀) = true
  · let R₀ := Nat.find hex
    have hR₀_true : D (f^[R₀] m₀) = true := Nat.find_spec hex
    have hR₀_lt : ∀ r < R₀, D (f^[r] m₀) = false := fun r hr => by
      have hne : D (f^[r] m₀) ≠ true := Nat.find_min hex hr
      cases h : D (f^[r] m₀)
      · rfl
      · exact (hne h).elim
    let seq := g4SeqA hJ_inf R₀
    have hseq_mem : ∀ r, seq r ∈ J := by
      intro r
      cases r with
      | zero => exact (Classical.choose_spec (exists_gt_of_infinite_nat hJ_inf (2 * R₀))).1
      | succ r => exact (Classical.choose_spec (exists_gt_of_infinite_nat hJ_inf (seq r))).1
    have hseq0_gt : 2 * R₀ < seq 0 :=
      (Classical.choose_spec (exists_gt_of_infinite_nat hJ_inf (2 * R₀))).2
    have hseq_step : ∀ r, seq r < seq (r + 1) := fun r =>
      (Classical.choose_spec (exists_gt_of_infinite_nat hJ_inf (seq r))).2
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_step
    let nextTarget (j : ℕ) : ℕ :=
      if h : ∃ r, seq r = j then seq (Classical.choose h + 1) else j + 1
    have hnt_gt : ∀ j, j < nextTarget j := by
      intro j
      dsimp only [nextTarget]
      split_ifs with h
      · exact calc j = seq (Classical.choose h) := (Classical.choose_spec h).symm
          _ < seq (Classical.choose h + 1) := hseq_step _
      · omega
    have hnt_seq : ∀ r, nextTarget (seq r) = seq (r + 1) := by
      intro r
      have hexr : ∃ r', seq r' = seq r := ⟨r, rfl⟩
      dsimp only [nextTarget]
      rw [dite_eq_left hexr]
      have heq : Classical.choose hexr = r := hseq_mono.injective (Classical.choose_spec hexr)
      rw [heq]
    rcases g4_build_play (seq 0) nextTarget hnt_gt τ with
      ⟨ρ, hcons, hv0, htp0, hm0, hstep⟩
    have hrun : ∀ r ≤ R₀,
        ρ.vertex (3 * (seq r + 1)) = .t (seq r) ∧
        τ.mem.eval (ρ.take (3 * (seq r + 1))) = f^[r] m₀ ∧
        tpPrefix ρ.col (3 * (seq r + 1)) ≤ -((seq 0 + 3 : ℕ) : ℚ) + 2 * (r : ℚ) := by
      intro r hr
      induction r with
      | zero =>
        refine ⟨hv0, ?_, ?_⟩
        · rw [hm0, hJ_dir (seq 0) (hseq_mem 0)]; rfl
        · rw [htp0]; simp
      | succ r ih =>
        rcases ih (by omega) with ⟨hvr, hmr, htpr⟩
        have hfalse : D (f^[r] m₀) = false := hR₀_lt r (by omega)
        have hnot_stop : τ.choose (.t (seq r)) rfl (f^[r] m₀) ≠ .tStop (seq r) := by
          intro hst
          have hd := hJ_dec (seq r) (hseq_mem r) (f^[r] m₀)
          rw [hst, decide_eq_true rfl, hfalse] at hd; cases hd
        have hgo : τ.choose (.t (seq r)) rfl (τ.mem.eval (ρ.take (3 * (seq r + 1)))) =
            .tGo (seq r) := by
          rw [hmr]
          exact (g4_out_t (τ.choose_valid (.t (seq r)) rfl (f^[r] m₀))).resolve_left hnot_stop
        rcases (hstep (seq r) hvr).2 hgo with ⟨hv_next, hm_next, htp_next, _⟩
        rw [hnt_seq r] at hv_next hm_next htp_next
        refine ⟨hv_next, ?_, ?_⟩
        · rw [hm_next, hmr]
          have htf := congrFun (hJ_trans (seq r) (hseq_mem r) (seq (r + 1))
            (hseq_mem (r + 1)) (hseq_step r)) (f^[r] m₀)
          change transF (seq r) (seq (r + 1)) (f^[r] m₀) = f^[r + 1] m₀
          rw [htf, Function.iterate_succ_apply']
        · push_cast at htpr ⊢; linarith
    rcases hrun R₀ le_rfl with ⟨hvR, hmR, htpR⟩
    have hstopR : τ.choose (.t (seq R₀)) rfl (τ.mem.eval (ρ.take (3 * (seq R₀ + 1)))) =
        .tStop (seq R₀) := by
      rw [hmR]
      have hd := hJ_dec (seq R₀) (hseq_mem R₀) (f^[R₀] m₀)
      rw [hR₀_true] at hd
      exact of_decide_eq_true hd
    have hconst := (hstep (seq R₀) hvR).1 hstopR
    have htpR_neg : tpPrefix ρ.col (3 * (seq R₀ + 1)) ≤ -1 := by
      have hq : ((2 * R₀ : ℕ) : ℚ) ≤ (seq 0 : ℚ) := by exact_mod_cast (le_of_lt hseq0_gt)
      push_cast at hq htpR; linarith
    have hnot_in : ρ.col ∉ objTPinfGe :=
      not_mem_objTPinfGe_of_frequently_le_neg_one fun i =>
        ⟨max i (3 * (seq R₀ + 1)), le_max_left _ _, by
          rw [hconst _ (le_max_right _ _)]; exact htpR_neg⟩
    exact hnot_in ((Strategy.isWinning_iff _ _).1 hwin ρ hcons)
  · push Not at hex
    have hall_false : ∀ r : ℕ, D (f^[r] m₀) = false := fun r => by
      cases h : D (f^[r] m₀)
      · rfl
      · exact (hex r h).elim
    let seq := g4SeqB hJ_inf
    have hseq_mem : ∀ r, seq r ∈ J := by
      intro r
      cases r with
      | zero => exact Classical.choose_spec hJ_inf.nonempty
      | succ r =>
        exact (Classical.choose_spec (exists_gt_of_infinite_nat hJ_inf (seq r + 4 * r + 10))).1
    have hseq_gap : ∀ r, seq r + 4 * r + 10 < seq (r + 1) := fun r =>
      (Classical.choose_spec (exists_gt_of_infinite_nat hJ_inf (seq r + 4 * r + 10))).2
    have hseq_step : ∀ r, seq r < seq (r + 1) := fun r => by have := hseq_gap r; omega
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_step
    let nextTarget (j : ℕ) : ℕ :=
      if h : ∃ r, seq r = j then seq (Classical.choose h + 1) else j + 1
    have hnt_gt : ∀ j, j < nextTarget j := by
      intro j
      dsimp only [nextTarget]
      split_ifs with h
      · exact calc j = seq (Classical.choose h) := (Classical.choose_spec h).symm
          _ < seq (Classical.choose h + 1) := hseq_step _
      · omega
    have hnt_seq : ∀ r, nextTarget (seq r) = seq (r + 1) := by
      intro r
      have hexr : ∃ r', seq r' = seq r := ⟨r, rfl⟩
      dsimp only [nextTarget]
      rw [dite_eq_left hexr]
      have heq : Classical.choose hexr = r := hseq_mono.injective (Classical.choose_spec hexr)
      rw [heq]
    rcases g4_build_play (seq 0) nextTarget hnt_gt τ with
      ⟨ρ, hcons, hv0, htp0, hm0, hstep⟩
    have hrun : ∀ r : ℕ,
        ρ.vertex (3 * (seq r + 1)) = .t (seq r) ∧
        τ.mem.eval (ρ.take (3 * (seq r + 1))) = f^[r] m₀ ∧
        tpPrefix ρ.col (3 * (seq r + 1)) ≤ 2 * (r : ℚ) := by
      intro r
      induction r with
      | zero =>
        refine ⟨hv0, ?_, ?_⟩
        · rw [hm0, hJ_dir (seq 0) (hseq_mem 0)]; rfl
        · rw [htp0]; have : (0 : ℚ) ≤ (seq 0 : ℚ) := Nat.cast_nonneg _; push_cast; linarith
      | succ r ih =>
        rcases ih with ⟨hvr, hmr, htpr⟩
        have hnot_stop : τ.choose (.t (seq r)) rfl (f^[r] m₀) ≠ .tStop (seq r) := by
          intro hst
          have hd := hJ_dec (seq r) (hseq_mem r) (f^[r] m₀)
          rw [hst, decide_eq_true rfl, hall_false r] at hd; cases hd
        have hgo : τ.choose (.t (seq r)) rfl (τ.mem.eval (ρ.take (3 * (seq r + 1)))) =
            .tGo (seq r) := by
          rw [hmr]
          exact (g4_out_t (τ.choose_valid (.t (seq r)) rfl (f^[r] m₀))).resolve_left hnot_stop
        rcases (hstep (seq r) hvr).2 hgo with ⟨hv_next, hm_next, htp_next, _⟩
        rw [hnt_seq r] at hv_next hm_next htp_next
        refine ⟨hv_next, ?_, ?_⟩
        · rw [hm_next, hmr]
          have htf := congrFun (hJ_trans (seq r) (hseq_mem r) (seq (r + 1))
            (hseq_mem (r + 1)) (hseq_step r)) (f^[r] m₀)
          change transF (seq r) (seq (r + 1)) (f^[r] m₀) = f^[r + 1] m₀
          rw [htf, Function.iterate_succ_apply']
        · push_cast; linarith
    have hnot_in : ρ.col ∉ objTPinfGe :=
      not_mem_objTPinfGe_of_frequently_le_neg_one fun i => by
        rcases hrun i with ⟨hvi, hmi, htpi⟩
        have hnot_stop : τ.choose (.t (seq i)) rfl (f^[i] m₀) ≠ .tStop (seq i) := by
          intro hst
          have hd := hJ_dec (seq i) (hseq_mem i) (f^[i] m₀)
          rw [hst, decide_eq_true rfl, hall_false i] at hd; cases hd
        have hgo : τ.choose (.t (seq i)) rfl (τ.mem.eval (ρ.take (3 * (seq i + 1)))) =
            .tGo (seq i) := by
          rw [hmi]
          exact (g4_out_t (τ.choose_valid (.t (seq i)) rfl (f^[i] m₀))).resolve_left hnot_stop
        rcases (hstep (seq i) hvi).2 hgo with ⟨_, _, _, hdip⟩
        rw [hnt_seq i] at hdip
        let d' := seq (i + 1) - seq i - 1
        have hseq_ge : i ≤ seq i := hseq_mono.id_le i
        have hgap := hseq_gap i
        have hd'_div : 2 * i + 5 ≤ d' / 2 := by omega
        refine ⟨3 * (seq i + 1) + 1 + d' + 1 + (d' + d' / 2), by omega, ?_⟩
        rw [hdip]
        have hdivq : ((2 * i + 5 : ℕ) : ℚ) ≤ ((d' / 2 : ℕ) : ℚ) := by exact_mod_cast hd'_div
        push_cast at hdivq
        linarith
    exact hnot_in ((Strategy.isWinning_iff _ _).1 hwin ρ hcons)

/-- **Theorem `thm:insufficientTPinf`** (`main.tex:335-336, 368`): in the acyclic, finitely
branching arena `g4Arena` with weights in `{-1, 0, 1}`, Player 1 wins both `TPinfg` and `TPinfge`
from `s 0`, yet no strategy using a step counter and arbitrary finite memory wins `TPinfge`
(nor `TPinfg`). -/
theorem stepCounterFinMem_insufficient_tpInf :
    g4Arena.IsFinitelyBranching ∧
    g4Arena.IsAcyclic ∧
    (∀ e, g4Arena.col e = -1 ∨ g4Arena.col e = 0 ∨ g4Arena.col e = 1) ∧
    G4V.s 0 ∈ g4Arena.WinningRegion objTPinfGt ∧
    G4V.s 0 ∈ g4Arena.WinningRegion objTPinfGe ∧
    ∀ (M : Type*) [Finite M] (σ : StepCounterMemStrategy g4Arena M),
      ¬ (σ.toStrategy (.s 0)).IsWinning objTPinfGt ∧
      ¬ (σ.toStrategy (.s 0)).IsWinning objTPinfGe := by
  have hwin_gt := g4_p1_wins_tpInfGt
  have hwin_ge : G4V.s 0 ∈ g4Arena.WinningRegion objTPinfGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_gt ⊢
    rcases hwin_gt with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPinfGe_of_mem_objTPinfGt_g4 ((Strategy.isWinning_iff _ _).1 hσ ρ hρ)⟩
  refine ⟨g4Arena_isFinitelyBranching, g4Arena_isAcyclic, g4Arena_weights_small,
    hwin_gt, hwin_ge, fun M _ σ => ?_⟩
  have hno_ge : ¬ (σ.toStrategy (.s 0)).IsWinning objTPinfGe := fun hwin => by
    obtain ⟨τ, hτ⟩ := encoding_the_step_finMem g4Dist g4_sameLength hwin
    exact g4_no_finMem_wins_tpInfGe τ hτ
  have hno_gt : ¬ (σ.toStrategy (.s 0)).IsWinning objTPinfGt := fun hwin =>
    hno_ge ((Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPinfGe_of_mem_objTPinfGt_g4 ((Strategy.isWinning_iff _ _).1 hwin ρ hρ))
  exact ⟨hno_gt, hno_ge⟩

/-! ### Joint Non-Vacuity Witnesses for Upper-Bound Theorems -/

/-- Vertices of a concrete non-degenerate acyclic two-player finitely branching witness arena
where Player 1 and Player 2 alternate, each having genuine binary branching at every step. -/
inductive WitnessAcycV where
  | p1v (n : ℕ)
  | p2v (n : ℕ)
  deriving DecidableEq

/-- Edges of `witnessAcycArena`. -/
inductive WitnessAcycE where
  | p1Good (n : ℕ)
  | p1Bad (n : ℕ)
  | p2Left (n : ℕ)
  | p2Right (n : ℕ)
  deriving DecidableEq

/-- Concrete non-degenerate two-player acyclic finitely branching arena with genuine binary
branching for both players: at `p1v n`, Player 1 may play `p1Good n` (`+1`) or `p1Bad n` (`-1`),
and at `p2v n`, Player 2 may play `p2Left n` (`0`) or `p2Right n` (`+1`). -/
def witnessAcycArena : Arena WitnessAcycV WitnessAcycE ℚ where
  owner := fun
    | .p1v _ => .p1
    | .p2v _ => .p2
  fromVertex := fun
    | .p1Good n | .p1Bad n => .p1v n
    | .p2Left n | .p2Right n => .p2v n
  toVertex := fun
    | .p1Good n | .p1Bad n => .p2v n
    | .p2Left n | .p2Right n => .p1v (n + 1)
  col := fun
    | .p1Good _ => 1
    | .p1Bad _ => -1
    | .p2Left _ => 0
    | .p2Right _ => 1
  nonblocking := fun
    | .p1v n => ⟨.p1Good n, rfl⟩
    | .p2v n => ⟨.p2Left n, rfl⟩

/-- Joint non-vacuity witness showing that `witnessAcycArena` is a non-degenerate two-player
acyclic finitely branching arena in which `p1v 0` lies in the winning regions of `MPsupge`,
`TPsupinf`, and `TPsupge`, jointly inhabiting `stepCounter_suffices_uniformly_mpSupGe`,
`stepCounter_suffices_uniformly_tpSupInf`, `memoryless_suffices_uniformly_mpSupGe_of_acyclic`,
`memoryless_suffices_uniformly_tpSupInf_of_acyclic`, `stepCounterBit_suffices_tpSupGe`,
`tpSupGe_safe_memoryless`, and `tpSupGe_open_stepCounterBit`. -/
theorem witness_upperBounds_acyclic_twoPlayer :
    witnessAcycArena.IsFinitelyBranching ∧
    witnessAcycArena.IsAcyclic ∧
    (∃ v₁, witnessAcycArena.owner v₁ = .p1) ∧
    (∃ v₂, witnessAcycArena.owner v₂ = .p2) ∧
    WitnessAcycV.p1v 0 ∈ witnessAcycArena.WinningRegion objMPsupGe ∧
    WitnessAcycV.p1v 0 ∈ witnessAcycArena.WinningRegion objTPsupInf ∧
    WitnessAcycV.p1v 0 ∈ witnessAcycArena.WinningRegion objTPsupGe ∧
    (∃ σ : StepCounterStrategy witnessAcycArena, σ.IsUniformlyWinning objMPsupGe) ∧
    (∃ σ : StepCounterStrategy witnessAcycArena, σ.IsUniformlyWinning objTPsupInf) ∧
    (∃ σ : MemorylessStrategy witnessAcycArena, σ.IsUniformlyWinning objMPsupGe) ∧
    (∃ σ : MemorylessStrategy witnessAcycArena, σ.IsUniformlyWinning objTPsupInf) ∧
    (∃ σ : StepCounterBitStrategy witnessAcycArena,
      (σ.toStrategy (.p1v 0)).IsWinning objTPsupGe) := by
  have hfb : witnessAcycArena.IsFinitelyBranching := by
    rw [Arena.isFinitelyBranching_iff]
    intro v
    cases v with
    | p1v n =>
      refine Set.Finite.subset
        (Set.Finite.insert (.p1Good n) (Set.finite_singleton (.p1Bad n))) ?_
      intro e he
      rw [Arena.mem_outEdges] at he
      cases e with
      | p1Good k => have h : WitnessAcycV.p1v k = .p1v n := he; cases h; exact Set.mem_insert _ _
      | p1Bad k =>
        have h : WitnessAcycV.p1v k = .p1v n := he; cases h; exact Set.mem_insert_of_mem _ rfl
      | p2Left _ | p2Right _ => cases he
    | p2v n =>
      refine Set.Finite.subset
        (Set.Finite.insert (.p2Left n) (Set.finite_singleton (.p2Right n))) ?_
      intro e he
      rw [Arena.mem_outEdges] at he
      cases e with
      | p2Left k => have h : WitnessAcycV.p2v k = .p2v n := he; cases h; exact Set.mem_insert _ _
      | p2Right k =>
        have h : WitnessAcycV.p2v k = .p2v n := he; cases h; exact Set.mem_insert_of_mem _ rfl
      | p1Good _ | p1Bad _ => cases he
  have hacyc : witnessAcycArena.IsAcyclic := by
    let dist : WitnessAcycV → ℕ
      | .p1v n => 2 * n
      | .p2v n => 2 * n + 1
    have hstep : ∀ e : WitnessAcycE,
        dist (witnessAcycArena.toVertex e) = dist (witnessAcycArena.fromVertex e) + 1 := by
      intro e; cases e <;> simp [witnessAcycArena, dist] <;> omega
    have haux : ∀ (v : WitnessAcycV) (es : List WitnessAcycE),
        witnessAcycArena.IsValidHistory v es →
        dist (witnessAcycArena.lastVertex v es) = dist v + es.length := by
      intro v es hval
      induction es generalizing v with
      | nil => simp [Arena.lastVertex_nil]
      | cons e rest ih =>
        rw [Arena.isValidHistory_cons_iff] at hval
        rw [Arena.lastVertex_cons, ih _ hval.2, hstep e, hval.1]; simp; omega
    rw [Arena.isAcyclic_iff]
    intro v es hval hne heq
    have h1 := haux v es hval
    rw [heq] at h1
    have hpos : 0 < es.length := List.length_pos_iff.2 hne
    omega
  let σGood : Strategy witnessAcycArena (.p1v 0) :=
    { choose := fun h _ =>
        match h.target with
        | .p1v n => .p1Good n
        | .p2v n => .p2Left n
      choose_valid := fun h _ => by cases h.target <;> rfl }
  have hgood_tp : ∀ ρ : Play witnessAcycArena (.p1v 0), σGood.PlayConsistent ρ →
      ∀ r : ℕ, ρ.vertex (2 * r) = .p1v r ∧ (r : ℚ) ≤ tpPrefix ρ.col (2 * r) := by
    intro ρ hρ r
    have hρ' := (Strategy.playConsistent_iff σGood ρ).1 hρ
    induction r with
    | zero => exact ⟨Play.vertex_zero ρ, by simp [tpPrefix_zero]⟩
    | succ r ih =>
      rcases ih with ⟨hvr, htpr⟩
      have htgt : (ρ.take (2 * r)).target = .p1v r := by rw [Play.target_take, hvr]
      have he0 : ρ.edges (2 * r) = .p1Good r := by
        have hc := hρ' (2 * r) (by rw [hvr]; rfl)
        rw [hc]; dsimp only [σGood]; rw [htgt]
      have hv1 : ρ.vertex (2 * r + 1) = .p2v r := by rw [Play.vertex_succ, he0]; rfl
      have hfv1 : witnessAcycArena.fromVertex (ρ.edges (2 * r + 1)) = .p2v r := by
        rw [ρ.fromVertex_edges, hv1]
      have he1 : ρ.edges (2 * r + 1) = .p2Left r ∨ ρ.edges (2 * r + 1) = .p2Right r := by
        cases he : ρ.edges (2 * r + 1) with
        | p2Left k =>
          rw [he] at hfv1; have h : WitnessAcycV.p2v k = .p2v r := hfv1
          cases h; exact Or.inl rfl
        | p2Right k =>
          rw [he] at hfv1; have h : WitnessAcycV.p2v k = .p2v r := hfv1
          cases h; exact Or.inr rfl
        | p1Good _ | p1Bad _ => rw [he] at hfv1; cases hfv1
      have hidx : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      rcases he1 with he1 | he1
      · refine ⟨by rw [hidx, Play.vertex_succ, he1]; rfl, ?_⟩
        rw [hidx, tpPrefix_succ_g4, tpPrefix_succ_g4, Play.col_apply, Play.col_apply, he0, he1]
        change ((r + 1 : ℕ) : ℚ) ≤ tpPrefix ρ.col (2 * r) + 1 + 0
        push_cast; linarith
      · refine ⟨by rw [hidx, Play.vertex_succ, he1]; rfl, ?_⟩
        rw [hidx, tpPrefix_succ_g4, tpPrefix_succ_g4, Play.col_apply, Play.col_apply, he0, he1]
        change ((r + 1 : ℕ) : ℚ) ≤ tpPrefix ρ.col (2 * r) + 1 + 1
        push_cast; linarith
  have hwin_inf : WitnessAcycV.p1v 0 ∈ witnessAcycArena.WinningRegion objTPsupInf := by
    rw [Arena.mem_winningRegion_iff]
    refine ⟨σGood, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
    rw [mem_objTPsupInf_iff]
    intro m hm i hi
    rw [mem_objTPsupInfOpen_iff]
    let r := max m i
    refine ⟨2 * r, by omega, ?_⟩
    have hr := (hgood_tp ρ hρ r).2
    have hmr : (m : ℚ) ≤ (r : ℚ) := by exact_mod_cast (le_max_left m i)
    linarith
  have hwin_mp : WitnessAcycV.p1v 0 ∈ witnessAcycArena.WinningRegion objMPsupGe := by
    rw [Arena.mem_winningRegion_iff]
    refine ⟨σGood, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
    rw [mem_objMPsupGe_iff]
    intro m hm i hi
    rw [mem_objMPsupGeOpen_iff]
    refine ⟨2 * i, by omega, ?_⟩
    rw [mpPrefix_eq]
    have hpos : (0 : ℚ) < ((2 * i : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * i by omega)
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    rw [le_div_iff₀ hpos]
    have hneg : -(1 : ℚ) / (m : ℚ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hm_pos)
    have hprod : -(1 : ℚ) / (m : ℚ) * ((2 * i : ℕ) : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hpos)
    have hr := (hgood_tp ρ hρ i).2
    have hi0 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
    linarith
  have hwin_tp : WitnessAcycV.p1v 0 ∈ witnessAcycArena.WinningRegion objTPsupGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_inf ⊢
    rcases hwin_inf with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => by
      have h := (Strategy.isWinning_iff _ _).1 hσ ρ hρ
      rw [mem_objTPsupInf] at h; rw [mem_objTPsupGe, h]; exact le_top⟩
  exact ⟨hfb, hacyc, ⟨.p1v 0, rfl⟩, ⟨.p2v 0, rfl⟩, hwin_mp, hwin_inf, hwin_tp,
    stepCounter_suffices_uniformly_mpSupGe hfb,
    stepCounter_suffices_uniformly_tpSupInf hfb,
    memoryless_suffices_uniformly_mpSupGe_of_acyclic hfb hacyc,
    memoryless_suffices_uniformly_tpSupInf_of_acyclic hfb hacyc,
    stepCounterBit_suffices_tpSupGe hfb hwin_tp⟩

end Papers.arxiv_2406_17482
