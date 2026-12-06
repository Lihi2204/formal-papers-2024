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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic Finite-Memory and Infinitely Branching Lower Bounds

This module formalizes:
- **Acyclic finite-memory lower bound for total payoff** (`lem:FMnotSufficient` for `TPsupg` and
  `TPsupge` over acyclic finitely branching arenas with weights in `{-1, 0, 1}`):
  `finMem_insufficient_tpSupGe_acyclic`.
- **Lemma `lem:infBranchingLB`** (`main.tex:250-288, 632-643`, `fig:LB-0a` and `fig:LB-0b`):
  - `infBranching_lowerBound_tp` on `infBranchingArena1` ($\mathcal{A}_1$), showing Player 1 wins
    `TPinfg`, `TPinfge`, `TPsupg`, and `TPsupge` while no step-counter plus finite-memory strategy
    wins any of them.
  - `tpSupgeHard_counterexample_infBranching` on `infBranchingArena1`, demonstrating that omitting
    the finite-branching hypothesis from `lem:TPsupgeHard` (`main.tex:584`) makes the lemma false:
    Player 1 wins `TPsupge` from `s`, yet no step-counter plus finite-memory (in particular 1-bit)
    strategy wins the open sub-objective `objTPsupGeOpen m` for any `m ≥ 1`.
  - `infBranching_lowerBound_mp_tpSupInf` on `infBranchingArena1Prime` ($\mathcal{A}'_1$), showing
    Player 1 wins `MPsupg`, `MPsupge`, and `TPsupinf` while no step-counter plus finite-memory
    strategy wins any of them.

## Main definitions

- `Papers.arxiv_2406_17482.fmAcyclicTPArena`: acyclic finitely branching arena with weights in
  `{-1, 0, 1}` defeating all finite-memory strategies for `objTPsupGe`.
- `Papers.arxiv_2406_17482.infBranchingArena1`: the infinitely branching arena $\mathcal{A}_1$
  of `fig:LB-0a`.
- `Papers.arxiv_2406_17482.infBranchingArena1Prime`: the infinitely branching arena
  $\mathcal{A}'_1$ of `fig:LB-0b`.

## Main results

- `Papers.arxiv_2406_17482.finMem_insufficient_tpSupGe_acyclic`
- `Papers.arxiv_2406_17482.infBranching_lowerBound_tp`
- `Papers.arxiv_2406_17482.tpSupgeHard_counterexample_infBranching`
- `Papers.arxiv_2406_17482.infBranching_lowerBound_mp_tpSupInf`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib

/-! ### Private Objective and Strategy Helpers -/

private theorem tpWord_singleton'' (q : ℚ) : tpWord [q] = q := by
  simp [tpWord_eq_sum]

private theorem tpPrefix_succ' (w : ωSequence ℚ) (n : ℕ) :
    tpPrefix w (n + 1) = tpPrefix w n + w n := by
  rw [tpPrefix_eq_tpWord_take, tpPrefix_eq_tpWord_take, ωSequence.take_succ', tpWord_append,
    tpWord_singleton'']

private theorem liminfTP_le_limsupTP (w : ωSequence ℚ) : liminfTP w ≤ limsupTP w := by
  rw [liminfTP_eq, limsupTP_eq]
  exact Filter.liminf_le_limsup (f := Filter.atTop)
    (h := ⟨⊤, Filter.eventually_map.2 (Filter.Eventually.of_forall fun _ => le_top)⟩)
    (h' := ⟨⊥, Filter.eventually_map.2 (Filter.Eventually.of_forall fun _ => bot_le)⟩)

private theorem not_mem_objTPsupGe_of_eventually_le' {w : ωSequence ℚ} {N : ℕ} {c : ℚ}
    (hc : c < 0) (hbdd : ∀ j ≥ N, tpPrefix w j ≤ c) : w ∉ objTPsupGe := by
  intro hw
  rw [mem_objTPsupGe_iff_open] at hw
  obtain ⟨m, hm⟩ := exists_nat_gt (-(1 : ℚ) / c)
  let M : ℕ := max (max N m) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hmem := hw M hM1
  rw [mem_objTPsupGeOpen_iff] at hmem
  rcases hmem with ⟨j, hjM, htp⟩
  have hjN : N ≤ j := le_trans (le_trans (le_max_left N m) (le_max_left _ 1)) hjM
  have hjle : tpPrefix w j ≤ c := hbdd j hjN
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmc : -(1 : ℚ) / c < (M : ℚ) := by
    have : (m : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast (le_trans (le_max_right N m) (le_max_left _ 1))
    linarith
  have hneg_c : 0 < -c := by linarith
  have h1 : 1 < (M : ℚ) * (-c) := by
    have hdiv : 1 / (-c) < (M : ℚ) := by
      have : -(1 : ℚ) / c = 1 / (-c) := by ring
      rwa [← this]
    rwa [div_lt_iff₀ hneg_c] at hdiv
  have h2 : (-(1 : ℚ) / (M : ℚ)) * (M : ℚ) = -1 := by field_simp
  have h3 : (-(1 : ℚ) / (M : ℚ)) * (M : ℚ) ≤ c * (M : ℚ) :=
    mul_le_mul_of_nonneg_right (le_trans htp hjle) (le_of_lt hM_pos)
  nlinarith

private theorem mem_objTPinfGt_of_eventually_ge {w : ωSequence ℚ} {N : ℕ} {c : ℚ}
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

private theorem mem_objTPinfGe_of_mem_objTPinfGt {w : ωSequence ℚ} (h : w ∈ objTPinfGt) :
    w ∈ objTPinfGe := by
  rw [mem_objTPinfGt] at h
  rw [mem_objTPinfGe]
  exact le_of_lt h

private theorem mem_objTPsupGt_of_mem_objTPinfGt {w : ωSequence ℚ} (h : w ∈ objTPinfGt) :
    w ∈ objTPsupGt := by
  rw [mem_objTPinfGt] at h
  rw [mem_objTPsupGt]
  exact lt_of_lt_of_le h (liminfTP_le_limsupTP w)

private theorem mem_objTPsupGe_of_mem_objTPsupGt {w : ωSequence ℚ} (h : w ∈ objTPsupGt) :
    w ∈ objTPsupGe := by
  rw [mem_objTPsupGt] at h
  rw [mem_objTPsupGe]
  exact le_of_lt h

private theorem not_mem_of_not_objTPsupGe {w : ωSequence ℚ} (h : w ∉ objTPsupGe) :
    w ∉ objTPsupGt ∧ w ∉ objTPinfGe ∧ w ∉ objTPinfGt :=
  ⟨fun h1 => h (mem_objTPsupGe_of_mem_objTPsupGt h1),
   fun h1 => h (by
     rw [mem_objTPinfGe] at h1
     rw [mem_objTPsupGe]
     exact le_trans h1 (liminfTP_le_limsupTP w)),
   fun h1 => h (mem_objTPsupGe_of_mem_objTPsupGt (mem_objTPsupGt_of_mem_objTPinfGt h1))⟩

private theorem exists_nat_bound_of_finite {M : Type*} [Finite M] (f : M → ℕ) :
    ∃ K : ℕ, ∀ m : M, f m ≤ K := by
  have : Fintype M := Fintype.ofFinite M
  exact ⟨Finset.univ.sup f, fun m => Finset.le_sup (f := f) (Finset.mem_univ m)⟩

private theorem play_take_zero_eq_nil {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (ρ : Play A v₀) : ρ.take 0 = History.nil A v₀ :=
  History.ext (by rw [Play.edges_take, History.edges_nil, ωSequence.take_zero])

private theorem memStrategy_choose_congr {V E C M : Type*} {A : Arena V E C}
    (σ : MemoryStrategy A M) {v₁ v₂ : V} (hv : v₁ = v₂)
    (h₁ : A.owner v₁ = .p1) (h₂ : A.owner v₂ = .p1) (m : M) :
    σ.choose v₁ h₁ m = σ.choose v₂ h₂ m := by
  subst hv; rfl

private theorem scMemStrategy_choose_congr {V E C M : Type*} {A : Arena V E C}
    (σ : StepCounterMemStrategy A M) {v₁ v₂ : V} (hv : v₁ = v₂)
    (h₁ : A.owner v₁ = .p1) (h₂ : A.owner v₂ = .p1) (s : ℕ) (m : M) :
    σ.choose v₁ h₁ s m = σ.choose v₂ h₂ s m := by
  subst hv; rfl

/-! ### Part 1: Acyclic Finitely Branching Finite-Memory Lower Bound for `TPsupge` -/

/-- Vertices of the acyclic finitely branching arena `fmAcyclicTPArena`. -/
inductive FMAcycV where
  | s (k : ℕ)
  | dropV (k step : ℕ)
  | u (m : ℕ)
  | upV (m step : ℕ)
  | q (n : ℕ)
  deriving DecidableEq

/-- Edges of the acyclic finitely branching arena `fmAcyclicTPArena`. -/
inductive FMAcycE where
  | sNext (k : ℕ)
  | sDrop (k : ℕ)
  | dropStep (k step : ℕ)
  | uNext (m : ℕ)
  | uExit (m : ℕ)
  | upStep (m step : ℕ)
  | qStep (n : ℕ)
  deriving DecidableEq

/-- Acyclic finitely branching arena with weights in `{-1, 0, 1}` in which Player 2 chooses a
challenge `k` (yielding total payoff `-(k + 2)` upon entering `u 0`), after which Player 1 must
descend to `u m` (`-m`) and exit via `+(2m + 2)` to reach `q 0` with final payoff `m - k`. -/
def fmAcyclicTPArena : Arena FMAcycV FMAcycE ℚ where
  owner := fun
    | .s _ => .p2
    | .dropV _ _ | .u _ | .upV _ _ | .q _ => .p1
  fromVertex := fun
    | .sNext k => .s k
    | .sDrop k => .s k
    | .dropStep k step => .dropV k step
    | .uNext m => .u m
    | .uExit m => .u m
    | .upStep m step => .upV m step
    | .qStep n => .q n
  toVertex := fun
    | .sNext k => .s (k + 1)
    | .sDrop k => .dropV k 0
    | .dropStep k step => if step < 2 * k then .dropV k (step + 1) else .u 0
    | .uNext m => .u (m + 1)
    | .uExit m => .upV m 0
    | .upStep m step => if step < 2 * m then .upV m (step + 1) else .q 0
    | .qStep n => .q (n + 1)
  col := fun
    | .sNext _ => 1
    | .sDrop _ => -1
    | .dropStep _ _ => -1
    | .uNext _ => -1
    | .uExit _ => 1
    | .upStep _ _ => 1
    | .qStep _ => 0
  nonblocking := fun
    | .s k => ⟨.sNext k, rfl⟩
    | .dropV k step => ⟨.dropStep k step, rfl⟩
    | .u m => ⟨.uNext m, rfl⟩
    | .upV m step => ⟨.upStep m step, rfl⟩
    | .q n => ⟨.qStep n, rfl⟩

theorem fmAcyclicTPArena_isFinitelyBranching : fmAcyclicTPArena.IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  intro v
  cases v with
  | s k =>
    refine Set.Finite.subset (Set.Finite.insert (.sNext k) (Set.finite_singleton (.sDrop k))) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | sNext j =>
      have h : FMAcycV.s j = .s k := he
      cases h; exact Set.mem_insert _ _
    | sDrop j =>
      have h : FMAcycV.s j = .s k := he
      cases h; exact Set.mem_insert_of_mem _ rfl
    | dropStep _ _ | uNext _ | uExit _ | upStep _ _ | qStep _ => cases he
  | dropV k step =>
    refine Set.Finite.subset (Set.finite_singleton (.dropStep k step)) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | dropStep j s =>
      have h : FMAcycV.dropV j s = .dropV k step := he
      cases h; rfl
    | sNext _ | sDrop _ | uNext _ | uExit _ | upStep _ _ | qStep _ => cases he
  | u m =>
    refine Set.Finite.subset (Set.Finite.insert (.uNext m) (Set.finite_singleton (.uExit m))) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | uNext j =>
      have h : FMAcycV.u j = .u m := he
      cases h; exact Set.mem_insert _ _
    | uExit j =>
      have h : FMAcycV.u j = .u m := he
      cases h; exact Set.mem_insert_of_mem _ rfl
    | sNext _ | sDrop _ | dropStep _ _ | upStep _ _ | qStep _ => cases he
  | upV m step =>
    refine Set.Finite.subset (Set.finite_singleton (.upStep m step)) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | upStep j s =>
      have h : FMAcycV.upV j s = .upV m step := he
      cases h; rfl
    | sNext _ | sDrop _ | dropStep _ _ | uNext _ | uExit _ | qStep _ => cases he
  | q n =>
    refine Set.Finite.subset (Set.finite_singleton (.qStep n)) ?_
    intro e he
    rw [Arena.mem_outEdges] at he
    cases e with
    | qStep j =>
      have h : FMAcycV.q j = .q n := he
      cases h; rfl
    | sNext _ | sDrop _ | dropStep _ _ | uNext _ | uExit _ | upStep _ _ => cases he

private def fmAcycRank : FMAcycV → ℕ × ℕ
  | .s k => (0, k)
  | .dropV _ step => (1, step)
  | .u m => (2, m)
  | .upV _ step => (3, step)
  | .q n => (4, n)

private theorem fmAcycRank_step (e : FMAcycE) :
    Prod.Lex (· < ·) (· < ·) (fmAcycRank (fmAcyclicTPArena.fromVertex e))
      (fmAcycRank (fmAcyclicTPArena.toVertex e)) := by
  cases e with
  | sNext k => exact Prod.Lex.right _ (Nat.lt_succ_self k)
  | sDrop k => exact Prod.Lex.left _ _ (by decide)
  | dropStep k step =>
    dsimp only [fmAcyclicTPArena]
    split_ifs
    · exact Prod.Lex.right _ (Nat.lt_succ_self step)
    · exact Prod.Lex.left _ _ (by decide)
  | uNext m => exact Prod.Lex.right _ (Nat.lt_succ_self m)
  | uExit m => exact Prod.Lex.left _ _ (by decide)
  | upStep m step =>
    dsimp only [fmAcyclicTPArena]
    split_ifs
    · exact Prod.Lex.right _ (Nat.lt_succ_self step)
    · exact Prod.Lex.left _ _ (by decide)
  | qStep n => exact Prod.Lex.right _ (Nat.lt_succ_self n)

private theorem prodLex_lt_trans {a b c : ℕ × ℕ}
    (h1 : Prod.Lex (· < ·) (· < ·) a b) (h2 : Prod.Lex (· < ·) (· < ·) b c) :
    Prod.Lex (· < ·) (· < ·) a c := by
  cases h1 with
  | left _ _ h1 =>
    cases h2 with
    | left _ _ h2 => exact Prod.Lex.left _ _ (lt_trans h1 h2)
    | right _ _ => exact Prod.Lex.left _ _ h1
  | right _ h1 =>
    cases h2 with
    | left _ _ h2 => exact Prod.Lex.left _ _ h2
    | right _ h2 => exact Prod.Lex.right _ (lt_trans h1 h2)

private theorem prodLex_lt_irrefl (a : ℕ × ℕ) : ¬ Prod.Lex (· < ·) (· < ·) a a := by
  intro h
  cases h with
  | left _ _ h => exact lt_irrefl _ h
  | right _ h => exact lt_irrefl _ h

theorem fmAcyclicTPArena_isAcyclic : fmAcyclicTPArena.IsAcyclic := by
  have haux : ∀ (v : FMAcycV) (es : List FMAcycE),
      es ≠ [] → fmAcyclicTPArena.IsValidHistory v es →
      Prod.Lex (· < ·) (· < ·) (fmAcycRank v)
        (fmAcycRank (fmAcyclicTPArena.lastVertex v es)) := by
    intro v es hne hval
    induction es generalizing v with
    | nil => exact (hne rfl).elim
    | cons e rest ih =>
      rw [Arena.isValidHistory_cons_iff] at hval
      rcases hval with ⟨hfv, hrest⟩
      rw [Arena.lastVertex_cons]
      have h1 : Prod.Lex (· < ·) (· < ·) (fmAcycRank v)
          (fmAcycRank (fmAcyclicTPArena.toVertex e)) := by
        rw [← hfv]; exact fmAcycRank_step e
      cases rest with
      | nil => simpa [Arena.lastVertex_nil] using h1
      | cons e' rest' =>
        exact prodLex_lt_trans h1 (ih (fmAcyclicTPArena.toVertex e) (List.cons_ne_nil _ _) hrest)
  rw [Arena.isAcyclic_iff]
  intro v es hval hne heq
  have hlt := haux v es hne hval
  rw [heq] at hlt
  exact prodLex_lt_irrefl _ hlt

private theorem fmAcyc_out_dropV {e : FMAcycE} {k step : ℕ}
    (h : fmAcyclicTPArena.fromVertex e = .dropV k step) : e = .dropStep k step := by
  cases e with
  | dropStep k' step' =>
    have h' : FMAcycV.dropV k' step' = .dropV k step := h
    cases h'; rfl
  | sNext _ | sDrop _ | uNext _ | uExit _ | upStep _ _ | qStep _ => cases h

private theorem fmAcyc_out_upV {e : FMAcycE} {m step : ℕ}
    (h : fmAcyclicTPArena.fromVertex e = .upV m step) : e = .upStep m step := by
  cases e with
  | upStep m' step' =>
    have h' : FMAcycV.upV m' step' = .upV m step := h
    cases h'; rfl
  | sNext _ | sDrop _ | dropStep _ _ | uNext _ | uExit _ | qStep _ => cases h

private theorem fmAcyc_out_q {e : FMAcycE} {n : ℕ}
    (h : fmAcyclicTPArena.fromVertex e = .q n) : e = .qStep n := by
  cases e with
  | qStep n' =>
    have h' : FMAcycV.q n' = .q n := h
    cases h'; rfl
  | sNext _ | sDrop _ | dropStep _ _ | uNext _ | uExit _ | upStep _ _ => cases h

private theorem fmAcyc_out_u {e : FMAcycE} {m : ℕ}
    (h : fmAcyclicTPArena.fromVertex e = .u m) : e = .uNext m ∨ e = .uExit m := by
  cases e with
  | uNext m' =>
    have h' : FMAcycV.u m' = .u m := h
    cases h'; exact Or.inl rfl
  | uExit m' =>
    have h' : FMAcycV.u m' = .u m := h
    cases h'; exact Or.inr rfl
  | sNext _ | sDrop _ | dropStep _ _ | upStep _ _ | qStep _ => cases h

private theorem fmAcyc_dropWalk (ρ : Play fmAcyclicTPArena (.s 0)) {n k : ℕ}
    (hv : ρ.vertex n = .dropV k 0) :
    ρ.vertex (n + 2 * k + 1) = .u 0 ∧
    tpPrefix ρ.col (n + 2 * k + 1) = tpPrefix ρ.col n - ((2 * k + 1 : ℕ) : ℚ) ∧
    (∀ j < 2 * k + 1, ρ.edges (n + j) = .dropStep k j) := by
  have hstep : ∀ d ≤ 2 * k,
      ρ.vertex (n + d) = .dropV k d ∧
      tpPrefix ρ.col (n + d) = tpPrefix ρ.col n - (d : ℚ) ∧
      (∀ j < d, ρ.edges (n + j) = .dropStep k j) := by
    intro d hd
    induction d with
    | zero => exact ⟨by simpa using hv, by simp, fun j hj => by omega⟩
    | succ d ih =>
      rcases ih (by omega) with ⟨hvd, htpd, hjed⟩
      have hed : ρ.edges (n + d) = .dropStep k d :=
        fmAcyc_out_dropV (by rw [ρ.fromVertex_edges, hvd])
      refine ⟨?_, ?_, ?_⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        dsimp only [fmAcyclicTPArena]
        have hlt : d < 2 * k := by omega
        simp [hlt]
      · rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hed, htpd]
        change tpPrefix ρ.col n - (d : ℚ) + (-1 : ℚ) = tpPrefix ρ.col n - ((d + 1 : ℕ) : ℚ)
        push_cast; ring
      · intro j hj
        by_cases hj' : j = d
        · subst hj'; exact hed
        · exact hjed j (by omega)
  rcases hstep (2 * k) le_rfl with ⟨hv2k, htp2k, hj2k⟩
  have he2k : ρ.edges (n + 2 * k) = .dropStep k (2 * k) :=
    fmAcyc_out_dropV (by rw [ρ.fromVertex_edges, hv2k])
  refine ⟨?_, ?_, ?_⟩
  · rw [Play.vertex_succ, he2k]
    simp [fmAcyclicTPArena]
  · rw [tpPrefix_succ', Play.col_apply, he2k, htp2k]
    change tpPrefix ρ.col n - ((2 * k : ℕ) : ℚ) + (-1 : ℚ) =
      tpPrefix ρ.col n - ((2 * k + 1 : ℕ) : ℚ)
    push_cast; ring
  · intro j hj
    by_cases hj' : j = 2 * k
    · subst hj'; exact he2k
    · exact hj2k j (by omega)

private theorem fmAcyc_upWalk (ρ : Play fmAcyclicTPArena (.s 0)) {n m : ℕ}
    (hv : ρ.vertex n = .upV m 0) :
    ρ.vertex (n + 2 * m + 1) = .q 0 ∧
    tpPrefix ρ.col (n + 2 * m + 1) = tpPrefix ρ.col n + ((2 * m + 1 : ℕ) : ℚ) := by
  have hstep : ∀ d ≤ 2 * m,
      ρ.vertex (n + d) = .upV m d ∧
      tpPrefix ρ.col (n + d) = tpPrefix ρ.col n + (d : ℚ) := by
    intro d hd
    induction d with
    | zero => exact ⟨by simpa using hv, by simp⟩
    | succ d ih =>
      rcases ih (by omega) with ⟨hvd, htpd⟩
      have hed : ρ.edges (n + d) = .upStep m d :=
        fmAcyc_out_upV (by rw [ρ.fromVertex_edges, hvd])
      refine ⟨?_, ?_⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        dsimp only [fmAcyclicTPArena]
        have hlt : d < 2 * m := by omega
        simp [hlt]
      · rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hed, htpd]
        change tpPrefix ρ.col n + (d : ℚ) + 1 = tpPrefix ρ.col n + ((d + 1 : ℕ) : ℚ)
        push_cast; ring
  rcases hstep (2 * m) le_rfl with ⟨hv2m, htp2m⟩
  have he2m : ρ.edges (n + 2 * m) = .upStep m (2 * m) :=
    fmAcyc_out_upV (by rw [ρ.fromVertex_edges, hv2m])
  refine ⟨?_, ?_⟩
  · rw [Play.vertex_succ, he2m]
    simp [fmAcyclicTPArena]
  · rw [tpPrefix_succ', Play.col_apply, he2m, htp2m]
    change tpPrefix ρ.col n + ((2 * m : ℕ) : ℚ) + 1 =
      tpPrefix ρ.col n + ((2 * m + 1 : ℕ) : ℚ)
    push_cast; ring

private theorem fmAcyc_qWalk (ρ : Play fmAcyclicTPArena (.s 0)) {n : ℕ}
    (hv : ρ.vertex n = .q 0) :
    ∀ d : ℕ, ρ.vertex (n + d) = .q d ∧ tpPrefix ρ.col (n + d) = tpPrefix ρ.col n := by
  intro d
  induction d with
  | zero => exact ⟨by simpa using hv, by simp⟩
  | succ d ih =>
    rcases ih with ⟨hvd, htpd⟩
    have hed : ρ.edges (n + d) = .qStep d := fmAcyc_out_q (by rw [ρ.fromVertex_edges, hvd])
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, Play.vertex_succ, hed]; rfl
    · rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hed, htpd]
      change tpPrefix ρ.col n + 0 = tpPrefix ρ.col n; ring

private theorem fmAcyc_p1_wins_tpInfGt :
    FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPinfGt := by
  rw [Arena.mem_winningRegion_iff]
  let σ : Strategy fmAcyclicTPArena (.s 0) :=
    { choose := fun h _ =>
        match h.target with
        | .s k => .sNext k
        | .dropV k step => .dropStep k step
        | .u 0 => .uNext 0
        | .u (k + 1) =>
          if FMAcycE.sDrop k ∈ h.edges then .uExit (k + 1) else .uNext (k + 1)
        | .upV m step => .upStep m step
        | .q n => .qStep n
      choose_valid := fun h _ => by
        cases ht : h.target with
        | s k => rfl
        | dropV k step => rfl
        | u m =>
          cases m with
          | zero => rfl
          | succ k => dsimp only; split_ifs <;> rfl
        | upV m step => rfl
        | q n => rfl }
  refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
  have hρ' := (Strategy.playConsistent_iff σ ρ).1 hρ
  by_cases hall : ∀ n : ℕ, ρ.edges n = .sNext n
  · have htp : ∀ n : ℕ, tpPrefix ρ.col n = (n : ℚ) := by
      intro n
      induction n with
      | zero => simp [tpPrefix_zero]
      | succ n ih =>
        rw [tpPrefix_succ', Play.col_apply, hall n, ih]
        change (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ)
        push_cast; ring
    exact mem_objTPinfGt_of_eventually_ge (N := 1) (c := 1) (by norm_num) fun j hj => by
      rw [htp j]; exact_mod_cast hj
  · push Not at hall
    classical
    let k := Nat.find hall
    have hk_ne : ρ.edges k ≠ .sNext k := Nat.find_spec hall
    have hk_lt : ∀ j < k, ρ.edges j = .sNext j := fun j hj => by
      by_contra hne; exact Nat.find_min hall hj hne
    have hpref : ∀ j ≤ k, ρ.vertex j = .s j ∧ tpPrefix ρ.col j = (j : ℚ) := by
      intro j hj
      induction j with
      | zero => exact ⟨Play.vertex_zero ρ, by simp [tpPrefix_zero]⟩
      | succ j ih =>
        rcases ih (by omega) with ⟨hvj, htpj⟩
        have hej : ρ.edges j = .sNext j := hk_lt j (by omega)
        refine ⟨?_, ?_⟩
        · rw [Play.vertex_succ, hej]; rfl
        · rw [tpPrefix_succ', Play.col_apply, hej, htpj]
          change (j : ℚ) + 1 = ((j + 1 : ℕ) : ℚ); push_cast; ring
    rcases hpref k le_rfl with ⟨hvk, htpk⟩
    have hek : ρ.edges k = .sDrop k := by
      have hfv := ρ.fromVertex_edges k
      rw [hvk] at hfv
      cases he : ρ.edges k with
      | sNext j =>
        rw [he] at hfv
        have hj : FMAcycV.s j = .s k := hfv
        cases hj; exact (hk_ne he).elim
      | sDrop j =>
        rw [he] at hfv
        have hj : FMAcycV.s j = .s k := hfv
        cases hj; rfl
      | dropStep _ _ | uNext _ | uExit _ | upStep _ _ | qStep _ =>
        rw [he] at hfv; cases hfv
    have hv_k1 : ρ.vertex (k + 1) = .dropV k 0 := by rw [Play.vertex_succ, hek]; rfl
    have htp_k1 : tpPrefix ρ.col (k + 1) = (k : ℚ) - 1 := by
      rw [tpPrefix_succ', Play.col_apply, hek, htpk]
      change (k : ℚ) + (-1 : ℚ) = (k : ℚ) - 1; ring
    rcases fmAcyc_dropWalk ρ hv_k1 with ⟨hv_u0, htp_u0, hdrop_edges⟩
    have hu0_idx : k + 1 + 2 * k + 1 = 3 * k + 2 := by omega
    rw [hu0_idx] at hv_u0 htp_u0
    have htp_u0' : tpPrefix ρ.col (3 * k + 2) = -((k + 2 : ℕ) : ℚ) := by
      rw [htp_u0, htp_k1]; push_cast; ring
    have hno_other_drop : ∀ m ≤ k + 1, ∀ r ≠ k,
        (∀ j < m, ρ.edges (3 * k + 2 + j) = .uNext j) →
        FMAcycE.sDrop r ∉ (ρ.take (3 * k + 2 + m)).edges := by
      intro m _ r hr hu_prev hmem
      rw [Play.edges_take, List.mem_iff_getElem] at hmem
      rcases hmem with ⟨i, hi, heqi⟩
      rw [ωSequence.length_take] at hi
      rw [ωSequence.take_get (a := ρ.edges) (n := 3 * k + 2 + m) (m := i)] at heqi
      by_cases h1 : i < k
      · rw [hk_lt i h1] at heqi; cases heqi
      · by_cases h2 : i = k
        · subst h2; rw [hek] at heqi; cases heqi; exact hr rfl
        · by_cases h3 : i < 3 * k + 2
          · have hstep_eq := hdrop_edges (i - (k + 1)) (by omega)
            have hi_eq : k + 1 + (i - (k + 1)) = i := by omega
            rw [hi_eq] at hstep_eq
            rw [hstep_eq] at heqi; cases heqi
          · have hu_eq := hu_prev (i - (3 * k + 2)) (by omega)
            have hi_eq : 3 * k + 2 + (i - (3 * k + 2)) = i := by omega
            rw [hi_eq] at hu_eq
            rw [hu_eq] at heqi; cases heqi
    have hu_walk : ∀ m ≤ k + 1,
        ρ.vertex (3 * k + 2 + m) = .u m ∧
        tpPrefix ρ.col (3 * k + 2 + m) = -((k + 2 : ℕ) : ℚ) - (m : ℚ) ∧
        (∀ j < m, ρ.edges (3 * k + 2 + j) = .uNext j) := by
      intro m hm
      induction m with
      | zero => exact ⟨by simpa using hv_u0, by simpa using htp_u0', fun j hj => by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hvm, htpm, hjm⟩
        have htgt : (ρ.take (3 * k + 2 + m)).target = .u m := by
          rw [Play.target_take, hvm]
        have he_choose := hρ' (3 * k + 2 + m) (by rw [hvm]; rfl)
        have hem : ρ.edges (3 * k + 2 + m) = .uNext m := by
          rw [he_choose]
          dsimp only [σ]
          rw [htgt]
          cases m with
          | zero => rfl
          | succ m' =>
            have hnot : FMAcycE.sDrop m' ∉ (ρ.take (3 * k + 2 + (m' + 1))).edges :=
              hno_other_drop (m' + 1) (by omega) m' (by omega) hjm
            dsimp only; split_ifs; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [← Nat.add_assoc, Play.vertex_succ, hem]; rfl
        · rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hem, htpm]
          change -((k + 2 : ℕ) : ℚ) - (m : ℚ) + (-1 : ℚ) =
            -((k + 2 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ)
          push_cast; ring
        · intro j hj
          by_cases hj' : j = m
          · subst hj'; exact hem
          · exact hjm j (by omega)
    rcases hu_walk (k + 1) le_rfl with ⟨hv_uk1, htp_uk1, _⟩
    have hmem_drop : FMAcycE.sDrop k ∈ (ρ.take (3 * k + 2 + (k + 1))).edges := by
      rw [Play.edges_take, List.mem_iff_getElem]
      refine ⟨k, by rw [ωSequence.length_take]; omega, ?_⟩
      rw [ωSequence.take_get (a := ρ.edges) (n := 3 * k + 2 + (k + 1)) (m := k)]
      exact hek
    have htgt_uk1 : (ρ.take (3 * k + 2 + (k + 1))).target = .u (k + 1) := by
      rw [Play.target_take, hv_uk1]
    have he_exit : ρ.edges (3 * k + 2 + (k + 1)) = .uExit (k + 1) := by
      have he := hρ' (3 * k + 2 + (k + 1)) (by rw [hv_uk1]; rfl)
      rw [he]; dsimp only [σ]; rw [htgt_uk1]
      dsimp only; split_ifs; rfl
    have hv_up0 : ρ.vertex (3 * k + 2 + (k + 1) + 1) = .upV (k + 1) 0 := by
      rw [Play.vertex_succ, he_exit]; rfl
    have htp_up0 : tpPrefix ρ.col (3 * k + 2 + (k + 1) + 1) =
        -((k + 2 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) + 1 := by
      rw [tpPrefix_succ', Play.col_apply, he_exit, htp_uk1]; rfl
    rcases fmAcyc_upWalk ρ hv_up0 with ⟨hv_q0, htp_q0⟩
    have htp_q0' : tpPrefix ρ.col (3 * k + 2 + (k + 1) + 1 + 2 * (k + 1) + 1) = 1 := by
      rw [htp_q0, htp_up0]; push_cast; ring
    have hq_all := fmAcyc_qWalk ρ hv_q0
    exact mem_objTPinfGt_of_eventually_ge
      (N := 3 * k + 2 + (k + 1) + 1 + 2 * (k + 1) + 1) (c := 1) (by norm_num) fun j hj => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [(hq_all d).2, htp_q0']

private def fmAcycDropEdge {M : Type*} (k : ℕ) (σ : MemoryStrategy fmAcyclicTPArena M)
    (v : FMAcycV) (m : M) : FMAcycE :=
  match v with
  | .s j => if j < k then .sNext j else .sDrop j
  | .dropV j s => .dropStep j s
  | .u j => σ.choose (.u j) rfl m
  | .upV j s => .upStep j s
  | .q j => .qStep j

private def fmAcycDropState {M : Type*} (k : ℕ) (σ : MemoryStrategy fmAcyclicTPArena M) :
    ℕ → FMAcycV × M
  | 0 => (.s 0, σ.mem.init)
  | n + 1 =>
    let st := fmAcycDropState k σ n
    let e := fmAcycDropEdge k σ st.1 st.2
    (fmAcyclicTPArena.toVertex e, σ.mem.update st.2 e)

private def fmAcycUMem {M : Type*} (σ : MemoryStrategy fmAcyclicTPArena M) (init : M) : ℕ → M
  | 0 => init
  | m + 1 => σ.mem.update (fmAcycUMem σ init m) (.uNext m)

private theorem fmAcyc_dropWalk_play (k : ℕ) {M : Type*} (σ : MemoryStrategy fmAcyclicTPArena M) :
    ∃ ρ : Play fmAcyclicTPArena (.s 0),
      (σ.toStrategy (.s 0)).PlayConsistent ρ ∧
      ρ.vertex (3 * k + 2) = .u 0 ∧
      tpPrefix ρ.col (3 * k + 2) = -((k + 2 : ℕ) : ℚ) := by
  let edgeAt (n : ℕ) : FMAcycE :=
    fmAcycDropEdge k σ (fmAcycDropState k σ n).1 (fmAcycDropState k σ n).2
  have hedge_from : ∀ n, fmAcyclicTPArena.fromVertex (edgeAt n) = (fmAcycDropState k σ n).1 := by
    intro n
    dsimp only [edgeAt, fmAcycDropEdge]
    cases (fmAcycDropState k σ n).1 with
    | s j => dsimp only; split_ifs <;> rfl
    | dropV j s => rfl
    | u j => exact σ.choose_valid (.u j) rfl (fmAcycDropState k σ n).2
    | upV j s => rfl
    | q j => rfl
  let ρ : Play fmAcyclicTPArena (.s 0) :=
    { edges := ωSequence.mk edgeAt
      valid_zero := hedge_from 0
      valid_step := fun n => hedge_from (n + 1) }
  have hv_eq : ∀ n, ρ.vertex n = (fmAcycDropState k σ n).1 := by
    intro n
    induction n with
    | zero => exact Play.vertex_zero ρ
    | succ n _ => rw [Play.vertex_succ]; rfl
  have hm_eq : ∀ n, σ.mem.eval (ρ.take n) = (fmAcycDropState k σ n).2 := by
    intro n
    induction n with
    | zero => rw [play_take_zero_eq_nil]; exact MemoryStructure.eval_nil σ.mem (.s 0)
    | succ n ih =>
      rw [Play.take_succ, MemoryStructure.eval_snoc, ih]
      rfl
  have hρ_cons : (σ.toStrategy (.s 0)).PlayConsistent ρ := by
    rw [Strategy.playConsistent_iff]
    intro n hp1
    rw [hv_eq] at hp1
    rw [MemoryStrategy.toStrategy_choose, hm_eq n]
    have htgt : (ρ.take n).target = (fmAcycDropState k σ n).1 := by rw [Play.target_take, hv_eq]
    generalize_proofs hpf
    change edgeAt n = σ.choose (ρ.take n).target hpf (fmAcycDropState k σ n).2
    dsimp only [edgeAt, fmAcycDropEdge]
    cases hv : (fmAcycDropState k σ n).1 with
    | s j => simp [fmAcyclicTPArena, hv] at hp1
    | dropV j s =>
      have hvalid := (σ.choose_valid (ρ.take n).target hpf (fmAcycDropState k σ n).2).trans
        (htgt.trans hv)
      exact (fmAcyc_out_dropV hvalid).symm
    | u j =>
      exact (memStrategy_choose_congr σ (htgt.trans hv) hpf rfl _).symm
    | upV j s =>
      have hvalid := (σ.choose_valid (ρ.take n).target hpf (fmAcycDropState k σ n).2).trans
        (htgt.trans hv)
      exact (fmAcyc_out_upV hvalid).symm
    | q j =>
      have hvalid := (σ.choose_valid (ρ.take n).target hpf (fmAcycDropState k σ n).2).trans
        (htgt.trans hv)
      exact (fmAcyc_out_q hvalid).symm
  have hs_pref : ∀ j ≤ k, ρ.vertex j = .s j ∧ tpPrefix ρ.col j = (j : ℚ) := by
    intro j hj
    induction j with
    | zero => exact ⟨Play.vertex_zero ρ, by simp [tpPrefix_zero]⟩
    | succ j ih =>
      rcases ih (by omega) with ⟨hvj, htpj⟩
      have hej : ρ.edges j = .sNext j := by
        change edgeAt j = .sNext j
        dsimp only [edgeAt, fmAcycDropEdge]
        rw [← hv_eq j, hvj]
        have hlt : j < k := by omega
        simp [hlt]
      refine ⟨?_, ?_⟩
      · rw [Play.vertex_succ, hej]; rfl
      · rw [tpPrefix_succ', Play.col_apply, hej, htpj]
        change (j : ℚ) + 1 = ((j + 1 : ℕ) : ℚ); push_cast; ring
  rcases hs_pref k le_rfl with ⟨hvk, htpk⟩
  have hek : ρ.edges k = .sDrop k := by
    change edgeAt k = .sDrop k
    dsimp only [edgeAt, fmAcycDropEdge]
    rw [← hv_eq k, hvk]
    simp
  have hv_k1 : ρ.vertex (k + 1) = .dropV k 0 := by rw [Play.vertex_succ, hek]; rfl
  have htp_k1 : tpPrefix ρ.col (k + 1) = (k : ℚ) - 1 := by
    rw [tpPrefix_succ', Play.col_apply, hek, htpk]
    change (k : ℚ) + (-1 : ℚ) = (k : ℚ) - 1; ring
  rcases fmAcyc_dropWalk ρ hv_k1 with ⟨hv_u0, htp_u0, _⟩
  have hu0_idx : k + 1 + 2 * k + 1 = 3 * k + 2 := by omega
  rw [hu0_idx] at hv_u0 htp_u0
  have htp_u0' : tpPrefix ρ.col (3 * k + 2) = -((k + 2 : ℕ) : ℚ) := by
    rw [htp_u0, htp_k1]; push_cast; ring
  exact ⟨ρ, hρ_cons, hv_u0, htp_u0'⟩

/-- **Acyclic finite-memory lower bound for total payoff** (`lem:FMnotSufficient` for `TPsupg` and
`TPsupge` over acyclic finitely branching arenas): in `fmAcyclicTPArena`, which is acyclic, finitely
branching, and uses weights in `{-1, 0, 1}`, Player 1 wins `TPinfg`, `TPinfge`, `TPsupg`, and
`TPsupge` from `s 0`, yet no finite-memory strategy wins `TPsupg` or `TPsupge` (nor any stronger
total-payoff objective). -/
theorem finMem_insufficient_tpSupGe_acyclic :
    fmAcyclicTPArena.IsFinitelyBranching ∧
    fmAcyclicTPArena.IsAcyclic ∧
    (∀ e, fmAcyclicTPArena.col e = -1 ∨ fmAcyclicTPArena.col e = 0 ∨
      fmAcyclicTPArena.col e = 1) ∧
    FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPinfGt ∧
    FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPinfGe ∧
    FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPsupGt ∧
    FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPsupGe ∧
    ∀ (M : Type*) [Finite M] (σ : MemoryStrategy fmAcyclicTPArena M),
      ¬ (σ.toStrategy (.s 0)).IsWinning objTPsupGt ∧
      ¬ (σ.toStrategy (.s 0)).IsWinning objTPsupGe := by
  have hwt : ∀ e, fmAcyclicTPArena.col e = -1 ∨ fmAcyclicTPArena.col e = 0 ∨
      fmAcyclicTPArena.col e = 1 := by
    intro e; cases e <;> simp [fmAcyclicTPArena]
  have hwin_infGt := fmAcyc_p1_wins_tpInfGt
  have hwin_infGe : FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPinfGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_infGt ⊢
    rcases hwin_infGt with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPinfGe_of_mem_objTPinfGt ((Strategy.isWinning_iff _ _).1 hσ ρ hρ)⟩
  have hwin_supGt : FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPsupGt := by
    rw [Arena.mem_winningRegion_iff] at hwin_infGt ⊢
    rcases hwin_infGt with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPsupGt_of_mem_objTPinfGt ((Strategy.isWinning_iff _ _).1 hσ ρ hρ)⟩
  have hwin_supGe : FMAcycV.s 0 ∈ fmAcyclicTPArena.WinningRegion objTPsupGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_supGt ⊢
    rcases hwin_supGt with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPsupGe_of_mem_objTPsupGt ((Strategy.isWinning_iff _ _).1 hσ ρ hρ)⟩
  refine ⟨fmAcyclicTPArena_isFinitelyBranching, fmAcyclicTPArena_isAcyclic, hwt,
    hwin_infGt, hwin_infGe, hwin_supGt, hwin_supGe, fun M _ σ => ?_⟩
  have hnot_supGe : ¬ (σ.toStrategy (.s 0)).IsWinning objTPsupGe := by
    intro hwin
    classical
    let exitIdx (init : M) : ℕ :=
      if h : ∃ m : ℕ, σ.choose (.u m) rfl (fmAcycUMem σ init m) ≠ .uNext m then Nat.find h else 0
    obtain ⟨B, hB⟩ := exists_nat_bound_of_finite exitIdx
    let k := B + 1
    rcases fmAcyc_dropWalk_play k σ with ⟨ρ, hρ_cons, hv_u0, htp_u0⟩
    have hρ_win : ρ.col ∈ objTPsupGe := (Strategy.isWinning_iff _ _).1 hwin ρ hρ_cons
    have hρ_cons' := (Strategy.playConsistent_iff (σ.toStrategy (.s 0)) ρ).1 hρ_cons
    let init : M := σ.mem.eval (ρ.take (3 * k + 2))
    by_cases hex : ∃ m : ℕ, σ.choose (.u m) rfl (fmAcycUMem σ init m) ≠ .uNext m
    · let m₀ := Nat.find hex
      have hm₀_ne :
          σ.choose (.u m₀) rfl (fmAcycUMem σ init m₀) ≠ .uNext m₀ := Nat.find_spec hex
      have hm₀_lt :
          ∀ j < m₀, σ.choose (.u j) rfl (fmAcycUMem σ init j) = .uNext j := fun j hj => by
        by_contra hne; exact Nat.find_min hex hj hne
      have hm₀_le : m₀ ≤ B := by
        have h1 : exitIdx init = m₀ := by dsimp only [exitIdx]; exact dite_eq_left hex
        rw [← h1]; exact hB init
      have hu_walk : ∀ j ≤ m₀,
          ρ.vertex (3 * k + 2 + j) = .u j ∧
          σ.mem.eval (ρ.take (3 * k + 2 + j)) = fmAcycUMem σ init j ∧
          tpPrefix ρ.col (3 * k + 2 + j) = -((k + 2 : ℕ) : ℚ) - (j : ℚ) := by
        intro j hj
        induction j with
        | zero => exact ⟨by simpa using hv_u0, by rfl, by simpa using htp_u0⟩
        | succ j ih =>
          rcases ih (by omega) with ⟨hvj, hmj, htpj⟩
          have htgt : (ρ.take (3 * k + 2 + j)).target = .u j := by
            rw [Play.target_take, hvj]
          have hej : ρ.edges (3 * k + 2 + j) = .uNext j := by
            have hc := hρ_cons' (3 * k + 2 + j) (by rw [hvj]; rfl)
            rw [hc, MemoryStrategy.toStrategy_choose, hmj]
            rw [memStrategy_choose_congr σ htgt _ rfl _, hm₀_lt j (by omega)]
          refine ⟨?_, ?_, ?_⟩
          · rw [← Nat.add_assoc, Play.vertex_succ, hej]; rfl
          · rw [← Nat.add_assoc, Play.take_succ, MemoryStructure.eval_snoc, hmj, hej]; rfl
          · rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hej, htpj]
            change -((k + 2 : ℕ) : ℚ) - (j : ℚ) + (-1 : ℚ) =
              -((k + 2 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)
            push_cast; ring
      rcases hu_walk m₀ le_rfl with ⟨hv_m0, hm_m0, htp_m0⟩
      have hch_exit : σ.choose (.u m₀) rfl (fmAcycUMem σ init m₀) = .uExit m₀ :=
        (fmAcyc_out_u
          (σ.choose_valid (.u m₀) rfl (fmAcycUMem σ init m₀))).resolve_left hm₀_ne
      have htgt_m0 : (ρ.take (3 * k + 2 + m₀)).target = .u m₀ := by
        rw [Play.target_take, hv_m0]
      have he_m0 : ρ.edges (3 * k + 2 + m₀) = .uExit m₀ := by
        have hc := hρ_cons' (3 * k + 2 + m₀) (by rw [hv_m0]; rfl)
        rw [hc, MemoryStrategy.toStrategy_choose, hm_m0]
        rw [memStrategy_choose_congr σ htgt_m0 _ rfl _, hch_exit]
      have hv_up0 : ρ.vertex (3 * k + 2 + m₀ + 1) = .upV m₀ 0 := by
        rw [Play.vertex_succ, he_m0]; rfl
      have htp_up0 : tpPrefix ρ.col (3 * k + 2 + m₀ + 1) =
          -((k + 2 : ℕ) : ℚ) - (m₀ : ℚ) + 1 := by
        rw [tpPrefix_succ', Play.col_apply, he_m0, htp_m0]; rfl
      rcases fmAcyc_upWalk ρ hv_up0 with ⟨hv_q0, htp_q0⟩
      have htp_q0' : tpPrefix ρ.col (3 * k + 2 + m₀ + 1 + 2 * m₀ + 1) ≤ -1 := by
        rw [htp_q0, htp_up0]
        have hmk : (m₀ : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast (show m₀ + 1 ≤ k by omega)
        push_cast; linarith
      have hq_all := fmAcyc_qWalk ρ hv_q0
      exact not_mem_objTPsupGe_of_eventually_le'
        (N := 3 * k + 2 + m₀ + 1 + 2 * m₀ + 1) (c := -1) (by norm_num) (fun j hj => by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
          rw [(hq_all d).2]; exact htp_q0') hρ_win
    · push Not at hex
      have hu_all : ∀ j : ℕ,
          ρ.vertex (3 * k + 2 + j) = .u j ∧
          σ.mem.eval (ρ.take (3 * k + 2 + j)) = fmAcycUMem σ init j ∧
          tpPrefix ρ.col (3 * k + 2 + j) = -((k + 2 : ℕ) : ℚ) - (j : ℚ) := by
        intro j
        induction j with
        | zero => exact ⟨by simpa using hv_u0, by rfl, by simpa using htp_u0⟩
        | succ j ih =>
          rcases ih with ⟨hvj, hmj, htpj⟩
          have htgt : (ρ.take (3 * k + 2 + j)).target = .u j := by
            rw [Play.target_take, hvj]
          have hej : ρ.edges (3 * k + 2 + j) = .uNext j := by
            have hc := hρ_cons' (3 * k + 2 + j) (by rw [hvj]; rfl)
            rw [hc, MemoryStrategy.toStrategy_choose, hmj]
            rw [memStrategy_choose_congr σ htgt _ rfl _, hex j]
          refine ⟨?_, ?_, ?_⟩
          · rw [← Nat.add_assoc, Play.vertex_succ, hej]; rfl
          · rw [← Nat.add_assoc, Play.take_succ, MemoryStructure.eval_snoc, hmj, hej]; rfl
          · rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hej, htpj]
            change -((k + 2 : ℕ) : ℚ) - (j : ℚ) + (-1 : ℚ) =
              -((k + 2 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)
            push_cast; ring
      exact not_mem_objTPsupGe_of_eventually_le' (N := 3 * k + 2) (c := -1) (by norm_num)
        (fun j hj => by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
          rw [(hu_all d).2.2]
          have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
          have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
          push_cast; linarith) hρ_win
  exact ⟨fun hw => hnot_supGe ((Strategy.isWinning_iff _ _).2 fun ρ hρ =>
    mem_objTPsupGe_of_mem_objTPsupGt ((Strategy.isWinning_iff _ _).1 hw ρ hρ)), hnot_supGe⟩

/-! ### Part 2: Infinitely Branching Arena `𝒜₁` (`fig:LB-0a`) and `lem:infBranchingLB` -/

/-- Vertices of the infinitely branching arena $\mathcal{A}_1$ (`fig:LB-0a`). -/
inductive InfBranch1V where
  | s
  | t
  | q
  deriving DecidableEq

/-- Edges of the infinitely branching arena $\mathcal{A}_1$ (`fig:LB-0a`). -/
inductive InfBranch1E where
  | challenge (i : ℕ)
  | reply (j : ℕ)
  | loop
  deriving DecidableEq

/-- The infinitely branching arena $\mathcal{A}_1$ (`fig:LB-0a`, `main.tex:634`): Player 2 moves
from `s` to `t` with weight `-i` (`i ∈ ℕ`), Player 1 replies from `t` to `q` with weight `+j`
(`j ∈ ℕ`), and then loops at `q` with weight `0`. -/
def infBranchingArena1 : Arena InfBranch1V InfBranch1E ℚ where
  owner := fun
    | .s => .p2
    | .t | .q => .p1
  fromVertex := fun
    | .challenge _ => .s
    | .reply _ => .t
    | .loop => .q
  toVertex := fun
    | .challenge _ => .t
    | .reply _ => .q
    | .loop => .q
  col := fun
    | .challenge i => -(i : ℚ)
    | .reply j => (j : ℚ)
    | .loop => 0
  nonblocking := fun
    | .s => ⟨.challenge 0, rfl⟩
    | .t => ⟨.reply 0, rfl⟩
    | .q => ⟨.loop, rfl⟩

private theorem infB1_reply_of_from_t {e : InfBranch1E}
    (h : infBranchingArena1.fromVertex e = .t) : ∃ j : ℕ, e = .reply j := by
  cases e with
  | reply j => exact ⟨j, rfl⟩
  | challenge _ | loop => cases h

private theorem infB1_loop_of_from_q {e : InfBranch1E}
    (h : infBranchingArena1.fromVertex e = .q) : e = .loop := by
  cases e with
  | loop => rfl
  | challenge _ | reply _ => cases h

private theorem infB1_p1_wins_tpInfGt :
    InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPinfGt := by
  rw [Arena.mem_winningRegion_iff]
  let σ : Strategy infBranchingArena1 .s :=
    { choose := fun h _ =>
        match h.target with
        | .s => .challenge 0
        | .t =>
          match h.edges with
          | .challenge i :: _ => .reply (i + 1)
          | _ => .reply 0
        | .q => .loop
      choose_valid := fun h _ => by
        cases ht : h.target with
        | s => rfl
        | t =>
          dsimp only
          cases h.edges with
          | nil => rfl
          | cons e rest => cases e <;> rfl
        | q => rfl }
  refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
  have hρ' := (Strategy.playConsistent_iff σ ρ).1 hρ
  have he0_from : infBranchingArena1.fromVertex (ρ.edges 0) = .s := by
    rw [ρ.fromVertex_edges, Play.vertex_zero]
  obtain ⟨i, hi⟩ : ∃ i, ρ.edges 0 = .challenge i := by
    cases he : ρ.edges 0 with
    | challenge i => exact ⟨i, rfl⟩
    | reply _ | loop => rw [he] at he0_from; cases he0_from
  have hv1 : ρ.vertex 1 = .t := by rw [Play.vertex_succ, hi]; rfl
  have he1 : ρ.edges 1 = .reply (i + 1) := by
    have htgt : (ρ.take 1).target = .t := by rw [Play.target_take, hv1]
    have hc := hρ' 1 (by rw [hv1]; rfl)
    rw [hc]; dsimp only [σ]; rw [htgt]
    have he1_edges : (ρ.take 1).edges = [.challenge i] := by
      rw [Play.edges_take, ωSequence.take_succ', ωSequence.take_zero, List.nil_append, hi]
    rw [he1_edges]
  have hq : ∀ d : ℕ, ρ.vertex (2 + d) = .q ∧ tpPrefix ρ.col (2 + d) = 1 := by
    intro d
    induction d with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [Nat.add_zero, Play.vertex_succ, he1]; rfl
      · rw [Nat.add_zero, tpPrefix_succ', tpPrefix_succ', tpPrefix_zero, Play.col_apply,
          Play.col_apply, hi, he1]
        change 0 + -(i : ℚ) + ((i + 1 : ℕ) : ℚ) = 1
        push_cast; ring
    | succ d ih =>
      rcases ih with ⟨hvq, htpq⟩
      have hel : ρ.edges (2 + d) = .loop :=
        infB1_loop_of_from_q (by rw [ρ.fromVertex_edges, hvq])
      refine ⟨?_, ?_⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, hel]; rfl
      · rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hel, htpq]
        change 1 + (0 : ℚ) = 1; ring
  exact mem_objTPinfGt_of_eventually_ge (N := 2) (c := 1) (by norm_num) fun j hj => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [(hq d).2]

private theorem infB1_play_of_challenge {M : Type*}
    (σ : StepCounterMemStrategy infBranchingArena1 M) (i : ℕ) :
    ∃ (ρ : Play infBranchingArena1 .s) (j : ℕ),
      (σ.toStrategy .s).PlayConsistent ρ ∧
      σ.choose .t rfl 1 (σ.memUpdate 0 σ.init (.challenge i)) = .reply j ∧
      tpPrefix ρ.col 1 = -(i : ℚ) ∧
      ∀ n ≥ 2, tpPrefix ρ.col n = -(i : ℚ) + (j : ℚ) := by
  let m₁ := σ.memUpdate 0 σ.init (.challenge i)
  obtain ⟨j, hj⟩ := infB1_reply_of_from_t (σ.choose_valid .t rfl 1 m₁)
  let edgeAt : ℕ → InfBranch1E
    | 0 => .challenge i
    | 1 => .reply j
    | _ + 2 => .loop
  let ρ : Play infBranchingArena1 .s :=
    { edges := ωSequence.mk edgeAt
      valid_zero := rfl
      valid_step := fun n => by
        cases n with
        | zero => rfl
        | succ n => cases n <;> rfl }
  have hedge_ge2 : ∀ d : ℕ, ρ.edges (2 + d) = .loop := by
    intro d
    have hcomm : 2 + d = d + 2 := Nat.add_comm 2 d
    rw [hcomm]; rfl
  have hv1 : ρ.vertex 1 = .t := by rw [Play.vertex_succ]; rfl
  have hvq : ∀ n ≥ 2, ρ.vertex n = .q := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    cases d with
    | zero => rw [Nat.add_zero, Play.vertex_succ]; rfl
    | succ d => rw [← Nat.add_assoc, Play.vertex_succ, hedge_ge2 d]; rfl
  have hcons : (σ.toStrategy .s).PlayConsistent ρ := by
    rw [Strategy.playConsistent_iff]
    intro n hp1
    cases n with
    | zero =>
      rw [Play.vertex_zero] at hp1
      simp [infBranchingArena1] at hp1
    | succ n =>
      cases n with
      | zero =>
        rw [StepCounterMemStrategy.toStrategy_choose]
        have htgt : (ρ.take 1).target = .t := by rw [Play.target_take, hv1]
        have hlen : (ρ.take 1).length = 1 := Play.length_take ρ 1
        have hev : σ.evalMem (ρ.take 1) = m₁ := by
          rw [Play.take_succ, StepCounterMemStrategy.evalMem_snoc, play_take_zero_eq_nil,
            History.length_nil, StepCounterMemStrategy.evalMem_nil]
          rfl
        rw [hlen, hev]
        rw [scMemStrategy_choose_congr σ htgt _ rfl 1 m₁, hj]
        rfl
      | succ n =>
        rw [StepCounterMemStrategy.toStrategy_choose]
        have htgt : (ρ.take (n + 2)).target = .q := by
          rw [Play.target_take, hvq (n + 2) (by omega)]
        generalize_proofs hpf
        have hval := (σ.choose_valid (ρ.take (n + 2)).target hpf
          (ρ.take (n + 2)).length (σ.evalMem (ρ.take (n + 2)))).trans htgt
        exact (infB1_loop_of_from_q hval).symm
  have htp1 : tpPrefix ρ.col 1 = -(i : ℚ) := by
    rw [tpPrefix_succ', tpPrefix_zero, Play.col_apply]
    change 0 + -(i : ℚ) = -(i : ℚ); ring
  have htp_ge2 : ∀ n ≥ 2, tpPrefix ρ.col n = -(i : ℚ) + (j : ℚ) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero =>
      rw [Nat.add_zero, tpPrefix_succ', Play.col_apply, htp1]; rfl
    | succ d ih =>
      rw [← Nat.add_assoc, tpPrefix_succ', Play.col_apply, hedge_ge2 d, ih (by omega)]
      change -(i : ℚ) + (j : ℚ) + 0 = -(i : ℚ) + (j : ℚ); ring
  exact ⟨ρ, j, hcons, hj, htp1, htp_ge2⟩

/-- **Lemma `lem:infBranchingLB` (total payoff, $\mathcal{A}_1$)** (`main.tex:632-637`,
`fig:LB-0a`): in the infinitely branching arena `infBranchingArena1`, Player 1 wins `TPinfg`,
`TPinfge`, `TPsupg`, and `TPsupge` from `s`, yet no strategy using a step counter and arbitrary
finite memory wins any of these four objectives. -/
theorem infBranching_lowerBound_tp :
    InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPinfGt ∧
    InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPinfGe ∧
    InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPsupGt ∧
    InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPsupGe ∧
    ∀ (M : Type*) [Finite M] (σ : StepCounterMemStrategy infBranchingArena1 M),
      ¬ (σ.toStrategy .s).IsWinning objTPinfGt ∧
      ¬ (σ.toStrategy .s).IsWinning objTPinfGe ∧
      ¬ (σ.toStrategy .s).IsWinning objTPsupGt ∧
      ¬ (σ.toStrategy .s).IsWinning objTPsupGe := by
  have hwin_infGt := infB1_p1_wins_tpInfGt
  have hwin_infGe : InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPinfGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_infGt ⊢
    rcases hwin_infGt with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPinfGe_of_mem_objTPinfGt ((Strategy.isWinning_iff _ _).1 hσ ρ hρ)⟩
  have hwin_supGt : InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPsupGt := by
    rw [Arena.mem_winningRegion_iff] at hwin_infGt ⊢
    rcases hwin_infGt with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPsupGt_of_mem_objTPinfGt ((Strategy.isWinning_iff _ _).1 hσ ρ hρ)⟩
  have hwin_supGe : InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPsupGe := by
    rw [Arena.mem_winningRegion_iff] at hwin_supGt ⊢
    rcases hwin_supGt with ⟨σ, hσ⟩
    exact ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ =>
      mem_objTPsupGe_of_mem_objTPsupGt ((Strategy.isWinning_iff _ _).1 hσ ρ hρ)⟩
  refine ⟨hwin_infGt, hwin_infGe, hwin_supGt, hwin_supGe, fun M _ σ => ?_⟩
  let replyVal (m : M) : ℕ :=
    match σ.choose .t rfl 1 m with
    | .reply j => j
    | _ => 0
  obtain ⟨K, hK⟩ := exists_nat_bound_of_finite replyVal
  rcases infB1_play_of_challenge σ (K + 1) with ⟨ρ, j, hcons, hch, _, htp2⟩
  have hjK : j ≤ K := by
    have hr : replyVal (σ.memUpdate 0 σ.init (.challenge (K + 1))) = j := by
      dsimp only [replyVal]; rw [hch]
    rw [← hr]
    exact hK _
  have hnot_supGe : ρ.col ∉ objTPsupGe :=
    not_mem_objTPsupGe_of_eventually_le' (N := 2) (c := -1) (by norm_num) fun n hn => by
      rw [htp2 n hn]
      have : (j : ℚ) ≤ (K : ℚ) := by exact_mod_cast hjK
      push_cast; linarith
  rcases not_mem_of_not_objTPsupGe hnot_supGe with ⟨hnot_supGt, hnot_infGe, hnot_infGt⟩
  exact ⟨fun hw => hnot_infGt ((Strategy.isWinning_iff _ _).1 hw ρ hcons),
    fun hw => hnot_infGe ((Strategy.isWinning_iff _ _).1 hw ρ hcons),
    fun hw => hnot_supGt ((Strategy.isWinning_iff _ _).1 hw ρ hcons),
    fun hw => hnot_supGe ((Strategy.isWinning_iff _ _).1 hw ρ hcons)⟩

private theorem infB1_no_scMem_open (m : ℕ) (hm : 1 ≤ m) (M : Type*) [Finite M]
    (σ : StepCounterMemStrategy infBranchingArena1 M) :
    ¬ (σ.toStrategy .s).IsWinning (objTPsupGeOpen m) := by
  intro hwin_open
  let replyVal (x : M) : ℕ :=
    match σ.choose .t rfl 1 x with
    | .reply j => j
    | _ => 0
  obtain ⟨K, hK⟩ := exists_nat_bound_of_finite replyVal
  rcases infB1_play_of_challenge σ (K + 2) with ⟨ρ, j, hcons, hch, htp1, htp2⟩
  have hjK : j ≤ K := by
    have hr : replyVal (σ.memUpdate 0 σ.init (.challenge (K + 2))) = j := by
      dsimp only [replyVal]; rw [hch]
    rw [← hr]; exact hK _
  have hmem := (Strategy.isWinning_iff _ _).1 hwin_open ρ hcons
  rw [mem_objTPsupGeOpen_iff] at hmem
  rcases hmem with ⟨n, hnm, htp_n⟩
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hge_neg1 : (-1 : ℚ) ≤ -(1 : ℚ) / (m : ℚ) := by
    rw [le_div_iff₀ hm_pos]
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  by_cases hn1 : n = 1
  · rw [hn1, htp1] at htp_n
    have hK0 : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
    push_cast at htp_n; linarith
  · have hn2 : 2 ≤ n := by omega
    rw [htp2 n hn2] at htp_n
    have hjq : (j : ℚ) ≤ (K : ℚ) := by exact_mod_cast hjK
    push_cast at htp_n; linarith

/-- **Counterexample to unguarded `lem:TPsupgeHard` (`main.tex:584`) without finite branching**:
in `infBranchingArena1`, vertex `s` lies in the winning region for `objTPsupGe`, yet for every
`m ≥ 1` no step-counter plus finite-memory strategy — and in particular no step-counter plus
1-bit strategy — wins the open sub-objective `objTPsupGeOpen m` from `s`. -/
theorem tpSupgeHard_counterexample_infBranching :
    InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPsupGe ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (M : Type*) [Finite M] (σ : StepCounterMemStrategy infBranchingArena1 M),
      ¬ (σ.toStrategy .s).IsWinning (objTPsupGeOpen m)) ∧
    (∀ σ : StepCounterBitStrategy infBranchingArena1,
      ¬ (σ.toStrategy .s).IsWinning (objTPsupGeOpen 1)) :=
  ⟨infBranching_lowerBound_tp.{0}.2.2.2.1,
   fun m hm M _ σ => infB1_no_scMem_open m hm M σ,
   fun σ => infB1_no_scMem_open 1 le_rfl Bool σ⟩

/-! ### Part 3: Infinitely Branching Arena `𝒜₁'` (`fig:LB-0b`) and `lem:infBranchingLB` -/

/-- Vertices of the infinitely branching arena $\mathcal{A}'_1$ (`fig:LB-0b`). -/
inductive InfBranch1PrimeV where
  | s
  | t
  deriving DecidableEq

/-- Edges of the infinitely branching arena $\mathcal{A}'_1$ (`fig:LB-0b`). -/
inductive InfBranch1PrimeE where
  | challenge (i : ℕ)
  | reply (j : ℕ)
  deriving DecidableEq

/-- The infinitely branching arena $\mathcal{A}'_1$ (`fig:LB-0b`, `main.tex:638`): strict
alternation between Player 2 (`s → t`, weight `-i`) and Player 1 (`t → s`, weight `+j`). -/
def infBranchingArena1Prime : Arena InfBranch1PrimeV InfBranch1PrimeE ℚ where
  owner := fun
    | .s => .p2
    | .t => .p1
  fromVertex := fun
    | .challenge _ => .s
    | .reply _ => .t
  toVertex := fun
    | .challenge _ => .t
    | .reply _ => .s
  col := fun
    | .challenge i => -(i : ℚ)
    | .reply j => (j : ℚ)
  nonblocking := fun
    | .s => ⟨.challenge 0, rfl⟩
    | .t => ⟨.reply 0, rfl⟩

private theorem infB1P_challenge_of_from_s {e : InfBranch1PrimeE}
    (h : infBranchingArena1Prime.fromVertex e = .s) : ∃ i : ℕ, e = .challenge i := by
  cases e with
  | challenge i => exact ⟨i, rfl⟩
  | reply _ => cases h

private theorem infB1P_reply_of_from_t {e : InfBranch1PrimeE}
    (h : infBranchingArena1Prime.fromVertex e = .t) : ∃ j : ℕ, e = .reply j := by
  cases e with
  | reply j => exact ⟨j, rfl⟩
  | challenge _ => cases h

private theorem infB1P_p1_wins :
    ∃ σ : Strategy infBranchingArena1Prime .s,
      σ.IsWinning objMPsupGt ∧ σ.IsWinning objMPsupGe ∧ σ.IsWinning objTPsupInf := by
  let σ : Strategy infBranchingArena1Prime .s :=
    { choose := fun h _ =>
        match h.target with
        | .s => .challenge 0
        | .t =>
          match h.edges.getLast? with
          | some (.challenge i) => .reply (i + 2)
          | _ => .reply 0
      choose_valid := fun h _ => by
        cases ht : h.target with
        | s => rfl
        | t =>
          dsimp only
          cases h.edges.getLast? with
          | none => rfl
          | some e => cases e <;> rfl }
  have hrounds : ∀ ρ : Play infBranchingArena1Prime .s, σ.PlayConsistent ρ →
      ∀ r : ℕ, ρ.vertex (2 * r) = .s ∧ tpPrefix ρ.col (2 * r) = (2 * r : ℚ) := by
    intro ρ hρ r
    have hρ' := (Strategy.playConsistent_iff σ ρ).1 hρ
    induction r with
    | zero => exact ⟨Play.vertex_zero ρ, by simp [tpPrefix_zero]⟩
    | succ r ih =>
      rcases ih with ⟨hvs, htps⟩
      obtain ⟨i, hi⟩ := infB1P_challenge_of_from_s (by rw [ρ.fromVertex_edges, hvs])
      have hv1 : ρ.vertex (2 * r + 1) = .t := by rw [Play.vertex_succ, hi]; rfl
      have hlast : (ρ.take (2 * r + 1)).edges.getLast? = some (.challenge i) := by
        rw [Play.edges_take, ωSequence.take_succ', List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_singleton, hi]
      have htgt : (ρ.take (2 * r + 1)).target = .t := by rw [Play.target_take, hv1]
      have he1 : ρ.edges (2 * r + 1) = .reply (i + 2) := by
        have hc := hρ' (2 * r + 1) (by rw [hv1]; rfl)
        rw [hc]; dsimp only [σ]; rw [htgt, hlast]
      have hidx : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [hidx, Play.vertex_succ, he1]; rfl
      · rw [hidx, tpPrefix_succ', tpPrefix_succ', Play.col_apply, Play.col_apply, hi, he1, htps]
        change (2 * (r : ℚ)) + -(i : ℚ) + ((i + 2 : ℕ) : ℚ) = 2 * ((r + 1 : ℕ) : ℚ)
        push_cast; ring
  refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_,
    (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_,
    (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
  · rw [mem_objMPsupGt_iff]
    refine ⟨1, le_rfl, fun i hi => ?_⟩
    refine ⟨2 * i, by omega, ?_⟩
    have hr := (hrounds ρ hρ i).2
    rw [mpPrefix_eq, hr]
    have hpos : (0 : ℚ) < ((2 * i : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * i by omega)
    rw [le_div_iff₀ hpos]
    push_cast; linarith
  · rw [mem_objMPsupGe_iff]
    intro m hm i hi
    rw [mem_objMPsupGeOpen_iff]
    refine ⟨2 * i, by omega, ?_⟩
    have hr := (hrounds ρ hρ i).2
    rw [mpPrefix_eq, hr]
    have hpos : (0 : ℚ) < ((2 * i : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * i by omega)
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    rw [le_div_iff₀ hpos]
    have hneg : -(1 : ℚ) / (m : ℚ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hm_pos)
    have hprod : -(1 : ℚ) / (m : ℚ) * ((2 * i : ℕ) : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hpos)
    push_cast at hprod ⊢; linarith
  · rw [mem_objTPsupInf_iff]
    intro m hm i hi
    rw [mem_objTPsupInfOpen_iff]
    let r := max m i
    refine ⟨2 * r, by omega, ?_⟩
    rw [(hrounds ρ hρ r).2]
    have hmr : (m : ℚ) ≤ (r : ℚ) := by exact_mod_cast (le_max_left m i)
    linarith

private def infB1PEdge {M : Type*} (K : ℕ → ℕ)
    (σ : StepCounterMemStrategy infBranchingArena1Prime M)
    (n : ℕ) (v : InfBranch1PrimeV) (m : M) : InfBranch1PrimeE :=
  match v with
  | .s => .challenge (K (n / 2) + 1)
  | .t => σ.choose .t rfl n m

private def infB1PState {M : Type*} (K : ℕ → ℕ)
    (σ : StepCounterMemStrategy infBranchingArena1Prime M) : ℕ → InfBranch1PrimeV × M
  | 0 => (.s, σ.init)
  | n + 1 =>
    let st := infB1PState K σ n
    let e := infB1PEdge K σ n st.1 st.2
    (infBranchingArena1Prime.toVertex e, σ.memUpdate n st.2 e)

/-- **Lemma `lem:infBranchingLB` (mean payoff and `TPsupinf`, $\mathcal{A}'_1$)**
(`main.tex:638-643`, `fig:LB-0b`): in the infinitely branching arena `infBranchingArena1Prime`,
Player 1 wins `MPsupg`, `MPsupge`, and `TPsupinf` from `s`, yet no strategy using a step counter
and arbitrary finite memory wins any of them. -/
theorem infBranching_lowerBound_mp_tpSupInf :
    InfBranch1PrimeV.s ∈ infBranchingArena1Prime.WinningRegion objMPsupGt ∧
    InfBranch1PrimeV.s ∈ infBranchingArena1Prime.WinningRegion objMPsupGe ∧
    InfBranch1PrimeV.s ∈ infBranchingArena1Prime.WinningRegion objTPsupInf ∧
    ∀ (M : Type*) [Finite M] (σ : StepCounterMemStrategy infBranchingArena1Prime M),
      ¬ (σ.toStrategy .s).IsWinning objMPsupGt ∧
      ¬ (σ.toStrategy .s).IsWinning objMPsupGe ∧
      ¬ (σ.toStrategy .s).IsWinning objTPsupInf := by
  rcases infB1P_p1_wins with ⟨σ₀, h1, h2, h3⟩
  refine ⟨(Arena.mem_winningRegion_iff _ _ _).2 ⟨σ₀, h1⟩,
    (Arena.mem_winningRegion_iff _ _ _).2 ⟨σ₀, h2⟩,
    (Arena.mem_winningRegion_iff _ _ _).2 ⟨σ₀, h3⟩, fun M _ σ => ?_⟩
  let replyVal (r : ℕ) (m : M) : ℕ :=
    match σ.choose .t rfl (2 * r + 1) m with
    | .reply j => j
    | _ => 0
  have hK_ex : ∀ r : ℕ, ∃ K : ℕ, ∀ m : M, replyVal r m ≤ K :=
    fun r => exists_nat_bound_of_finite (replyVal r)
  choose K hK using hK_ex
  let edgeAt (n : ℕ) : InfBranch1PrimeE :=
    infB1PEdge K σ n (infB1PState K σ n).1 (infB1PState K σ n).2
  have hedge_from : ∀ n,
      infBranchingArena1Prime.fromVertex (edgeAt n) = (infB1PState K σ n).1 := by
    intro n
    dsimp only [edgeAt, infB1PEdge]
    cases (infB1PState K σ n).1 with
    | s => rfl
    | t => exact σ.choose_valid .t rfl n (infB1PState K σ n).2
  let ρ : Play infBranchingArena1Prime .s :=
    { edges := ωSequence.mk edgeAt
      valid_zero := hedge_from 0
      valid_step := fun n => hedge_from (n + 1) }
  have hv_eq : ∀ n, ρ.vertex n = (infB1PState K σ n).1 := by
    intro n
    induction n with
    | zero => exact Play.vertex_zero ρ
    | succ n _ => rw [Play.vertex_succ]; rfl
  have hm_eq : ∀ n, σ.evalMem (ρ.take n) = (infB1PState K σ n).2 := by
    intro n
    induction n with
    | zero => rw [play_take_zero_eq_nil]; exact StepCounterMemStrategy.evalMem_nil σ .s
    | succ n ih =>
      rw [Play.take_succ, StepCounterMemStrategy.evalMem_snoc, Play.length_take, ih]; rfl
  have hcons : (σ.toStrategy .s).PlayConsistent ρ := by
    rw [Strategy.playConsistent_iff]
    intro n hp1
    rw [hv_eq] at hp1
    rw [StepCounterMemStrategy.toStrategy_choose, Play.length_take, hm_eq n]
    have htgt : (ρ.take n).target = (infB1PState K σ n).1 := by rw [Play.target_take, hv_eq]
    generalize_proofs hpf
    change edgeAt n = σ.choose (ρ.take n).target hpf n (infB1PState K σ n).2
    dsimp only [edgeAt, infB1PEdge]
    cases hv : (infB1PState K σ n).1 with
    | s => simp [infBranchingArena1Prime, hv] at hp1
    | t => exact (scMemStrategy_choose_congr σ (htgt.trans hv) hpf rfl n _).symm
  have hparity : ∀ r : ℕ,
      ρ.vertex (2 * r) = .s ∧
      ρ.vertex (2 * r + 1) = .t ∧
      tpPrefix ρ.col (2 * r) ≤ -(r : ℚ) ∧
      tpPrefix ρ.col (2 * r + 1) ≤ -((r + 1 : ℕ) : ℚ) := by
    intro r
    induction r with
    | zero =>
      have hv0 : ρ.vertex 0 = .s := Play.vertex_zero ρ
      have he0 : ρ.edges 0 = .challenge (K 0 + 1) := by
        change edgeAt 0 = _; dsimp only [edgeAt, infB1PEdge]; rw [← hv_eq 0, hv0]
      have hv1 : ρ.vertex 1 = .t := by rw [Play.vertex_succ, he0]; rfl
      have htp1 : tpPrefix ρ.col 1 = -((K 0 + 1 : ℕ) : ℚ) := by
        rw [tpPrefix_succ', tpPrefix_zero, Play.col_apply, he0]
        change 0 + -((K 0 + 1 : ℕ) : ℚ) = -((K 0 + 1 : ℕ) : ℚ); ring
      refine ⟨hv0, hv1, by simp [tpPrefix_zero], ?_⟩
      rw [htp1]; have hK0 : (0 : ℚ) ≤ (K 0 : ℚ) := Nat.cast_nonneg _; push_cast; linarith
    | succ r ih =>
      rcases ih with ⟨hvs, hvt, htpe, _⟩
      have he_r : ρ.edges (2 * r) = .challenge (K r + 1) := by
        change edgeAt (2 * r) = _; dsimp only [edgeAt, infB1PEdge]
        rw [← hv_eq (2 * r), hvs]; simp
      have he_t : ρ.edges (2 * r + 1) =
          σ.choose .t rfl (2 * r + 1) (infB1PState K σ (2 * r + 1)).2 := by
        change edgeAt (2 * r + 1) = _; dsimp only [edgeAt, infB1PEdge]
        rw [← hv_eq (2 * r + 1), hvt]
      obtain ⟨j, hj⟩ := infB1P_reply_of_from_t (e := ρ.edges (2 * r + 1))
        (by rw [ρ.fromVertex_edges, hvt])
      have hjK : j ≤ K r := by
        have hr : replyVal r (infB1PState K σ (2 * r + 1)).2 = j := by
          dsimp only [replyVal]; rw [← he_t, hj]
        rw [← hr]; exact hK r _
      have hidx : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      have hvs' : ρ.vertex (2 * (r + 1)) = .s := by rw [hidx, Play.vertex_succ, hj]; rfl
      have htpe' : tpPrefix ρ.col (2 * (r + 1)) ≤ -((r + 1 : ℕ) : ℚ) := by
        rw [hidx, tpPrefix_succ', tpPrefix_succ', Play.col_apply, Play.col_apply, he_r, hj]
        have hjq : (j : ℚ) ≤ (K r : ℚ) := by exact_mod_cast hjK
        change tpPrefix ρ.col (2 * r) + -((K r + 1 : ℕ) : ℚ) + (j : ℚ) ≤ -((r + 1 : ℕ) : ℚ)
        push_cast; linarith
      have he_r1 : ρ.edges (2 * (r + 1)) = .challenge (K (r + 1) + 1) := by
        change edgeAt (2 * (r + 1)) = _; dsimp only [edgeAt, infB1PEdge]
        rw [← hv_eq (2 * (r + 1)), hvs']; simp
      have hvt' : ρ.vertex (2 * (r + 1) + 1) = .t := by rw [Play.vertex_succ, he_r1]; rfl
      have htpo' : tpPrefix ρ.col (2 * (r + 1) + 1) ≤ -((r + 2 : ℕ) : ℚ) := by
        rw [tpPrefix_succ', Play.col_apply, he_r1]
        have hK0 : (0 : ℚ) ≤ (K (r + 1) : ℚ) := Nat.cast_nonneg _
        change tpPrefix ρ.col (2 * (r + 1)) + -((K (r + 1) + 1 : ℕ) : ℚ) ≤ -((r + 2 : ℕ) : ℚ)
        push_cast at htpe' ⊢; linarith
      exact ⟨hvs', hvt', htpe', htpo'⟩
  have htp_half : ∀ n ≥ 1, tpPrefix ρ.col n ≤ -((n : ℚ) / 2) := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
    · have hle := (hparity r).2.2.1
      push_cast; linarith
    · have hle := (hparity r).2.2.2
      push_cast at hle ⊢; linarith
  have hnot_mpGe : ρ.col ∉ objMPsupGe := by
    intro hmp
    rw [mem_objMPsupGe_iff] at hmp
    have hmem := hmp 3 (by omega) 1 le_rfl
    rw [mem_objMPsupGeOpen_iff] at hmem
    rcases hmem with ⟨j, hj1, hmp_j⟩
    have hjpos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
    rw [mpPrefix_eq, le_div_iff₀ hjpos] at hmp_j
    have hle := htp_half j hj1
    nlinarith
  have hnot_mpGt : ρ.col ∉ objMPsupGt := fun h => hnot_mpGe (by
    rw [mem_objMPsupGt] at h; rw [mem_objMPsupGe]; exact le_of_lt h)
  have hnot_tpInf : ρ.col ∉ objTPsupInf := by
    intro hinf
    rw [mem_objTPsupInf_iff] at hinf
    have hmem := hinf 1 le_rfl 1 le_rfl
    rw [mem_objTPsupInfOpen_iff] at hmem
    rcases hmem with ⟨j, hj1, htp_j⟩
    have hle := htp_half j hj1
    have hjpos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
    linarith
  exact ⟨fun hw => hnot_mpGt ((Strategy.isWinning_iff _ _).1 hw ρ hcons),
    fun hw => hnot_mpGe ((Strategy.isWinning_iff _ _).1 hw ρ hcons),
    fun hw => hnot_tpInf ((Strategy.isWinning_iff _ _).1 hw ρ hcons)⟩

end Papers.arxiv_2406_17482
