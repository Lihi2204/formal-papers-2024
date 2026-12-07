module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.LinkedEmbedding
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.FineGrained.Sparsification
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic and Single-Seed Randomized `3SAT-3` Sparsification

This module derives the clause-count lower bounds for `ThreeSATThree` used by Theorem 1.1
(`fact:density-makes-hard`), Theorem A.6 (`fact:density-makes-hard-decision`), and Theorem 3.8
(`thm:hardness-eth`) under standard Lean axioms:
* `eth_not_decidableInExpTime_threeSATThree`: assuming `ETH`, there exists `δ > 0` such that
  `ThreeSATThree` is not decidable in time `2^(δ * m) * poly(L)`.
* `reth_not_solvesWithErrorInExpTime_threeSATThree`: assuming `rETH`, there exists `δ > 0` such
  that `ThreeSATThree` has no `ErrorModel.rp` solver in time `2^(δ * m) * poly(L)`, proved via
  single-seed Impagliazzo–Paturi–Zane sparsification reusing one random seed across all leaves
  (exploiting zero false positives of `ErrorModel.rp`).
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification
open Turing Turing.MultiTapeTM Finset
open ClauseSet.Sparsification (threshold base one_le_threshold BranchingRule)
open scoped BigOperators

/-! ### Section 1: Clause-Count Reduction from `ThreeSAT` to `ThreeSATThree` -/

section ThreeSATThreeTransfer

private theorem length_vars_le_three_mul (φ : CNF ℕ) (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    φ.vars.length ≤ 3 * φ.length := by
  induction φ with
  | nil => simp [CNF.vars]
  | cons c rest ih =>
    have hc := hφ c List.mem_cons_self
    have hr := ih fun d hd => hφ d (List.mem_cons_of_mem c hd)
    simp only [CNF.vars, List.flatten_cons, List.map_append, List.length_append,
      List.length_map, List.length_cons] at hr ⊢
    omega

private theorem length_toThreeSATThree_le (φ : CNF ℕ) :
    (toThreeSATThree φ).length ≤ 4 * φ.length + 1 := by
  by_cases hw : ∀ c ∈ φ, c.length ≤ 3
  · rw [length_toThreeSATThree φ hw]
    have := length_vars_le_three_mul φ hw
    omega
  · have hfalse : (φ.all fun c => decide (c.length ≤ 3)) = false := by
      rw [Bool.eq_false_iff]
      intro h; exact hw (by simpa using h)
    simp [toThreeSATThree, hfalse]

/-- Assuming `ETH`, there exists `δ > 0` such that `ThreeSATThree` is not decidable within time
`2 ^ (δ * m) * poly(L)` in the clause count `m = φ.length`. -/
theorem eth_not_decidableInExpTime_threeSATThree (hETH : ETH) :
    ∃ δ : ℝ, 0 < δ ∧ ¬ DecidableInExpTime ThreeSATThree encCNF List.length δ := by
  have hnot := ETH_iff_not_decidableInSubexpTime_length.mp hETH
  simp only [DecidableInSubexpTime, not_forall] at hnot
  obtain ⟨δ₀, hδ₀_pos, hδ₀_not⟩ := hnot
  refine ⟨δ₀ / 5, by positivity, fun h33 => hδ₀_not ?_⟩
  have hP33 : SolvesPromiseInExpTime (PromiseProblem.ofSet ThreeSATThree) encCNF
      List.length (δ₀ / 5) := solvesPromiseInExpTime_ofSet_iff.mpr h33
  have hP3 : SolvesPromiseInExpTime (PromiseProblem.ofSet ThreeSAT) encCNF List.length
      ((4 : ℕ) * (δ₀ / 5)) :=
    hP33.of_promiseReduction computableInPolyTime_toThreeSATThree
      (fun φ hφ => (mem_ThreeSATThree_toThreeSATThree_iff φ).mpr hφ)
      (fun φ hφ hmem => (show φ ∉ ThreeSAT from hφ)
        ((mem_ThreeSATThree_toThreeSATThree_iff φ).mp hmem))
      (c := 4) (fun φ => by have := length_toThreeSATThree_le φ; omega) (by positivity)
  have hmono : SolvesPromiseInExpTime (PromiseProblem.ofSet ThreeSAT) encCNF List.length δ₀ :=
    hP3.mono (by norm_num; linarith)
  exact solvesPromiseInExpTime_ofSet_iff.mp hmono

end ThreeSATThreeTransfer

/-! ### Section 2: Single-Seed Randomized Sparsification for `ErrorModel.rp` -/

section RandSparsification

private abbrev encState : Sparsify.State ↪ List Bool := encPair (encList encCNF) encBool

private abbrev rule3 {α : ℕ} (hα : 1 ≤ α) :
    BranchingRule (threshold 3 α) ℕ {ψ : CNF ℕ // Normalized 3 ψ} :=
  CNF.Sparsification.rule (one_le_threshold (by decide : 1 ≤ 3) hα) 3

private theorem normalized_root3 (φ : CNF ℕ) : Normalized 3 (Sparsify.root 3 φ) := by
  unfold Sparsify.root
  split_ifs with h
  · simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact normalized_normalize fun C hC => h C hC
  · exact ⟨by simp, by simp, by simp, by simp [CNF.toClauseSet, ClauseSet.Sparsification.Reduced]⟩

private def rootState3 (φ : CNF ℕ) : {ψ : CNF ℕ // Normalized 3 ψ} :=
  ⟨Sparsify.root 3 φ, normalized_root3 φ⟩

private theorem exists_of_mem_root3 {φ : CNF ℕ} {C : Clause ℕ} (hC : C ∈ Sparsify.root 3 φ) :
    ∃ D ∈ φ, C.toFinset = D.toFinset := by
  unfold Sparsify.root at hC
  split_ifs at hC
  · have hsub : List.Sublist (normalize φ) (φ.map dedup) :=
      (reduce_sublist _).trans (dedupClauses_sublist _)
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp (hsub.subset hC)
    exact ⟨D, hD, toFinset_dedup D⟩
  · simp at hC

private theorem length_root3_le (φ : CNF ℕ) : (Sparsify.root 3 φ).length ≤ φ.length := by
  unfold Sparsify.root
  split_ifs
  · exact ((reduce_sublist _).trans (dedupClauses_sublist _)).length_le.trans
      (List.length_map _).le
  · exact Nat.zero_le _

private theorem mem_vars_of_mem_root3 {φ : CNF ℕ} :
    ∀ C ∈ (Sparsify.root 3 φ).toClauseSet, ∀ l ∈ C, l.1 ∈ φ.vars.toFinset := by
  intro C hC l hl
  obtain ⟨C', hC', rfl⟩ := mem_toClauseSet.mp hC
  obtain ⟨D, hD, hDeq⟩ := exists_of_mem_root3 hC'
  rw [hDeq, List.mem_toFinset] at hl
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, hl⟩, rfl⟩)

private def nodeBound3 (α : ℕ) (φ : CNF ℕ) : ℕ :=
  (φ.length + φ.numVars * (3 * base 3 α ^ 6)) *
    (2 * (3 * (2 * (encCNF φ).length + 1)) + 1)

private def stateBound3 (α : ℕ) (φ : CNF ℕ) : ℕ :=
  2 * ((φ.numVars * (3 * base 3 α ^ 6) + 1) * (2 * nodeBound3 α φ + 1)) + 2

private theorem step3_map {α : ℕ} (hα : 1 ≤ α) (g : CNF ℕ → Bool)
    (stk : List {ψ : CNF ℕ // Normalized 3 ψ}) (acc : Bool) :
    Sparsify.step 3 α g (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        ((rule3 hα).tree.searchStep (fun acc t => acc || g t.1) (stk, acc)) := by
  cases stk with
  | nil => rfl
  | cons s rest =>
    have hiff := isSparse_eq_true_iff (one_le_threshold (by decide : 1 ≤ 3) hα) s.2
    by_cases hs : ClauseSet.Sparsification.Sparse (threshold 3 α) s.1.toClauseSet
    · have hs' : isSparse (threshold 3 α) 3 s.1 = true := hiff.mpr hs
      simp [Sparsify.step, Cslib.BinaryBranching.searchStep, BranchingRule.tree, hs, hs', rule3,
        CNF.Sparsification.rule]
    · have hs' : isSparse (threshold 3 α) 3 s.1 = false := by
        simpa using fun h => hs (hiff.mp h)
      simp [Sparsify.step, Cslib.BinaryBranching.searchStep, BranchingRule.tree, hs, hs', rule3,
        CNF.Sparsification.rule]

private theorem iterate_step3_map {α : ℕ} (hα : 1 ≤ α) (g : CNF ℕ → Bool) (n : ℕ)
    (stk : List {ψ : CNF ℕ // Normalized 3 ψ}) (acc : Bool) :
    (Sparsify.step 3 α g)^[n] (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        (((rule3 hα).tree.searchStep (fun acc t => acc || g t.1))^[n] (stk, acc)) := by
  induction n generalizing stk acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step3_map hα]
    obtain ⟨stk', acc'⟩ := (rule3 hα).tree.searchStep (fun acc t => acc || g t.1) (stk, acc)
    exact ih stk' acc'

private theorem iterate_step3_nil (α : ℕ) (g : CNF ℕ → Bool) (n : ℕ) (acc : Bool) :
    (Sparsify.step 3 α g)^[n] ([], acc) = ([], acc) :=
  Function.iterate_fixed rfl n

private theorem exists_of_mem_walk3 {α : ℕ} (hα : 1 ≤ α) {φ : CNF ℕ} {w : List Bool}
    (hw : (rule3 hα).tree.IsNodeWord (rootState3 φ) w) {C : Clause ℕ}
    (hC : C ∈ ((rule3 hα).tree.walk (rootState3 φ) w).1) :
    ∃ D ∈ φ, C.toFinset ⊆ D.toFinset := by
  obtain ⟨D', hD', hCD'⟩ := BranchingRule.refines_walk
    (one_le_threshold (by decide : 1 ≤ 3) hα) hw C.toFinset (mem_toClauseSet.mpr ⟨C, hC, rfl⟩)
  obtain ⟨D'', hD'', rfl⟩ := mem_toClauseSet.mp hD'
  obtain ⟨D, hD, hDeq⟩ := exists_of_mem_root3 hD''
  exact ⟨D, hD, hDeq ▸ hCD'⟩

private theorem length_walk3_le {α : ℕ} (hα : 1 ≤ α) {φ : CNF ℕ} {w : List Bool}
    (hw : (rule3 hα).tree.IsNodeWord (rootState3 φ) w) :
    ((rule3 hα).tree.walk (rootState3 φ) w).1.length ≤
      φ.length + φ.numVars * (3 * base 3 α ^ 6) := by
  have h : (((rule3 hα).tree.walk (rootState3 φ) w).1.toClauseSet).card ≤
      (rootState3 φ).1.toClauseSet.card + φ.vars.toFinset.card * (3 * base 3 α ^ 6) :=
    BranchingRule.card_walk_le (by decide : 1 ≤ 3) hα (rootState3 φ).2.reduced
      (rootState3 φ).2.card_le φ.vars.toFinset mem_vars_of_mem_root3 hw
  rw [Normalized.card_toClauseSet ((rule3 hα).tree.walk (rootState3 φ) w).2] at h
  refine h.trans (Nat.add_le_add_right ?_ _)
  rw [Normalized.card_toClauseSet (rootState3 φ).2]
  exact length_root3_le φ

private theorem length_walk3_le_of_isSparse {α : ℕ} (hα : 1 ≤ α) {φ : CNF ℕ} {w : List Bool}
    (hw : (rule3 hα).tree.IsNodeWord (rootState3 φ) w)
    (hs : isSparse (threshold 3 α) 3 ((rule3 hα).tree.walk (rootState3 φ) w).1 = true) :
    ((rule3 hα).tree.walk (rootState3 φ) w).1.length ≤ Sparsify.occBound 3 α * φ.numVars + 1 := by
  set ψ := (rule3 hα).tree.walk (rootState3 φ) w
  have hsparse := (isSparse_eq_true_iff (one_le_threshold (by decide : 1 ≤ 3) hα) ψ.2).mp hs
  rw [← Normalized.card_toClauseSet ψ.2]
  refine ClauseSet.Sparsification.card_le_of_sparse (one_le_threshold (by decide : 1 ≤ 3) hα)
    hsparse ψ.2.card_le φ.vars.toFinset fun C' hC' l hl => ?_
  obtain ⟨C, hC, rfl⟩ := mem_toClauseSet.mp hC'
  obtain ⟨D, hD, hCD⟩ := exists_of_mem_walk3 hα hw hC
  have hl' := List.mem_toFinset.mp (hCD hl)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, hl'⟩, rfl⟩)

private theorem length_le_of_mem_walk3 {α : ℕ} (hα : 1 ≤ α) {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ 3) {w : List Bool}
    (hw : (rule3 hα).tree.IsNodeWord (rootState3 φ) w) {C : Clause ℕ}
    (hC : C ∈ ((rule3 hα).tree.walk (rootState3 φ) w).1) : C.length ≤ 3 := by
  obtain ⟨D, hD, hCD⟩ := exists_of_mem_walk3 hα hw hC
  rw [← List.toFinset_card_of_nodup (((rule3 hα).tree.walk (rootState3 φ) w).2.nodup C hC)]
  exact (Finset.card_le_card hCD).trans ((List.toFinset_card_le D).trans (hφ D hD))

private theorem length_encCNF_walk3_le {α : ℕ} (hα : 1 ≤ α) {φ : CNF ℕ} {w : List Bool}
    (hw : (rule3 hα).tree.IsNodeWord (rootState3 φ) w) :
    (encCNF ((rule3 hα).tree.walk (rootState3 φ) w).1).length ≤ nodeBound3 α φ := by
  set ψ := (rule3 hα).tree.walk (rootState3 φ) w
  refine (length_encList_le _ ψ.1 (b := 3 * (2 * (encCNF φ).length + 1)) fun C hC => ?_).trans
    (Nat.mul_le_mul_right _ (length_walk3_le hα hw))
  refine (length_encList_le _ C (b := (encCNF φ).length) fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ (ψ.2.length_le C hC))
  obtain ⟨D, hD, hCD⟩ := exists_of_mem_walk3 hα hw hC
  exact (length_le_encList_of_mem _ (List.mem_toFinset.mp (hCD (List.mem_toFinset.mpr hl)))).trans
    (length_le_encList_of_mem _ hD)

private theorem length_encState3_le {α : ℕ} (hα : 1 ≤ α) {φ : CNF ℕ}
    {stk : List {ψ : CNF ℕ // Normalized 3 ψ}} {acc : Bool}
    (hstk : stk.length ≤ φ.numVars * (3 * base 3 α ^ 6) + 1)
    (hmem : ∀ t ∈ stk, ∃ w, (rule3 hα).tree.IsNodeWord (rootState3 φ) w ∧
      (rule3 hα).tree.walk (rootState3 φ) w = t) :
    (encState (stk.map Subtype.val, acc)).length ≤ stateBound3 α φ := by
  have h := length_encList_le encCNF (stk.map Subtype.val) (b := nodeBound3 α φ) fun ψ hψ => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
    obtain ⟨w, hw, rfl⟩ := hmem t ht
    exact length_encCNF_walk3_le hα hw
  rw [List.length_map] at h
  have h' := h.trans (Nat.mul_le_mul_right _ hstk)
  simp only [encState, length_encPair, encBool_apply, List.length_singleton, stateBound3]
  omega

private theorem iterate_step3 {α M : ℕ} (hα : 1 ≤ α) (hM : Sparsify.LeafBound 3 α M)
    (g : CNF ℕ → Bool) (φ : CNF ℕ) :
    ((Sparsify.step 3 α g)^[Sparsify.rounds M φ] ([Sparsify.root 3 φ], false)).1 = [] ∧
    (((Sparsify.step 3 α g)^[Sparsify.rounds M φ] ([Sparsify.root 3 φ], false)).2 = true ↔
      ∃ w, (rule3 hα).tree.IsLeafWord (rootState3 φ) w ∧
        g ((rule3 hα).tree.walk (rootState3 φ) w).1 = true) ∧
    ∀ i, ∃ (stk : List {ψ : CNF ℕ // Normalized 3 ψ}) (acc : Bool),
      (Sparsify.step 3 α g)^[i] ([Sparsify.root 3 φ], false) = (stk.map Subtype.val, acc) ∧
      stk.length ≤ φ.numVars * (3 * base 3 α ^ 6) + 1 ∧
      ∀ t ∈ stk, ∃ w, (rule3 hα).tree.IsNodeWord (rootState3 φ) w ∧
        (rule3 hα).tree.walk (rootState3 φ) w = t := by
  classical
  set R := rule3 hα
  set s₀ := rootState3 φ
  have hlen : ∀ w, R.tree.IsLeafWord s₀ w → w.length ≤ φ.numVars * (3 * base 3 α ^ 6) :=
    fun w hw => BranchingRule.length_le_of_isLeafWord (by decide : 1 ≤ 3) hα s₀.2.reduced
      s₀.2.card_le φ.vars.toFinset mem_vars_of_mem_root3 hw
  obtain ⟨L, hnd, hL, N, hN, h⟩ := R.tree.exists_iterate_searchStep
    (BranchingRule.tree_terminating (one_le_threshold (by decide : 1 ≤ 3) hα))
    (fun acc t => acc || g t.1) s₀ hlen
  have hLcard : L.length ≤ 2 ^ (φ.numVars / M + 1) := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (BranchingRule.card_le_of_isLeafWord (by decide : 1 ≤ 3) hα s₀.2.reduced s₀.2.card_le
      φ.vars.toFinset mem_vars_of_mem_root3 L.toFinset
      fun w hw => (hL w).mp (List.mem_toFinset.mp hw)).trans (hM φ.numVars)
  have hNr : N ≤ Sparsify.rounds M φ := by
    rw [Sparsify.rounds, CNF.length_distinctVars]
    have : 2 ^ (φ.numVars / M + 2) = 2 * 2 ^ (φ.numVars / M + 1) := by rw [pow_succ']
    omega
  have hinit : ([Sparsify.root 3 φ], false) = ([s₀].map Subtype.val, false) := rfl
  obtain ⟨hfin, hmid⟩ := h [] false
  have hacc : (L.map (R.tree.walk s₀)).foldl (fun acc t => acc || g t.1) false =
      decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).1 = true) := by
    rw [List.foldl_or_eq, Bool.false_or, List.any_map, Bool.eq_iff_iff, List.any_eq_true,
      decide_eq_true_iff]
    simp only [hL, Function.comp_apply]
  have hN' : (Sparsify.step 3 α g)^[N] ([Sparsify.root 3 φ], false) =
      ([], decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).1 = true)) := by
    rw [hinit, iterate_step3_map hα, hfin, hacc]; simp
  have hR' : (Sparsify.step 3 α g)^[Sparsify.rounds M φ] ([Sparsify.root 3 φ], false) =
      ([], decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).1 = true)) := by
    rw [show Sparsify.rounds M φ = (Sparsify.rounds M φ - N) + N by omega,
      Function.iterate_add_apply, hN', iterate_step3_nil]
  refine ⟨by rw [hR'], by rw [hR']; simp, fun i => ?_⟩
  · by_cases hi : i ≤ N
    · obtain ⟨stk, L', _, heq, hstk, hmem⟩ := hmid i hi
      refine ⟨stk, (L'.map (R.tree.walk s₀)).foldl (fun acc t => acc || g t.1) false, ?_, hstk,
        fun t ht => ?_⟩
      · rw [hinit, iterate_step3_map hα, heq]; simp
      · obtain ⟨w, hw, _, rfl⟩ := hmem t ht; exact ⟨w, hw, rfl⟩
    · refine ⟨[], decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).1 = true), ?_,
        by simp, by simp⟩
      rw [show i = (i - N) + N by omega, Function.iterate_add_apply, hN', iterate_step3_nil]
      rfl

private theorem computableInPolyTime_pow_add_one (m : ℕ) :
    ComputableInPolyTime (fun L : ℕ => (L + 1) ^ m) encUnary encUnary := by
  induction m with
  | zero =>
    exact (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1).of_enc_eq
      fun _ => by simp
  | succ m ih =>
    have h1 : ComputableInPolyTime (fun L : ℕ => L + 1) encUnary encUnary := by fun_prop
    exact (ComputableInPolyTime.unary_mul' ih h1).of_enc_eq fun L => by rw [pow_succ]

private theorem card_reject_take_le {α : Type} (V : α × List Bool → Bool) (a : α)
    {ℓ B : ℕ} (hle : ℓ ≤ B) :
    ((Finset.univ : Finset (Fin B → Bool)).filter fun x =>
      V (a, (List.ofFn x).take ℓ) = false).card =
      acceptCount (fun p => !V p) a ℓ * 2 ^ (B - ℓ) := by
  have hsum : ℓ + (B - ℓ) = B := Nat.add_sub_of_le hle
  let e : (Fin B → Bool) ≃ (Fin ℓ → Bool) × (Fin (B - ℓ) → Bool) :=
    (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hsum)).symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin ℓ) (Fin (B - ℓ)) Bool)
  have htake (x : Fin B → Bool) :
      (List.ofFn x).take ℓ = List.ofFn (e x).1 := by
    refine List.ext_getElem (by simp [hle]) fun i hi _ => ?_
    have hi_ℓ : i < ℓ := by simpa [hle] using hi
    simp only [List.getElem_take, List.getElem_ofFn, e, Equiv.trans_apply,
      Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.arrowCongr_apply, Equiv.symm_symm]
    rfl
  let S : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u => (!V (a, List.ofFn u)) = true
  have hcard_S : S.card = acceptCount (fun p => !V p) a ℓ := rfl
  have hbij : ((Finset.univ : Finset (Fin B → Bool)).filter fun x =>
      V (a, (List.ofFn x).take ℓ) = false).card =
      (S ×ˢ (Finset.univ : Finset (Fin (B - ℓ) → Bool))).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun x₁ _ x₂ _ h => e.injective h) ?_
    · intro x hx
      have hfx := (Finset.mem_filter.mp hx).2
      rw [htake x] at hfx
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfx]⟩, Finset.mem_univ _⟩
    · intro y hy
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
      rw [htake (e.symm y), e.apply_symm_apply]
      have hy1 := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      simpa using hy1
  rw [hbij, Finset.card_product, hcard_S, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private theorem computableInO_space_eq_time {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S) : ComputableInO f encIn encOut T T := by
  obtain ⟨c, hf, _⟩ := h
  obtain ⟨k, hf'⟩ := hf.exists_space_linear
  exact .of_bounds hf' ((k + 1) * (c + 1))
    (fun a => Nat.mul_le_mul_right (T a + 1) (by nlinarith : c ≤ (k + 1) * (c + 1)))
    (fun a => by nlinarith)
    (fun a => by have := hf.length_le a; nlinarith)

private theorem computableInO_budgetB {M C_B e dMul dUniv wMul : ℕ}
    (hM_pos : 1 ≤ M) (hdMul_le : dMul ≤ dUniv) (hdUniv_pos : 1 ≤ dUniv)
    (hMulDeg : ComputableInDegree (fun p : ℕ × ℕ => p.1 * p.2)
      (encPair encUnary encUnary) encUnary dMul wMul) :
    ∃ TB SB : CNF ℕ → ℕ,
      ComputableInO
        (fun φ : CNF ℕ => pow2Unary (φ.distinctVars.length / M + 2) *
          (C_B * ((encCNF φ).length + 1) ^ (2 * e)))
        encCNF encUnary TB SB ∧
      ∃ cB eB : ℕ, ∀ φ, (TB φ : ℝ) ≤
        cB * (2 ^ (((dUniv : ℝ) / M) * φ.numVars) * ((encCNF φ).length + 1) ^ eB) + cB := by
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hExpPoly : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length / M + 2)
      encCNF encNat := by
    have hdv : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
      SAT.computableInPolyTime_distinctVars
    have hlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
      (ComputableInPolyTime.length encNat).comp hdv
    have hdiv : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length / M) encCNF encUnary :=
      ComputableInPolyTime.unary_div' hlen (ComputableInPolyTime.const M)
    have hadd : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length / M + 2)
        encCNF encUnary := by fun_prop
    exact ComputableInPolyTime.unary_to_binary.comp hadd
  have hPolyFactor : ComputableInPolyTime
      (fun φ : CNF ℕ => C_B * ((encCNF φ).length + 1) ^ (2 * e)) encCNF encUnary := by
    have hlen : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length) encCNF encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_enc_eq .id' fun _ => rfl)
    have hpow := (computableInPolyTime_pow_add_one (2 * e)).comp hlen
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C_B) hpow
  obtain ⟨dE, _, hExpDeg⟩ := hExpPoly.exists_degree
  obtain ⟨dF, _, hFacDeg⟩ := hPolyFactor.exists_degree
  have hBO_raw := hMulDeg.inO.comp ((computableInO_pow2Unary.comp hExpDeg.inO).prod hFacDeg.inO)
  refine ⟨_, _, hBO_raw.of_enc_eq fun _ => rfl, ?_⟩
  set eB := dE + dF + 2 * e * dMul + 3
  set K_B := (8 + 2 * C_B + 10) ^ dMul + 20 * 2 ^ 2 * 4 ^ 3 + 20
  refine ⟨K_B * 4 ^ dMul + 10, eB, fun φ => ?_⟩
  set L := (encCNF φ).length
  set N := φ.numVars
  have hNL : N ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hExp_le : φ.distinctVars.length / M + 2 ≤ L + 2 := by
    rw [CNF.length_distinctVars]
    have hdiv : N / M ≤ N := Nat.div_le_self N M
    change N / M + 2 ≤ L + 2
    omega
  have hpow_le : pow2Unary (φ.distinctVars.length / M + 2) ≤ 4 * 2 ^ (N / M) := by
    rw [pow2Unary_eq, CNF.length_distinctVars, pow_add]
    change 2 ^ (N / M) * 2 ^ 2 ≤ 4 * 2 ^ (N / M)
    have : 2 ^ (N / M) * 2 ^ 2 = 4 * 2 ^ (N / M) := by ring
    omega
  have hpair_le : (encPair encUnary encUnary
      (pow2Unary (φ.distinctVars.length / M + 2), C_B * (L + 1) ^ (2 * e))).length + 1 ≤
      (8 + 2 * C_B + 10) * 2 ^ (N / M) * (L + 1) ^ (2 * e) := by
    rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
      List.length_replicate]
    dsimp only
    have h1 : 1 ≤ 2 ^ (N / M) := Nat.one_le_two_pow
    have h2 : 1 ≤ (L + 1) ^ (2 * e) := Nat.one_le_pow _ _ hL1
    have h1a : 2 * pow2Unary (φ.distinctVars.length / M + 2) ≤ 8 * 2 ^ (N / M) := by omega
    have h1b : 8 * 2 ^ (N / M) ≤ 8 * 2 ^ (N / M) * (L + 1) ^ (2 * e) :=
      Nat.le_mul_of_pos_right _ h2
    have h2b : C_B * (L + 1) ^ (2 * e) ≤ C_B * 2 ^ (N / M) * (L + 1) ^ (2 * e) := by
      have := Nat.mul_le_mul_right ((L + 1) ^ (2 * e)) (Nat.le_mul_of_pos_right C_B h1)
      simpa [Nat.mul_assoc] using this
    have h3b : 1 ≤ 2 ^ (N / M) * (L + 1) ^ (2 * e) := Nat.mul_pos h1 h2
    have hdist : (8 + 2 * C_B + 10) * 2 ^ (N / M) * (L + 1) ^ (2 * e) =
        8 * 2 ^ (N / M) * (L + 1) ^ (2 * e) +
        2 * (C_B * 2 ^ (N / M) * (L + 1) ^ (2 * e)) +
        10 * (2 ^ (N / M) * (L + 1) ^ (2 * e)) := by ring
    omega
  have hmul_term : ((encPair encUnary encUnary
      (pow2Unary (φ.distinctVars.length / M + 2), C_B * (L + 1) ^ (2 * e))).length + 1) ^ dMul ≤
      (8 + 2 * C_B + 10) ^ dMul * (2 ^ (N / M)) ^ dMul * (L + 1) ^ (2 * e * dMul) := by
    calc _ ≤ ((8 + 2 * C_B + 10) * 2 ^ (N / M) * (L + 1) ^ (2 * e)) ^ dMul :=
          Nat.pow_le_pow_left hpair_le dMul
      _ = (8 + 2 * C_B + 10) ^ dMul * (2 ^ (N / M)) ^ dMul * (L + 1) ^ (2 * e * dMul) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul (L + 1)]
  have h2_le_dU : (2 ^ (N / M)) ^ dMul ≤ (2 ^ (N / M)) ^ dUniv :=
    Nat.pow_le_pow_right Nat.one_le_two_pow hdMul_le
  have h2_1_le : 2 ^ (N / M) ≤ (2 ^ (N / M)) ^ dUniv := Nat.le_self_pow (by omega) _
  have h1_le_dU : 1 ≤ (2 ^ (N / M)) ^ dUniv := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have h2_real : (((2 ^ (N / M)) ^ dUniv : ℕ) : ℝ) ≤ 2 ^ (((dUniv : ℝ) / M) * N) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
    have := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg dUniv)
    linarith [show ((dUniv : ℝ) / M) * N = (N : ℝ) / M * dUniv by ring]
  have hE1 : (L + 1) ^ (2 * e * dMul) ≤ (L + 1) ^ eB := Nat.pow_le_pow_right hL1 (by omega)
  have hE2 : (L + 1) ^ dE ≤ (L + 1) ^ eB := Nat.pow_le_pow_right hL1 (by omega)
  have hE3 : (L + 1) ^ dF ≤ (L + 1) ^ eB := Nat.pow_le_pow_right hL1 (by omega)
  have hE4 : (L + 1) ^ 3 ≤ (L + 1) ^ eB := Nat.pow_le_pow_right hL1 (by omega)
  have hExp3 : (φ.distinctVars.length / M + 2 + 1) ^ 3 ≤ 4 ^ 3 * (L + 1) ^ 3 := by
    calc (φ.distinctVars.length / M + 2 + 1) ^ 3 ≤ (4 * (L + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = 4 ^ 3 * (L + 1) ^ 3 := by rw [Nat.mul_pow]
  have hNat : ((encPair encUnary encUnary
        (pow2Unary (φ.distinctVars.length / M + 2), C_B * (L + 1) ^ (2 * e))).length + 1) ^ dMul +
      (((L + 1) ^ dE +
        ((φ.distinctVars.length / M + 2 + 1) ^ 3 * 2 ^ (φ.distinctVars.length / M + 2) +
          (φ.distinctVars.length / M + 2 + 1) ^ 3)) + (L + 1) ^ dF) ≤
      (K_B * 4 ^ dMul + 10) * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) := by
    have ht1 : (8 + 2 * C_B + 10) ^ dMul * (2 ^ (N / M)) ^ dMul * (L + 1) ^ (2 * e * dMul) ≤
        (8 + 2 * C_B + 10) ^ dMul * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2_le_dU) hE1
    have ht2 : (φ.distinctVars.length / M + 2 + 1) ^ 3 * 2 ^ (φ.distinctVars.length / M + 2) ≤
        4 * 4 ^ 3 * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) := by
      have hpow_le' : 2 ^ (φ.distinctVars.length / M + 2) ≤ 4 * 2 ^ (N / M) := by
        rw [← pow2Unary_eq]; exact hpow_le
      have h1 := Nat.mul_le_mul hExp3 hpow_le'
      have h2 : 4 ^ 3 * (L + 1) ^ 3 * (4 * 2 ^ (N / M)) =
          4 * 4 ^ 3 * (2 ^ (N / M) * (L + 1) ^ 3) := by ring
      rw [h2] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2_1_le hE4))
    have ht3 : (φ.distinctVars.length / M + 2 + 1) ^ 3 ≤
        4 ^ 3 * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) := by
      have := hExp3.trans (Nat.mul_le_mul_left _ hE4)
      exact this.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    have ht4 : (L + 1) ^ dE ≤ (2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB :=
      hE2.trans (Nat.le_mul_of_pos_left _ (by omega))
    have ht5 : (L + 1) ^ dF ≤ (2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB :=
      hE3.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h4d : 1 ≤ 4 ^ dMul := Nat.one_le_pow _ _ (by decide)
    have hKB_ge : (8 + 2 * C_B + 10) ^ dMul + 4 * 4 ^ 3 + 4 ^ 3 + 2 ≤ K_B * 4 ^ dMul + 10 := by
      have hle : K_B ≤ K_B * 4 ^ dMul := Nat.le_mul_of_pos_right K_B h4d
      dsimp only [K_B] at hle ⊢; omega
    have hprod : ((8 + 2 * C_B + 10) ^ dMul + 4 * 4 ^ 3 + 4 ^ 3 + 2) *
        ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) ≤
        (K_B * 4 ^ dMul + 10) * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) :=
      Nat.mul_le_mul_right _ hKB_ge
    have hdist : ((8 + 2 * C_B + 10) ^ dMul + 4 * 4 ^ 3 + 4 ^ 3 + 2) *
        ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) =
        (8 + 2 * C_B + 10) ^ dMul * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) +
        4 * 4 ^ 3 * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) +
        4 ^ 3 * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) +
        2 * ((2 ^ (N / M)) ^ dUniv * (L + 1) ^ eB) := by ring
    omega
  have hNatR : ((((encPair encUnary encUnary
        (pow2Unary (φ.distinctVars.length / M + 2), C_B * (L + 1) ^ (2 * e))).length + 1) ^ dMul +
      (((L + 1) ^ dE +
        ((φ.distinctVars.length / M + 2 + 1) ^ 3 * 2 ^ (φ.distinctVars.length / M + 2) +
          (φ.distinctVars.length / M + 2 + 1) ^ 3)) + (L + 1) ^ dF) : ℕ) : ℝ) ≤
      ((K_B * 4 ^ dMul + 10 : ℕ) : ℝ) *
        (2 ^ (((dUniv : ℝ) / M) * N) * ((L : ℝ) + 1) ^ eB) := by
    have h1 : ((((encPair encUnary encUnary
          (pow2Unary (φ.distinctVars.length / M + 2), C_B * (L + 1) ^ (2 * e))).length + 1) ^
            dMul +
        (((L + 1) ^ dE +
          ((φ.distinctVars.length / M + 2 + 1) ^ 3 * 2 ^ (φ.distinctVars.length / M + 2) +
            (φ.distinctVars.length / M + 2 + 1) ^ 3)) + (L + 1) ^ dF) : ℕ) : ℝ) ≤
        ((K_B * 4 ^ dMul + 10 : ℕ) : ℝ) *
          ((((2 ^ (N / M)) ^ dUniv : ℕ) : ℝ) * ((L : ℝ) + 1) ^ eB) := by
      exact_mod_cast hNat
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2_real (by positivity)) (Nat.cast_nonneg _))
  dsimp only [Function.comp_apply]
  push_cast at hNatR ⊢
  have hKnn : (0 : ℝ) ≤ (K_B : ℝ) * 4 ^ dMul + 10 := by positivity
  linarith

private theorem computableInO_seededStep {α dTake wTake dLe wLe dWL wWL dUniv : ℕ}
    {ℓ : CNF ℕ → ℕ} {V : CNF ℕ × List Bool → Bool}
    {Tℓ : CNF ℕ → ℕ} {Tv : CNF ℕ × List Bool → ℕ}
    (hdTake_le : dTake ≤ dUniv) (hdLe_le : dLe ≤ dUniv) (hdWL_le : dWL ≤ dUniv)
    (hTakeDeg : ComputableInDegree (fun p : List Bool × ℕ => p.1.take p.2)
      (encPair encBits encUnary) encBits dTake wTake)
    (hLeDeg : ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encUnary encUnary) encBool dLe wLe)
    (hWLDeg : ComputableInDegree (fun w : List Bool => w.length) encBits encUnary dWL wWL)
    (hℓ' : ComputableInO ℓ encCNF encUnary Tℓ Tℓ)
    (hV' : ComputableInO V (encPair encCNF encBits) encBool Tv Tv) :
    let leafDec (w : List Bool) (ψ : CNF ℕ) : Bool :=
      if decide (ℓ ψ ≤ w.length) then V (ψ, w.take (ℓ ψ)) else false
    let seededStep (sw : Sparsify.State × List Bool) : Sparsify.State × List Bool :=
      (Sparsify.step 3 α (leafDec sw.2) sw.1, sw.2)
    ∃ dS : ℕ, ∃ Tst : Sparsify.State × List Bool → ℕ,
      ComputableInO seededStep (encPair encState encBits) (encPair encState encBits) Tst Tst ∧
      ∃ cS : ℕ, ∀ sw : Sparsify.State × List Bool,
        Tst sw ≤ cS * (((encState sw.1).length + 1) ^ dS + sw.2.length + 1 +
          if sw.1.1.isEmpty = false ∧ isSparse (threshold 3 α) 3 (sw.1.1.headD []) = true then
            Tℓ (sw.1.1.headD []) + (sw.2.length + ℓ (sw.1.1.headD []) + 1) ^ dUniv +
              (if ℓ (sw.1.1.headD []) ≤ sw.2.length then
                Tv (sw.1.1.headD [], sw.2.take (ℓ (sw.1.1.headD []))) else 0)
          else 0) := by
  intro leafDec seededStep
  have hEmpty : ComputableInPolyTime (fun s : Sparsify.State => s.1.isEmpty)
      encState encBool := by
    unfold encState; fun_prop
  have hSparse : ComputableInPolyTime
      (fun s : Sparsify.State => isSparse (threshold 3 α) 3 (s.1.headD [])) encState encBool := by
    have h := computableInPolyTime_isSparse encNat
      (ClauseSet.Sparsification.computableInPolyTime_threshold_le 3 α) 3
    have hH : ComputableInPolyTime (fun s : Sparsify.State => s.1.headD []) encState encCNF := by
      unfold encState; fun_prop
    exact h.comp hH
  have hHead : ComputableInPolyTime (fun s : Sparsify.State => s.1.headD []) encState encCNF := by
    unfold encState; fun_prop
  have hTail : ComputableInPolyTime (fun s : Sparsify.State => s.1.tail) encState
      (encList encCNF) := by
    unfold encState; fun_prop
  have hAcc : ComputableInPolyTime (fun s : Sparsify.State => s.2) encState encBool := by
    unfold encState; fun_prop
  have hInner : ComputableInPolyTime
      (fun s : Sparsify.State => (next (threshold 3 α) 3 (s.1.headD []) false ::
        next (threshold 3 α) 3 (s.1.headD []) true :: s.1.tail, s.2)) encState encState := by
    have h := computableInPolyTime_next encNat
      (ClauseSet.Sparsification.computableInPolyTime_threshold_le 3 α) 3
    unfold encState encCNF; fun_prop
  have hOr : ComputableInPolyTime (fun p : Bool × Bool => p.1 || p.2)
      (encPair encBool encBool) encBool := by fun_prop
  obtain ⟨d1, _, hEmptyD⟩ := hEmpty.exists_degree
  obtain ⟨d2, _, hSparseD⟩ := hSparse.exists_degree
  obtain ⟨d3, _, hHeadD⟩ := hHead.exists_degree
  obtain ⟨d4, _, hTailD⟩ := hTail.exists_degree
  obtain ⟨d5, _, hAccD⟩ := hAcc.exists_degree
  obtain ⟨d6, _, hInnerD⟩ := hInner.exists_degree
  obtain ⟨dOr, _, hOrD⟩ := hOr.exists_degree
  set dS := d1 + d2 + d3 + d4 + d5 + d6 + 1
  have hfstO : ComputableInO Prod.fst (encPair encState encBits) encState
      (fun sw => (encPair encState encBits sw).length)
      (fun sw => (encPair encState encBits sw).length) :=
    ComputableInO.fst encState encBits
  have hsndO : ComputableInO Prod.snd (encPair encState encBits) encBits
      (fun sw => (encPair encState encBits sw).length)
      (fun sw => (encPair encState encBits sw).length) :=
    ComputableInO.snd encState encBits
  have hEmptyO := (hEmptyD.mono (d' := dS) (by omega) le_rfl).inO.comp hfstO
  have hSparseO := (hSparseD.mono (d' := dS) (by omega) le_rfl).inO.comp hfstO
  have hHeadO := (hHeadD.mono (d' := dS) (by omega) le_rfl).inO.comp hfstO
  have hTailO := (hTailD.mono (d' := dS) (by omega) le_rfl).inO.comp hfstO
  have hAccO := (hAccD.mono (d' := dS) (by omega) le_rfl).inO.comp hfstO
  have hInnerO := ((hInnerD.mono (d' := dS) (by omega) le_rfl).inO.comp hfstO).prod hsndO
  have hLenHead := hℓ'.comp hHeadO
  have hWLenO := hWLDeg.inO.comp hsndO
  have hGuardO := hLeDeg.inO.comp (hLenHead.prod hWLenO)
  have hTakeO := hTakeDeg.inO.comp (hsndO.prod hLenHead)
  have hVerCall := hV'.comp (hHeadO.prod hTakeO)
  have hLeafDecO := hGuardO.ite hVerCall (ComputableInO.const false)
  have hLeafO := (hTailO.prod (hOrD.inO.comp (hAccO.prod hLeafDecO))).prod hsndO
  have hFullStep := hEmptyO.ite (ComputableInO.of_eq fun _ => rfl) (hSparseO.ite hLeafO hInnerO)
  have hFullEq := computableInO_space_eq_time (hFullStep.of_enc_eq (g := seededStep) fun sw => by
    rcases sw with ⟨⟨stk, acc⟩, w⟩
    cases stk with
    | nil => rfl
    | cons ψ rest =>
      dsimp only [seededStep, Sparsify.step, leafDec, Function.comp_apply]
      by_cases hsp : isSparse (threshold 3 α) 3 ψ = true
      · simp [hsp]
      · simp [hsp])
  refine ⟨dS, _, hFullEq, ?_⟩
  set Kst := 5 ^ dOr + 4 ^ dLe + 4 ^ dTake + 4 ^ dWL + 40
  refine ⟨Kst, fun sw => ?_⟩
  set Slen := (encState sw.1).length
  set Wlen := sw.2.length
  set ψ := sw.1.1.headD []
  have hpair_len : (encPair encState encBits sw).length = 2 * Slen + 1 + Wlen := by
    simp [length_encPair, encBits_apply, Slen, Wlen]
  have hS1 : 1 ≤ (Slen + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hS_le : Slen ≤ (Slen + 1) ^ dS := by
    have := Nat.le_self_pow (by omega : dS ≠ 0) (Slen + 1); omega
  have h4 (p : Bool × Bool) : (encPair encBool encBool p).length = 4 := by simp
  have hLe_arg : ((encPair encUnary encUnary (ℓ ψ, Wlen)).length + 1) ^ dLe ≤
      3 ^ dLe * (Wlen + ℓ ψ + 1) ^ dUniv := by
    have h1 : (encPair encUnary encUnary (ℓ ψ, Wlen)).length + 1 ≤ 3 * (Wlen + ℓ ψ + 1) := by
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]; omega
    calc _ ≤ (3 * (Wlen + ℓ ψ + 1)) ^ dLe := Nat.pow_le_pow_left h1 dLe
      _ = 3 ^ dLe * (Wlen + ℓ ψ + 1) ^ dLe := Nat.mul_pow _ _ _
      _ ≤ 3 ^ dLe * (Wlen + ℓ ψ + 1) ^ dUniv :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdLe_le)
  have hTake_arg : ((encPair encBits encUnary (sw.2, ℓ ψ)).length + 1) ^ dTake ≤
      3 ^ dTake * (Wlen + ℓ ψ + 1) ^ dUniv := by
    have h1 : (encPair encBits encUnary (sw.2, ℓ ψ)).length + 1 ≤ 3 * (Wlen + ℓ ψ + 1) := by
      simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, Wlen]; omega
    calc _ ≤ (3 * (Wlen + ℓ ψ + 1)) ^ dTake := Nat.pow_le_pow_left h1 dTake
      _ = 3 ^ dTake * (Wlen + ℓ ψ + 1) ^ dTake := Nat.mul_pow _ _ _
      _ ≤ 3 ^ dTake * (Wlen + ℓ ψ + 1) ^ dUniv :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdTake_le)
  have hWL_arg : (Wlen + 1) ^ dWL ≤ (Wlen + ℓ ψ + 1) ^ dUniv :=
    (Nat.pow_le_pow_left (by omega) dWL).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hdWL_le)
  have h3Le : 3 ^ dLe ≤ 4 ^ dLe := Nat.pow_le_pow_left (by decide) dLe
  have h3Take : 3 ^ dTake ≤ 4 ^ dTake := Nat.pow_le_pow_left (by decide) dTake
  have h1Or : 1 ≤ 5 ^ dOr := Nat.one_le_pow _ _ (by decide)
  have h1Le : 1 ≤ 4 ^ dLe := Nat.one_le_pow _ _ (by decide)
  have h1Take : 1 ≤ 4 ^ dTake := Nat.one_le_pow _ _ (by decide)
  have h1WL : 1 ≤ 4 ^ dWL := Nat.one_le_pow _ _ (by decide)
  simp only [Function.comp_apply, hpair_len, h4, encBits_apply]
  change _ ≤ Kst * _
  have hψ_eq : sw.1.1.headD [] = ψ := rfl; have hW_eq : sw.2.length = Wlen := rfl
  simp only [hψ_eq, hW_eq]
  have h5Or : (4 + 1) ^ dOr = 5 ^ dOr := rfl
  have hLe4 := hLe_arg.trans (Nat.mul_le_mul_right _ h3Le)
  have hTake4 := hTake_arg.trans (Nat.mul_le_mul_right _ h3Take)
  have hWL4 := hWL_arg.trans (Nat.le_mul_of_pos_left _ h1WL)
  have hbound_sum (Bsum : ℕ) (hB1 : 1 ≤ Bsum) (hBU : (Wlen + ℓ ψ + 1) ^ dUniv ≤ Bsum) :
      5 ^ dOr + 4 ^ dLe * (Wlen + ℓ ψ + 1) ^ dUniv + 4 ^ dTake * (Wlen + ℓ ψ + 1) ^ dUniv +
        4 ^ dWL * (Wlen + ℓ ψ + 1) ^ dUniv + 40 * Bsum ≤ Kst * Bsum := by
    have h1 := Nat.le_mul_of_pos_right (5 ^ dOr) hB1
    have h2 := Nat.mul_le_mul_left (4 ^ dLe) hBU; have h3 := Nat.mul_le_mul_left (4 ^ dTake) hBU
    have h4' := Nat.mul_le_mul_left (4 ^ dWL) hBU
    have hdist : Kst * Bsum =
        5 ^ dOr * Bsum + 4 ^ dLe * Bsum + 4 ^ dTake * Bsum + 4 ^ dWL * Bsum + 40 * Bsum := by
      dsimp only [Kst]; ring
    omega
  cases hE : sw.1.1.isEmpty
  · cases hSp : isSparse (threshold 3 α) 3 ψ
    · simp only [Bool.false_eq_true, ↓reduceIte, and_false]; dsimp only [Kst]; nlinarith
    · simp only [Bool.false_eq_true, ↓reduceIte, and_true, decide_eq_true_eq]
      by_cases hle : ℓ ψ ≤ Wlen
      · simp only [hle, ↓reduceIte, h5Or]
        have := hbound_sum ((Slen + 1) ^ dS + Wlen + 1 +
          (Tℓ ψ + (Wlen + ℓ ψ + 1) ^ dUniv + Tv (ψ, List.take (ℓ ψ) sw.2))) (by omega) (by omega)
        omega
      · simp only [hle, ↓reduceIte, h5Or]
        have := hbound_sum ((Slen + 1) ^ dS + Wlen + 1 + (Tℓ ψ + (Wlen + ℓ ψ + 1) ^ dUniv + 0))
          (by omega) (by omega)
        omega
  · simp only [↓reduceIte, Bool.true_eq_false, false_and]; dsimp only [Kst]; nlinarith

/-- Pure arithmetic bound assembling the randomized sparsification runtime into
`cFin * (2 ^ (δ_r * N) * (L + 1) ^ Efin) + cFin`. -/
private theorem rp_sparsify_time_bound
    {α M dUniv dS cS C_B c₀ c₁ c₂ e cB eB dw dn di : ℕ} {δ_r : ℝ} {TB : CNF ℕ → ℕ}
    (hM_pos : 1 ≤ M) (hdUniv_pos : 1 ≤ dUniv) (hM_bound : (dUniv + 4 : ℝ) / M < δ_r)
    (hTB_le : ∀ φ : CNF ℕ, (TB φ : ℝ) ≤
      cB * (2 ^ ((dUniv : ℝ) / M * φ.numVars) * ((encCNF φ).length + 1 : ℝ) ^ eB) + cB)
    (hsb : ∀ φ : CNF ℕ, stateBound3 α φ ≤ c₂ * ((encCNF φ).length + 1) ^ 3)
    (φ : CNF ℕ) (w : List Bool)
    (hw_len : w.length =
      pow2Unary (φ.distinctVars.length / M + 2) * (C_B * ((encCNF φ).length + 1) ^ (2 * e)))
    (finLen : ℕ) (hfin_len : finLen ≤ 2 * stateBound3 α φ + 1 + w.length) :
    let Efin := max eB (max dw (max dn (max di (3 * dS + 2 * e * dUniv + 2 * e + 6))))
    let K1 := (8 * C_B + 4) ^ dUniv + (c₂ + 1) ^ dS + 10 * C_B + 2 * c₂ + 60
    let K2 := c₀ * (c₁ + 1) ^ e + c₀ + 10
    let cFin := cB + 40 * (cS + 1) * (K1 + 8 * K2) + 200 * C_B + 200
    let Bφ := pow2Unary (φ.distinctVars.length / M + 2) * (C_B * ((encCNF φ).length + 1) ^ (2 * e))
    let leafC := ⌈(c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
      ((2 ^ (φ.numVars / M + 2) : ℕ) : ℝ) * (((encCNF φ).length : ℝ) + 1) ^ (2 * e)⌉₊
    let Rb := cS * ((stateBound3 α φ + 1) ^ dS + w.length + 1 + 2 * leafC +
      (w.length + Bφ + 1) ^ dUniv)
    let Bb := 2 * stateBound3 α φ + 1 + w.length
    let Tv := 10 * (encPair encCNF encBits (φ, w)).length +
      ((encCNF φ).length + 1) ^ dw + ((encCNF φ).length + 1) ^ dn +
      ((encCNF φ).length + 1) ^ di +
      (Sparsify.rounds M φ + 2) * (Rb + Bb + ((encNat (Sparsify.rounds M φ)).length + 1) ^ 2) +
      2 * finLen
    (((encCNF φ).length + TB φ + Tv : ℕ) : ℝ) ≤
      cFin * (2 ^ (δ_r * φ.numVars) * (((encCNF φ).length : ℝ) + 1) ^ Efin) + cFin := by
  intro Efin K1 K2 cFin Bφ leafC Rb Bb Tv
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hδr_pos : 0 < δ_r := lt_trans (by positivity) hM_bound
  set L := (encCNF φ).length; set N := φ.numVars
  have hNL : N ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have hL1R : (1 : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hL1
  have hE_ge (a : ℕ) (ha : a ≤ Efin) : ((L : ℝ) + 1) ^ a ≤ ((L : ℝ) + 1) ^ Efin :=
    pow_le_pow_right₀ hL1R ha
  have hE_geN (a : ℕ) (ha : a ≤ Efin) : (L + 1) ^ a ≤ (L + 1) ^ Efin := Nat.pow_le_pow_right hL1 ha
  have hX_def : (2 : ℝ) ^ (((dUniv + 4 : ℝ) / M) * N) ≤ 2 ^ (δ_r * N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hM_bound.le (Nat.cast_nonneg N))
  set X : ℝ := 2 ^ (δ_r * N); set PE : ℝ := ((L : ℝ) + 1) ^ Efin
  set YdU : ℝ := (((2 ^ (N / M)) ^ dUniv : ℕ) : ℝ)
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hPE1 : (1 : ℝ) ≤ PE := one_le_pow₀ hL1R
  have hX_pow (a : ℕ) (ha : a ≤ dUniv + 4) : (((2 ^ (N / M)) ^ a : ℕ) : ℝ) ≤ X := by
    have h1 : (((2 ^ (N / M)) ^ a : ℕ) : ℝ) ≤ 2 ^ (((a : ℝ) / M) * N) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
      have := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg a)
      linarith [show ((a : ℝ) / M) * N = (N : ℝ) / M * a by ring]
    have h2 : ((a : ℝ) / M) ≤ (dUniv + 4 : ℝ) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha) hM_posR.le
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N))).trans hX_def)
  have h2NM_le_X : ((2 ^ (N / M) : ℕ) : ℝ) ≤ X := by simpa using hX_pow 1 (by omega)
  have hB_le : Bφ ≤ 4 * C_B * 2 ^ (N / M) * (L + 1) ^ (2 * e) := by
    dsimp only [Bφ]
    rw [pow2Unary_eq, CNF.length_distinctVars, pow_add]
    exact le_of_eq (by dsimp only [N, L]; ring)
  have hB_pow : (2 * Bφ + 1) ^ dUniv ≤
      (8 * C_B + 4) ^ dUniv * (2 ^ (N / M)) ^ dUniv * (L + 1) ^ (2 * e * dUniv) := by
    have h1 : 2 * Bφ + 1 ≤ (8 * C_B + 4) * 2 ^ (N / M) * (L + 1) ^ (2 * e) := by
      have h1' : 1 ≤ 2 ^ (N / M) * (L + 1) ^ (2 * e) :=
        Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hL1)
      have hdist : (8 * C_B + 4) * 2 ^ (N / M) * (L + 1) ^ (2 * e) =
          2 * (4 * C_B * 2 ^ (N / M) * (L + 1) ^ (2 * e)) +
          4 * (2 ^ (N / M) * (L + 1) ^ (2 * e)) := by ring
      omega
    calc (2 * Bφ + 1) ^ dUniv
        ≤ ((8 * C_B + 4) * 2 ^ (N / M) * (L + 1) ^ (2 * e)) ^ dUniv :=
          Nat.pow_le_pow_left h1 dUniv
      _ = (8 * C_B + 4) ^ dUniv * (2 ^ (N / M)) ^ dUniv * (L + 1) ^ (2 * e * dUniv) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul (L + 1)]
  have hstate_pow : (stateBound3 α φ + 1) ^ dS ≤ (c₂ + 1) ^ dS * (L + 1) ^ (3 * dS) := by
    have h1 : stateBound3 α φ + 1 ≤ (c₂ + 1) * (L + 1) ^ 3 := by
      have hsb' : stateBound3 α φ ≤ c₂ * (L + 1) ^ 3 := hsb φ
      have hL3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ hL1
      have hdist : (c₂ + 1) * (L + 1) ^ 3 = c₂ * (L + 1) ^ 3 + (L + 1) ^ 3 := by ring
      omega
    calc (stateBound3 α φ + 1) ^ dS
        ≤ ((c₂ + 1) * (L + 1) ^ 3) ^ dS := Nat.pow_le_pow_left h1 dS
      _ = (c₂ + 1) ^ dS * (L + 1) ^ (3 * dS) := by rw [Nat.mul_pow, ← pow_mul]
  have hlc_le : (leafC : ℝ) ≤
      4 * (K2 : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) := by
    set inner : ℝ := (c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
      ((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)
    have h1 : (leafC : ℝ) < inner + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpow2 : ((2 ^ (N / M + 2) : ℕ) : ℝ) = 4 * ((2 ^ (N / M) : ℕ) : ℝ) := by
      rw [pow_add]; push_cast; ring
    have hge1 : (1 : ℝ) ≤ 4 * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) := by
      have h0 : (1 : ℝ) ≤ ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ hL1R)
      linarith
    have hK2 : (c₀ * ((c₁ : ℝ) + 1) ^ e + c₀ : ℝ) + 1 ≤ (K2 : ℝ) := by
      dsimp only [K2]; push_cast; linarith
    have hm := mul_le_mul_of_nonneg_right hK2
      (by positivity : (0 : ℝ) ≤ 4 * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e))
    have hinner_eq : inner = (c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
        (4 * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) := by
      dsimp only [inner]; rw [hpow2]; ring
    have heq2 : (K2 : ℝ) * (4 * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) =
        4 * (K2 : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) := by ring
    linarith
  have h2dU_ge1 : (1 : ℝ) ≤ YdU := by
    dsimp only [YdU]; exact_mod_cast Nat.one_le_pow _ _ Nat.one_le_two_pow
  have h2NM_le_dU : ((2 ^ (N / M) : ℕ) : ℝ) ≤ YdU := by
    dsimp only [YdU]; exact_mod_cast Nat.le_self_pow (by omega) (2 ^ (N / M))
  have hR_le : (Rb : ℝ) ≤ (cS : ℝ) * ((K1 : ℝ) + 8 * (K2 : ℝ)) * YdU * PE := by
    have hRb_eq : Rb = cS * ((stateBound3 α φ + 1) ^ dS + Bφ + 1 + 2 * leafC +
        (Bφ + Bφ + 1) ^ dUniv) := by dsimp only [Rb]; rw [hw_len]
    rw [hRb_eq]
    have ht1 : (((stateBound3 α φ + 1) ^ dS : ℕ) : ℝ) ≤
        (((c₂ + 1) ^ dS : ℕ) : ℝ) * YdU * PE := by
      have h1 : (((stateBound3 α φ + 1) ^ dS : ℕ) : ℝ) ≤
          (((c₂ + 1) ^ dS : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (3 * dS) := by exact_mod_cast hstate_pow
      have h2 : ((L : ℝ) + 1) ^ (3 * dS) ≤ PE := hE_ge _ (by omega)
      have h3 : PE ≤ YdU * PE := le_mul_of_one_le_left (by positivity) h2dU_ge1
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg ((c₂ + 1) ^ dS))
      linarith
    have ht2 : (Bφ : ℝ) + 1 ≤ ((4 * C_B + 1 : ℕ) : ℝ) * YdU * PE := by
      have h1 : (Bφ : ℝ) ≤
          ((4 * C_B : ℕ) : ℝ) * (((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) := by
        rw [← mul_assoc]; exact_mod_cast hB_le
      have h2 : ((L : ℝ) + 1) ^ (2 * e) ≤ PE := hE_ge _ (by omega)
      have h3 := mul_le_mul h2NM_le_dU h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (4 * C_B))
      have h5 : (1 : ℝ) ≤ YdU * PE := one_le_mul_of_one_le_of_one_le h2dU_ge1 hPE1
      have heq : ((4 * C_B : ℕ) : ℝ) * (YdU * PE) + YdU * PE =
          ((4 * C_B + 1 : ℕ) : ℝ) * YdU * PE := by push_cast; ring
      linarith
    have ht3 : 2 * (leafC : ℝ) ≤ 8 * (K2 : ℝ) * YdU * PE := by
      have h2 : ((L : ℝ) + 1) ^ (2 * e) ≤ PE := hE_ge _ (by omega)
      have h3 := mul_le_mul h2NM_le_dU h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * (K2 : ℝ))
      have heq1 : 2 * (4 * (K2 : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) =
          8 * (K2 : ℝ) * (((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) := by ring
      have heq2 : 8 * (K2 : ℝ) * (YdU * PE) = 8 * (K2 : ℝ) * YdU * PE := by ring
      linarith
    have ht4 : (((Bφ + Bφ + 1) ^ dUniv : ℕ) : ℝ) ≤
        (((8 * C_B + 4) ^ dUniv : ℕ) : ℝ) * YdU * PE := by
      have h1 : (((Bφ + Bφ + 1) ^ dUniv : ℕ) : ℝ) ≤
          (((8 * C_B + 4) ^ dUniv : ℕ) : ℝ) * YdU * ((L : ℝ) + 1) ^ (2 * e * dUniv) := by
        have := hB_pow
        rw [two_mul] at this
        dsimp only [YdU]
        exact_mod_cast this
      have h2 : ((L : ℝ) + 1) ^ (2 * e * dUniv) ≤ PE := hE_ge _ (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : (0 : ℝ) ≤ (((8 * C_B + 4) ^ dUniv : ℕ) : ℝ) * YdU)
      linarith
    have hK1_ge : (((c₂ + 1) ^ dS : ℕ) : ℝ) + ((4 * C_B + 1 : ℕ) : ℝ) +
        (((8 * C_B + 4) ^ dUniv : ℕ) : ℝ) ≤ (K1 : ℝ) := by
      have hnat : (c₂ + 1) ^ dS + (4 * C_B + 1) + (8 * C_B + 4) ^ dUniv ≤ K1 := by
        dsimp only [K1]; omega
      exact_mod_cast hnat
    have hmK := mul_le_mul_of_nonneg_right hK1_ge (by positivity : (0 : ℝ) ≤ YdU * PE)
    have hsum_inner :
        (((stateBound3 α φ + 1) ^ dS : ℕ) : ℝ) + (Bφ : ℝ) + 1 + 2 * (leafC : ℝ) +
          (((Bφ + Bφ + 1) ^ dUniv : ℕ) : ℝ) ≤
        ((K1 : ℝ) + 8 * (K2 : ℝ)) * YdU * PE := by
      have heq1 : ((((c₂ + 1) ^ dS : ℕ) : ℝ) + ((4 * C_B + 1 : ℕ) : ℝ) +
          (((8 * C_B + 4) ^ dUniv : ℕ) : ℝ)) * (YdU * PE) =
          (((c₂ + 1) ^ dS : ℕ) : ℝ) * YdU * PE + ((4 * C_B + 1 : ℕ) : ℝ) * YdU * PE +
          (((8 * C_B + 4) ^ dUniv : ℕ) : ℝ) * YdU * PE := by ring
      have heq2 : ((K1 : ℝ) + 8 * (K2 : ℝ)) * YdU * PE =
          (K1 : ℝ) * (YdU * PE) + 8 * (K2 : ℝ) * YdU * PE := by ring
      linarith
    have hcast : ((cS * ((stateBound3 α φ + 1) ^ dS + Bφ + 1 + 2 * leafC +
        (Bφ + Bφ + 1) ^ dUniv) : ℕ) : ℝ) =
        (cS : ℝ) * ((((stateBound3 α φ + 1) ^ dS : ℕ) : ℝ) + (Bφ : ℝ) + 1 +
          2 * (leafC : ℝ) + (((Bφ + Bφ + 1) ^ dUniv : ℕ) : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      norm_num
    rw [hcast]
    have := mul_le_mul_of_nonneg_left hsum_inner (Nat.cast_nonneg cS)
    have heq3 : (cS : ℝ) * (((K1 : ℝ) + 8 * (K2 : ℝ)) * YdU * PE) =
        (cS : ℝ) * ((K1 : ℝ) + 8 * (K2 : ℝ)) * YdU * PE := by ring
    linarith
  have hBbound_le : (Bb : ℝ) ≤
      ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE := by
    have hBb_eq : Bb = 2 * stateBound3 α φ + 1 + Bφ := by dsimp only [Bb]; rw [hw_len]
    rw [hBb_eq]
    have h1 : (stateBound3 α φ : ℝ) ≤ (c₂ : ℝ) * ((L : ℝ) + 1) ^ 3 := by exact_mod_cast hsb φ
    have h2 : ((L : ℝ) + 1) ^ 3 ≤ PE := hE_ge _ (by omega)
    have h3 : (Bφ : ℝ) ≤
        ((4 * C_B : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) := by
      exact_mod_cast hB_le
    have h4 : ((L : ℝ) + 1) ^ (2 * e) ≤ PE := hE_ge _ (by omega)
    have h2ge1 : (1 : ℝ) ≤ ((2 ^ (N / M) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hs1 : (stateBound3 α φ : ℝ) ≤ (c₂ : ℝ) * (((2 ^ (N / M) : ℕ) : ℝ) * PE) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (le_mul_of_one_le_left (by positivity) h2ge1)) (Nat.cast_nonneg c₂))
    have hb1 := mul_le_mul_of_nonneg_left h4
      (by positivity : (0 : ℝ) ≤ ((4 * C_B : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ))
    have h1ge := one_le_mul_of_one_le_of_one_le h2ge1 hPE1
    have hcast : ((2 * stateBound3 α φ + 1 + Bφ : ℕ) : ℝ) =
        2 * (stateBound3 α φ : ℝ) + 1 + (Bφ : ℝ) := by push_cast; ring
    have heq : 2 * ((c₂ : ℝ) * (((2 ^ (N / M) : ℕ) : ℝ) * PE)) +
        ((2 ^ (N / M) : ℕ) : ℝ) * PE +
        ((4 * C_B : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE ≤
        ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE := by
      have hnn : (0 : ℝ) ≤ ((2 ^ (N / M) : ℕ) : ℝ) * PE := by positivity
      have heq' : ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE -
          (2 * ((c₂ : ℝ) * (((2 ^ (N / M) : ℕ) : ℝ) * PE)) +
            ((2 ^ (N / M) : ℕ) : ℝ) * PE +
            ((4 * C_B : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE) =
          ((2 ^ (N / M) : ℕ) : ℝ) * PE := by push_cast; ring
      linarith
    linarith
  have hr_le : ((Sparsify.rounds M φ + 2 : ℕ) : ℝ) ≤ 6 * ((2 ^ (N / M) : ℕ) : ℝ) := by
    have h1 : Sparsify.rounds M φ + 1 ≤ 5 * 2 ^ (N / M) := Sparsify.rounds_add_one_le M φ
    have h2 : 1 ≤ 2 ^ (N / M) := Nat.one_le_two_pow
    exact_mod_cast (by omega : Sparsify.rounds M φ + 2 ≤ 6 * 2 ^ (N / M))
  have henc_rnd : (((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 : ℝ) ≤ 16 * PE := by
    have h1 : (encNat (Sparsify.rounds M φ)).length = N / M + 3 :=
      Sparsify.length_encNat_rounds M φ
    have h2 : N / M + 3 + 1 ≤ 4 * (L + 1) := by have := Nat.div_le_self N M; omega
    have h3 : ((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 ≤ 16 * (L + 1) ^ 2 := by
      rw [h1]
      calc (N / M + 3 + 1) ^ 2 ≤ (4 * (L + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 16 * (L + 1) ^ 2 := by ring
    have h4 : (L + 1) ^ 2 ≤ (L + 1) ^ Efin := hE_geN 2 (by omega)
    dsimp only [PE]
    exact_mod_cast h3.trans (Nat.mul_le_mul_left 16 h4)
  have hTB_φ : (TB φ : ℝ) ≤ (cB : ℝ) * (X * PE) + (cB : ℝ) := by
    have h1 := hTB_le φ
    have h2 : (2 : ℝ) ^ (((dUniv : ℝ) / M) * N) ≤ X := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hX_def
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N)
      exact div_le_div_of_nonneg_right (by linarith) hM_posR.le
    have h3 : ((L : ℝ) + 1) ^ eB ≤ PE := hE_ge eB (by omega)
    have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg cB)
    linarith
  have hpair_φw : ((encPair encCNF encBits (φ, w)).length : ℝ) ≤
      ((4 * C_B + 4 : ℕ) : ℝ) * (X * PE) := by
    rw [length_encPair, encBits_apply, hw_len]
    have h1 : (Bφ : ℝ) ≤
        ((4 * C_B : ℕ) : ℝ) * (((2 ^ (N / M) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) := by
      rw [← mul_assoc]; exact_mod_cast hB_le
    have h2 : ((L : ℝ) + 1) ^ (2 * e) ≤ PE := hE_ge _ (by omega)
    have h3 : (L : ℝ) + 1 ≤ PE := by simpa using hE_ge 1 (by omega)
    have h3' : (L : ℝ) + 1 ≤ X * PE := h3.trans (le_mul_of_one_le_left (by positivity) hX1)
    have h4 := mul_le_mul h2NM_le_X h2 (by positivity) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (4 * C_B))
    have h6 := one_le_mul_of_one_le_of_one_le hX1 hPE1
    have hcast : ((2 * L + 1 + Bφ : ℕ) : ℝ) = 2 * (L : ℝ) + 1 + (Bφ : ℝ) := by
      push_cast; ring
    have heq : 2 * (X * PE) + X * PE + ((4 * C_B : ℕ) : ℝ) * (X * PE) ≤
        ((4 * C_B + 4 : ℕ) : ℝ) * (X * PE) := by
      have hnn : (0 : ℝ) ≤ X * PE := by positivity
      have : ((4 * C_B + 4 : ℕ) : ℝ) * (X * PE) -
          (2 * (X * PE) + X * PE + ((4 * C_B : ℕ) : ℝ) * (X * PE)) = X * PE := by
        push_cast; ring
      linarith
    change ((2 * L + 1 + Bφ : ℕ) : ℝ) ≤ _
    linarith
  have hX_mul : ((2 ^ (N / M) : ℕ) : ℝ) * YdU ≤ X := by
    rw [show ((2 ^ (N / M) : ℕ) : ℝ) * YdU = (((2 ^ (N / M)) ^ (dUniv + 1) : ℕ) : ℝ) by
      dsimp only [YdU]; rw [pow_succ']; push_cast; rfl]
    exact hX_pow (dUniv + 1) (by omega)
  have hX_sq : ((2 ^ (N / M) : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) ≤ X := by
    rw [show ((2 ^ (N / M) : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) =
      (((2 ^ (N / M)) ^ 2 : ℕ) : ℝ) by rw [pow_two]; push_cast; rfl]
    exact hX_pow 2 (by omega)
  have hround_prod :
      ((Sparsify.rounds M φ + 2 : ℕ) : ℝ) *
        ((Rb : ℝ) + (Bb : ℝ) + (((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 : ℝ)) ≤
      (6 * (cS : ℝ) * ((K1 : ℝ) + 8 * (K2 : ℝ)) +
        6 * ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) + 96) * (X * PE) := by
    have hsum_inner :
        (Rb : ℝ) + (Bb : ℝ) + (((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 : ℝ) ≤
        (cS : ℝ) * ((K1 : ℝ) + 8 * (K2 : ℝ)) * YdU * PE +
        ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE + 16 * PE := by linarith
    have hmul := mul_le_mul hr_le hsum_inner (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hX_mul (by positivity : (0 : ℝ) ≤ PE)
    have h2 := mul_le_mul_of_nonneg_right hX_sq (by positivity : (0 : ℝ) ≤ PE)
    have h3 := mul_le_mul_of_nonneg_right h2NM_le_X (by positivity : (0 : ℝ) ≤ PE)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * cS * (K1 + 8 * K2))
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤
      6 * (2 * c₂ + 4 * C_B + 2 : ℕ))
    have h6 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 96)
    have heq_rhs :
        6 * ((2 ^ (N / M) : ℕ) : ℝ) *
          ((cS : ℝ) * ((K1 : ℝ) + 8 * (K2 : ℝ)) * YdU * PE +
            ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE + 16 * PE) =
        6 * (cS : ℝ) * ((K1 : ℝ) + 8 * (K2 : ℝ)) * (((2 ^ (N / M) : ℕ) : ℝ) * YdU * PE) +
        6 * ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) *
          (((2 ^ (N / M) : ℕ) : ℝ) * ((2 ^ (N / M) : ℕ) : ℝ) * PE) +
        96 * (((2 ^ (N / M) : ℕ) : ℝ) * PE) := by ring
    linarith
  have hLp (a : ℕ) (ha : a ≤ Efin) : (((L + 1) ^ a : ℕ) : ℝ) ≤ X * PE :=
    (show (((L + 1) ^ a : ℕ) : ℝ) ≤ PE by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]; exact hE_ge a ha).trans
      (le_mul_of_one_le_left (by positivity) hX1)
  have hLw := hLp dw (by omega); have hLn := hLp dn (by omega); have hLi := hLp di (by omega)
  have hL_le : (L : ℝ) ≤ X * PE :=
    (show (L : ℝ) ≤ ((L + 1) ^ 1 : ℕ) by push_cast; linarith).trans (hLp 1 (by omega))
  have hfin_R : (2 * (finLen : ℝ)) ≤ 2 * ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) * (X * PE) := by
    have h1 : (finLen : ℝ) ≤ (Bb : ℝ) := by exact_mod_cast hfin_len
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2NM_le_X (by positivity : (0 : ℝ) ≤ PE))
      (Nat.cast_nonneg (2 * c₂ + 4 * C_B + 2))
    linarith
  have hcFin_ge :
      (cB : ℝ) + 1 + 10 * ((4 * C_B + 4 : ℕ) : ℝ) + 3 +
      (6 * (cS : ℝ) * ((K1 : ℝ) + 8 * (K2 : ℝ)) +
        8 * ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ) + 96) ≤ (cFin : ℝ) := by
    have hK1_ge8 : (8 * ((2 * c₂ + 4 * C_B + 2 : ℕ) : ℝ)) ≤ 16 * (K1 : ℝ) := by
      exact_mod_cast (show 8 * (2 * c₂ + 4 * C_B + 2) ≤ 16 * K1 by dsimp only [K1]; omega)
    have h10_CB : 10 * ((4 * C_B + 4 : ℕ) : ℝ) ≤ 40 * (C_B : ℝ) + 40 := by push_cast; linarith
    have hcS_mul := mul_le_mul_of_nonneg_right
      (by linarith : (cS : ℝ) ≤ (cS : ℝ) + 1) (by positivity : (0 : ℝ) ≤ (K1 : ℝ) + 8 * (K2 : ℝ))
    have h1_mul : (K1 : ℝ) + 8 * (K2 : ℝ) ≤ ((cS : ℝ) + 1) * ((K1 : ℝ) + 8 * (K2 : ℝ)) :=
      le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) cS])
    have hA := mul_le_mul_of_nonneg_left hcS_mul (by norm_num : (0 : ℝ) ≤ 6)
    have hB := mul_le_mul_of_nonneg_left h1_mul (by norm_num : (0 : ℝ) ≤ 16)
    have hC : (0 : ℝ) ≤ ((cS : ℝ) + 1) * ((K1 : ℝ) + 8 * (K2 : ℝ)) := by positivity
    have hK_cast : (cFin : ℝ) = (cB : ℝ) + 40 * ((cS : ℝ) + 1) * ((K1 : ℝ) + 8 * (K2 : ℝ)) +
        200 * (C_B : ℝ) + 200 := by dsimp only [cFin]; push_cast; ring
    linarith [Nat.cast_nonneg (α := ℝ) K2, Nat.cast_nonneg (α := ℝ) C_B]
  have hfinal_mul := mul_le_mul_of_nonneg_right hcFin_ge (by positivity : (0 : ℝ) ≤ X * PE)
  have hTv_cast : (Tv : ℝ) =
      10 * ((encPair encCNF encBits (φ, w)).length : ℝ) +
      (((L + 1) ^ dw : ℕ) : ℝ) + (((L + 1) ^ dn : ℕ) : ℝ) + (((L + 1) ^ di : ℕ) : ℝ) +
      ((Sparsify.rounds M φ + 2 : ℕ) : ℝ) *
        ((Rb : ℝ) + (Bb : ℝ) + (((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 : ℝ)) +
      2 * (finLen : ℝ) := by
    have hrnd_cast : ((((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 : ℕ) : ℝ) =
        (((encNat (Sparsify.rounds M φ)).length : ℝ) + 1) ^ 2 := by push_cast; rfl
    dsimp only [Tv, L]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, hrnd_cast]
    norm_num
  have hCB_le_cFin : (cB : ℝ) ≤ (cFin : ℝ) := by
    exact_mod_cast (show cB ≤ cFin by dsimp only [cFin]; omega)
  change ((L + TB φ + Tv : ℕ) : ℝ) ≤ (cFin : ℝ) * (X * PE) + (cFin : ℝ)
  rw [Nat.cast_add, Nat.cast_add, hTv_cast]; linarith

/-- **Randomized `3SAT-3` sparsification lower bound**: assuming `rETH`, there exists `δ > 0` such
that `ThreeSATThree` has no `ErrorModel.rp` solver running in time `2 ^ (δ * m) * poly(L)` in the
clause count `m = φ.length`. -/
theorem reth_not_solvesWithErrorInExpTime_threeSATThree (hRETH : rETH) :
    ∃ δ : ℝ, 0 < δ ∧
      ¬ SolvesWithErrorInExpTime (PromiseProblem.ofSet ThreeSATThree) encCNF ErrorModel.rp
        List.length δ := by
  -- Universal polynomial degrees of seed primitives (independent of `M`, `α`, `δ`, `ℓ`, `V`, `e`).
  have hTakePoly : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.take p.2)
      (encPair encBits encUnary) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary)
  obtain ⟨dTake, _, hTakeDeg⟩ := hTakePoly.exists_degree
  have hMulPoly : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary)
  obtain ⟨dMul, _, hMulDeg⟩ := hMulPoly.exists_degree
  have hLePoly : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encUnary encUnary) encBool := by fun_prop
  obtain ⟨dLe, _, hLeDeg⟩ := hLePoly.exists_degree
  have hWLenPoly : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  obtain ⟨dWL, _, hWLDeg⟩ := hWLenPoly.exists_degree
  set dUniv := max (max dTake dMul) (max (max dLe dWL) 1)
  have hdUniv_pos : 1 ≤ dUniv := (le_max_right _ _).trans (le_max_right _ _)
  have hdTake_le : dTake ≤ dUniv := (le_max_left dTake dMul).trans (le_max_left _ _)
  have hdMul_le : dMul ≤ dUniv := (le_max_right dTake dMul).trans (le_max_left _ _)
  have hdLe_le : dLe ≤ dUniv :=
    ((le_max_left dLe dWL).trans (le_max_left _ 1)).trans (le_max_right _ _)
  have hdWL_le : dWL ≤ dUniv :=
    ((le_max_right dLe dWL).trans (le_max_left _ 1)).trans (le_max_right _ _)
  -- Unpack `rETH` and choose `M` and `α` using only `dUniv` and `δ_r`.
  obtain ⟨δ_r, hδr_pos, hδr_not⟩ := hRETH
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((dUniv + 4 : ℝ) / δ_r)
  set M := max M₀ 1
  have hM_pos : 1 ≤ M := le_max_right _ _
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hM_bound : ((dUniv + 4 : ℝ)) / M < δ_r := by
    have h1 : (dUniv + 4 : ℝ) / δ_r < M := lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
    rw [div_lt_iff₀ hM_posR, mul_comm, ← div_lt_iff₀ hδr_pos]
    exact h1
  obtain ⟨α, hα, hcount⟩ :=
    ClauseSet.Sparsification.exists_sum_choose_le (k := 3) (by decide : 1 ≤ 3)
      (ε := 1 / M) (by positivity)
  have hLB : Sparsify.LeafBound 3 α M := fun N => by
    have hlt : N < M * (N / M + 1) := by
      have := Nat.mod_lt N (by omega : 0 < M)
      have := Nat.div_add_mod N M
      nlinarith
    have hltR : (N : ℝ) < M * ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    have h₂ : (1 / M : ℝ) * N ≤ ((N / M + 1 : ℕ) : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hM_posR]
      linarith
    exact_mod_cast (hcount N).trans
      (Real.rpow_natCast 2 _ ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂)
  set δ₃ : ℝ := 1 / ((M : ℝ) * (Sparsify.occBound 3 α + 1))
  have hδ₃_pos : 0 < δ₃ := by positivity
  refine ⟨δ₃ / 5, by positivity, fun h33 => hδr_not ?_⟩
  -- Transfer from `ThreeSATThree` to `ThreeSAT` at clause-count rate `δ₃`.
  have h3_raw : SolvesWithErrorInExpTime (PromiseProblem.ofSet ThreeSAT) encCNF ErrorModel.rp
      List.length ((4 : ℕ) * (δ₃ / 5)) :=
    h33.of_promiseReduction computableInPolyTime_toThreeSATThree
      (fun φ hφ => (mem_ThreeSATThree_toThreeSATThree_iff φ).mpr hφ)
      (fun φ hφ hmem => (show φ ∉ ThreeSAT from hφ)
        ((mem_ThreeSATThree_toThreeSATThree_iff φ).mp hmem))
      (c := 4) (fun φ => by have := length_toThreeSATThree_le φ; omega) (by positivity)
  have h3 : SolvesWithErrorInExpTime (PromiseProblem.ofSet ThreeSAT) encCNF ErrorModel.rp
      List.length δ₃ := h3_raw.mono (by norm_num; linarith)
  obtain ⟨e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀, hℓ, hV, ht, hyes, hno⟩ := h3
  have hℓ' : ComputableInO ℓ encCNF encUnary Tℓ Tℓ := computableInO_space_eq_time hℓ
  have hV' : ComputableInO V (encPair encCNF encBits) encBool Tv Tv :=
    computableInO_space_eq_time hV
  obtain ⟨cℓ, hcℓ⟩ := hℓ'.length_le
  -- Bound `ℓ ψ` on every sparse leaf `ψ` of `φ` by a computable unary budget `B φ`.
  set Kx := 3 * base 3 α ^ 6
  set c₁ := (1 + Kx) * 19
  set c₂ := 2 * (Kx + 1) * (2 * c₁ + 1) + 2
  set C_B := (cℓ + 1) * (c₀ * (c₁ + 1) ^ e + c₀ + 2)
  have hCB_pos : 1 ≤ C_B := by
    dsimp only [C_B]
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hnb (φ : CNF ℕ) : nodeBound3 α φ ≤ c₁ * ((encCNF φ).length + 1) ^ 2 := by
    set L := (encCNF φ).length
    have hNL : φ.numVars ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
    have hmL : φ.length ≤ L := length_le_length_encList _ φ
    have h₁ : φ.length + φ.numVars * Kx ≤ (1 + Kx) * (L + 1) := by nlinarith
    have h₂ : 2 * (3 * (2 * L + 1)) + 1 ≤ 19 * (L + 1) := by omega
    calc nodeBound3 α φ ≤ ((1 + Kx) * (L + 1)) * (19 * (L + 1)) := Nat.mul_le_mul h₁ h₂
      _ = c₁ * (L + 1) ^ 2 := by ring
  have hsb (φ : CNF ℕ) : stateBound3 α φ ≤ c₂ * ((encCNF φ).length + 1) ^ 3 := by
    set L := (encCNF φ).length
    have hNL : φ.numVars ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
    have h₁ : φ.numVars * Kx + 1 ≤ (Kx + 1) * (L + 1) := by nlinarith
    have h₂ : 2 * nodeBound3 α φ + 1 ≤ (2 * c₁ + 1) * (L + 1) ^ 2 := by
      have := hnb φ
      have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos L)
      nlinarith
    have h₃ : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos L)
    have h₄ := Nat.mul_le_mul h₁ h₂
    have e₁ : 2 * (((Kx + 1) * (L + 1)) * ((2 * c₁ + 1) * (L + 1) ^ 2)) + 2 * (L + 1) ^ 3 =
        c₂ * (L + 1) ^ 3 := by simp only [c₂]; ring
    change 2 * ((φ.numVars * Kx + 1) * (2 * nodeBound3 α φ + 1)) + 2 ≤ _
    omega
  -- Explicit seed-length function `B φ = C_B * pow2Unary (N / M + 2) * (L + 1)^(2 * e)`.
  let B (φ : CNF ℕ) : ℕ :=
    pow2Unary (φ.distinctVars.length / M + 2) * (C_B * ((encCNF φ).length + 1) ^ (2 * e))
  have hleaf_bound (φ ψ : CNF ℕ) (hlen : ψ.length ≤ Sparsify.occBound 3 α * φ.numVars + 1)
      (henc : (encCNF ψ).length ≤ nodeBound3 α φ) (w₀ : List Bool) (hw₀ : w₀.length = ℓ ψ) :
      ((encCNF ψ).length + Tℓ ψ + Tv (ψ, w₀) : ℝ) ≤
        (c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
          ((2 ^ (φ.numVars / M + 2) : ℕ) : ℝ) * (((encCNF φ).length : ℝ) + 1) ^ (2 * e) ∧
      ℓ ψ ≤ B φ := by
    set L := (encCNF φ).length
    set N := φ.numVars
    have hδ_exp : δ₃ * (ψ.length : ℝ) ≤ ((N / M + 2 : ℕ) : ℝ) := by
      have h1 : δ₃ * (ψ.length : ℝ) ≤ δ₃ * ((Sparsify.occBound 3 α * N + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hδ₃_pos.le
      have h2 : δ₃ * ((Sparsify.occBound 3 α * N + 1 : ℕ) : ℝ) ≤ (N : ℝ) / M + 1 := by
        have hpos_den : (0 : ℝ) < (M : ℝ) * (Sparsify.occBound 3 α + 1) := by positivity
        have hocc_nn : (0 : ℝ) ≤ Sparsify.occBound 3 α := Nat.cast_nonneg _
        have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        have h3 : ((Sparsify.occBound 3 α * N + 1 : ℕ) : ℝ) ≤
            (Sparsify.occBound 3 α + 1) * (N + M) := by
          push_cast; nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast hM_pos]
        calc δ₃ * ((Sparsify.occBound 3 α * N + 1 : ℕ) : ℝ)
            ≤ δ₃ * ((Sparsify.occBound 3 α + 1) * (N + M)) :=
              mul_le_mul_of_nonneg_left h3 hδ₃_pos.le
          _ = (N + M : ℝ) / M := by dsimp only [δ₃]; field_simp
          _ = (N : ℝ) / M + 1 := by field_simp
      have h3 : (N : ℝ) / M + 1 ≤ ((N / M + 2 : ℕ) : ℝ) := by
        have hlt : N < M * (N / M + 1) := by
          have := Nat.mod_lt N (by omega : 0 < M)
          have := Nat.div_add_mod N M
          nlinarith
        have hltR : (N : ℝ) < M * ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hdiv : (N : ℝ) / M ≤ ((N / M + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hM_posR]; linarith
        push_cast at hdiv ⊢; linarith
      exact (h1.trans h2).trans h3
    have h2pow : (2 : ℝ) ^ (δ₃ * ψ.length) ≤ ((2 ^ (N / M + 2) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_exp
    have hpoly : (((encCNF ψ).length : ℝ) + 1) ^ e ≤
        ((c₁ : ℝ) + 1) ^ e * (((L : ℝ) + 1) ^ (2 * e)) := by
      have hle1 : ((encCNF ψ).length : ℝ) + 1 ≤ ((c₁ : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 := by
        have h1 : ((encCNF ψ).length : ℝ) ≤ c₁ * ((L : ℝ) + 1) ^ 2 := by
          exact_mod_cast henc.trans (hnb φ)
        have h2 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
        nlinarith
      calc (((encCNF ψ).length : ℝ) + 1) ^ e
          ≤ (((c₁ : ℝ) + 1) * ((L : ℝ) + 1) ^ 2) ^ e := pow_le_pow_left₀ (by positivity) hle1 e
        _ = ((c₁ : ℝ) + 1) ^ e * ((L : ℝ) + 1) ^ (2 * e) := by rw [mul_pow, ← pow_mul]
    have htψ := ht ψ w₀ hw₀
    have h1ge : (1 : ℝ) ≤ ((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]))
    have hbound_real : ((encCNF ψ).length + Tℓ ψ + Tv (ψ, w₀) : ℝ) ≤
        (c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
          ((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) := by
      have hm1 := mul_le_mul h2pow hpoly (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀)
      have hm3 : (c₀ : ℝ) ≤ c₀ * (((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) :=
        le_mul_of_one_le_right (Nat.cast_nonneg c₀) h1ge
      linarith
    refine ⟨hbound_real, ?_⟩
    have hℓ_len : ℓ ψ ≤ cℓ * (Tℓ ψ + 1) := by
      have := hcℓ ψ
      simpa [encUnary_apply] using this
    have hTℓ_le : (Tℓ ψ : ℝ) ≤
        (c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
          ((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e) := by
      have hnn1 : (0 : ℝ) ≤ (encCNF ψ).length := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ Tv (ψ, w₀) := Nat.cast_nonneg _
      linarith
    have hℓ_real : (ℓ ψ : ℝ) ≤ (B φ : ℝ) := by
      have h1 : (ℓ ψ : ℝ) ≤ cℓ * ((Tℓ ψ : ℝ) + 1) := by exact_mod_cast hℓ_len
      have h2 : (cℓ : ℝ) ≤ (cℓ + 1 : ℕ) := by push_cast; linarith
      have h3 : (Tℓ ψ : ℝ) + 1 ≤
          (c₀ * ((c₁ : ℝ) + 1) ^ e + c₀ + 2) *
            (((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e)) := by
        linarith
      have h4 : (cℓ : ℝ) * ((Tℓ ψ : ℝ) + 1) ≤
          ((cℓ + 1 : ℕ) : ℝ) * ((c₀ * ((c₁ : ℝ) + 1) ^ e + c₀ + 2) *
            (((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      have hBeq : (B φ : ℝ) =
          ((cℓ + 1 : ℕ) : ℝ) * ((c₀ * ((c₁ : ℝ) + 1) ^ e + c₀ + 2) *
            (((2 ^ (N / M + 2) : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (2 * e))) := by
        dsimp only [B, C_B]
        rw [pow2Unary_eq, CNF.length_distinctVars]
        push_cast; ring
      linarith
    exact_mod_cast hℓ_real
  -- Computability of `B : CNF ℕ → ℕ` in `encUnary`.
  obtain ⟨TB, SB, hBO, hTB_bound⟩ := computableInO_budgetB hM_pos hdMul_le hdUniv_pos hMulDeg
  -- Define the guarded single-seed leaf decider and search verifier `V_sp`.
  let leafDec (w : List Bool) (ψ : CNF ℕ) : Bool :=
    if decide (ℓ ψ ≤ w.length) then V (ψ, w.take (ℓ ψ)) else false
  let seededStep (sw : Sparsify.State × List Bool) : Sparsify.State × List Bool :=
    (Sparsify.step 3 α (leafDec sw.2) sw.1, sw.2)
  have hiter_seeded (n : ℕ) (s : Sparsify.State) (w : List Bool) :
      seededStep^[n] (s, w) = ((Sparsify.step 3 α (leafDec w))^[n] s, w) := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
  let V_sp (pw : CNF ℕ × List Bool) : Bool :=
    if pw.1.all (fun c => decide (c.length ≤ 3)) then
      (seededStep^[Sparsify.rounds M pw.1] (([Sparsify.root 3 pw.1], false), pw.2)).1.2
    else false
  obtain ⟨dS, Tst, hStepO', cS, hTst_le⟩ :=
    computableInO_seededStep (α := α) hdTake_le hdLe_le hdWL_le hTakeDeg hLeDeg hWLDeg hℓ' hV'
  -- Now prove `ComputableInO V_sp` via `ComputableInO.iterate` on `seededStep`.
  let leafCost (φ : CNF ℕ) : ℕ :=
    ⌈(c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
      ((2 ^ (φ.numVars / M + 2) : ℕ) : ℝ) * (((encCNF φ).length : ℝ) + 1) ^ (2 * e)⌉₊
  have hleafCost_ge (φ : CNF ℕ) (w : List Bool) (ψ : CNF ℕ)
      (hlen : ψ.length ≤ Sparsify.occBound 3 α * φ.numVars + 1)
      (henc : (encCNF ψ).length ≤ nodeBound3 α φ) :
      Tℓ ψ + (if ℓ ψ ≤ w.length then Tv (ψ, w.take (ℓ ψ)) else 0) ≤ 2 * leafCost φ := by
    have hceil := Nat.le_ceil ((c₀ * ((c₁ : ℝ) + 1) ^ e + c₀) *
      ((2 ^ (φ.numVars / M + 2) : ℕ) : ℝ) * (((encCNF φ).length : ℝ) + 1) ^ (2 * e))
    have hTℓ : Tℓ ψ ≤ leafCost φ := by
      have h1 := (hleaf_bound φ ψ hlen henc (List.replicate (ℓ ψ) false)
        (List.length_replicate ..)).1
      have hnn1 : (0 : ℝ) ≤ (encCNF ψ).length := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ Tv (ψ, List.replicate (ℓ ψ) false) := Nat.cast_nonneg _
      exact_mod_cast (by linarith : (Tℓ ψ : ℝ) ≤ leafCost φ)
    have hTv : (if ℓ ψ ≤ w.length then Tv (ψ, w.take (ℓ ψ)) else 0) ≤ leafCost φ := by
      split_ifs with hle
      · have h2 := (hleaf_bound φ ψ hlen henc (w.take (ℓ ψ)) (by simp [hle])).1
        have hnn1 : (0 : ℝ) ≤ (encCNF ψ).length := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ Tℓ ψ := Nat.cast_nonneg _
        exact_mod_cast (by linarith : (Tv (ψ, w.take (ℓ ψ)) : ℝ) ≤ leafCost φ)
      · exact Nat.zero_le _
    omega
  -- Combine `ComputableInO.iterate` on `seededStep` with the width-3 check, keeping `w` linear
  -- in all non-leaf operations via `ComputableInO.fst`/`snd`.
  have hrtPoly : ComputableInPolyTime
      (fun φ : CNF ℕ => (([Sparsify.root 3 φ], false) : Sparsify.State)) encCNF encState := by
    have h := computableInPolyTime_normalize encNat
    unfold Sparsify.root encState encCNF; fun_prop
  obtain ⟨dn, _, hRoundsDeg⟩ := (Sparsify.computableInPolyTime_rounds M).exists_degree
  obtain ⟨di, _, hInitDeg⟩ := hrtPoly.exists_degree
  obtain ⟨dw, _, hWidthDeg⟩ := (computableInPolyTime_all_length_le 3).exists_degree
  have hRoundsO := hRoundsDeg.inO.comp (ComputableInO.fst encCNF encBits)
  have hInitO := (hInitDeg.inO.comp (ComputableInO.fst encCNF encBits)).prod
    (ComputableInO.snd encCNF encBits)
  have hWidthO := hWidthDeg.inO.comp (ComputableInO.fst encCNF encBits)
  -- Linear-time extraction of `(.1).2` from `(Sparsify.State × List Bool)`.
  have hExtractO : ComputableInO (fun sw : Sparsify.State × List Bool => sw.1.2)
      (encPair encState encBits) encBool
      (fun sw => 2 * (encPair encState encBits sw).length)
      (fun sw => 2 * (encPair encState encBits sw).length) := by
    have h1 := (ComputableInO.snd (encList encCNF) encBool).comp
      (ComputableInO.fst encState encBits)
    exact h1.mono 2 (fun sw => by
      simp only [encState, length_encPair, encBits_apply]; omega) (fun sw => by
      simp only [encState, length_encPair, encBits_apply]; omega)
  let Rbound (pw : CNF ℕ × List Bool) : ℕ :=
    cS * ((stateBound3 α pw.1 + 1) ^ dS + pw.2.length + 1 + 2 * leafCost pw.1 +
      (pw.2.length + B pw.1 + 1) ^ dUniv)
  let Bbound (pw : CNF ℕ × List Bool) : ℕ := 2 * stateBound3 α pw.1 + 1 + pw.2.length
  have hstep_bound (pw : CNF ℕ × List Bool) (i : ℕ) :
      Tst (seededStep^[i] (([Sparsify.root 3 pw.1], false), pw.2)) ≤ Rbound pw := by
    rw [hiter_seeded]
    obtain ⟨stk, acc, heq, hstk, hmem⟩ := (iterate_step3 hα hLB (leafDec pw.2) pw.1).2.2 i
    rw [heq]
    have hS := length_encState3_le hα hstk hmem (acc := acc)
    refine (hTst_le _).trans (Nat.mul_le_mul_left cS ?_)
    have h1 : ((encState (stk.map Subtype.val, acc)).length + 1) ^ dS ≤
        (stateBound3 α pw.1 + 1) ^ dS := Nat.pow_le_pow_left (by omega) dS
    dsimp only
    by_cases hc : (stk.map Subtype.val).isEmpty = false ∧
        isSparse (threshold 3 α) 3 ((stk.map Subtype.val).headD []) = true
    · rw [ite_eq_left hc]
      cases stk with
      | nil => simp at hc
      | cons s rest =>
        obtain ⟨w, hw, rfl⟩ := hmem s List.mem_cons_self
        simp only [List.map_cons, List.headD_cons] at h1 hc ⊢
        have hlen := length_walk3_le_of_isSparse hα hw hc.2
        have henc := length_encCNF_walk3_le hα hw
        have hℓ_le := (hleaf_bound pw.1 _ hlen henc (List.replicate (ℓ _) false)
          (List.length_replicate ..)).2
        have hlc := hleafCost_ge pw.1 pw.2 _ hlen henc
        have hpow := Nat.pow_le_pow_left
          (by omega : pw.2.length + ℓ ((rule3 hα).tree.walk (rootState3 pw.1) w).1 + 1 ≤
            pw.2.length + B pw.1 + 1) dUniv
        omega
    · rw [ite_eq_right hc]; omega
  have hIterO := ComputableInO.iterate (encIn := encPair encCNF encBits)
    (encB := encPair encState encBits)
    hRoundsO hInitO hStepO'
    (R := Rbound) (Q := Rbound) (B := Bbound)
    (fun pw i _ => hstep_bound pw i)
    (fun pw i _ => hstep_bound pw i)
    (fun pw i _ => by
      dsimp only [Function.comp_apply]
      rw [hiter_seeded]
      obtain ⟨stk, acc, heq, hstk, hmem⟩ := (iterate_step3 hα hLB (leafDec pw.2) pw.1).2.2 i
      rw [heq, length_encPair, encBits_apply]
      have hS := length_encState3_le hα hstk hmem (acc := acc)
      dsimp only [Bbound]; omega)
  have hVsp_raw := hWidthO.ite (hExtractO.comp hIterO) (ComputableInO.const false)
  let Tv_sp (pw : CNF ℕ × List Bool) : ℕ :=
    10 * (encPair encCNF encBits pw).length +
    ((encCNF pw.1).length + 1) ^ dw + ((encCNF pw.1).length + 1) ^ dn +
    ((encCNF pw.1).length + 1) ^ di +
    (Sparsify.rounds M pw.1 + 2) *
      (Rbound pw + Bbound pw + ((encNat (Sparsify.rounds M pw.1)).length + 1) ^ 2) +
    2 * (encPair encState encBits
      (seededStep^[Sparsify.rounds M pw.1] (([Sparsify.root 3 pw.1], false), pw.2))).length
  have hVsp_O : ComputableInO V_sp (encPair encCNF encBits) encBool Tv_sp Tv_sp := by
    refine (hVsp_raw.of_enc_eq fun _ => rfl).mono 1 (fun pw => ?_) (fun pw => ?_)
    all_goals
      dsimp only [Function.comp_apply, Tv_sp, seededStep, leafDec]
      have hmul : (Sparsify.rounds M pw.1 + 2) *
          (Rbound pw + Bbound pw + ((encNat (Sparsify.rounds M pw.1)).length + 1) ^ 2) =
          (Sparsify.rounds M pw.1 + 1) *
            (Rbound pw + Bbound pw + ((encNat (Sparsify.rounds M pw.1)).length + 1) ^ 2) +
          Rbound pw + Bbound pw + ((encNat (Sparsify.rounds M pw.1)).length + 1) ^ 2 := by ring
      have hsq : (encNat (Sparsify.rounds M pw.1)).length ≤
          ((encNat (Sparsify.rounds M pw.1)).length + 1) ^ 2 := by
        have h1 : (encNat (Sparsify.rounds M pw.1)).length + 1 ≤
            ((encNat (Sparsify.rounds M pw.1)).length + 1) ^ 2 :=
          Nat.le_self_pow (by decide) _
        omega
      split_ifs <;> omega
  clear hVsp_raw hIterO hExtractO hWidthO hInitO hRoundsO hStepO' hTst_le hWidthDeg hInitDeg
    hRoundsDeg hrtPoly hleafCost_ge hstep_bound
  -- Assemble the `ErrorModel.rp` solver `(B, V_sp)` at exponent `δ_r` and upgrade to `bounded`.
  have hRP_solver : SolvesWithErrorInExpTime (PromiseProblem.ofSet ThreeSAT) encCNF
      ErrorModel.rp CNF.numVars δ_r := by
    obtain ⟨cB, eB, hTB_le⟩ := hTB_bound
    set Efin := max eB (max dw (max dn (max di (3 * dS + 2 * e * dUniv + 2 * e + 6))))
    set K1 := (8 * C_B + 4) ^ dUniv + (c₂ + 1) ^ dS + 10 * C_B + 2 * c₂ + 60
    set K2 := c₀ * (c₁ + 1) ^ e + c₀ + 10
    set cFin := cB + 40 * (cS + 1) * (K1 + 8 * K2) + 200 * C_B + 200
    refine ⟨Efin, B, V_sp, TB, SB, Tv_sp, Tv_sp, cFin, hBO, hVsp_O, ?_, ?_, ?_⟩
    · -- Runtime bound when `w.length = B φ`.
      intro φ w hw_len
      have hfin_len : (encPair encState encBits
          (seededStep^[Sparsify.rounds M φ] (([Sparsify.root 3 φ], false), w))).length ≤
          2 * stateBound3 α φ + 1 + w.length := by
        rw [hiter_seeded]
        obtain ⟨stk, acc, heq, hstk, hmem⟩ :=
          (iterate_step3 hα hLB (leafDec w) φ).2.2 (Sparsify.rounds M φ)
        rw [heq, length_encPair, encBits_apply]
        have hS := length_encState3_le hα hstk hmem (acc := acc)
        dsimp only; omega
      have hres := rp_sparsify_time_bound (α := α) (M := M) (dUniv := dUniv) (dS := dS) (cS := cS)
        (C_B := C_B) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (e := e) (cB := cB) (eB := eB)
        (dw := dw) (dn := dn) (di := di) hM_pos hdUniv_pos hM_bound hTB_le hsb φ w hw_len _ hfin_len
      change (((encCNF φ).length + TB φ + Tv_sp (φ, w) : ℕ) : ℝ) ≤
        (cFin : ℝ) * (2 ^ (δ_r * φ.numVars) * (((encCNF φ).length : ℝ) + 1) ^ Efin) + cFin at hres
      rw [Nat.cast_add, Nat.cast_add] at hres
      exact hres
    · -- Yes-instances (`φ ∈ ThreeSAT`): at least one leaf `ψ*` is satisfiable, so rejection ≤ 1/2.
      intro φ hφ
      obtain ⟨hw3, σ, hσ⟩ := hφ
      have hall3 : (φ.all fun c => decide (c.length ≤ 3)) = true :=
        List.all_eq_true.mpr fun c hc => decide_eq_true (hw3 c hc)
      have hroot : Sparsify.root 3 φ = normalize φ := ite_eq_left hall3
      have hsat0 : ((rule3 hα).toClauseSet (rootState3 φ)).Sat σ := by
        change (Sparsify.root 3 φ).toClauseSet.Sat σ
        rw [hroot, sat_toClauseSet_normalize_iff]; exact hσ
      obtain ⟨lw, hlw_leaf, hlw_sat⟩ :=
        (BranchingRule.exists_isLeafWord_sat_iff
          (one_le_threshold (by decide : 1 ≤ 3) hα) (rootState3 φ) σ).mpr hsat0
      set ψStar := ((rule3 hα).tree.walk (rootState3 φ) lw).1
      have hψ_w3 : ∀ c ∈ ψStar, c.length ≤ 3 :=
        fun c hc => length_le_of_mem_walk3 hα hw3 hlw_leaf.isNodeWord hc
      have hψ_sat : ψStar.Satisfiable :=
        ⟨σ, (CNF.sat_toClauseSet_iff ψStar σ).mp hlw_sat⟩
      have hψ_in3 : ψStar ∈ (PromiseProblem.ofSet ThreeSAT).yes := ⟨hψ_w3, hψ_sat⟩
      have hψ_sparse : isSparse (threshold 3 α) 3 ψStar = true :=
        (isSparse_eq_true_iff (one_le_threshold (by decide : 1 ≤ 3) hα)
          ((rule3 hα).tree.walk (rootState3 φ) lw).2).mpr hlw_leaf.isLeaf_walk
      have hψ_len : ψStar.length ≤ Sparsify.occBound 3 α * φ.numVars + 1 :=
        length_walk3_le_of_isSparse hα hlw_leaf.isNodeWord hψ_sparse
      have hψ_enc : (encCNF ψStar).length ≤ nodeBound3 α φ :=
        length_encCNF_walk3_le hα hlw_leaf.isNodeWord
      have hℓ_le : ℓ ψStar ≤ B φ :=
        (hleaf_bound φ ψStar hψ_len hψ_enc (List.replicate (ℓ ψStar) false)
          (List.length_replicate ..)).2
      have hsub : (Finset.univ.filter fun x : Fin (B φ) → Bool =>
          (!V_sp (φ, List.ofFn x)) = true) ⊆
          (Finset.univ.filter fun x : Fin (B φ) → Bool =>
            V (ψStar, (List.ofFn x).take (ℓ ψStar)) = false) := by
        intro x hx
        have hVsp_f : V_sp (φ, List.ofFn x) = false := by
          simpa using (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hne
        have hVt : V (ψStar, (List.ofFn x).take (ℓ ψStar)) = true :=
          Bool.eq_true_of_not_eq_false hne
        have hld : leafDec (List.ofFn x) ψStar = true := by
          simp [leafDec, hℓ_le, hVt]
        have hrun := (iterate_step3 hα hLB (leafDec (List.ofFn x)) φ).2.1
        have hVsp_t : V_sp (φ, List.ofFn x) = true := by
          dsimp only [V_sp]
          rw [ite_eq_left hall3, hiter_seeded]
          exact hrun.mpr ⟨lw, hlw_leaf, hld⟩
        rw [hVsp_f] at hVsp_t; cases hVsp_t
      have hcard_le : acceptCount (fun p => !V_sp p) φ (B φ) ≤
          acceptCount (fun p => !V p) ψStar (ℓ ψStar) * 2 ^ (B φ - ℓ ψStar) := by
        rw [← card_reject_take_le V ψStar hℓ_le]
        exact Finset.card_le_card hsub
      have hyesStar := hyes ψStar hψ_in3
      have h2pow_eq : (2 : ℝ) ^ (ℓ ψStar) * (2 : ℝ) ^ (B φ - ℓ ψStar) = (2 : ℝ) ^ (B φ) := by
        rw [← pow_add, Nat.add_sub_of_le hℓ_le]
      calc (acceptCount (fun p => !V_sp p) φ (B φ) : ℝ)
          ≤ (acceptCount (fun p => !V p) ψStar (ℓ ψStar) : ℝ) * (2 : ℝ) ^ (B φ - ℓ ψStar) := by
            exact_mod_cast hcard_le
        _ ≤ (ErrorModel.rp.yesErr * (2 : ℝ) ^ (ℓ ψStar)) * (2 : ℝ) ^ (B φ - ℓ ψStar) :=
            mul_le_mul_of_nonneg_right hyesStar (by positivity)
        _ = ErrorModel.rp.yesErr * (2 : ℝ) ^ (B φ) := by rw [mul_assoc, h2pow_eq]
    · -- No-instances (`φ ∉ ThreeSAT`): `V_sp (φ, w) = false` for all `w` of length `B φ`.
      intro φ hφ
      have h0 : acceptCount V_sp φ (B φ) = 0 := by
        rw [acceptCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ htrue
        dsimp only [V_sp] at htrue
        by_cases hall3 : (φ.all fun c => decide (c.length ≤ 3)) = true
        · rw [ite_eq_left hall3, hiter_seeded] at htrue
          obtain ⟨lw, hlw_leaf, hld⟩ :=
            (iterate_step3 hα hLB (leafDec (List.ofFn x)) φ).2.1.mp htrue
          have hw3 : ∀ c ∈ φ, c.length ≤ 3 := fun c hc =>
            decide_eq_true_eq.mp (List.all_eq_true.mp hall3 c hc)
          set ψ := ((rule3 hα).tree.walk (rootState3 φ) lw).1
          have hψ_not3 : ψ ∈ (PromiseProblem.ofSet ThreeSAT).no := by
            intro hψ_in
            apply hφ
            refine ⟨hw3, ?_⟩
            obtain ⟨σ, hσ⟩ := hψ_in.2
            have hroot : Sparsify.root 3 φ = normalize φ := ite_eq_left hall3
            have hsat_root : ((rule3 hα).toClauseSet (rootState3 φ)).Sat σ :=
              (BranchingRule.exists_isLeafWord_sat_iff
                (one_le_threshold (by decide : 1 ≤ 3) hα) (rootState3 φ) σ).mp
                ⟨lw, hlw_leaf, (CNF.sat_toClauseSet_iff ψ σ).mpr hσ⟩
            change (Sparsify.root 3 φ).toClauseSet.Sat σ at hsat_root
            rw [hroot, sat_toClauseSet_normalize_iff] at hsat_root
            exact ⟨σ, hsat_root⟩
          have hnoψ := hno ψ hψ_not3
          simp only [ErrorModel.rp, ErrorModel.oneSidedRP, zero_mul] at hnoψ
          have hzero : acceptCount V ψ (ℓ ψ) = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hnoψ)
          dsimp only [leafDec] at hld
          split_ifs at hld with hle
          have hle' : ℓ ψ ≤ B φ := by simpa using decide_eq_true_eq.mp hle
          have hpos : 0 < acceptCount V ψ (ℓ ψ) :=
            acceptCount_pos_iff.mpr ⟨(List.ofFn x).take (ℓ ψ), by simp [hle'], hld⟩
          omega
        · rw [ite_eq_right hall3] at htrue; cases htrue
      simp [h0, ErrorModel.rp, ErrorModel.oneSidedRP]
  obtain ⟨eFin, hRP_O⟩ := hRP_solver
  exact ⟨eFin, hRP_O.oneSidedRP_to_twoSided (fun _ => by positivity) (by norm_num) (by norm_num)⟩

end RandSparsification

end Papers.arxiv_2407_07051
