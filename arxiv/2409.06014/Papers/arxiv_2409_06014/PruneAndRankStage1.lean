module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Cslib.Probability.PMF
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Adaptive Tree Composition and Stage 1 of `PruneAndRank`

This module provides monadic composition `treeBindPMF` of deterministic decision trees with
randomized continuations and formalizes Stage 1 of Algorithm 2 (`alg:prune-and-rank`,
`main.tex:397-405`) together with **Lemma 11** (`lem:prune-and-rank-stage-1`).

## Main definitions

* `treeBindPMF`: compose a `DecisionTree ι α` with `α → PMF (DecisionTree ι β)`.
* `tourneyMaxTree`, `pruneListTree`, `stage1DetTree`, `stage1Alg`: Stage 1 pruning algorithm.

## Main results

* `treeBindPMF_map_eval`, `treeBindPMF_depth_le`, `treeBindPMF_eval_prop`.
* `stage1Alg_depth_le`: deterministic `≤ 3 * n` query bound for Stage 1.
* `pruneAndRank_stage1_prob` (**Lemma 11**, `lem:prune-and-rank-stage-1`, `main.tex:425-428`):
  Stage 1 reduces `X` to at most `k^{1+c}` elements containing `I.max` with probability at least
  `1 - 5 * k^{-c} * log k`.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib Cslib.Probability

/-! ### Monadic Composition of Decision Trees and PMFs -/

/-- Compose a deterministic decision tree `t : DecisionTree ι α` with a randomized continuation
`f : α → PMF (DecisionTree ι β)` into a single distribution over `DecisionTree ι β`. -/
noncomputable def treeBindPMF {ι α β : Type*} :
    DecisionTree ι α → (α → PMF (DecisionTree ι β)) → PMF (DecisionTree ι β)
  | DecisionTree.leaf a, f => f a
  | DecisionTree.node i t₀ t₁, f =>
    (treeBindPMF t₀ f).bind fun u₀ ↦
      (treeBindPMF t₁ f).map fun u₁ ↦ DecisionTree.node i u₀ u₁

theorem treeBindPMF_map_eval {ι α β : Type*} (t : DecisionTree ι α)
    (f : α → PMF (DecisionTree ι β)) (x : ι → Bool) :
    (treeBindPMF t f).map (fun u ↦ u.eval x) = (f (t.eval x)).map (fun u ↦ u.eval x) := by
  induction t with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeBindPMF, DecisionTree.eval_node]
    rw [PMF.map_bind]
    cases hxi : x i
    · simp only [Bool.cond_false]
      have hconst : ∀ u₀ : DecisionTree ι β,
          ((treeBindPMF t₁ f).map fun u₁ ↦ DecisionTree.node i u₀ u₁).map (fun u ↦ u.eval x) =
            PMF.pure (u₀.eval x) := by
        intro u₀
        rw [PMF.map_comp]
        have heq : (fun u ↦ u.eval x) ∘ (fun u₁ ↦ DecisionTree.node i u₀ u₁) =
            Function.const _ (u₀.eval x) := by
          funext u₁
          simp [DecisionTree.eval_node, hxi]
        rw [heq, PMF.map_const]
      simp only [hconst]
      change (treeBindPMF t₀ f).map (fun u₀ ↦ u₀.eval x) = _
      exact ih₀
    · simp only [Bool.cond_true]
      have hconst : ∀ u₀ : DecisionTree ι β,
          ((treeBindPMF t₁ f).map fun u₁ ↦ DecisionTree.node i u₀ u₁).map (fun u ↦ u.eval x) =
            (treeBindPMF t₁ f).map (fun u₁ ↦ u₁.eval x) := by
        intro u₀
        rw [PMF.map_comp]
        have heq : (fun u ↦ u.eval x) ∘ (fun u₁ ↦ DecisionTree.node i u₀ u₁) =
            fun u₁ ↦ u₁.eval x := by
          funext u₁
          simp [DecisionTree.eval_node, hxi]
        rw [heq]
      simp only [hconst, PMF.bind_const]
      exact ih₁

theorem treeBindPMF_depth_le {ι α β : Type*} (t : DecisionTree ι α)
    (f : α → PMF (DecisionTree ι β)) {d : ℕ}
    (hf : ∀ a, ∀ u ∈ (f a).support, u.depth ≤ d) :
    ∀ u ∈ (treeBindPMF t f).support, u.depth ≤ t.depth + d := by
  induction t with
  | leaf a =>
    intro u hu
    simpa [treeBindPMF, DecisionTree.depth_leaf] using hf a u hu
  | node i t₀ t₁ ih₀ ih₁ =>
    intro u hu
    simp only [treeBindPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hu
    rcases hu with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
    simp only [DecisionTree.depth_node]
    have h0 := ih₀ u₀ hu₀
    have h1 := ih₁ u₁ hu₁
    omega

theorem treeBindPMF_eval_prop {ι α β : Type*} (t : DecisionTree ι α)
    (f : α → PMF (DecisionTree ι β)) (P : β → Prop)
    (hf : ∀ a, ∀ u ∈ (f a).support, ∀ x, P (u.eval x)) :
    ∀ u ∈ (treeBindPMF t f).support, ∀ x, P (u.eval x) := by
  induction t with
  | leaf a => exact hf a
  | node i t₀ t₁ ih₀ ih₁ =>
    intro u hu x
    simp only [treeBindPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hu
    rcases hu with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
    rw [DecisionTree.eval_node]
    cases x i
    · exact ih₀ u₀ hu₀ x
    · exact ih₁ u₁ hu₁ x

/-! ### Stage 1 of Algorithm 2 (`alg:prune-and-rank` lines 1–8, `lem:prune-and-rank-stage-1`) -/

/-- Tournament-max decision tree comparing each sampled element in `ys` against the current
candidate `cur`. -/
def tourneyMaxTree {n : ℕ} : List (Fin n) → Fin n → DecisionTree (Pair n) (Fin n)
  | [], cur => DecisionTree.leaf cur
  | y :: ys, cur =>
    if hne : y = cur then tourneyMaxTree ys cur
    else
      DecisionTree.node (Pair.ofNe hne)
        (tourneyMaxTree ys (if y < cur then y else cur))
        (tourneyMaxTree ys (if y < cur then cur else y))

private theorem tourneyMaxTree_depth_le {n : ℕ} (ys : List (Fin n)) (cur : Fin n) :
    (tourneyMaxTree ys cur).depth ≤ ys.length := by
  induction ys generalizing cur with
  | nil => simp [tourneyMaxTree, DecisionTree.depth_leaf]
  | cons y ys ih =>
    simp only [tourneyMaxTree, List.length_cons]
    by_cases hne : y = cur
    · simp only [hne, ↓reduceDIte]
      exact le_trans (ih cur) (Nat.le_succ _)
    · simp only [hne, ↓reduceDIte, DecisionTree.depth_node]
      have h0 := ih (if y < cur then y else cur)
      have h1 := ih (if y < cur then cur else y)
      omega

private theorem tourneyMaxTree_eval {n : ℕ} (G : CompGraph n) (ys : List (Fin n)) (cur : Fin n) :
    (tourneyMaxTree ys cur).eval G = ys.foldl (fun t y ↦ if G.gt y t then y else t) cur := by
  induction ys generalizing cur with
  | nil => simp [tourneyMaxTree, DecisionTree.eval_leaf]
  | cons y ys ih =>
    simp only [tourneyMaxTree, List.foldl_cons]
    by_cases hne : y = cur
    · subst hne
      simp [G.gt_irrefl, ih]
    · simp only [hne, ↓reduceDIte, DecisionTree.eval_node]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte, Pair.ofNe_lt hlt, CompGraph.gt_of_lt_iff G hlt]
        cases hval : G ⟨y, cur, hlt⟩ <;> simp [ih]
      · have hnot : ¬ y < cur := not_lt.mpr (le_of_lt hgt)
        simp only [hnot, ↓reduceIte, Pair.ofNe_gt hgt, CompGraph.gt_of_gt_iff G hgt]
        cases hval : G ⟨cur, y, hgt⟩ <;> simp [ih]

/-- Pruning decision tree comparing every element of `xs` against threshold `t`, keeping those
not smaller than `t`. -/
def pruneListTree {n : ℕ} (t : Fin n) :
    List (Fin n) → Finset (Fin n) → DecisionTree (Pair n) (Finset (Fin n))
  | [], acc => DecisionTree.leaf acc
  | x :: xs, acc =>
    if hne : x = t then pruneListTree t xs (insert x acc)
    else
      DecisionTree.node (Pair.ofNe hne)
        (pruneListTree t xs (if x < t then insert x acc else acc))
        (pruneListTree t xs (if x < t then acc else insert x acc))

private theorem pruneListTree_depth_le {n : ℕ} (t : Fin n) (xs : List (Fin n))
    (acc : Finset (Fin n)) : (pruneListTree t xs acc).depth ≤ xs.length := by
  induction xs generalizing acc with
  | nil => simp [pruneListTree, DecisionTree.depth_leaf]
  | cons x xs ih =>
    simp only [pruneListTree, List.length_cons]
    by_cases hne : x = t
    · simp only [hne, ↓reduceDIte]
      exact le_trans (ih _) (Nat.le_succ _)
    · simp only [hne, ↓reduceDIte, DecisionTree.depth_node]
      have h0 := ih (if x < t then insert x acc else acc)
      have h1 := ih (if x < t then acc else insert x acc)
      omega

private theorem pruneListTree_eval {n : ℕ} (G : CompGraph n) (t : Fin n)
    (xs : List (Fin n)) (acc : Finset (Fin n)) :
    (pruneListTree t xs acc).eval G = acc ∪ (xs.toFinset.filter fun x ↦ ¬ G.gt t x) := by
  induction xs generalizing acc with
  | nil => simp [pruneListTree, DecisionTree.eval_leaf]
  | cons x xs ih =>
    simp only [pruneListTree]
    by_cases hne : x = t
    · subst hne
      simp only [↓reduceDIte, ih]
      ext u
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset,
        List.mem_cons]
      have hirr : ¬ G.gt x x := G.gt_irrefl x
      by_cases hux : u = x
      · subst hux; simp [hirr]
      · simp [hux]
    · simp only [hne, ↓reduceDIte, DecisionTree.eval_node]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        rw [Pair.ofNe_lt hlt]
        cases hval : G ⟨x, t, hlt⟩
        · simp only [Bool.cond_false, ih]
          have hnot : ¬ G.gt t x := by
            rw [CompGraph.gt_of_gt_iff G hlt]; simp [hval]
          ext u
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset,
            List.mem_cons]
          constructor
          · rintro ((rfl | hu) | ⟨hu, hng⟩)
            · exact Or.inr ⟨Or.inl rfl, hnot⟩
            · exact Or.inl hu
            · exact Or.inr ⟨Or.inr hu, hng⟩
          · rintro (hu | ⟨rfl | hu, hng⟩)
            · exact Or.inl (Or.inr hu)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hu, hng⟩
        · simp only [Bool.cond_true, ih]
          have hgt_tx : G.gt t x := by
            rw [CompGraph.gt_of_gt_iff G hlt]; exact hval
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          constructor
          · rintro (hu | ⟨hu, hng⟩)
            · exact Or.inl hu
            · exact Or.inr ⟨Or.inr hu, hng⟩
          · rintro (hu | ⟨rfl | hu, hng⟩)
            · exact Or.inl hu
            · exact (hng hgt_tx).elim
            · exact Or.inr ⟨hu, hng⟩
      · have hnot_lt : ¬ x < t := not_lt.mpr (le_of_lt hgt)
        simp only [hnot_lt, ↓reduceIte]
        rw [Pair.ofNe_gt hgt]
        cases hval : G ⟨t, x, hgt⟩
        · simp only [Bool.cond_false, ih]
          have hgt_tx : G.gt t x := by
            rw [CompGraph.gt_of_lt_iff G hgt]; exact hval
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          constructor
          · rintro (hu | ⟨hu, hng⟩)
            · exact Or.inl hu
            · exact Or.inr ⟨Or.inr hu, hng⟩
          · rintro (hu | ⟨rfl | hu, hng⟩)
            · exact Or.inl hu
            · exact (hng hgt_tx).elim
            · exact Or.inr ⟨hu, hng⟩
        · simp only [Bool.cond_true, ih]
          have hnot : ¬ G.gt t x := by
            rw [CompGraph.gt_of_lt_iff G hgt]; simp [hval]
          ext u
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset,
            List.mem_cons]
          constructor
          · rintro ((rfl | hu) | ⟨hu, hng⟩)
            · exact Or.inr ⟨Or.inl rfl, hnot⟩
            · exact Or.inl hu
            · exact Or.inr ⟨Or.inr hu, hng⟩
          · rintro (hu | ⟨rfl | hu, hng⟩)
            · exact Or.inl (Or.inr hu)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hu, hng⟩

/-- Stage 1 sample count `s₁ = ⌊2 * n * log k / k^{1 + c}⌋` (`main.tex:399`). -/
noncomputable def stage1SampleCount (n k : ℕ) (c : ℝ) : ℕ :=
  Nat.floor (2 * (n : ℝ) * Real.log k / (k : ℝ) ^ (1 + c))

/-- Deterministic decision tree for Stage 1 given a fixed sequence `σ : Fin s → Fin n` of
sampled elements. -/
def stage1DetTree {n s : ℕ} (σ : Fin s → Fin n) : DetAlg n :=
  match s with
  | 0 => DecisionTree.leaf Finset.univ
  | m + 1 =>
    let ys : List (Fin n) := (List.finRange m).map fun j ↦ σ j.succ
    (tourneyMaxTree ys (σ 0)).bind fun t ↦ pruneListTree t (List.finRange n) ∅

/-- Stage 1 randomized algorithm: sample `stage1SampleCount n k c` elements independently and
uniformly from `Fin n`, find their tournament winner `t`, and prune all elements smaller than
`t`. -/
noncomputable def stage1Alg (n k : ℕ) (hn : 0 < n) (c : ℝ) : RandAlg n :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (PMF.uniformOfFintype (Fin (stage1SampleCount n k c) → Fin n)).map stage1DetTree

theorem stage1SampleCount_le_two_mul {n k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) :
    stage1SampleCount n k c ≤ 2 * n := by
  unfold stage1SampleCount
  refine Nat.floor_le_of_le ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hlog_le : Real.log k ≤ (k : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hk_pos
    linarith
  have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ (1 + c) := by
    conv_lhs => rw [← Real.rpow_one (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ (1 + c) := Real.rpow_pos_of_pos hk_pos _
  rw [div_le_iff₀ hpow_pos]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hcast]
  nlinarith

private theorem stage1DetTree_depth_le {n s : ℕ} (σ : Fin s → Fin n) :
    (stage1DetTree σ).depth ≤ s + n := by
  cases s with
  | zero => simp [stage1DetTree, DecisionTree.depth_leaf]
  | succ m =>
    unfold stage1DetTree
    dsimp only
    have h1 := DecisionTree.depth_bind_le
      (tourneyMaxTree ((List.finRange m).map fun j ↦ σ j.succ) (σ 0))
      (fun w ↦ pruneListTree w (List.finRange n) ∅)
      (fun w ↦ by simpa [List.length_finRange] using pruneListTree_depth_le w (List.finRange n) ∅)
    have h2 : (tourneyMaxTree ((List.finRange m).map fun j ↦ σ j.succ) (σ 0)).depth ≤ m := by
      simpa [List.length_finRange] using
        tourneyMaxTree_depth_le ((List.finRange m).map fun j ↦ σ j.succ) (σ 0)
    omega

/-- Worst-case query bound for Stage 1 (`main.tex:423`): every tree in the support of
`stage1Alg` has query depth at most `3 * n`. -/
theorem stage1Alg_depth_le {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c) :
    (stage1Alg n k hn c).DepthLe (3 * n) := by
  intro t ht
  rw [stage1Alg, PMF.mem_support_map_iff] at ht
  rcases ht with ⟨σ, _, rfl⟩
  have hs_le : stage1SampleCount n k c ≤ 2 * n := stage1SampleCount_le_two_mul hk hc0
  have hd := stage1DetTree_depth_le σ
  omega

/-- In a valid instance `I`, if `t` is the tournament-max of a list `l` of uncorrupted elements,
then `t` is uncorrupted and dominates every other element in `l`. -/
private theorem foldl_max_uncorrupted {n k : ℕ} (I : Instance n k) (ys : List (Fin n))
    (cur : Fin n) (hcur : cur ∉ I.corrupted) (hys : ∀ y ∈ ys, y ∉ I.corrupted) :
    let t := ys.foldl (fun a b ↦ if I.graph.gt b a then b else a) cur
    t ∉ I.corrupted ∧ (cur ≠ t → I.graph.gt t cur) ∧ ∀ y ∈ ys, y ≠ t → I.graph.gt t y := by
  induction ys generalizing cur with
  | nil =>
    refine ⟨hcur, fun h ↦ (h rfl).elim, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons y ys ih =>
    have hy : y ∉ I.corrupted := hys y List.mem_cons_self
    have hys' : ∀ z ∈ ys, z ∉ I.corrupted := fun z hz ↦ hys z (List.mem_cons_of_mem y hz)
    set cur' := if I.graph.gt y cur then y else cur
    have hcur' : cur' ∉ I.corrupted := by
      dsimp [cur']; split_ifs <;> assumption
    obtain ⟨ht_unc, hcur'_le, hys_le⟩ := ih cur' hcur' hys'
    refine ⟨ht_unc, ?_, ?_⟩
    · intro hne
      by_cases hgt : I.graph.gt y cur
      · have hcur'_eq : cur' = y := by simp [cur', hgt]
        simp only [List.foldl_cons, hgt, ↓reduceIte]
        by_cases hyt : y = ys.foldl (fun a b ↦ if I.graph.gt b a then b else a) y
        · exact hyt ▸ hgt
        · rw [hcur'_eq] at hcur'_le ht_unc
          exact I.uncorrupted_trans _ ht_unc y hy cur hcur (hcur'_le hyt) hgt
      · have hcur'_eq : cur' = cur := by simp [cur', hgt]
        simp only [List.foldl_cons, hgt, ↓reduceIte] at hne ⊢
        rw [hcur'_eq] at hcur'_le
        exact hcur'_le hne
    · intro z hz hzt
      rcases List.mem_cons.mp hz with hzy | hzys
      · subst z
        by_cases hgt : I.graph.gt y cur
        · have hcur'_eq : cur' = y := by simp [cur', hgt]
          simp only [List.foldl_cons, hgt, ↓reduceIte] at hzt ⊢
          rw [hcur'_eq] at hcur'_le
          exact hcur'_le hzt
        · have hcur'_eq : cur' = cur := by simp [cur', hgt]
          simp only [List.foldl_cons, hgt, ↓reduceIte] at hzt ⊢
          rw [hcur'_eq] at hcur'_le ht_unc
          by_cases hyc : y = cur
          · subst hyc; exact hcur'_le hzt
          · have hcy : I.graph.gt cur y := (I.graph.not_gt_iff_gt_of_ne hyc).mp hgt
            by_cases hct : cur = ys.foldl (fun a b ↦ if I.graph.gt b a then b else a) cur
            · exact hct ▸ hcy
            · exact I.uncorrupted_trans _ ht_unc cur hcur y hy (hcur'_le hct) hcy
      · exact hys_le z hzys hzt

/-- **Lemma 11** (`lem:prune-and-rank-stage-1`, `main.tex:425-428`): for all `k ≥ 2`,
`0 < c ≤ 1`, `2 * k + 1 < n`, and every valid `I : Instance n k`, Stage 1 reduces `Finset.univ`
to a set `X'` of at most `k^{1 + c}` elements containing `I.max` with probability at least
`1 - 5 * k^{-c} * log k`. -/
theorem pruneAndRank_stage1_prob {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 < n)
    {c : ℝ} (hc1 : c ≤ 1) (I : Instance n k) :
    1 - 5 * (k : ℝ) ^ (-c) * Real.log k ≤
      ((stage1Alg n k (by omega) c).toOuterMeasure
        {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
          ((t.eval I.graph).card : ℝ) ≤ (k : ℝ) ^ (1 + c)}).toReal := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set s₁ := stage1SampleCount n k c
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlog2_le : Real.log 2 ≤ Real.log k :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  -- Case 1: if k^c < 3, the bound 1 - 5 * k^(-c) * log k is already negative.
  by_cases hkc : (k : ℝ) ^ c < 3
  · have hkc_pos : 0 < (k : ℝ) ^ c := Real.rpow_pos_of_pos hk_pos c
    have hinv : (1 / 3 : ℝ) < (k : ℝ) ^ (-c) := by
      rw [Real.rpow_neg (le_of_lt hk_pos), ← one_div]
      exact one_div_lt_one_div_of_lt hkc_pos hkc
    have hlog2 := Real.log_two_gt_d9
    have hneg : 1 - 5 * (k : ℝ) ^ (-c) * Real.log k ≤ 0 := by nlinarith
    exact le_trans hneg ENNReal.toReal_nonneg
  push Not at hkc
  -- Reduce to failure probability on uniform samples σ : Fin s₁ → Fin n.
  set μ := PMF.uniformOfFintype (Fin s₁ → Fin n)
  set Good : Set (Fin s₁ → Fin n) :=
    {σ | I.max (by omega) ∈ (stage1DetTree σ).eval I.graph ∧
         (((stage1DetTree σ).eval I.graph).card : ℝ) ≤ (k : ℝ) ^ (1 + c)}
  have hmap_prob :
      ((stage1Alg n k (by omega) c).toOuterMeasure
        {t : DetAlg n | I.max (by omega) ∈ t.eval I.graph ∧
          ((t.eval I.graph).card : ℝ) ≤ (k : ℝ) ^ (1 + c)}).toReal =
      (μ.toOuterMeasure Good).toReal := by
    rw [stage1Alg, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap_prob]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good
  suffices hbad : (μ.toOuterMeasure Goodᶜ).toReal ≤ 5 * (k : ℝ) ^ (-c) * Real.log k by linarith
  -- Event E1: all s₁ samples are uncorrupted.
  -- Event E2 (when k^(1+c) < n): at least one sample lands in TopH (top ⌊k^(1+c)⌋ - k uncorrupted).
  set Bad1 : Set (Fin s₁ → Fin n) := {σ | ∃ j : Fin s₁, σ j ∈ I.corrupted}
  have hBad1_prob : (μ.toOuterMeasure Bad1).toReal ≤ 2 * (k : ℝ) ^ (-c) * Real.log k := by
    have hunion : Bad1 = ⋃ j : Fin s₁, {σ : Fin s₁ → Fin n | σ j ∈ I.corrupted} := by
      ext σ; simp [Bad1]
    -- Count-based union bound over j : Fin s₁.
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcnt_gen : ∀ s : ℕ,
        (Finset.univ.filter fun σ : Fin s → Fin n ↦ ∃ j : Fin s, σ j ∈ I.corrupted).card ≤
          s * (k * n ^ (s - 1)) := by
      intro s
      cases s with
      | zero => simp
      | succ m =>
        have hsub : (Finset.univ.filter fun σ : Fin (m + 1) → Fin n ↦
              ∃ j : Fin (m + 1), σ j ∈ I.corrupted) ⊆
            Finset.univ.biUnion fun j : Fin (m + 1) ↦
              Finset.univ.filter fun σ : Fin (m + 1) → Fin n ↦ σ j ∈ I.corrupted := by
          intro σ hσ
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hσ).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hj⟩⟩
        have hj_card : ∀ j : Fin (m + 1),
            (Finset.univ.filter fun σ : Fin (m + 1) → Fin n ↦ σ j ∈ I.corrupted).card =
            k * n ^ m := by
          intro j
          let T : Fin (m + 1) → Finset (Fin n) := fun l ↦ if l = j then I.corrupted else Finset.univ
          have hpi : (Finset.univ.filter fun σ : Fin (m + 1) → Fin n ↦ σ j ∈ I.corrupted) =
              Fintype.piFinset T := by
            ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
            constructor
            · intro h l; by_cases hl : l = j <;> simp [hl, h]
            · intro h; simpa using h j
          rw [hpi, Fintype.card_piFinset,
            ← Finset.mul_prod_erase Finset.univ (fun l ↦ (T l).card) (Finset.mem_univ j)]
          have h1 : (T j).card = k := by simp [T, I.card_corrupted]
          have h2 : ∏ l ∈ Finset.univ.erase j, (T l).card = n ^ m := by
            have hcongr : ∀ l ∈ Finset.univ.erase j, (T l).card = n := by
              intro l hl
              have hne : l ≠ j := (Finset.mem_erase.mp hl).1
              simp [T, hne]
            rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            simp
          rw [h1, h2]
        calc (Finset.univ.filter fun σ : Fin (m + 1) → Fin n ↦
                ∃ j : Fin (m + 1), σ j ∈ I.corrupted).card
            ≤ ∑ j : Fin (m + 1),
                (Finset.univ.filter fun σ : Fin (m + 1) → Fin n ↦ σ j ∈ I.corrupted).card :=
              le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ = (m + 1) * (k * n ^ m) := by simp [hj_card]
    have hcnt : (Finset.univ.filter fun σ : Fin s₁ → Fin n ↦ σ ∈ Bad1).card ≤
        s₁ * (k * n ^ (s₁ - 1)) := hcnt_gen s₁
    have hcard_all : Fintype.card (Fin s₁ → Fin n) = n ^ s₁ := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_all]
    by_cases hs0 : s₁ = 0
    · have h0 : (Finset.univ.filter fun σ : Fin s₁ → Fin n ↦ σ ∈ Bad1).card = 0 := by
        have hzero : s₁ * (k * n ^ (s₁ - 1)) = 0 := by rw [hs0, zero_mul]
        omega
      simp only [h0, Nat.cast_zero, zero_div]
      positivity
    · have hs_pos : 0 < s₁ := Nat.pos_of_ne_zero hs0
      have hcnt' : ((Finset.univ.filter fun σ : Fin s₁ → Fin n ↦ σ ∈ Bad1).card : ℝ) ≤
          (s₁ : ℝ) * (k : ℝ) * (n : ℝ) ^ (s₁ - 1) := by
        have hcast : ((Finset.univ.filter fun σ : Fin s₁ → Fin n ↦ σ ∈ Bad1).card : ℝ) ≤
            ((s₁ * (k * n ^ (s₁ - 1)) : ℕ) : ℝ) := by exact_mod_cast hcnt
        push_cast at hcast ⊢
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_le : (s₁ : ℝ) ≤ 2 * (n : ℝ) * Real.log k / (k : ℝ) ^ (1 + c) :=
        Nat.floor_le (by positivity)
      have hpow_eq : ((n ^ s₁ : ℕ) : ℝ) = (n : ℝ) ^ (s₁ - 1) * (n : ℝ) := by
        push_cast
        rw [← pow_succ, Nat.sub_add_cancel hs_pos]
      calc ((Finset.univ.filter fun σ : Fin s₁ → Fin n ↦ σ ∈ Bad1).card : ℝ) / ((n ^ s₁ : ℕ) : ℝ)
          ≤ ((s₁ : ℝ) * (k : ℝ) * (n : ℝ) ^ (s₁ - 1)) / ((n : ℝ) ^ (s₁ - 1) * (n : ℝ)) := by
            rw [hpow_eq]
            exact div_le_div_of_nonneg_right hcnt' (by positivity)
        _ = (s₁ : ℝ) * (k : ℝ) / (n : ℝ) := by
            field_simp
        _ ≤ (2 * (n : ℝ) * Real.log k / (k : ℝ) ^ (1 + c)) * (k : ℝ) / (n : ℝ) := by
            gcongr
        _ = 2 * (k : ℝ) ^ (-c) * Real.log k := by
            rw [Real.rpow_add hk_pos, Real.rpow_one, Real.rpow_neg (le_of_lt hk_pos)]
            field_simp
  -- For any σ ∉ Bad1, stage1DetTree σ always keeps I.max.
  have hmax_aux : ∀ (s : ℕ) (σ : Fin s → Fin n), (∀ j : Fin s, σ j ∉ I.corrupted) →
      I.max (by omega) ∈ (stage1DetTree σ).eval I.graph := by
    intro s σ hσ
    cases s with
    | zero => simp [stage1DetTree, DecisionTree.eval_leaf]
    | succ m =>
      simp only [stage1DetTree, DecisionTree.eval_bind, tourneyMaxTree_eval, pruneListTree_eval,
        Finset.empty_union, Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and]
      have ht_unc := (foldl_max_uncorrupted I
        ((List.finRange m).map fun j ↦ σ j.succ) (σ 0)
        (hσ 0) (fun y hy ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          exact hσ j.succ)).1
      intro hgt
      have hne : _ ≠ I.max (by omega) := I.graph.gt_ne hgt
      exact I.graph.gt_asymm hgt (I.max_gt_uncorrupted (by omega) ht_unc hne)
  have hmax_of_not_Bad1 : ∀ σ : Fin s₁ → Fin n, σ ∉ Bad1 →
      I.max (by omega) ∈ (stage1DetTree σ).eval I.graph := by
    intro σ hσ
    simp only [Bad1, Set.mem_ofPred_eq, not_exists] at hσ
    exact hmax_aux s₁ σ hσ
  -- Case 2: n ≤ k^(1 + c) — size bound holds unconditionally!
  by_cases hn_le : (n : ℝ) ≤ (k : ℝ) ^ (1 + c)
  · have hsub : Goodᶜ ⊆ Bad1 := by
      intro σ hnot
      by_contra hnot1
      apply hnot
      refine ⟨hmax_of_not_Bad1 σ hnot1, ?_⟩
      have hcard : ((stage1DetTree σ).eval I.graph).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ ((stage1DetTree σ).eval I.graph)
      exact le_trans (by exact_mod_cast hcard) hn_le
    have hle := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
    have hpos : 0 ≤ (k : ℝ) ^ (-c) * Real.log k := by positivity
    linarith
  -- Case 3: k^(1 + c) < n and 3 ≤ k^c.
  push Not at hn_le
  set h : ℕ := Nat.floor ((k : ℝ) ^ (1 + c)) - k
  have hk1c_ge_3k : 3 * (k : ℝ) ≤ (k : ℝ) ^ (1 + c) := by
    rw [Real.rpow_add hk_pos, Real.rpow_one]
    nlinarith
  have hh_ge_half : (k : ℝ) ^ (1 + c) / 2 ≤ (h : ℝ) := by
    have hfl : (k : ℝ) ^ (1 + c) - 1 < (Nat.floor ((k : ℝ) ^ (1 + c)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hge_k : k ≤ Nat.floor ((k : ℝ) ^ (1 + c)) := by
      refine Nat.le_floor ?_
      linarith
    have hh_cast : (h : ℝ) = (Nat.floor ((k : ℝ) ^ (1 + c)) : ℝ) - (k : ℝ) := by
      exact Nat.cast_sub hge_k
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hh_le_unc : h ≤ n - k := by
    have hfl_le : (Nat.floor ((k : ℝ) ^ (1 + c)) : ℝ) ≤ (k : ℝ) ^ (1 + c) :=
      Nat.floor_le (by positivity)
    have hfl_lt : Nat.floor ((k : ℝ) ^ (1 + c)) < n := by
      exact_mod_cast lt_of_le_of_lt hfl_le hn_le
    omega
  -- TopH: uncorrupted elements with < h uncorrupted elements larger than them.
  set TopH : Finset (Fin n) := I.uncorrupted.filter fun u ↦ I.graph.inDeg I.uncorrupted u < h
  have hTopH_card : h ≤ TopH.card := by
    -- In a transitive tournament of size n - k ≥ h, the complement of TopH has size ≤ (n - k) - h.
    -- Actually, order I.uncorrupted by inDeg: in a transitive tournament on U, inDeg maps U
    -- bijectively to Finset.range U.card!
    have hinj : Set.InjOn (I.graph.inDeg I.uncorrupted) (I.uncorrupted : Set (Fin n)) := by
      intro u hu v hv heq
      by_contra hne
      have hu_unc : u ∉ I.corrupted := (I.mem_uncorrupted_iff).mp hu
      have hv_unc : v ∉ I.corrupted := (I.mem_uncorrupted_iff).mp hv
      rcases I.graph.gt_or_gt_of_ne hne with huv | hvu
      · have hsub : insert u (I.uncorrupted.filter fun w ↦ I.graph.gt w u) ⊆
            I.uncorrupted.filter fun w ↦ I.graph.gt w v := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwf
          · exact Finset.mem_filter.mpr ⟨hu, huv⟩
          · obtain ⟨hwU, hwu⟩ := Finset.mem_filter.mp hwf
            exact Finset.mem_filter.mpr ⟨hwU,
              I.uncorrupted_trans w ((I.mem_uncorrupted_iff).mp hwU) u hu_unc v hv_unc hwu huv⟩
        have hnot : u ∉ I.uncorrupted.filter fun w ↦ I.graph.gt w u := by
          simp [CompGraph.gt_irrefl]
        have hlt := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hlt
        rw [CompGraph.inDeg_eq_card_filter, CompGraph.inDeg_eq_card_filter] at heq
        omega
      · have hsub : insert v (I.uncorrupted.filter fun w ↦ I.graph.gt w v) ⊆
            I.uncorrupted.filter fun w ↦ I.graph.gt w u := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwf
          · exact Finset.mem_filter.mpr ⟨hv, hvu⟩
          · obtain ⟨hwU, hwv⟩ := Finset.mem_filter.mp hwf
            exact Finset.mem_filter.mpr ⟨hwU,
              I.uncorrupted_trans w ((I.mem_uncorrupted_iff).mp hwU) v hv_unc u hu_unc hwv hvu⟩
        have hnot : v ∉ I.uncorrupted.filter fun w ↦ I.graph.gt w v := by
          simp [CompGraph.gt_irrefl]
        have hlt := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hlt
        rw [CompGraph.inDeg_eq_card_filter, CompGraph.inDeg_eq_card_filter] at heq
        omega
    have himg_sub : I.uncorrupted.image (I.graph.inDeg I.uncorrupted) ⊆
        Finset.range I.uncorrupted.card := by
      intro d hd
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
      rw [Finset.mem_range]
      have hle := I.graph.inDeg_le_card_erase I.uncorrupted u
      rw [Finset.card_erase_of_mem hu] at hle
      have hpos : 0 < I.uncorrupted.card := by rw [I.card_uncorrupted]; omega
      omega
    have himg_eq : I.uncorrupted.image (I.graph.inDeg I.uncorrupted) =
        Finset.range I.uncorrupted.card :=
      Finset.eq_of_subset_of_card_le himg_sub (by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range])
    have hbij : TopH.card = (Finset.range h).card := by
      rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨u, ⟨_, hlt⟩, rfl⟩; exact hlt
      · intro hdh
        have hd_mem : d ∈ Finset.range I.uncorrupted.card := by
          rw [Finset.mem_range, I.card_uncorrupted]; omega
        rw [← himg_eq, Finset.mem_image] at hd_mem
        obtain ⟨u, hu, hdu⟩ := hd_mem
        exact ⟨u, ⟨hu, hdu.symm ▸ hdh⟩, hdu⟩
    rw [hbij, Finset.card_range]
  -- Event Bad2: every sample lands in I.uncorrupted \ TopH (uncorrupted, yet misses TopH).
  set Bad2 : Set (Fin s₁ → Fin n) := {σ | ∀ j : Fin s₁, σ j ∈ I.uncorrupted \ TopH}
  have hs1_pos : 0 < s₁ := by
    unfold s₁ stage1SampleCount
    have hgt1 : (1 : ℝ) ≤ 2 * (n : ℝ) * Real.log k / (k : ℝ) ^ (1 + c) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)]
      have hlog2 := Real.log_two_gt_d9
      nlinarith
    have : 1 ≤ Nat.floor (2 * (n : ℝ) * Real.log k / (k : ℝ) ^ (1 + c)) :=
      Nat.le_floor (by simpa using hgt1)
    omega
  have hcard_aux : ∀ (s : ℕ) (σ : Fin s → Fin n) (j : Fin s),
      (∀ l : Fin s, σ l ∉ I.corrupted) → σ j ∈ TopH →
      (((stage1DetTree σ).eval I.graph).card : ℝ) ≤ (k : ℝ) ^ (1 + c) := by
    intro s σ j hσ hj_top
    cases s with
    | zero => exact Fin.elim0 j
    | succ m =>
      simp only [stage1DetTree, DecisionTree.eval_bind, tourneyMaxTree_eval, pruneListTree_eval,
        Finset.empty_union]
      set t := ((List.finRange m).map fun l ↦ σ l.succ).foldl
        (fun a b ↦ if I.graph.gt b a then b else a) (σ 0)
      obtain ⟨ht_unc, ht_ge0, ht_ge_ys⟩ := foldl_max_uncorrupted I
        ((List.finRange m).map fun l ↦ σ l.succ) (σ 0)
        (hσ 0) (fun y hy ↦ by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hy
          exact hσ l.succ)
      -- Show t ∈ TopH (since t ≥ σ j and σ j ∈ TopH).
      have ht_in_TopH : t ∈ TopH := by
        set z := σ j
        have hz_lt : I.graph.inDeg I.uncorrupted z < h := (Finset.mem_filter.mp hj_top).2
        have hz_unc : z ∉ I.corrupted := (I.mem_uncorrupted_iff).mp (Finset.mem_filter.mp hj_top).1
        have ht_le_z : I.graph.inDeg I.uncorrupted t ≤ I.graph.inDeg I.uncorrupted z := by
          by_cases htz : t = z
          · rw [htz]
          · have ht_gt_z : I.graph.gt t z := by
              rcases Fin.eq_zero_or_eq_succ j with hj0 | ⟨l, hjl⟩
              · rw [show z = σ 0 by simp [z, hj0]] at htz ⊢
                exact ht_ge0 (Ne.symm htz)
              · rw [show z = σ l.succ by simp [z, hjl]] at htz ⊢
                exact ht_ge_ys _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩) (Ne.symm htz)
            rw [CompGraph.inDeg_eq_card_filter, CompGraph.inDeg_eq_card_filter]
            refine Finset.card_le_card fun w hw ↦ ?_
            obtain ⟨hwU, hwt⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hwU,
              I.uncorrupted_trans w ((I.mem_uncorrupted_iff).mp hwU) t ht_unc z hz_unc
                hwt ht_gt_z⟩
        exact Finset.mem_filter.mpr
          ⟨(I.mem_uncorrupted_iff).mpr ht_unc, lt_of_le_of_lt ht_le_z hz_lt⟩
      -- Count surviving elements: ≤ h uncorrupted + k corrupted = ⌊k^(1+c)⌋.
      have hsurv_sub : ((List.finRange n).toFinset.filter fun x ↦ ¬ I.graph.gt t x) ⊆
          I.corrupted ∪ insert t (I.uncorrupted.filter fun x ↦ I.graph.gt x t) := by
        intro x hx
        have hnotgt : ¬ I.graph.gt t x := (Finset.mem_filter.mp hx).2
        by_cases hcor : x ∈ I.corrupted
        · exact Finset.mem_union_left _ hcor
        · refine Finset.mem_union_right _ ?_
          by_cases hxt : x = t
          · subst x; exact Finset.mem_insert_self t _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨(I.mem_uncorrupted_iff).mpr hcor,
                (I.graph.not_gt_iff_gt_of_ne (Ne.symm hxt)).mp hnotgt⟩)
      have hcard_le : ((List.finRange n).toFinset.filter fun x ↦ ¬ I.graph.gt t x).card ≤
          Nat.floor ((k : ℝ) ^ (1 + c)) := by
        have ht_deg : (I.uncorrupted.filter fun x ↦ I.graph.gt x t).card < h := by
          rw [← CompGraph.inDeg_eq_card_filter]
          exact (Finset.mem_filter.mp ht_in_TopH).2
        have hc1 := Finset.card_le_card hsurv_sub
        have hc2 := Finset.card_union_le I.corrupted
          (insert t (I.uncorrupted.filter fun x ↦ I.graph.gt x t))
        have hc3 := Finset.card_insert_le t (I.uncorrupted.filter fun x ↦ I.graph.gt x t)
        rw [I.card_corrupted] at hc2
        have hge_k : k ≤ Nat.floor ((k : ℝ) ^ (1 + c)) := Nat.le_floor (by linarith)
        omega
      exact le_trans (by exact_mod_cast hcard_le) (Nat.floor_le (by positivity))
  have hsub_bad : Goodᶜ ⊆ Bad1 ∪ Bad2 := by
    intro σ hnot
    by_cases h1 : σ ∈ Bad1
    · exact Or.inl h1
    · refine Or.inr fun j ↦ ?_
      have hj_unc : σ j ∈ I.uncorrupted := by
        rw [I.mem_uncorrupted_iff]
        intro hcor
        exact h1 ⟨j, hcor⟩
      refine Finset.mem_sdiff.mpr ⟨hj_unc, ?_⟩
      intro hj_top
      apply hnot
      refine ⟨hmax_of_not_Bad1 σ h1, hcard_aux s₁ σ j (fun l hcor ↦ h1 ⟨l, hcor⟩) hj_top⟩
  -- Bound Pr[Bad2] ≤ (1 - h / n)^s₁ ≤ 3 * k^(-c) * log k.
  have hBad2_prob : (μ.toOuterMeasure Bad2).toReal ≤ 3 * (k : ℝ) ^ (-c) * Real.log k := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hpi : (Finset.univ.filter fun σ : Fin s₁ → Fin n ↦ σ ∈ Bad2) =
        Fintype.piFinset (fun _ : Fin s₁ ↦ I.uncorrupted \ TopH) := by
      ext σ; simp [Bad2, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hcard_sdiff : (I.uncorrupted \ TopH).card ≤ n - h := by
      have hTopH_sub : TopH ⊆ I.uncorrupted := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hTopH_sub, I.card_uncorrupted]
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase : ((I.uncorrupted \ TopH).card : ℝ) / (n : ℝ) ≤
        1 - (k : ℝ) ^ (1 + c) / (2 * (n : ℝ)) := by
      have h1 : ((I.uncorrupted \ TopH).card : ℝ) ≤ (n : ℝ) - (h : ℝ) := by
        have hhn : h ≤ n := by omega
        have hcast : ((I.uncorrupted \ TopH).card : ℝ) ≤ ((n - h : ℕ) : ℝ) := by
          exact_mod_cast hcard_sdiff
        rw [Nat.cast_sub hhn] at hcast
        exact hcast
      rw [div_le_iff₀ hn_pos]
      have hmul : (1 - (k : ℝ) ^ (1 + c) / (2 * (n : ℝ))) * (n : ℝ) =
          (n : ℝ) - (k : ℝ) ^ (1 + c) / 2 := by field_simp
      linarith
    have hbase_nn : 0 ≤ ((I.uncorrupted \ TopH).card : ℝ) / (n : ℝ) := by positivity
    have hexp_step : (1 - (k : ℝ) ^ (1 + c) / (2 * (n : ℝ))) ^ s₁ ≤
        Real.exp (-(s₁ : ℝ) * ((k : ℝ) ^ (1 + c) / (2 * (n : ℝ)))) := by
      have h1 := Real.add_one_le_exp (-((k : ℝ) ^ (1 + c) / (2 * (n : ℝ))))
      have hnonneg : 0 ≤ 1 - (k : ℝ) ^ (1 + c) / (2 * (n : ℝ)) := by
        have : (k : ℝ) ^ (1 + c) / (2 * (n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      calc (1 - (k : ℝ) ^ (1 + c) / (2 * (n : ℝ))) ^ s₁
          ≤ (Real.exp (-((k : ℝ) ^ (1 + c) / (2 * (n : ℝ))))) ^ s₁ :=
            pow_le_pow_left₀ hnonneg (by linarith) s₁
        _ = Real.exp (-(s₁ : ℝ) * ((k : ℝ) ^ (1 + c) / (2 * (n : ℝ)))) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hs1_lo : 2 * (n : ℝ) * Real.log k / (k : ℝ) ^ (1 + c) - 1 < (s₁ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hexp_le : -(s₁ : ℝ) * ((k : ℝ) ^ (1 + c) / (2 * (n : ℝ))) ≤
        -Real.log k + 1 / 2 := by
      have hpos_f : 0 < (k : ℝ) ^ (1 + c) / (2 * (n : ℝ)) := by positivity
      have hmul : (2 * (n : ℝ) * Real.log k / (k : ℝ) ^ (1 + c) - 1) *
          ((k : ℝ) ^ (1 + c) / (2 * (n : ℝ))) =
          Real.log k - (k : ℝ) ^ (1 + c) / (2 * (n : ℝ)) := by
        have hpow_ne : (k : ℝ) ^ (1 + c) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hk_pos _)
        field_simp
      have hhalf : (k : ℝ) ^ (1 + c) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := le_of_lt (Real.exp_pos _)
      nlinarith
    have hinv_k : (k : ℝ)⁻¹ ≤ (k : ℝ) ^ (-c) := by
      rw [← Real.rpow_neg_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega)) (by linarith)
    calc (((I.uncorrupted \ TopH).card ^ s₁ : ℕ) : ℝ) / ((n ^ s₁ : ℕ) : ℝ)
        = (((I.uncorrupted \ TopH).card : ℝ) / (n : ℝ)) ^ s₁ := by push_cast; rw [div_pow]
      _ ≤ (1 - (k : ℝ) ^ (1 + c) / (2 * (n : ℝ))) ^ s₁ := pow_le_pow_left₀ hbase_nn hbase s₁
      _ ≤ Real.exp (-(s₁ : ℝ) * ((k : ℝ) ^ (1 + c) / (2 * (n : ℝ)))) := hexp_step
      _ ≤ Real.exp (-Real.log k + 1 / 2) := Real.exp_le_exp.mpr hexp_le
      _ = (k : ℝ)⁻¹ * Real.exp (1 / 2 : ℝ) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log hk_pos]
      _ ≤ (k : ℝ) ^ (-c) * 2 := mul_le_mul hinv_k hexp_half_le (by positivity) (by positivity)
      _ ≤ 3 * (k : ℝ) ^ (-c) * Real.log k := by
          have hlog2 := Real.log_two_gt_d9
          have hpow_nn : 0 ≤ (k : ℝ) ^ (-c) := by positivity
          nlinarith
  -- Combine via union bound Bad1 ∪ Bad2.
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_bad
  have hunion_le : (μ.toOuterMeasure (Bad1 ∪ Bad2)).toReal ≤
      (μ.toOuterMeasure Bad1).toReal + (μ.toOuterMeasure Bad2).toReal := by
    have h1 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) Bad1 Bad2
    have hlt1 : μ.toOuterMeasure Bad1 ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ Bad1
    have hlt2 : μ.toOuterMeasure Bad2 ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ Bad2
    calc (μ.toOuterMeasure (Bad1 ∪ Bad2)).toReal
        ≤ (μ.toOuterMeasure Bad1 + μ.toOuterMeasure Bad2).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hlt1, hlt2⟩) h1
      _ = (μ.toOuterMeasure Bad1).toReal + (μ.toOuterMeasure Bad2).toReal :=
          ENNReal.toReal_add hlt1 hlt2
  linarith

end Papers.arxiv_2409_06014

end
