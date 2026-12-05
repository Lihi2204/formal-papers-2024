module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hünkar Can Tunç, Ameya Prashant Deshmukh,
   Berk Çirisci, Constantin Enea, Andreas Pavlogiannis, "CSSTs: A Dynamic Data Structure for
   Partial Orders in Concurrent Execution Analysis", arXiv:2403.17818,
   https://arxiv.org/abs/2403.17818. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2403_17818.ChainDAG
public import Papers.arxiv_2403_17818.SparseSegmentTree
public import Papers.arxiv_2403_17818.SuffixMinArray

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-!
# Incremental CSSTs: Soundness, Completeness, Sparsity, and Complexity

This module formalizes Section `sec:incremental_ds` of `arXiv:2403.17818`
(*CSSTs: A Dynamic Data Structure for Partial Orders in Concurrent Execution Analysis*,
`main.tex`, lines 179–240).

## Main definitions

- `IncrementalCSST`: collection of `k(k - 1)` suffix minima arrays `A_{t₁}^{t₂}` (`t₁ ≠ t₂`),
  each represented by a minima-indexed `SuffixMinSST (chainLen t₁)`.
- `IncrementalCSST.succ`, `IncrementalCSST.pred`, `IncrementalCSST.reachable`,
  `IncrementalCSST.insertEdge`: executable Algorithm 3 operations and exact step-count functions
  (`*Steps`).
- `ReachablePair`: online sequence of incremental cross-chain edge insertions starting from the
  empty chain DAG.
- `IncrementalCSST.totalTreeNodes`: total SST nodes across all `k(k - 1)` trees.

## Main results

- `ds_inc_soundness`: Lemma (Soundness) (`lem:ds-inc-soundness`, `main.tex:212-214`).
- `ds_inc_completeness`: Lemma (Completeness) (`lem:ds-inc-completeness`, `main.tex:217-219`).
- `ds_inc_sparsity`: Lemma (Sparsity) (`lem:ds-inc-sparsity`, `main.tex:226-229`).
- `ds_inc_succ_correct`, `ds_inc_pred_correct`, `ds_inc_reachable_correct`: query correctness
  (`main.tex:197, 210`).
- `ds_inc_tree_edgeHeight_le`: SST height bound (`main.tex:232`, citing `lem:sparse_tree_height`).
- `thm_ds_incremental`, `thm_ds_incremental_asymptotic`: Theorem (`thm:ds_incremental`,
  `main.tex:184-187`) establishing correctness and `O(k² min(log n, d))` update /
  `O(min(log n, d))` query time bounds.
- `ds_inc_total_space_le_totalSources`, `ds_inc_total_space_le_density`: total space bounds
  (`main.tex:236-239`).
-/

public section

namespace Papers.arxiv_2403_17818

/-! ### Incremental CSST Data Structure and Algorithm 3 -/

/-- Incremental CSST storing `k(k - 1)` suffix minima arrays `A_{t₁}^{t₂}` (`t₁ ≠ t₂`) via
minima-indexed Sparse Segment Trees (`main.tex:194`). -/
@[ext]
structure IncrementalCSST {k : ℕ} (chainLen : Fin k → ℕ) where
  /-- For each ordered pair of distinct chains `(t₁, t₂)`, the SST representing `A_{t₁}^{t₂}`. -/
  trees : (t₁ t₂ : Fin k) → t₁ ≠ t₂ → SuffixMinSST (chainLen t₁)

namespace IncrementalCSST

variable {k : ℕ} {chainLen : Fin k → ℕ}

/-- Initial empty Incremental CSST (all `k(k - 1)` SSTs empty, representing `⊤` everywhere). -/
def empty (chainLen : Fin k → ℕ) : IncrementalCSST chainLen where
  trees t₁ _ _ := SuffixMinSST.empty (chainLen t₁)

/-- Logical suffix minima array `A_{t₁}^{t₂}` (`t₁ ≠ t₂`) represented by `S.trees t₁ t₂ h`. -/
noncomputable def array (S : IncrementalCSST chainLen) (t₁ t₂ : Fin k) (h : t₁ ≠ t₂) :
    Fin (chainLen t₁) → ℕ∞ :=
  (S.trees t₁ t₂ h).toArray

/-- The logical array `S.array t₁ t₂ h` equals `(S.trees t₁ t₂ h).toArray`. -/
theorem array_eq_toArray (S : IncrementalCSST chainLen) (t₁ t₂ : Fin k) (h : t₁ ≠ t₂) :
    S.array t₁ t₂ h = (S.trees t₁ t₂ h).toArray := by
  rfl

/-- Replace the SST for the distinct chain pair `(a, b)` in `S`. -/
def setTree (S : IncrementalCSST chainLen) (a b : Fin k)
    (T : SuffixMinSST (chainLen a)) : IncrementalCSST chainLen where
  trees t₁ t₂ h :=
    if h₁ : t₁ = a then
      if t₂ = b then h₁.symm ▸ T else S.trees t₁ t₂ h
    else
      S.trees t₁ t₂ h

/-- Reading back the tree written by `setTree` at `(a, b)` returns the written tree `T`. -/
theorem setTree_trees_self (S : IncrementalCSST chainLen) {a b : Fin k} (hab : a ≠ b)
    (T : SuffixMinSST (chainLen a)) :
    (S.setTree a b T).trees a b hab = T := by
  simp [setTree]

private theorem setTree_trees_of_ne (S : IncrementalCSST chainLen) {a b t₁ t₂ : Fin k}
    (h : t₁ ≠ t₂) (T : SuffixMinSST (chainLen a)) (hne : (t₁, t₂) ≠ (a, b)) :
    (S.setTree a b T).trees t₁ t₂ h = S.trees t₁ t₂ h := by
  simp only [setTree]
  split_ifs with h₁ h₂
  · exact (hne (Prod.ext h₁ h₂)).elim
  · rfl
  · rfl

private theorem setTree_self_eq (S : IncrementalCSST chainLen) {a b : Fin k} (hab : a ≠ b)
    {T : SuffixMinSST (chainLen a)} (hT : S.trees a b hab = T) :
    S = S.setTree a b T := by
  apply IncrementalCSST.ext
  funext c d hcd
  by_cases heq : (c, d) = (a, b)
  · have h₁ : c = a := congrArg Prod.fst heq
    have h₂ : d = b := congrArg Prod.snd heq
    subst h₁ h₂
    rw [setTree_trees_self, hT]
  · rw [setTree_trees_of_ne _ _ _ heq]

/-- Successor query `succ(⟨t₁, j₁⟩, t₂)` (`main.tex:197`, Algorithm 3). -/
noncomputable def succ (S : IncrementalCSST chainLen) (u : ChainNode chainLen) (t₂ : Fin k) : ℕ∞ :=
  if h : u.1 = t₂ then (u.2.val : ℕ∞) else (S.trees u.1 t₂ h).minQuery u.2

/-- Exact SST node-visit step count of `succ`. -/
def succSteps (S : IncrementalCSST chainLen) (u : ChainNode chainLen) (t₂ : Fin k) : ℕ :=
  if h : u.1 = t₂ then 1 else (S.trees u.1 t₂ h).minQuerySteps u.2

/-- A same-chain `succ` query takes exactly `1` step. -/
theorem succSteps_self_chain (S : IncrementalCSST chainLen) (t : Fin k) (j : Fin (chainLen t)) :
    S.succSteps ⟨t, j⟩ t = 1 := by
  simp [succSteps]

/-- Predecessor query `pred(⟨t₁, j₁⟩, t₂)` (`main.tex:197`, Algorithm 3). -/
def pred (S : IncrementalCSST chainLen) (u : ChainNode chainLen) (t₂ : Fin k) :
    Option (Fin (chainLen t₂)) :=
  if h : u.1 = t₂ then some (h ▸ u.2) else (S.trees t₂ u.1 (Ne.symm h)).argleqQuery u.2.val

/-- Exact SST node-visit step count of `pred`. -/
def predSteps (S : IncrementalCSST chainLen) (u : ChainNode chainLen) (t₂ : Fin k) : ℕ :=
  if h : u.1 = t₂ then 1 else (S.trees t₂ u.1 (Ne.symm h)).argleqQuerySteps u.2.val

/-- Reachability query `reachable(⟨t₁, j₁⟩, ⟨t₂, j₂⟩)` (`main.tex:197`, Algorithm 3). -/
noncomputable def reachable (S : IncrementalCSST chainLen) (u v : ChainNode chainLen) : Bool :=
  decide (S.succ u v.1 ≤ (v.2.val : ℕ∞))

/-- Exact step count of `reachable`. -/
def reachableSteps (S : IncrementalCSST chainLen) (u v : ChainNode chainLen) : ℕ :=
  S.succSteps u v.1 + 1

/-- Single inner-loop step of Algorithm 3 (`main.tex:199-203`) for pair `(t'₁, t'₂)`. -/
noncomputable def insertPairStep (S : IncrementalCSST chainLen) (u v : ChainNode chainLen)
    (t'₁ t'₂ : Fin k) : IncrementalCSST chainLen :=
  if hne : t'₁ ≠ t'₂ then
    match S.pred u t'₁ with
    | none => S
    | some j'₁ =>
        let sv := S.succ v t'₂
        if sv ≠ ⊤ then
          let j'₂ := sv.toNat
          if (j'₂ : ℕ∞) < S.succ ⟨t'₁, j'₁⟩ t'₂ then
            S.setTree t'₁ t'₂ ((S.trees t'₁ t'₂ hne).updateEntry j'₁ j'₂)
          else S
        else S
  else S

/-- Exact step count of one inner-loop step of Algorithm 3 for pair `(t'₁, t'₂)`. -/
noncomputable def insertPairStepCost (S : IncrementalCSST chainLen) (u v : ChainNode chainLen)
    (t'₁ t'₂ : Fin k) : ℕ :=
  if hne : t'₁ ≠ t'₂ then
    S.predSteps u t'₁ + S.succSteps v t'₂ +
    match S.pred u t'₁ with
    | none => 0
    | some j'₁ =>
        if S.succ v t'₂ ≠ ⊤ then
          S.succSteps ⟨t'₁, j'₁⟩ t'₂ +
          if ((S.succ v t'₂).toNat : ℕ∞) < S.succ ⟨t'₁, j'₁⟩ t'₂ then
            (S.trees t'₁ t'₂ hne).updateEntrySteps j'₁ (S.succ v t'₂).toNat
          else 0
        else 0
  else 0

/-- Ordered list of all `k(k - 1)` distinct chain pairs `(t'₁, t'₂)` (`t'₁ ≠ t'₂`). -/
def distinctChainPairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun t'₁ ↦
    ((List.finRange k).filter fun t'₂ ↦ decide (t'₁ ≠ t'₂)).map fun t'₂ ↦ (t'₁, t'₂)

/-- Sequential execution of Algorithm 3's double loop over a list `ps` of distinct chain pairs,
returning the updated state and exact cumulative step count. -/
noncomputable def insertEdgeLoop (S : IncrementalCSST chainLen) (u v : ChainNode chainLen) :
    List (Fin k × Fin k) → IncrementalCSST chainLen × ℕ
  | [] => (S, 0)
  | (t'₁, t'₂) :: rest =>
      let c := S.insertPairStepCost u v t'₁ t'₂
      let S₁ := S.insertPairStep u v t'₁ t'₂
      let res := S₁.insertEdgeLoop u v rest
      (res.1, c + res.2)

/-- Algorithm 3 `insertEdge(u, v)` (`main.tex:199-203`): updates transitive reachability across
all `k(k - 1)` pairs of distinct chains. -/
noncomputable def insertEdge (S : IncrementalCSST chainLen) (u v : ChainNode chainLen) :
    IncrementalCSST chainLen :=
  (S.insertEdgeLoop u v (distinctChainPairs k)).1

/-- Exact step count of `insertEdge(u, v)`. -/
noncomputable def insertEdgeSteps (S : IncrementalCSST chainLen) (u v : ChainNode chainLen) : ℕ :=
  (S.insertEdgeLoop u v (distinctChainPairs k)).2

/-- Total number of allocated SST nodes across all `k(k - 1)` trees of `S`. -/
def totalTreeNodes (S : IncrementalCSST chainLen) : ℕ :=
  ∑ t₁ : Fin k, ∑ t₂ : Fin k, if h : t₁ ≠ t₂ then (S.trees t₁ t₂ h).nodeCount else 0

/-- Semantic formula for `totalTreeNodes` as a double sum over distinct chain pairs. -/
theorem totalTreeNodes_eq_sum (S : IncrementalCSST chainLen) :
    S.totalTreeNodes =
      ∑ t₁ : Fin k, ∑ t₂ : Fin k, if h : t₁ ≠ t₂ then (S.trees t₁ t₂ h).nodeCount else 0 := by
  rfl

/-! ### Properties of `distinctChainPairs` -/

private theorem nodup_filter {α : Type*} {l : List α} (h : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter]
    cases p a
    · exact ih h.2
    · rw [List.nodup_cons]
      exact ⟨fun hmem ↦ h.1 (List.mem_filter.mp hmem).1, ih h.2⟩

private theorem nodup_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a (List.mem_cons_self), ih hl.2 (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hxy ↦ hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy),
      ?_⟩
    intro z hz₁ z' hz₂ heq
    subst heq
    rw [List.mem_flatMap] at hz₂
    rcases hz₂ with ⟨y, hyl, hzy⟩
    have hay : a ≠ y := fun h ↦ hl.1 (h.symm ▸ hyl)
    exact hdisj a List.mem_cons_self y (List.mem_cons_of_mem a hyl) hay z hz₁ hzy

private theorem mem_distinctChainPairs_iff {k : ℕ} {p : Fin k × Fin k} :
    p ∈ distinctChainPairs k ↔ p.1 ≠ p.2 := by
  rcases p with ⟨t₁, t₂⟩
  simp only [distinctChainPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, heq⟩
    have h₁ : a = t₁ := congrArg Prod.fst heq
    have h₂ : b = t₂ := congrArg Prod.snd heq
    subst h₁ h₂
    exact hab
  · intro hne
    exact ⟨t₁, t₂, hne, rfl⟩

private theorem distinctChainPairs_nodup (k : ℕ) : (distinctChainPairs k).Nodup := by
  refine nodup_flatMap (List.nodup_finRange k) ?_ ?_
  · intro t₁ _
    refine List.Nodup.map (fun a b hab ↦ congrArg Prod.snd hab) ?_
    exact nodup_filter (List.nodup_finRange k) _
  · intro x _ y _ hxy z hzx hzy
    rw [List.mem_map] at hzx hzy
    rcases hzx with ⟨a, _, rfl⟩
    rcases hzy with ⟨b, _, heq⟩
    exact hxy (congrArg Prod.fst heq).symm

private theorem distinctChainPairs_length (k : ℕ) :
    (distinctChainPairs k).length = k * (k - 1) := by
  rw [← List.toFinset_card_of_nodup (distinctChainPairs_nodup k)]
  have hset : (distinctChainPairs k).toFinset =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2) := by
    ext p
    simp [List.mem_toFinset, mem_distinctChainPairs_iff]
  rw [hset]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k × Fin k)))
    (p := fun p : Fin k × Fin k ↦ p.1 ≠ p.2)
  have huniv : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hdiag : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ ¬ p.1 ≠ p.2)).card = k := by
    have hbij : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ ¬ p.1 ≠ p.2)).card =
        (Finset.univ : Finset (Fin k)).card := by
      symm
      refine Finset.card_bij (fun t _ ↦ (t, t)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_
      · intro t _; simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        exact ⟨p.1, Finset.mem_univ p.1, Prod.ext rfl hp⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [huniv, hdiag] at hsum
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hsum ⊢
    exact hsum
  | succ m =>
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by
      rw [Nat.mul_succ]
    rw [Nat.add_sub_cancel]
    omega

end IncrementalCSST

/-! ### Reachable States and Combined Inductive Invariant -/

/-- Online incremental reachability trace: pairs `(G, S)` obtained from the empty chain DAG and
empty Incremental CSST by a finite sequence of valid cross-chain `insertEdge` operations. -/
inductive ReachablePair {k : ℕ} (chainLen : Fin k → ℕ) :
    ChainDAG chainLen → IncrementalCSST chainLen → Prop where
  /-- Initial empty chain DAG and empty Incremental CSST. -/
  | init : ReachablePair chainLen (ChainDAG.empty chainLen) (IncrementalCSST.empty chainLen)
  /-- One incremental cross-chain edge insertion preserving acyclicity. -/
  | insert {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
      (h : ReachablePair chainLen G S)
      (u v : ChainNode chainLen) (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u) :
      ReachablePair chainLen (G.insertEdge u v hne hacyc) (S.insertEdge u v)

/-- Combined inductive invariant maintained by Incremental CSSTs for a chain DAG `G`. -/
structure IncInvariant {k : ℕ} {chainLen : Fin k → ℕ}
    (G : ChainDAG chainLen) (S : IncrementalCSST chainLen) : Prop where
  /-- Soundness with range bound: every finite entry `A_{t₁}^{t₂}[j₁] = a` has `a < chainLen t₂`
  and `⟨t₁, j₁⟩ →* ⟨t₂, a⟩` in `G` (`lem:ds-inc-soundness`). -/
  sound : ∀ {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) (j₁ : Fin (chainLen t₁)) (a : ℕ),
    S.array t₁ t₂ hne j₁ = (a : ℕ∞) →
      ∃ ha : a < chainLen t₂, G.Reach ⟨t₁, j₁⟩ ⟨t₂, ⟨a, ha⟩⟩
  /-- Completeness: `⟨t₁, j₁⟩ →* ⟨t₂, j₂⟩` with `t₁ ≠ t₂` implies
  `∃ j'₁ ≥ j₁, A_{t₁}^{t₂}[j'₁] ≤ j₂` (`lem:ds-inc-completeness`). -/
  complete : ∀ {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) (j₁ : Fin (chainLen t₁)) (j₂ : Fin (chainLen t₂)),
    G.Reach ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ →
      ∃ j'₁ : Fin (chainLen t₁), j₁ ≤ j'₁ ∧ S.array t₁ t₂ hne j'₁ ≤ (j₂.val : ℕ∞)
  /-- Support sparsity: every finite entry `j₁` in `A_{t₁}^{t₂}` has an outgoing cross-chain edge
  in `G` (`lem:ds-inc-sparsity`). -/
  sparse : ∀ {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) (j₁ : Fin (chainLen t₁)),
    S.array t₁ t₂ hne j₁ ≠ ⊤ → j₁ ∈ G.crossOutNodes t₁

namespace IncInvariant

variable {k : ℕ} {chainLen : Fin k → ℕ}

/-- The initial empty pair satisfies `IncInvariant`. -/
theorem empty (chainLen : Fin k → ℕ) :
    IncInvariant (ChainDAG.empty chainLen) (IncrementalCSST.empty chainLen) where
  sound hne j₁ a hent := by
    have htop : (IncrementalCSST.empty chainLen).array _ _ hne j₁ = ⊤ :=
      SuffixMinSST.toArray_empty _ j₁
    rw [htop] at hent
    exact (ENat.natCast_ne_top a hent.symm).elim
  complete hne j₁ j₂ hreach := by
    have hsame := (ChainDAG.reach_empty_iff).mp hreach
    exact (hne hsame.1).elim
  sparse hne j₁ hne_top := by
    have htop : (IncrementalCSST.empty chainLen).array _ _ hne j₁ = ⊤ :=
      SuffixMinSST.toArray_empty _ j₁
    exact (hne_top htop).elim

/-- Under `IncInvariant G S`, `S.succ u t₂` equals `G.earliestSucc u t₂`. -/
theorem succ_eq {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) (u : ChainNode chainLen) (t₂ : Fin k) :
    S.succ u t₂ = G.earliestSucc u t₂ := by
  rcases u with ⟨t₁, j₁⟩
  unfold IncrementalCSST.succ
  dsimp only
  split_ifs with heq
  · subst heq
    exact (G.earliestSucc_self_chain t₁ j₁).symm
  · rw [SuffixMinSST.minQuery_eq]
    by_cases htop : suffixMin (S.trees t₁ t₂ heq).toArray j₁ = ⊤
    · rw [htop]
      symm
      rw [G.earliestSucc_eq_top_iff]
      intro j₂ hreach
      obtain ⟨j'₁, hjle, hle⟩ := hInv.complete heq j₁ j₂ hreach
      have htop_j' := (suffixMin_eq_top_iff.mp htop) j'₁ hjle
      change S.array t₁ t₂ heq j'₁ = ⊤ at htop_j'
      rw [htop_j'] at hle
      exact not_lt_of_ge hle (ENat.natCast_lt_top j₂.val)
    · set a := (suffixMin (S.trees t₁ t₂ heq).toArray j₁).toNat
      have hval : suffixMin (S.trees t₁ t₂ heq).toArray j₁ = (a : ℕ∞) :=
        (ENat.natCast_toNat htop).symm
      rw [hval]
      symm
      rw [G.earliestSucc_eq_coe_iff]
      obtain ⟨⟨j'₁, hjle, hent⟩, hmin⟩ := suffixMin_eq_coe_iff.mp hval
      obtain ⟨ha, hreach'⟩ := hInv.sound heq j'₁ a hent
      refine ⟨ha, G.reach_trans (G.reach_intra_of_le hjle) hreach', ?_⟩
      intro j₂ hreach
      obtain ⟨m, hmle, hment⟩ := hInv.complete heq j₁ j₂ hreach
      exact ENat.natCast_le_natCast.mp ((hmin m hmle).trans hment)

/-- Under `IncInvariant G S`, `S.pred u t₂` equals `G.latestPred u t₂`. -/
theorem pred_eq {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) (u : ChainNode chainLen) (t₂ : Fin k) :
    S.pred u t₂ = G.latestPred u t₂ := by
  rcases u with ⟨t₁, j₁⟩
  unfold IncrementalCSST.pred
  dsimp only
  split_ifs with heq
  · subst heq
    exact (G.latestPred_self_chain t₁ j₁).symm
  · rw [SuffixMinSST.argleqQuery_eq]
    cases hval : argleq (S.trees t₂ t₁ (Ne.symm heq)).toArray j₁.val with
    | none =>
      symm
      rw [G.latestPred_eq_none_iff]
      intro j₂ hreach
      obtain ⟨j'₂, _, hle⟩ := hInv.complete (Ne.symm heq) j₂ j₁ hreach
      exact (argleq_eq_none_iff.mp hval) j'₂ hle
    | some j₂ =>
      symm
      rw [G.latestPred_eq_some_iff]
      obtain ⟨hle, hmax⟩ := argleq_eq_some_iff.mp hval
      have hne_top : S.array t₂ t₁ (Ne.symm heq) j₂ ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top j₁.val))
      have hcoe : S.array t₂ t₁ (Ne.symm heq) j₂ = ((S.array t₂ t₁ (Ne.symm heq) j₂).toNat : ℕ∞) :=
        (ENat.natCast_toNat hne_top).symm
      obtain ⟨ha, hreach⟩ := hInv.sound (Ne.symm heq) j₂ _ hcoe
      have ha_le : (S.array t₂ t₁ (Ne.symm heq) j₂).toNat ≤ j₁.val := by
        change S.array t₂ t₁ (Ne.symm heq) j₂ ≤ (j₁.val : ℕ∞) at hle
        rw [hcoe] at hle
        exact ENat.natCast_le_natCast.mp hle
      refine ⟨G.reach_trans hreach (G.reach_intra_of_le (Fin.mk_le_mk.mpr ha_le)), ?_⟩
      intro j' hreach'
      obtain ⟨m, hm_ge, hm_le⟩ := hInv.complete (Ne.symm heq) j' j₁ hreach'
      exact le_trans hm_ge (hmax m hm_le)

/-- Under `IncInvariant G S`, `S.reachable u v = true` iff `G.Reach u v`. -/
theorem reachable_iff {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) (u v : ChainNode chainLen) :
    S.reachable u v = true ↔ G.Reach u v := by
  rcases v with ⟨t₂, j₂⟩
  unfold IncrementalCSST.reachable
  simp only [decide_eq_true_eq]
  rw [hInv.succ_eq u t₂, G.earliestSucc_le_iff u j₂]

/-- Under `IncInvariant G S`, each array's density is at most `G.chainCrossDensity t₁`. -/
theorem density_le_chainCrossDensity {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    arrayDensity (S.array t₁ t₂ hne) ≤ G.chainCrossDensity t₁ := by
  rw [G.chainCrossDensity_eq_card]
  exact arrayDensity_le_of_subset fun j₁ hj₁ ↦ hInv.sparse hne j₁ hj₁

/-- Under `IncInvariant G S`, each array's density is at most `G.crossChainDensity`. -/
theorem density_le_crossChainDensity {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    arrayDensity (S.array t₁ t₂ hne) ≤ G.crossChainDensity :=
  (hInv.density_le_chainCrossDensity hne).trans (G.chainCrossDensity_le_crossChainDensity t₁)

/-- Under `IncInvariant G S`, every SST's edge height is at most
`min (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity`. -/
theorem tree_edgeHeight_le {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    (S.trees t₁ t₂ hne).edgeHeight ≤
      min (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity := by
  refine (S.trees t₁ t₂ hne).edgeHeight_le_min.trans (min_le_min ?_ ?_)
  · exact Nat.clog_mono_right 2 (chainLen_le_totalNodes chainLen t₁)
  · exact hInv.density_le_crossChainDensity hne

/-- Under `IncInvariant G S`, every SST's node height is at most
`min (Nat.clog 2 (totalNodes chainLen) + 1) G.crossChainDensity`. -/
theorem tree_nodeHeight_le {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    (S.trees t₁ t₂ hne).nodeHeight ≤
      min (Nat.clog 2 (totalNodes chainLen) + 1) G.crossChainDensity := by
  refine (S.trees t₁ t₂ hne).nodeHeight_le_min.trans (min_le_min ?_ ?_)
  · exact Nat.add_le_add_right (Nat.clog_mono_right 2 (chainLen_le_totalNodes chainLen t₁)) 1
  · exact hInv.density_le_crossChainDensity hne

/-! #### Simultaneous Target Tree & Preservation Under Algorithm 3's Sequential Loop -/

/-- The updated SST for pair `(t'₁, t'₂)` (`t'₁ ≠ t'₂`) computed from the pre-update state `S₀`. -/
noncomputable def targetTree (S₀ : IncrementalCSST chainLen) (u v : ChainNode chainLen)
    (t'₁ t'₂ : Fin k) (ht : t'₁ ≠ t'₂) : SuffixMinSST (chainLen t'₁) :=
  match S₀.pred u t'₁ with
  | none => S₀.trees t'₁ t'₂ ht
  | some j'₁ =>
      let sv := S₀.succ v t'₂
      if sv ≠ ⊤ then
        let j'₂ := sv.toNat
        if (j'₂ : ℕ∞) < S₀.succ ⟨t'₁, j'₁⟩ t'₂ then
          (S₀.trees t'₁ t'₂ ht).updateEntry j'₁ j'₂
        else S₀.trees t'₁ t'₂ ht
      else S₀.trees t'₁ t'₂ ht

/-- The simultaneous target Incremental CSST after inserting `(u, v)`. -/
noncomputable def targetState (S₀ : IncrementalCSST chainLen) (u v : ChainNode chainLen) :
    IncrementalCSST chainLen where
  trees t'₁ t'₂ ht := targetTree S₀ u v t'₁ t'₂ ht

private theorem targetTree_toArray_le (S₀ : IncrementalCSST chainLen)
    (u v : ChainNode chainLen) {t'₁ t'₂ : Fin k} (ht : t'₁ ≠ t'₂) (j : Fin (chainLen t'₁)) :
    (targetTree S₀ u v t'₁ t'₂ ht).toArray j ≤ S₀.array t'₁ t'₂ ht j := by
  unfold targetTree
  cases hpred : S₀.pred u t'₁ with
  | none => exact le_rfl
  | some j'₁ =>
    dsimp only
    split_ifs with _ hlt
    · rw [SuffixMinSST.toArray_updateEntry]
      split_ifs with hj
      · subst hj
        have hsucc_eq : S₀.succ ⟨t'₁, j⟩ t'₂ = suffixMin (S₀.trees t'₁ t'₂ ht).toArray j := by
          unfold IncrementalCSST.succ
          simp [ht, SuffixMinSST.minQuery_eq]
        rw [hsucc_eq] at hlt
        exact (le_of_lt hlt).trans (suffixMin_le le_rfl)
      · exact le_rfl
    · exact le_rfl
    · exact le_rfl

/-- The simultaneous target state preserves `IncInvariant` for `G.insertEdge u v hne hacyc`. -/
theorem targetState_invariant {G : ChainDAG chainLen} {S₀ : IncrementalCSST chainLen}
    (hInv : IncInvariant G S₀) {u v : ChainNode chainLen}
    (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u) :
    IncInvariant (G.insertEdge u v hne hacyc) (targetState S₀ u v) where
  sound {t'₁ t'₂} ht j₁ a hent := by
    change (targetTree S₀ u v t'₁ t'₂ ht).toArray j₁ = (a : ℕ∞) at hent
    unfold targetTree at hent
    cases hpred : S₀.pred u t'₁ with
    | none =>
      rw [hpred] at hent
      obtain ⟨ha, hreach⟩ := hInv.sound ht j₁ a hent
      exact ⟨ha, G.reach_of_reach_before_insert hne hacyc hreach⟩
    | some j'₁ =>
      rw [hpred] at hent
      dsimp only at hent
      split_ifs at hent with hfin _
      · rw [SuffixMinSST.toArray_updateEntry] at hent
        split_ifs at hent with hj
        · subst hj
          have ha_eq : (S₀.succ v t'₂).toNat = a := by
            simpa only [ENat.toNat_natCast] using congrArg ENat.toNat hent
          have hpred_G : G.latestPred u t'₁ = some j₁ := by rwa [← hInv.pred_eq u t'₁]
          have hreach₁ : G.Reach ⟨t'₁, j₁⟩ u := (G.latestPred_eq_some_iff u j₁).mp hpred_G |>.1
          have hsucc_G : G.earliestSucc v t'₂ = (a : ℕ∞) := by
            rw [← hInv.succ_eq v t'₂, ← ha_eq, ENat.natCast_toNat hfin]
          obtain ⟨ha, hreach₂, _⟩ := (G.earliestSucc_eq_coe_iff v t'₂ a).mp hsucc_G
          exact ⟨ha, (G.reach_insertEdge_iff hne hacyc).mpr (Or.inr ⟨hreach₁, hreach₂⟩)⟩
        · obtain ⟨ha, hreach⟩ := hInv.sound ht j₁ a hent
          exact ⟨ha, G.reach_of_reach_before_insert hne hacyc hreach⟩
      · obtain ⟨ha, hreach⟩ := hInv.sound ht j₁ a hent
        exact ⟨ha, G.reach_of_reach_before_insert hne hacyc hreach⟩
      · obtain ⟨ha, hreach⟩ := hInv.sound ht j₁ a hent
        exact ⟨ha, G.reach_of_reach_before_insert hne hacyc hreach⟩
  complete {t'₁ t'₂} ht j₁ j₂ hreach := by
    rcases (G.reach_insertEdge_iff hne hacyc).mp hreach with hold | ⟨hreach₁, hreach₂⟩
    · obtain ⟨j'₁, hjle, hle⟩ := hInv.complete ht j₁ j₂ hold
      exact ⟨j'₁, hjle, (targetTree_toArray_le S₀ u v ht j'₁).trans hle⟩
    · have hpred_ex : ∃ j'₁ : Fin (chainLen t'₁),
          S₀.pred u t'₁ = some j'₁ ∧ j₁ ≤ j'₁ := by
        rw [hInv.pred_eq u t'₁]
        cases hp : G.latestPred u t'₁ with
        | none =>
          exact ((G.latestPred_eq_none_iff u t'₁).mp hp j₁ hreach₁).elim
        | some j'₁ =>
          exact ⟨j'₁, rfl, ((G.latestPred_eq_some_iff u j'₁).mp hp).2 j₁ hreach₁⟩
      obtain ⟨j'₁, hpred, hj₁_le⟩ := hpred_ex
      have hsucc_le : S₀.succ v t'₂ ≤ (j₂.val : ℕ∞) := by
        rw [hInv.succ_eq v t'₂]
        exact (G.earliestSucc_le_iff v j₂).mpr hreach₂
      have hfin : S₀.succ v t'₂ ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hsucc_le (ENat.natCast_lt_top j₂.val))
      have hj'₂_le : ((S₀.succ v t'₂).toNat : ℕ∞) ≤ (j₂.val : ℕ∞) := by
        rwa [ENat.natCast_toNat hfin]
      by_cases hlt : ((S₀.succ v t'₂).toNat : ℕ∞) < S₀.succ ⟨t'₁, j'₁⟩ t'₂
      · refine ⟨j'₁, hj₁_le, ?_⟩
        change (targetTree S₀ u v t'₁ t'₂ ht).toArray j'₁ ≤ (j₂.val : ℕ∞)
        unfold targetTree
        rw [hpred]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hfin), ite_eq_left_of_eq_true _ _ (eq_true hlt),
          SuffixMinSST.toArray_updateEntry, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact hj'₂_le
      · have hold_succ : S₀.succ ⟨t'₁, j'₁⟩ t'₂ ≤ (j₂.val : ℕ∞) :=
          (le_of_not_gt hlt).trans hj'₂_le
        have hsucc_eq : S₀.succ ⟨t'₁, j'₁⟩ t'₂ = suffixMin (S₀.trees t'₁ t'₂ ht).toArray j'₁ := by
          unfold IncrementalCSST.succ
          simp [ht, SuffixMinSST.minQuery_eq]
        rw [hsucc_eq] at hold_succ
        obtain ⟨m, hm_ge, hm_le⟩ := suffixMin_le_coe_iff.mp hold_succ
        exact ⟨m, le_trans hj₁_le hm_ge, (targetTree_toArray_le S₀ u v ht m).trans hm_le⟩
  sparse {t'₁ t'₂} ht j₁ hne_top := by
    change (targetTree S₀ u v t'₁ t'₂ ht).toArray j₁ ≠ ⊤ at hne_top
    unfold targetTree at hne_top
    cases hpred : S₀.pred u t'₁ with
    | none =>
      rw [hpred] at hne_top
      exact G.crossOutNodes_subset_insertEdge hne hacyc t'₁ (hInv.sparse ht j₁ hne_top)
    | some j'₁ =>
      rw [hpred] at hne_top
      dsimp only at hne_top
      split_ifs at hne_top
      · rw [SuffixMinSST.toArray_updateEntry] at hne_top
        split_ifs at hne_top with hj
        · subst hj
          by_cases hchain : u.1 = t'₁
          · rcases u with ⟨ut, uj⟩
            dsimp only at hchain
            subst hchain
            have hj_eq : j₁ = uj :=
              (Option.some.inj (by simpa [IncrementalCSST.pred] using hpred)).symm
            subst hj_eq
            exact G.mem_crossOutNodes_insertEdge_self hne hacyc
          · unfold IncrementalCSST.pred at hpred
            simp only [hchain, ↓reduceDIte, SuffixMinSST.argleqQuery_eq] at hpred
            have hle := (argleq_eq_some_iff.mp hpred).1
            have hmem := hInv.sparse (Ne.symm hchain) j₁
              (ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top u.2.val)))
            exact G.crossOutNodes_subset_insertEdge hne hacyc t'₁ hmem
        · exact G.crossOutNodes_subset_insertEdge hne hacyc t'₁ (hInv.sparse ht j₁ hne_top)
      · exact G.crossOutNodes_subset_insertEdge hne hacyc t'₁ (hInv.sparse ht j₁ hne_top)
      · exact G.crossOutNodes_subset_insertEdge hne hacyc t'₁ (hInv.sparse ht j₁ hne_top)

/-- Magic Lemma A: under acyclicity `¬ G.Reach v u`, inserting `(u, v)` never modifies any array
`A_{t'₁}^{u.1}` (`t'₁ ≠ u.1`), so `pred u t'₁` is invariant throughout Algorithm 3's loop. -/
private theorem targetTree_eq_self_of_dst_eq {G : ChainDAG chainLen}
    {S₀ : IncrementalCSST chainLen} (hInv : IncInvariant G S₀)
    {u v : ChainNode chainLen} (hacyc : ¬ G.Reach v u)
    {t'₁ : Fin k} (ht : t'₁ ≠ u.1) :
    targetTree S₀ u v t'₁ u.1 ht = S₀.trees t'₁ u.1 ht := by
  unfold targetTree
  cases hpred : S₀.pred u t'₁ with
  | none => rfl
  | some j'₁ =>
    dsimp only
    split_ifs with hfin hlt
    · exfalso
      have hpred_G : G.latestPred u t'₁ = some j'₁ := by rwa [← hInv.pred_eq u t'₁]
      have hreach₁ : G.Reach ⟨t'₁, j'₁⟩ u := (G.latestPred_eq_some_iff u j'₁).mp hpred_G |>.1
      have hsucc_le : S₀.succ ⟨t'₁, j'₁⟩ u.1 ≤ (u.2.val : ℕ∞) := by
        rw [hInv.succ_eq ⟨t'₁, j'₁⟩ u.1]
        exact (G.earliestSucc_le_iff ⟨t'₁, j'₁⟩ u.2).mpr hreach₁
      have hsucc_v : G.earliestSucc v u.1 = ((S₀.succ v u.1).toNat : ℕ∞) := by
        rw [← hInv.succ_eq v u.1, ENat.natCast_toNat hfin]
      obtain ⟨ha, hreach_v, _⟩ := (G.earliestSucc_eq_coe_iff v u.1 _).mp hsucc_v
      have hlt_u : (S₀.succ v u.1).toNat < u.2.val :=
        ENat.natCast_lt_natCast.mp (lt_of_lt_of_le hlt hsucc_le)
      exact hacyc (G.reach_trans hreach_v (G.reach_intra_of_le (Fin.mk_le_mk.mpr (le_of_lt hlt_u))))
    · rfl
    · rfl

/-- Magic Lemma B: under acyclicity `¬ G.Reach v u`, `targetTree S₀ u v v.1 t'₂` only modifies an
index strictly before `v.2`, so `minQuery v.2` is invariant throughout Algorithm 3's loop. -/
private theorem minQuery_targetTree_eq_of_src_eq {G : ChainDAG chainLen}
    {S₀ : IncrementalCSST chainLen} (hInv : IncInvariant G S₀)
    {u v : ChainNode chainLen} (hacyc : ¬ G.Reach v u)
    {t'₂ : Fin k} (ht : v.1 ≠ t'₂) :
    (targetTree S₀ u v v.1 t'₂ ht).minQuery v.2 = (S₀.trees v.1 t'₂ ht).minQuery v.2 := by
  unfold targetTree
  cases hpred : S₀.pred u v.1 with
  | none => rfl
  | some j'₁ =>
    dsimp only
    split_ifs
    · rw [SuffixMinSST.minQuery_eq, SuffixMinSST.minQuery_eq]
      have hpred_G : G.latestPred u v.1 = some j'₁ := by rwa [← hInv.pred_eq u v.1]
      have hreach₁ : G.Reach ⟨v.1, j'₁⟩ u := (G.latestPred_eq_some_iff u j'₁).mp hpred_G |>.1
      have hj_lt : j'₁ < v.2 := by
        by_contra hge
        have hle : v.2 ≤ j'₁ := le_of_not_gt hge
        exact hacyc (G.reach_trans (G.reach_intra_of_le hle) hreach₁)
      apply le_antisymm
      · refine le_suffixMin fun j hj ↦ ?_
        have hne_j : j ≠ j'₁ := fun heq ↦ not_lt_of_ge (heq ▸ hj) hj_lt
        have hent : ((S₀.trees v.1 t'₂ ht).updateEntry j'₁ (S₀.succ v t'₂).toNat).toArray j =
            (S₀.trees v.1 t'₂ ht).toArray j := by
          simp only [SuffixMinSST.toArray_updateEntry, hne_j, ↓reduceIte]
        rw [← hent]
        exact suffixMin_le hj
      · refine le_suffixMin fun j hj ↦ ?_
        have hne_j : j ≠ j'₁ := fun heq ↦ not_lt_of_ge (heq ▸ hj) hj_lt
        simp only [SuffixMinSST.toArray_updateEntry, hne_j, ↓reduceIte]
        exact suffixMin_le hj
    · rfl
    · rfl

/-- Loop invariant for Algorithm 3's sequential iteration over remaining pairs `ps`. -/
private def LoopState (S₀ S : IncrementalCSST chainLen) (u v : ChainNode chainLen)
    (ps : List (Fin k × Fin k)) : Prop :=
  ∀ {a b : Fin k} (hab : a ≠ b),
    S.trees a b hab = if (a, b) ∈ ps then S₀.trees a b hab else targetTree S₀ u v a b hab

private theorem loopState_pred_eq {G : ChainDAG chainLen} {S₀ S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S₀) {u v : ChainNode chainLen} (hacyc : ¬ G.Reach v u)
    {ps : List (Fin k × Fin k)} (hL : LoopState S₀ S u v ps) (t'₁ : Fin k) :
    S.pred u t'₁ = S₀.pred u t'₁ := by
  unfold IncrementalCSST.pred
  split_ifs with heq
  · rfl
  · rw [hL (Ne.symm heq)]
    split_ifs
    · rfl
    · rw [targetTree_eq_self_of_dst_eq hInv hacyc (Ne.symm heq)]

private theorem loopState_succ_v_eq {G : ChainDAG chainLen} {S₀ S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S₀) {u v : ChainNode chainLen} (hacyc : ¬ G.Reach v u)
    {ps : List (Fin k × Fin k)} (hL : LoopState S₀ S u v ps) (t'₂ : Fin k) :
    S.succ v t'₂ = S₀.succ v t'₂ := by
  unfold IncrementalCSST.succ
  split_ifs with heq
  · rfl
  · rw [hL heq]
    split_ifs
    · rfl
    · exact minQuery_targetTree_eq_of_src_eq hInv hacyc heq

private theorem loopState_tree_nodeHeight_le {G : ChainDAG chainLen}
    {S₀ S : IncrementalCSST chainLen} (hInv : IncInvariant G S₀)
    {u v : ChainNode chainLen} (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u)
    {ps : List (Fin k × Fin k)} (hL : LoopState S₀ S u v ps)
    {a b : Fin k} (hab : a ≠ b) :
    (S.trees a b hab).nodeHeight ≤
      min (Nat.clog 2 (totalNodes chainLen) +
        1) (G.insertEdge u v hne hacyc).crossChainDensity := by
  rw [hL hab]
  split_ifs
  · exact (hInv.tree_nodeHeight_le hab).trans
      (min_le_min le_rfl (G.crossChainDensity_le_insertEdge hne hacyc))
  · exact (targetState_invariant hInv hne hacyc).tree_nodeHeight_le hab

private theorem loopState_succSteps_le {G : ChainDAG chainLen} {S₀ S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S₀) {u v : ChainNode chainLen} (hne : u.1 ≠ v.1)
    (hacyc : ¬ G.Reach v u) {ps : List (Fin k × Fin k)} (hL : LoopState S₀ S u v ps)
    (x : ChainNode chainLen) (t₂ : Fin k) :
    S.succSteps x t₂ ≤
      min (Nat.clog 2 (totalNodes chainLen) + 1)
        (G.insertEdge u v hne hacyc).crossChainDensity + 1 := by
  unfold IncrementalCSST.succSteps
  split_ifs with heq
  · omega
  · exact ((S.trees x.1 t₂ heq).minQuerySteps_le x.2).trans
      (Nat.add_le_add_right (loopState_tree_nodeHeight_le hInv hne hacyc hL heq) 1)

private theorem loopState_predSteps_le {G : ChainDAG chainLen} {S₀ S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S₀) {u v : ChainNode chainLen} (hne : u.1 ≠ v.1)
    (hacyc : ¬ G.Reach v u) {ps : List (Fin k × Fin k)} (hL : LoopState S₀ S u v ps)
    (x : ChainNode chainLen) (t₂ : Fin k) :
    S.predSteps x t₂ ≤
      min (Nat.clog 2 (totalNodes chainLen) + 1)
        (G.insertEdge u v hne hacyc).crossChainDensity + 1 := by
  unfold IncrementalCSST.predSteps
  split_ifs with heq
  · omega
  · exact ((S.trees t₂ x.1 (Ne.symm heq)).argleqQuerySteps_le x.2.val).trans
      (Nat.add_le_add_right (loopState_tree_nodeHeight_le hInv hne hacyc hL (Ne.symm heq)) 1)

private theorem insertEdgeLoop_spec {G : ChainDAG chainLen} {S₀ : IncrementalCSST chainLen}
    (hInv : IncInvariant G S₀) {u v : ChainNode chainLen}
    (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u) :
    ∀ (ps : List (Fin k × Fin k)) (S : IncrementalCSST chainLen),
      ps.Nodup → (∀ p ∈ ps, p.1 ≠ p.2) → LoopState S₀ S u v ps →
      (∀ {a b : Fin k} (hab : a ≠ b),
        (S.insertEdgeLoop u v ps).1.trees a b hab = targetTree S₀ u v a b hab) ∧
      (S.insertEdgeLoop u v ps).2 ≤
        ps.length * (5 * min (Nat.clog 2 (totalNodes chainLen) + 1)
          (G.insertEdge u v hne hacyc).crossChainDensity + 5) := by
  intro ps
  induction ps with
  | nil =>
    intro S _ _ hL
    refine ⟨fun hab ↦ ?_, by simp [IncrementalCSST.insertEdgeLoop]⟩
    simpa [IncrementalCSST.insertEdgeLoop] using hL hab
  | cons p rest ih =>
    intro S hnodup hne_ps hL
    rcases p with ⟨t'₁, t'₂⟩
    rw [List.nodup_cons] at hnodup
    have ht : t'₁ ≠ t'₂ := hne_ps (t'₁, t'₂) List.mem_cons_self
    have hpred_eq := loopState_pred_eq hInv hacyc hL t'₁
    have hsucc_eq := loopState_succ_v_eq hInv hacyc hL t'₂
    have htree_eq : S.trees t'₁ t'₂ ht = S₀.trees t'₁ t'₂ ht := by
      simpa using hL ht
    have hstep_cost : S.insertPairStepCost u v t'₁ t'₂ ≤
        5 * min (Nat.clog 2 (totalNodes chainLen) + 1)
          (G.insertEdge u v hne hacyc).crossChainDensity + 5 := by
      have hp_le := loopState_predSteps_le hInv hne hacyc hL u t'₁
      have hs_le := loopState_succSteps_le hInv hne hacyc hL v t'₂
      unfold IncrementalCSST.insertPairStepCost
      rw [dite_eq_left_of_eq_true (eq_true ht)]
      cases S.pred u t'₁ with
      | none => dsimp only; omega
      | some j'₁ =>
        dsimp only
        split_ifs
        · have hs2 := loopState_succSteps_le hInv hne hacyc hL ⟨t'₁, j'₁⟩ t'₂
          have hu := (S.trees t'₁ t'₂ ht).updateEntrySteps_le j'₁ (S.succ v t'₂).toNat
          have hh := loopState_tree_nodeHeight_le hInv hne hacyc hL ht
          rw [← Nat.add_assoc]
          omega
        · have hs2 := loopState_succSteps_le hInv hne hacyc hL ⟨t'₁, j'₁⟩ t'₂
          rw [Nat.add_zero]
          omega
        · omega
    have hnext_L : LoopState S₀ (S.insertPairStep u v t'₁ t'₂) u v rest := by
      intro a b hab
      have hstep_eq : S.insertPairStep u v t'₁ t'₂ =
          S.setTree t'₁ t'₂ (targetTree S₀ u v t'₁ t'₂ ht) := by
        unfold IncrementalCSST.insertPairStep targetTree
        rw [dite_eq_left_of_eq_true (eq_true ht), hpred_eq]
        cases S₀.pred u t'₁ with
        | none =>
          exact IncrementalCSST.setTree_self_eq S ht htree_eq
        | some j'₁ =>
          dsimp only
          rw [hsucc_eq]
          have hsucc_cur : S.succ ⟨t'₁, j'₁⟩ t'₂ = S₀.succ ⟨t'₁, j'₁⟩ t'₂ := by
            unfold IncrementalCSST.succ
            rw [dite_eq_right_of_eq_false (eq_false ht),
              dite_eq_right_of_eq_false (eq_false ht), htree_eq]
          rw [hsucc_cur]
          split_ifs
          · rw [htree_eq]
          · exact IncrementalCSST.setTree_self_eq S ht htree_eq
          · exact IncrementalCSST.setTree_self_eq S ht htree_eq
      rw [hstep_eq]
      by_cases heq : (a, b) = (t'₁, t'₂)
      · have h₁ : a = t'₁ := congrArg Prod.fst heq
        have h₂ : b = t'₂ := congrArg Prod.snd heq
        subst h₁ h₂
        simp only [IncrementalCSST.setTree_trees_self, hnodup.1, ↓reduceIte]
      · rw [IncrementalCSST.setTree_trees_of_ne _ _ _ heq, hL hab]
        have hmem_iff : ((a, b) ∈ (t'₁, t'₂) :: rest) ↔ ((a, b) ∈ rest) := by
          simp [heq]
        simp only [hmem_iff]
    obtain ⟨hres_trees, hres_cost⟩ := ih (S.insertPairStep u v t'₁ t'₂) hnodup.2
      (fun q hq ↦ hne_ps q (List.mem_cons_of_mem _ hq)) hnext_L
    refine ⟨fun hab ↦ hres_trees hab, ?_⟩
    simp only [IncrementalCSST.insertEdgeLoop, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- Algorithm 3's sequential `insertEdge` equals `targetState` and satisfies the exact step bound
`k(k - 1) · (5 · min(⌈log₂ n⌉ + 1, d') + 5)`. -/
theorem insertEdge_eq_and_steps {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) {u v : ChainNode chainLen}
    (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u) :
    S.insertEdge u v = targetState S u v ∧
    S.insertEdgeSteps u v ≤
      k * (k - 1) * (5 * min (Nat.clog 2 (totalNodes chainLen) + 1)
        (G.insertEdge u v hne hacyc).crossChainDensity + 5) := by
  have hL₀ : LoopState S S u v (IncrementalCSST.distinctChainPairs k) := by
    intro a b hab
    have hmem : (a, b) ∈ IncrementalCSST.distinctChainPairs k :=
      (IncrementalCSST.mem_distinctChainPairs_iff (p := (a, b))).mpr hab
    simp only [hmem, ↓reduceIte]
  obtain ⟨htrees, hcost⟩ := insertEdgeLoop_spec hInv hne hacyc
    (IncrementalCSST.distinctChainPairs k) S
    (IncrementalCSST.distinctChainPairs_nodup k)
    (fun p hp ↦ IncrementalCSST.mem_distinctChainPairs_iff.mp hp) hL₀
  refine ⟨?_, ?_⟩
  · apply IncrementalCSST.ext
    funext a b hab
    exact htrees hab
  · rw [IncrementalCSST.distinctChainPairs_length k] at hcost
    exact hcost

/-- Algorithm 3 preserves `IncInvariant` across any valid incremental edge insertion. -/
theorem insertEdge {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (hInv : IncInvariant G S) {u v : ChainNode chainLen}
    (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u) :
    IncInvariant (G.insertEdge u v hne hacyc) (S.insertEdge u v) := by
  rw [(hInv.insertEdge_eq_and_steps hne hacyc).1]
  exact targetState_invariant hInv hne hacyc

end IncInvariant

/-- Every reachable `(G, S)` pair satisfies `IncInvariant G S`. -/
theorem ReachablePair.invariant {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) : IncInvariant G S := by
  induction h with
  | init => exact IncInvariant.empty chainLen
  | insert _ u v hne hacyc ih => exact ih.insertEdge hne hacyc

/-! ### Main Compiled Theorems (`main.tex`) -/

/-- **Lemma (Soundness)** (`lem:ds-inc-soundness`, `main.tex:212-214`):
`A_{t₁}^{t₂}[j₁] = j₂ → ⟨t₁, j₁⟩ →* ⟨t₂, j₂⟩`. -/
theorem ds_inc_soundness {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂)
    (j₁ : Fin (chainLen t₁)) (j₂ : Fin (chainLen t₂))
    (hent : S.array t₁ t₂ hne j₁ = (j₂.val : ℕ∞)) :
    G.Reach ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ := by
  obtain ⟨ha, hreach⟩ := h.invariant.sound hne j₁ j₂.val hent
  have hfin : (⟨j₂.val, ha⟩ : Fin (chainLen t₂)) = j₂ := Fin.ext rfl
  rwa [hfin] at hreach

/-- **Lemma (Completeness)** (`lem:ds-inc-completeness`, `main.tex:217-219`):
`⟨t₁, j₁⟩ →* ⟨t₂, j₂⟩` and `t₁ ≠ t₂` imply `∃ j'₁ ≥ j₁, A_{t₁}^{t₂}[j'₁] ≤ j₂`. -/
theorem ds_inc_completeness {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂)
    (j₁ : Fin (chainLen t₁)) (j₂ : Fin (chainLen t₂))
    (hreach : G.Reach ⟨t₁, j₁⟩ ⟨t₂, j₂⟩) :
    ∃ j'₁ : Fin (chainLen t₁), j₁ ≤ j'₁ ∧ S.array t₁ t₂ hne j'₁ ≤ (j₂.val : ℕ∞) :=
  h.invariant.complete hne j₁ j₂ hreach

/-- **Lemma (Sparsity)** (`lem:ds-inc-sparsity`, `main.tex:226-229`):
if `d` is the cross-chain density of `G`, then the density of each array `A_{t₁}^{t₂}` is
bounded by `d`. -/
theorem ds_inc_sparsity {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    arrayDensity (S.array t₁ t₂ hne) ≤ G.crossChainDensity :=
  h.invariant.density_le_crossChainDensity hne

/-- Correctness of `succ` queries (`main.tex:197, 210`). -/
theorem ds_inc_succ_correct {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) (u : ChainNode chainLen) (t₂ : Fin k) :
    S.succ u t₂ = G.earliestSucc u t₂ :=
  h.invariant.succ_eq u t₂

/-- Correctness of `pred` queries (`main.tex:197, 210`). -/
theorem ds_inc_pred_correct {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) (u : ChainNode chainLen) (t₂ : Fin k) :
    S.pred u t₂ = G.latestPred u t₂ :=
  h.invariant.pred_eq u t₂

/-- Correctness of `reachable` queries (`main.tex:197, 210`). -/
theorem ds_inc_reachable_correct {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) (u v : ChainNode chainLen) :
    S.reachable u v = true ↔ G.Reach u v :=
  h.invariant.reachable_iff u v

/-- SST edge-height bound for Incremental CSSTs (`main.tex:232`, combining `lem:sparse_tree_height`
and `lem:ds-inc-sparsity`). -/
theorem ds_inc_tree_edgeHeight_le {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    (S.trees t₁ t₂ hne).edgeHeight ≤
      min (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity :=
  h.invariant.tree_edgeHeight_le hne

/-- **Theorem (`thm:ds_incremental`, `main.tex:184-187`)**: Incremental CSSTs maintain a chain DAG
`G` of `n = totalNodes chainLen` nodes, `k` chains, and cross-chain density `d` under incremental
edge insertions, answering `succ`/`pred`/`reachable` queries correctly in
`≤ min(⌈log₂ n⌉ + 1, d) + 2` steps and performing `insertEdge` in
`≤ k(k - 1) · (5 · min(⌈log₂ n⌉ + 1, d') + 5)` steps. -/
theorem thm_ds_incremental {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) :
    (∀ u t₂, S.succ u t₂ = G.earliestSucc u t₂ ∧
      S.succSteps u t₂ ≤ min (Nat.clog 2 (totalNodes chainLen) + 1) G.crossChainDensity + 1) ∧
    (∀ u t₂, S.pred u t₂ = G.latestPred u t₂ ∧
      S.predSteps u t₂ ≤ min (Nat.clog 2 (totalNodes chainLen) + 1) G.crossChainDensity + 1) ∧
    (∀ u v, (S.reachable u v = true ↔ G.Reach u v) ∧
      S.reachableSteps u v ≤ min (Nat.clog 2 (totalNodes chainLen) + 1) G.crossChainDensity + 2) ∧
    (∀ (u v : ChainNode chainLen) (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u),
      ReachablePair chainLen (G.insertEdge u v hne hacyc) (S.insertEdge u v) ∧
      S.insertEdgeSteps u v ≤
        k * (k - 1) * (5 * min (Nat.clog 2 (totalNodes chainLen) + 1)
          (G.insertEdge u v hne hacyc).crossChainDensity + 5)) := by
  have hInv := h.invariant
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u t₂
    refine ⟨hInv.succ_eq u t₂, ?_⟩
    unfold IncrementalCSST.succSteps
    split_ifs with heq
    · omega
    · exact ((S.trees u.1 t₂ heq).minQuerySteps_le u.2).trans
        (Nat.add_le_add_right (hInv.tree_nodeHeight_le heq) 1)
  · intro u t₂
    refine ⟨hInv.pred_eq u t₂, ?_⟩
    unfold IncrementalCSST.predSteps
    split_ifs with heq
    · omega
    · exact ((S.trees t₂ u.1 (Ne.symm heq)).argleqQuerySteps_le u.2.val).trans
        (Nat.add_le_add_right (hInv.tree_nodeHeight_le (Ne.symm heq)) 1)
  · intro u v
    refine ⟨hInv.reachable_iff u v, ?_⟩
    unfold IncrementalCSST.reachableSteps IncrementalCSST.succSteps
    split_ifs with heq
    · omega
    · have hs := ((S.trees u.1 v.1 heq).minQuerySteps_le u.2).trans
        (Nat.add_le_add_right (hInv.tree_nodeHeight_le heq) 1)
      omega
  · intro u v hne hacyc
    exact ⟨ReachablePair.insert h u v hne hacyc, (hInv.insertEdge_eq_and_steps hne hacyc).2⟩

/-- Explicit constant-factor `O(min(log n, d))` query and `O(k² min(log n, d'))` update form of
`thm:ds_incremental` (`main.tex:184-187`) whenever `2 ≤ n` and `1 ≤ d`. -/
theorem thm_ds_incremental_asymptotic {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S)
    (hn : 2 ≤ totalNodes chainLen) (hd : 1 ≤ G.crossChainDensity) :
    (∀ u t₂, S.succSteps u t₂ ≤ 3 * min (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity) ∧
    (∀ u t₂, S.predSteps u t₂ ≤ 3 * min (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity) ∧
    (∀ u v, S.reachableSteps u v ≤ 4 * min (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity) ∧
    (∀ (u v : ChainNode chainLen) (hne : u.1 ≠ v.1) (hacyc : ¬ G.Reach v u),
      S.insertEdgeSteps u v ≤
        15 * k ^ 2 * min (Nat.clog 2 (totalNodes chainLen))
          (G.insertEdge u v hne hacyc).crossChainDensity) := by
  obtain ⟨hsucc, hpred, hreach, hins⟩ := thm_ds_incremental h
  have hclog_pos : 1 ≤ Nat.clog 2 (totalNodes chainLen) := by
    by_contra h0
    have hzero : Nat.clog 2 (totalNodes chainLen) = 0 := by omega
    have hle := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (le_of_eq hzero)
    simp only [pow_zero] at hle
    omega
  have hM : 1 ≤ min (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity :=
    le_min hclog_pos hd
  have hmin_add : ∀ a b : ℕ, min (a + 1) b ≤ min a b + 1 := fun a b ↦ by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u t₂
    have h1 := (hsucc u t₂).2
    have h2 := hmin_add (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity
    omega
  · intro u t₂
    have h1 := (hpred u t₂).2
    have h2 := hmin_add (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity
    omega
  · intro u v
    have h1 := (hreach u v).2
    have h2 := hmin_add (Nat.clog 2 (totalNodes chainLen)) G.crossChainDensity
    omega
  · intro u v hne hacyc
    have h1 := (hins u v hne hacyc).2
    set d' := (G.insertEdge u v hne hacyc).crossChainDensity
    have hd' : 1 ≤ d' := le_trans hd (G.crossChainDensity_le_insertEdge hne hacyc)
    have hM' : 1 ≤ min (Nat.clog 2 (totalNodes chainLen)) d' := le_min hclog_pos hd'
    have h2 := hmin_add (Nat.clog 2 (totalNodes chainLen)) d'
    have hfactor : 5 * min (Nat.clog 2 (totalNodes chainLen) + 1) d' + 5 ≤
        15 * min (Nat.clog 2 (totalNodes chainLen)) d' := by omega
    have hk_le : k * (k - 1) ≤ k ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
    calc
      S.insertEdgeSteps u v
        ≤ k * (k - 1) * (5 * min (Nat.clog 2 (totalNodes chainLen) + 1) d' + 5) := h1
      _ ≤ k ^ 2 * (15 * min (Nat.clog 2 (totalNodes chainLen)) d') :=
          Nat.mul_le_mul hk_le hfactor
      _ = 15 * k ^ 2 * min (Nat.clog 2 (totalNodes chainLen)) d' := by
          rw [← Nat.mul_assoc, Nat.mul_comm (k ^ 2) 15]

/-! ### Total Space Bounds (`main.tex:236-239`) -/

/-- Total SST node count across all `k(k - 1)` trees is at most `(k - 1) * totalCrossChainSources G`
(establishing `O(D_total · k)` space where `D_total = ∑ t₁, chainCrossDensity G t₁`). -/
theorem ds_inc_total_space_le_totalSources {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) :
    S.totalTreeNodes ≤ (k - 1) * G.totalCrossChainSources := by
  have hInv := h.invariant
  rw [S.totalTreeNodes_eq_sum, G.totalCrossChainSources_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t₁ _ ↦ ?_
  have hinner :
      (∑ t₂ : Fin k, if hne : t₁ ≠ t₂ then (S.trees t₁ t₂ hne).nodeCount else 0) ≤
        ∑ t₂ : Fin k, if t₁ ≠ t₂ then G.chainCrossDensity t₁ else 0 := by
    refine Finset.sum_le_sum fun t₂ _ ↦ ?_
    split_ifs with hne
    · rw [(S.trees t₁ t₂ hne).nodeCount_eq_arrayDensity]
      exact hInv.density_le_chainCrossDensity hne
    · exact le_rfl
  refine hinner.trans ?_
  have hcard : ((Finset.univ : Finset (Fin k)).filter fun t₂ ↦ t₁ ≠ t₂).card = k - 1 := by
    have heq :
        (Finset.univ : Finset (Fin k)).filter (fun t₂ ↦ t₁ ≠ t₂) = Finset.univ.erase t₁ := by
      ext t₂
      simp [ne_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ t₁), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hcard]
  exact le_rfl

/-- Total SST node count across all `k(k - 1)` trees is at most `k * (k - 1) * G.crossChainDensity`
(`O(d · k²)` under the per-chain maximum cross-chain density `d`). -/
theorem ds_inc_total_space_le_density {k : ℕ} {chainLen : Fin k → ℕ}
    {G : ChainDAG chainLen} {S : IncrementalCSST chainLen}
    (h : ReachablePair chainLen G S) :
    S.totalTreeNodes ≤ k * (k - 1) * G.crossChainDensity := by
  calc
    S.totalTreeNodes ≤ (k - 1) * G.totalCrossChainSources :=
      ds_inc_total_space_le_totalSources h
    _ ≤ (k - 1) * (k * G.crossChainDensity) :=
      Nat.mul_le_mul_left (k - 1) G.totalCrossChainSources_le_mul_crossChainDensity
    _ = k * (k - 1) * G.crossChainDensity := by
      rw [← Nat.mul_assoc, Nat.mul_comm (k - 1) k]

end Papers.arxiv_2403_17818

end
