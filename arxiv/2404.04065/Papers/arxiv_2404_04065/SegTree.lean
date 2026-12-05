module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Balanced Binary Segment Tree Infrastructure

Provides a concrete, universe-polymorphic balanced binary segment tree `SegTree α` over index
intervals `[lo, hi]` with:
* logarithmic height (`build_depth_le`) and additive space accounting (`build_sumWeight_le`),
* `O(log n)` canonical interval decomposition (`rangeNodes`, `rangeNodes_length_le`),
* low-crossing pruning traversal (`pruneQuery`, `pruneQuery_spec`),
* output-sensitive two-boundary reporting traversal (`reportQuery`, `reportQuery_spec`).
-/

public section

namespace Papers.arxiv_2404_04065

/-- A concrete balanced binary segment tree storing payload values of type `α` on intervals
`[lo, hi]`. -/
inductive SegTree (α : Type*) where
  | leaf (idx : ℕ) (val : α)
  | node (lo hi : ℕ) (val : α) (left right : SegTree α)

namespace SegTree

/-- Left endpoint of a segment tree node's interval. -/
@[expose] def lo {α : Type*} : SegTree α → ℕ
  | .leaf idx _ => idx
  | .node lo _ _ _ _ => lo

@[simp]
theorem lo_leaf {α : Type*} (idx : ℕ) (v : α) : (SegTree.leaf idx v).lo = idx := rfl

@[simp]
theorem lo_node {α : Type*} (a b : ℕ) (v : α) (l r : SegTree α) :
    (SegTree.node a b v l r).lo = a := rfl

/-- Right endpoint of a segment tree node's interval. -/
@[expose] def hi {α : Type*} : SegTree α → ℕ
  | .leaf idx _ => idx
  | .node _ hi _ _ _ => hi

@[simp]
theorem hi_leaf {α : Type*} (idx : ℕ) (v : α) : (SegTree.leaf idx v).hi = idx := rfl

@[simp]
theorem hi_node {α : Type*} (a b : ℕ) (v : α) (l r : SegTree α) :
    (SegTree.node a b v l r).hi = b := rfl

/-- Payload stored at the root of a segment tree node. -/
@[expose] def val {α : Type*} : SegTree α → α
  | .leaf _ v => v
  | .node _ _ v _ _ => v

/-- Height (depth) of a segment tree (`0` for a single leaf). -/
@[expose] def depth {α : Type*} : SegTree α → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ l r => max l.depth r.depth + 1

@[simp]
theorem depth_leaf {α : Type*} (idx : ℕ) (v : α) : (SegTree.leaf idx v).depth = 0 := rfl

@[simp]
theorem depth_node {α : Type*} (a b : ℕ) (v : α) (l r : SegTree α) :
    (SegTree.node a b v l r).depth = max l.depth r.depth + 1 := rfl

/-- Number of nodes in a segment tree. -/
@[expose] def numNodes {α : Type*} : SegTree α → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Sum of a non-negative payload weight `w` over all nodes of the tree. -/
@[expose] def sumWeight {α : Type*} (w : α → ℕ) : SegTree α → ℕ
  | .leaf _ v => w v
  | .node _ _ v l r => w v + l.sumWeight w + r.sumWeight w

/-- Build a balanced binary segment tree over `[lo, hi]` with payload `f a b` at each node
representing `[a, b]`. -/
def build {α : Type*} (lo hi : ℕ) (f : ℕ → ℕ → α) : SegTree α :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    .node lo hi (f lo hi) (build lo mid f) (build (mid + 1) hi f)
  else
    .leaf lo (f lo lo)
termination_by hi - lo
decreasing_by all_goals omega

/-- Well-formedness predicate for a segment tree partitioning `[a, b]`. -/
@[expose] def IsIntervalTree {α : Type*} (a b : ℕ) : SegTree α → Prop
  | .leaf idx _ => a = idx ∧ b = idx
  | .node lo hi _ l r =>
      lo = a ∧ hi = b ∧ a < b ∧
      ∃ mid, a ≤ mid ∧ mid < b ∧ l.IsIntervalTree a mid ∧ r.IsIntervalTree (mid + 1) b

/-- Structural node-level invariant holding at every node `(a, b, v)` of a segment tree. -/
@[expose] def ForallNodes {α : Type*} (P : ℕ → ℕ → α → Prop) : SegTree α → Prop
  | .leaf idx v => P idx idx v
  | .node lo hi v l r => P lo hi v ∧ l.ForallNodes P ∧ r.ForallNodes P

lemma build_isIntervalTree {α : Type*} (f : ℕ → ℕ → α) :
    ∀ (d lo hi : ℕ), hi - lo ≤ d → lo ≤ hi → (build lo hi f).IsIntervalTree lo hi := by
  intro d
  induction d with
  | zero =>
    intro lo hi hd hle
    have heq : lo = hi := by omega
    subst heq; rw [build]; simp [IsIntervalTree]
  | succ d ih =>
    intro lo hi hd hle
    rw [build]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      dsimp only [IsIntervalTree]
      set mid := (lo + hi) / 2
      refine ⟨rfl, rfl, hlt, mid, by omega, by omega,
        ih lo mid (by omega) (by omega), ih (mid + 1) hi (by omega) (by omega)⟩
    · have heq : lo = hi := by omega
      subst heq; simp [IsIntervalTree]

lemma build_forallNodes {α : Type*} (f : ℕ → ℕ → α) (P : ℕ → ℕ → α → Prop) :
    ∀ (d lo hi : ℕ), hi - lo ≤ d → lo ≤ hi →
      (∀ a b, lo ≤ a → a ≤ b → b ≤ hi → P a b (f a b)) →
      (build lo hi f).ForallNodes P := by
  intro d
  induction d with
  | zero =>
    intro lo hi hd hle hP
    have : lo = hi := by omega
    subst this; rw [build]; simp only [lt_self_iff_false, ↓reduceDIte, ForallNodes]
    exact hP lo lo le_rfl le_rfl le_rfl
  | succ d ih =>
    intro lo hi hd hle hP
    rw [build]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, ForallNodes]
      let mid := (lo + hi) / 2
      exact ⟨hP lo hi le_rfl hle le_rfl,
        ih lo mid (by omega) (by omega) (fun a b h1 h2 h3 ↦ hP a b h1 h2 (by omega)),
        ih (mid + 1) hi (by omega) (by omega) (fun a b h1 h2 h3 ↦ hP a b (by omega) h2 h3)⟩
    · have : lo = hi := by omega
      subst this; simp only [lt_self_iff_false, ↓reduceDIte, ForallNodes]
      exact hP lo lo le_rfl le_rfl le_rfl

lemma build_numNodes {α : Type*} (f : ℕ → ℕ → α) :
    ∀ (d lo hi : ℕ), hi - lo ≤ d → lo ≤ hi →
      (build lo hi f).numNodes = 2 * (hi - lo + 1) - 1 := by
  intro d
  induction d with
  | zero =>
    intro lo hi hd hle
    have : lo = hi := by omega
    subst this; rw [build]; simp [numNodes]
  | succ d ih =>
    intro lo hi hd hle
    rw [build]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, numNodes]
      set mid := (lo + hi) / 2
      have h1 := ih lo mid (by omega) (by omega)
      have h2 := ih (mid + 1) hi (by omega) (by omega)
      omega
    · have : lo = hi := by omega
      subst this; simp [numNodes]

lemma build_depth_le_pow {α : Type*} (f : ℕ → ℕ → α) :
    ∀ (k lo hi : ℕ), lo ≤ hi → hi - lo + 1 ≤ 2 ^ k → (build lo hi f).depth ≤ k := by
  intro k
  induction k with
  | zero =>
    intro lo hi hle hpow
    have : lo = hi := by omega
    subst this; rw [build]; simp
  | succ k ih =>
    intro lo hi hle hpow
    rw [build]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, depth]
      set mid := (lo + hi) / 2
      have hpow' : hi - lo + 1 ≤ 2 * 2 ^ k := by simpa [pow_succ'] using hpow
      have h1 := ih lo mid (by omega) (by omega)
      have h2 := ih (mid + 1) hi (by omega) (by omega)
      omega
    · simp [hlt]

lemma build_depth_le {α : Type*} (f : ℕ → ℕ → α) {lo hi : ℕ} (hle : lo ≤ hi) :
    (build lo hi f).depth ≤ Nat.log 2 (hi - lo + 1) + 1 := by
  apply build_depth_le_pow f _ lo hi hle
  exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (hi - lo + 1)).le

/-- Additive weight bound directly on `SegTree.build lo hi f`. -/
lemma build_sumWeight_le {α : Type*} (f : ℕ → ℕ → α) (w : α → ℕ) (g : ℕ → ℕ) (C D : ℕ)
    (hw : ∀ a b, a ≤ b → w (f a b) ≤ C * (∑ i ∈ Finset.Icc a b, g i) + D)
    {lo hi : ℕ} (hle : lo ≤ hi) :
    (build lo hi f).sumWeight w ≤
      C * ((build lo hi f).depth + 1) * (∑ i ∈ Finset.Icc lo hi, g i) +
        D * (2 * (hi - lo + 1)) := by
  have hrec : ∀ (d a b : ℕ), b - a ≤ d → a ≤ b →
      (build a b f).sumWeight w ≤
        C * ((build a b f).depth + 1) * (∑ i ∈ Finset.Icc a b, g i) +
          D * (build a b f).numNodes := by
    intro d
    induction d with
    | zero =>
      intro a b hd hab
      have : a = b := by omega
      subst this; rw [build]; simp only [lt_self_iff_false, ↓reduceDIte, sumWeight, depth,
        numNodes, Nat.zero_add, mul_one]
      exact hw a a le_rfl
    | succ d ih =>
      intro a b hd hab
      rw [build]
      by_cases hlt : a < b
      · simp only [hlt, ↓reduceDIte, sumWeight, depth, numNodes]
        set mid := (a + b) / 2
        have hL := ih a mid (by omega) (by omega)
        have hR := ih (mid + 1) b (by omega) (by omega)
        have hv := hw a b hab
        have hpart : ∑ i ∈ Finset.Icc a b, g i =
            (∑ i ∈ Finset.Icc a mid, g i) + (∑ i ∈ Finset.Icc (mid + 1) b, g i) := by
          have hunion : Finset.Icc a b = Finset.Icc a mid ∪ Finset.Icc (mid + 1) b := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc a mid) (Finset.Icc (mid + 1) b) :=
            Finset.disjoint_left.mpr fun i h1 h2 ↦ by
              simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hunion, Finset.sum_union hdisj]
        set dL := (build a mid f).depth
        set dR := (build (mid + 1) b f).depth
        have hmL : C * (dL + 1) * (∑ i ∈ Finset.Icc a mid, g i) ≤
            C * (max dL dR + 1) * (∑ i ∈ Finset.Icc a mid, g i) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.add_le_add_right (le_max_left _ _) 1))
        have hmR : C * (dR + 1) * (∑ i ∈ Finset.Icc (mid + 1) b, g i) ≤
            C * (max dL dR + 1) * (∑ i ∈ Finset.Icc (mid + 1) b, g i) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.add_le_add_right (le_max_right _ _) 1))
        have hcalc : C * (max dL dR + 1 + 1) * (∑ i ∈ Finset.Icc a b, g i) =
            C * (∑ i ∈ Finset.Icc a b, g i) +
              C * (max dL dR + 1) * (∑ i ∈ Finset.Icc a mid, g i) +
              C * (max dL dR + 1) * (∑ i ∈ Finset.Icc (mid + 1) b, g i) := by
          rw [hpart]; ring
        have hD : D * (1 + (build a mid f).numNodes + (build (mid + 1) b f).numNodes) =
            D + D * (build a mid f).numNodes + D * (build (mid + 1) b f).numNodes := by ring
        omega
      · have : a = b := by omega
        subst this
        simp only [lt_self_iff_false, ↓reduceDIte, sumWeight, depth, numNodes, Nat.zero_add,
          mul_one]
        exact hw a a le_rfl
  have h1 := hrec (hi - lo) lo hi le_rfl hle
  have h2 := build_numNodes f (hi - lo) lo hi le_rfl hle
  have h3 : D * (build lo hi f).numNodes ≤ D * (2 * (hi - lo + 1)) :=
    Nat.mul_le_mul_left D (by omega)
  omega

/-- Canonical interval decomposition of `[ql, qr]` into pairwise-disjoint subtrees. -/
def rangeNodes {α : Type*} : SegTree α → ℕ → ℕ → List (SegTree α)
  | .leaf idx v, ql, qr =>
      if ql ≤ idx ∧ idx ≤ qr then [.leaf idx v] else []
  | .node lo hi v l r, ql, qr =>
      if qr < lo ∨ hi < ql then []
      else if ql ≤ lo ∧ hi ≤ qr then [.node lo hi v l r]
      else l.rangeNodes ql qr ++ r.rangeNodes ql qr

private lemma rangeNodes_eq_of_le_left {α : Type*} (qr : ℕ) :
    ∀ (S : SegTree α) (c d : ℕ), S.IsIntervalTree c d →
      ∀ q1 q2, q1 ≤ c → q2 ≤ c → S.rangeNodes q1 qr = S.rangeNodes q2 qr := by
  intro S
  induction S with
  | leaf idx' _ =>
    intro c d hS q1 q2 hq1 hq2
    obtain ⟨rfl, rfl⟩ := hS; simp only [rangeNodes, hq1, hq2, true_and]
  | node c' d' _ sl sr ihsl ihsr =>
    intro c d hS q1 q2 hq1 hq2
    obtain ⟨hc, hd, hcd, m', hm1, hm2, hsl, hsr⟩ := hS
    subst hc; subst hd
    simp only [rangeNodes]
    have h1 : (qr < c' ∨ d' < q1) ↔ (qr < c' ∨ d' < q2) := by omega
    have h2 : (q1 ≤ c' ∧ d' ≤ qr) ↔ (q2 ≤ c' ∧ d' ≤ qr) := by omega
    simp only [h1, h2]
    split_ifs
    · rfl
    · rfl
    · rw [ihsl c' m' hsl q1 q2 hq1 hq2, ihsr (m' + 1) d' hsr q1 q2 (by omega) (by omega)]

private lemma rangeNodes_eq_of_ge_right {α : Type*} (ql : ℕ) :
    ∀ (S : SegTree α) (c d : ℕ), S.IsIntervalTree c d →
      ∀ q1 q2, d ≤ q1 → d ≤ q2 → S.rangeNodes ql q1 = S.rangeNodes ql q2 := by
  intro S
  induction S with
  | leaf idx' _ =>
    intro c d hS q1 q2 hq1 hq2
    obtain ⟨rfl, rfl⟩ := hS; simp only [rangeNodes, hq1, hq2, and_true]
  | node c' d' _ sl sr ihsl ihsr =>
    intro c d hS q1 q2 hq1 hq2
    obtain ⟨hc, hd, hcd, m', hm1, hm2, hsl, hsr⟩ := hS
    subst hc; subst hd
    simp only [rangeNodes]
    have h1 : (q1 < c' ∨ d' < ql) ↔ (q2 < c' ∨ d' < ql) := by omega
    have h2 : (ql ≤ c' ∧ d' ≤ q1) ↔ (ql ≤ c' ∧ d' ≤ q2) := by omega
    simp only [h1, h2]
    split_ifs
    · rfl
    · rfl
    · rw [ihsl c' m' hsl q1 q2 (by omega) (by omega), ihsr (m' + 1) d' hsr q1 q2 hq1 hq2]

lemma rangeNodes_length_le_of_prefix {α : Type*} :
    ∀ (T : SegTree α) (a b qr : ℕ), T.IsIntervalTree a b →
      (T.rangeNodes a qr).length ≤ T.depth + 1 := by
  intro T
  induction T with
  | leaf idx v =>
    intro a b qr _; simp only [rangeNodes, depth]; split_ifs <;> simp
  | node a' b' v l r ihl ihr =>
    intro a b qr hit
    obtain ⟨ha, hb, hlt, mid, hmid1, hmid2, hl, hr⟩ := hit
    subst ha; subst hb
    simp only [rangeNodes, depth]
    split_ifs with h1 h2
    · simp
    · simp
    · rw [List.length_append]
      by_cases hqm : qr ≤ mid
      · have hremp : r.rangeNodes a' qr = [] := by
          cases r with
          | leaf idx' _ =>
            obtain ⟨h1', _⟩ := hr; simp only [rangeNodes]; split_ifs <;> [omega; rfl]
          | node x y _ _ _ =>
            obtain ⟨h1', _⟩ := hr; simp only [rangeNodes]
            simp only [show qr < x ∨ y < a' from Or.inl (by omega), ↓reduceIte]
        rw [hremp, List.length_nil, add_zero]
        exact (ihl a' mid qr hl).trans (by omega)
      · have hlfull : l.rangeNodes a' qr = [l] := by
          cases l with
          | leaf idx' _ =>
            obtain ⟨h1', h2'⟩ := hl; simp only [rangeNodes]; split_ifs <;> [rfl; omega]
          | node x y _ _ _ =>
            obtain ⟨h1', h2', _⟩ := hl; simp only [rangeNodes]
            have hnot : ¬ (qr < x ∨ y < a') := by omega
            have hcov : a' ≤ x ∧ y ≤ qr := by omega
            simp [hnot, hcov]
        rw [hlfull, rangeNodes_eq_of_le_left qr r (mid + 1) b' hr a' (mid + 1) (by omega) le_rfl,
          List.length_singleton]
        have := ihr (mid + 1) b' qr hr; omega

lemma rangeNodes_length_le_of_suffix {α : Type*} :
    ∀ (T : SegTree α) (a b ql : ℕ), T.IsIntervalTree a b →
      (T.rangeNodes ql b).length ≤ T.depth + 1 := by
  intro T
  induction T with
  | leaf idx v =>
    intro a b ql _; simp only [rangeNodes, depth]; split_ifs <;> simp
  | node a' b' v l r ihl ihr =>
    intro a b ql hit
    obtain ⟨ha, hb, hlt, mid, hmid1, hmid2, hl, hr⟩ := hit
    subst ha; subst hb
    simp only [rangeNodes, depth]
    split_ifs with h1 h2
    · simp
    · simp
    · rw [List.length_append]
      by_cases hqm : mid < ql
      · have hlemp : l.rangeNodes ql b' = [] := by
          cases l with
          | leaf idx' _ =>
            obtain ⟨_, h2'⟩ := hl; simp only [rangeNodes]; split_ifs <;> [omega; rfl]
          | node x y _ _ _ =>
            obtain ⟨_, h2', _⟩ := hl; simp only [rangeNodes]
            simp only [show b' < x ∨ y < ql from Or.inr (by omega), ↓reduceIte]
        rw [hlemp, List.length_nil, zero_add]
        exact (ihr (mid + 1) b' ql hr).trans (by omega)
      · have hrfull : r.rangeNodes ql b' = [r] := by
          cases r with
          | leaf idx' _ =>
            obtain ⟨h1', h2'⟩ := hr; simp only [rangeNodes]; split_ifs <;> [rfl; omega]
          | node x y _ _ _ =>
            obtain ⟨h1', h2', _⟩ := hr; simp only [rangeNodes]
            have hnot : ¬ (b' < x ∨ y < ql) := by omega
            have hcov : ql ≤ x ∧ y ≤ b' := by omega
            simp [hnot, hcov]
        rw [hrfull, rangeNodes_eq_of_ge_right ql l a' mid hl b' mid (by omega) le_rfl,
          List.length_singleton]
        have := ihl a' mid ql hl; omega

/-- Any query interval `[ql, qr]` decomposes into at most `2 * (T.depth + 1)` canonical nodes. -/
lemma rangeNodes_length_le {α : Type*} :
    ∀ (T : SegTree α) (a b ql qr : ℕ), T.IsIntervalTree a b →
      (T.rangeNodes ql qr).length ≤ 2 * (T.depth + 1) := by
  intro T
  induction T with
  | leaf idx v =>
    intro a b ql qr _; simp only [rangeNodes, depth]; split_ifs <;> simp
  | node a' b' v l r ihl ihr =>
    intro a b ql qr hit
    obtain ⟨ha, hb, hlt, mid, hmid1, hmid2, hl, hr⟩ := hit
    subst ha; subst hb
    simp only [rangeNodes, depth]
    split_ifs with h1 h2
    · simp
    · simp; omega
    · rw [List.length_append]
      by_cases hleft : qr ≤ mid
      · have hremp : r.rangeNodes ql qr = [] := by
          cases r with
          | leaf idx' _ =>
            obtain ⟨h1', _⟩ := hr; simp only [rangeNodes]; split_ifs <;> [omega; rfl]
          | node x y _ _ _ =>
            obtain ⟨h1', _⟩ := hr; simp only [rangeNodes]
            simp only [show qr < x ∨ y < ql from Or.inl (by omega), ↓reduceIte]
        rw [hremp, List.length_nil, add_zero]
        have := ihl a' mid ql qr hl; omega
      · by_cases hright : mid < ql
        · have hlemp : l.rangeNodes ql qr = [] := by
            cases l with
            | leaf idx' _ =>
              obtain ⟨_, h2'⟩ := hl; simp only [rangeNodes]; split_ifs <;> [omega; rfl]
            | node x y _ _ _ =>
              obtain ⟨_, h2', _⟩ := hl; simp only [rangeNodes]
              simp only [show qr < x ∨ y < ql from Or.inr (by omega), ↓reduceIte]
          rw [hlemp, List.length_nil, zero_add]
          have := ihr (mid + 1) b' ql qr hr; omega
        · rw [rangeNodes_eq_of_ge_right ql l a' mid hl qr mid (by omega) le_rfl,
              rangeNodes_eq_of_le_left qr r (mid + 1) b' hr ql (mid + 1) (by omega) le_rfl]
          have hL := rangeNodes_length_le_of_suffix l a' mid ql hl
          have hR := rangeNodes_length_le_of_prefix r (mid + 1) b' qr hr
          omega

/-- Exact coverage and node-invariant preservation for `rangeNodes`. -/
lemma rangeNodes_spec {α : Type*} (P : ℕ → ℕ → α → Prop) :
    ∀ (T : SegTree α) (a b ql qr : ℕ), T.IsIntervalTree a b → T.ForallNodes P →
      (∀ i : ℕ, (a ≤ i ∧ i ≤ b ∧ ql ≤ i ∧ i ≤ qr) ↔
        ∃ S ∈ T.rangeNodes ql qr, S.lo ≤ i ∧ i ≤ S.hi) ∧
      (∀ S ∈ T.rangeNodes ql qr,
        S.IsIntervalTree S.lo S.hi ∧ P S.lo S.hi S.val ∧ ql ≤ S.lo ∧ S.hi ≤ qr) := by
  intro T
  induction T with
  | leaf idx v =>
    intro a b ql qr hit hfn
    obtain ⟨ha, hb⟩ := hit; subst ha; subst hb
    simp only [rangeNodes]
    split_ifs with h
    · constructor
      · intro i; simp [SegTree.lo, SegTree.hi]; omega
      · intro S hS; simp only [List.mem_singleton] at hS; subst hS
        exact ⟨⟨rfl, rfl⟩, hfn, h.1, h.2⟩
    · constructor
      · intro i; simp; omega
      · intro S hS; simp at hS
  | node a' b' v l r ihl ihr =>
    intro a b ql qr hit hfn
    obtain ⟨ha, hb, hlt, mid, hmid1, hmid2, hl, hr⟩ := hit
    subst ha; subst hb
    obtain ⟨hPv, hfnL, hfnR⟩ := hfn
    simp only [rangeNodes]
    split_ifs with h1 h2
    · constructor
      · intro i; simp; omega
      · intro S hS; simp at hS
    · constructor
      · intro i; simp [SegTree.lo, SegTree.hi]; omega
      · intro S hS; simp only [List.mem_singleton] at hS; subst hS
        exact ⟨⟨rfl, rfl, hlt, mid, hmid1, hmid2, hl, hr⟩, hPv, h2.1, h2.2⟩
    · have hL := ihl a' mid ql qr hl hfnL
      have hR := ihr (mid + 1) b' ql qr hr hfnR
      constructor
      · intro i
        simp only [List.mem_append]
        constructor
        · intro hi'
          by_cases him : i ≤ mid
          · obtain ⟨S, hSL, hSi⟩ := (hL.1 i).mp ⟨hi'.1, him, hi'.2.2.1, hi'.2.2.2⟩
            exact ⟨S, Or.inl hSL, hSi⟩
          · obtain ⟨S, hSR, hSi⟩ := (hR.1 i).mp ⟨by omega, hi'.2.1, hi'.2.2.1, hi'.2.2.2⟩
            exact ⟨S, Or.inr hSR, hSi⟩
        · rintro ⟨S, hSL | hSR, hSi⟩
          · have := (hL.1 i).mpr ⟨S, hSL, hSi⟩; omega
          · have := (hR.1 i).mpr ⟨S, hSR, hSi⟩; omega
      · intro S hS
        rcases List.mem_append.mp hS with hSL | hSR
        · exact hL.2 S hSL
        · exact hR.2 S hSR

/-- Low-crossing pruning traversal returning `(canonicalHitNodes, visitedNodes, totalCost)`. -/
def pruneQuery {α : Type*} (allIn allOut : α → Bool) (nodeCost : α → ℕ) :
    SegTree α → List (SegTree α) × ℕ × ℕ
  | .leaf idx v =>
      let c := nodeCost v
      if allIn v then ([.leaf idx v], 1, c)
      else ([], 1, c)
  | .node lo hi v l r =>
      let c := nodeCost v
      if allIn v then ([.node lo hi v l r], 1, c)
      else if allOut v then ([], 1, c)
      else
        let (hL, vL, cL) := l.pruneQuery allIn allOut nodeCost
        let (hR, vR, cR) := r.pruneQuery allIn allOut nodeCost
        (hL ++ hR, 1 + vL + vR, c + cL + cR)

/-- Number of adjacent predicate transitions inside `[lo, hi - 1]`. -/
@[expose] def transCount (P : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter fun i ↦ P i ≠ P (i + 1)).card

/-- Explicit cardinality characterization of `transCount`. -/
theorem transCount_eq (P : ℕ → Bool) (lo hi : ℕ) :
    transCount P lo hi = ((Finset.Ico lo hi).filter fun i ↦ P i ≠ P (i + 1)).card := rfl

lemma exists_transition_of_mixed (P : ℕ → Bool) {lo hi : ℕ}
    (i j : ℕ) (hi1 : lo ≤ i) (hi2 : i ≤ hi) (hj1 : lo ≤ j) (hj2 : j ≤ hi)
    (hne : P i ≠ P j) : 1 ≤ transCount P lo hi := by
  have haux : ∀ (d a b : ℕ), b - a = d → lo ≤ a → b ≤ hi → a ≤ b → P a ≠ P b →
      ∃ t, lo ≤ t ∧ t < hi ∧ P t ≠ P (t + 1) := by
    intro d
    induction d with
    | zero =>
      intro a b hd _ _ hab hne'
      have : a = b := by omega
      exact absurd (this ▸ rfl) hne'
    | succ d ih =>
      intro a b hd ha hb hab hne'
      by_cases hstep : P a ≠ P (a + 1)
      · exact ⟨a, ha, by omega, hstep⟩
      · push Not at hstep
        exact ih (a + 1) b (by omega) (by omega) hb (by omega) (hstep ▸ hne')
  have hex : ∃ t, lo ≤ t ∧ t < hi ∧ P t ≠ P (t + 1) := by
    rcases le_total i j with hij | hji
    · exact haux (j - i) i j rfl hi1 hj2 hij hne
    · exact haux (i - j) j i rfl hj1 hi2 hji hne.symm
  obtain ⟨t, ht1, ht2, htne⟩ := hex
  exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, ht2⟩, htne⟩⟩

lemma transCount_split_le (P : ℕ → Bool) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid < hi) :
    transCount P lo mid + transCount P (mid + 1) hi ≤ transCount P lo hi := by
  dsimp only [transCount]
  have hdisj : Disjoint ((Finset.Ico lo mid).filter fun i ↦ P i ≠ P (i + 1))
      ((Finset.Ico (mid + 1) hi).filter fun i ↦ P i ≠ P (i + 1)) :=
    Finset.disjoint_left.mpr fun i ha hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card fun i hi' ↦ ?_
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hi' ⊢
  rcases hi' with ⟨⟨_, _⟩, hne⟩ | ⟨⟨_, _⟩, hne⟩ <;> exact ⟨⟨by omega, by omega⟩, hne⟩

/-- Exact correctness, invariant preservation, and visited-node/cost bounds for `pruneQuery`. -/
lemma pruneQuery_spec {α : Type*} (allIn allOut : α → Bool) (nodeCost : α → ℕ)
    (P : ℕ → Bool) (Inv : ℕ → ℕ → α → Prop) (C : ℕ) :
    ∀ (T : SegTree α) (a b : ℕ), T.IsIntervalTree a b →
      T.ForallNodes (fun lo' hi' v ↦
        Inv lo' hi' v ∧
        (allIn v = true ↔ ∀ i, lo' ≤ i → i ≤ hi' → P i = true) ∧
        (allOut v = true ↔ ∀ i, lo' ≤ i → i ≤ hi' → P i = false) ∧
        nodeCost v ≤ C) →
      let res := T.pruneQuery allIn allOut nodeCost
      (∀ i, (a ≤ i ∧ i ≤ b ∧ P i = true) ↔ ∃ S ∈ res.1, S.lo ≤ i ∧ i ≤ S.hi) ∧
      (∀ S ∈ res.1,
        S.IsIntervalTree S.lo S.hi ∧ Inv S.lo S.hi S.val ∧
        ∀ i, S.lo ≤ i → i ≤ S.hi → P i = true) ∧
      res.1.length ≤ res.2.1 ∧
      res.2.1 ≤ 1 + 2 * (T.depth + 1) * transCount P a b ∧
      res.2.2 ≤ C * res.2.1 := by
  intro T
  induction T with
  | leaf idx v =>
    intro a b hit hfn
    obtain ⟨ha, hb⟩ := hit; subst ha; subst hb
    obtain ⟨hInv, hIn, _, hCost⟩ := hfn
    simp only [pruneQuery, depth]
    split_ifs with hin
    · dsimp only
      refine ⟨fun i ↦ ?_, fun S hS ↦ ?_, by simp, by omega, by simpa using hCost⟩
      · simp only [List.mem_singleton, exists_eq_left, SegTree.lo, SegTree.hi]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hIn.mp hin i h1 h2⟩
      · simp only [List.mem_singleton] at hS; subst hS
        exact ⟨⟨rfl, rfl⟩, hInv, hIn.mp hin⟩
    · dsimp only
      refine ⟨fun i ↦ ?_, fun S hS ↦ by simp at hS, by simp, by omega, by simpa using hCost⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      rintro ⟨h1, h2, hPi⟩
      exact hin (hIn.mpr fun j hj1 hj2 ↦ by
        have hji : j = i := by omega
        exact hji ▸ hPi)
  | node a' b' v l r ihl ihr =>
    intro a b hit hfn
    obtain ⟨ha, hb, hlt, mid, hmid1, hmid2, hl, hr⟩ := hit
    subst ha; subst hb
    obtain ⟨⟨hInv, hIn, hOut, hCost⟩, hfnL, hfnR⟩ := hfn
    simp only [pruneQuery, depth]
    split_ifs with hin hout
    · dsimp only
      refine ⟨fun i ↦ ?_, fun S hS ↦ ?_, by simp, by omega, by simpa using hCost⟩
      · simp only [List.mem_singleton, exists_eq_left, SegTree.lo, SegTree.hi]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hIn.mp hin i h1 h2⟩
      · simp only [List.mem_singleton] at hS; subst hS
        exact ⟨⟨rfl, rfl, hlt, mid, hmid1, hmid2, hl, hr⟩, hInv, hIn.mp hin⟩
    · dsimp only
      refine ⟨fun i ↦ ?_, fun S hS ↦ by simp at hS, by simp, by omega, by simpa using hCost⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      rintro ⟨h1, h2, hPi⟩
      have hfalse := hOut.mp hout i h1 h2; simp [hPi] at hfalse
    · have hex_f : ∃ i, a' ≤ i ∧ i ≤ b' ∧ P i = false := by
        by_contra hall; push Not at hall
        exact hin (hIn.mpr fun i h1 h2 ↦ by
          cases hp : P i
          · exact absurd hp (hall i h1 h2)
          · rfl)
      have hex_t : ∃ j, a' ≤ j ∧ j ≤ b' ∧ P j = true := by
        by_contra hall; push Not at hall
        exact hout (hOut.mpr fun j h1 h2 ↦ by
          cases hp : P j
          · rfl
          · exact absurd hp (hall j h1 h2))
      obtain ⟨i, hi1, hi2, hif⟩ := hex_f
      obtain ⟨j, hj1, hj2, hjt⟩ := hex_t
      have htr_pos : 1 ≤ transCount P a' b' :=
        exists_transition_of_mixed P i j hi1 hi2 hj1 hj2 (by simp [hif, hjt])
      have htr_split := transCount_split_le P hmid1 hmid2
      have hL := ihl a' mid hl hfnL
      have hR := ihr (mid + 1) b' hr hfnR
      rcases hl_eq : l.pruneQuery allIn allOut nodeCost with ⟨hL1, vL, cL⟩
      rcases hr_eq : r.pruneQuery allIn allOut nodeCost with ⟨hR1, vR, cR⟩
      simp only [hl_eq, hr_eq] at hL hR ⊢
      refine ⟨fun x ↦ ?_, fun S hS ↦ ?_, by rw [List.length_append]; omega, ?_, ?_⟩
      · simp only [List.mem_append]
        constructor
        · rintro ⟨hx1, hx2, hPx⟩
          by_cases hxm : x ≤ mid
          · obtain ⟨S, hSL, hSx⟩ := (hL.1 x).mp ⟨hx1, hxm, hPx⟩
            exact ⟨S, Or.inl hSL, hSx⟩
          · obtain ⟨S, hSR, hSx⟩ := (hR.1 x).mp ⟨by omega, hx2, hPx⟩
            exact ⟨S, Or.inr hSR, hSx⟩
        · rintro ⟨S, hSL | hSR, hSx⟩
          · have hx := (hL.1 x).mpr ⟨S, hSL, hSx⟩; exact ⟨hx.1, by omega, hx.2.2⟩
          · have hx := (hR.1 x).mpr ⟨S, hSR, hSx⟩; exact ⟨by omega, hx.2.1, hx.2.2⟩
      · rcases List.mem_append.mp hS with hSL | hSR
        · exact hL.2.1 S hSL
        · exact hR.2.1 S hSR
      · set d := max l.depth r.depth
        have hmL : 2 * (l.depth + 1) * transCount P a' mid ≤
            2 * (d + 1) * transCount P a' mid :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (le_max_left _ _) 1))
        have hmR : 2 * (r.depth + 1) * transCount P (mid + 1) b' ≤
            2 * (d + 1) * transCount P (mid + 1) b' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (le_max_right _ _) 1))
        have hsum_tr : 2 * (d + 1) * transCount P a' mid +
            2 * (d + 1) * transCount P (mid + 1) b' ≤
            2 * (d + 1) * transCount P a' b' := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ htr_split
        have hfinal : 2 + 2 * (d + 1) * transCount P a' b' ≤
            2 * (d + 1 + 1) * transCount P a' b' := by
          have : 2 * (d + 1 + 1) * transCount P a' b' =
              2 * (d + 1) * transCount P a' b' + 2 * transCount P a' b' := by ring
          omega
        omega
      · have hmul : C * (1 + vL + vR) = C + C * vL + C * vR := by ring
        omega

/-- Output-sensitive reporting traversal for a 2-boundary predicate (e.g. open/closed annulus):
returns `(indices, visitedNodes, totalCost)`. -/
def reportQuery {α : Type*} (allIn allOut : α → Bool) (nodeCost : α → ℕ) :
    SegTree α → List ℕ × ℕ × ℕ
  | .leaf idx v =>
      let c := nodeCost v
      if allIn v then ([idx], 1, c + 1)
      else ([], 1, c)
  | .node lo hi v l r =>
      let c := nodeCost v
      if allIn v then (List.range' lo (hi - lo + 1), 1, c + (hi - lo + 1))
      else if allOut v then ([], 1, c)
      else
        let (pL, vL, cL) := l.reportQuery allIn allOut nodeCost
        let (pR, vR, cR) := r.reportQuery allIn allOut nodeCost
        (pL ++ pR, 1 + vL + vR, c + cL + cR)

/-- Exact correctness, duplicate-freedom, and output-sensitive cost bound for `reportQuery`.
Note `allOut` only needs one-way soundness (`allOut v = true → ∀ i, Q i = false`), matching
annulus range pruning where a mixed outer/inner node recurses safely when crossed by a boundary. -/
lemma reportQuery_spec {α : Type*} (allIn allOut : α → Bool) (nodeCost : α → ℕ)
    (Q P₁ P₂ : ℕ → Bool) (C : ℕ) :
    ∀ (T : SegTree α) (a b : ℕ), T.IsIntervalTree a b →
      T.ForallNodes (fun lo' hi' v ↦
        (allIn v = true ↔ ∀ i, lo' ≤ i → i ≤ hi' → Q i = true) ∧
        (allOut v = true → ∀ i, lo' ≤ i → i ≤ hi' → Q i = false) ∧
        (allIn v = false → allOut v = false → 1 ≤ transCount P₁ lo' hi' + transCount P₂ lo' hi') ∧
        nodeCost v ≤ C) →
      let res := T.reportQuery allIn allOut nodeCost
      (∀ i, i ∈ res.1 ↔ a ≤ i ∧ i ≤ b ∧ Q i = true) ∧
      res.1.Nodup ∧
      res.2.1 ≤ 1 + 2 * (T.depth + 1) * (transCount P₁ a b + transCount P₂ a b) ∧
      res.2.2 ≤ C * res.2.1 + res.1.length := by
  intro T
  induction T with
  | leaf idx v =>
    intro a b hit hfn
    obtain ⟨ha, hb⟩ := hit; subst ha; subst hb
    obtain ⟨hIn, _, _, hCost⟩ := hfn
    simp only [reportQuery, depth]
    split_ifs with hin
    · dsimp only
      refine ⟨fun i ↦ ?_, List.nodup_singleton b, by omega, by simpa using hCost⟩
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨le_rfl, le_rfl, hIn.mp hin i le_rfl le_rfl⟩
      · rintro ⟨h1, h2, _⟩; omega
    · dsimp only
      refine ⟨fun i ↦ ?_, List.nodup_nil, by omega, by simpa using hCost⟩
      simp only [List.not_mem_nil, false_iff]; rintro ⟨h1, h2, hQi⟩
      exact hin (hIn.mpr fun j hj1 hj2 ↦ by
        have hji : j = i := by omega
        exact hji ▸ hQi)
  | node a' b' v l r ihl ihr =>
    intro a b hit hfn
    obtain ⟨ha, hb, hlt, mid, hmid1, hmid2, hl, hr⟩ := hit
    subst ha; subst hb
    obtain ⟨⟨hIn, hOut, hMix, hCost⟩, hfnL, hfnR⟩ := hfn
    simp only [reportQuery, depth]
    split_ifs with hin hout
    · dsimp only
      refine ⟨fun i ↦ ?_, List.nodup_range', by omega, ?_⟩
      · simp only [List.mem_range']
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by omega, hIn.mp hin _ (by omega) (by omega)⟩
        · rintro ⟨h1, h2, _⟩; exact ⟨i - a', by omega, by omega⟩
      · simp only [List.length_range', mul_one]; omega
    · dsimp only
      refine ⟨fun i ↦ ?_, List.nodup_nil, by omega, by simpa using hCost⟩
      simp only [List.not_mem_nil, false_iff]; rintro ⟨h1, h2, hQi⟩
      have hf := hOut hout i h1 h2; simp [hQi] at hf
    · have htr_pos : 1 ≤ transCount P₁ a' b' + transCount P₂ a' b' :=
        hMix (Bool.eq_false_iff.mpr hin) (Bool.eq_false_iff.mpr hout)
      have htr1 := transCount_split_le P₁ hmid1 hmid2
      have htr2 := transCount_split_le P₂ hmid1 hmid2
      have hL := ihl a' mid hl hfnL
      have hR := ihr (mid + 1) b' hr hfnR
      rcases hl_eq : l.reportQuery allIn allOut nodeCost with ⟨pL, vL, cL⟩
      rcases hr_eq : r.reportQuery allIn allOut nodeCost with ⟨pR, vR, cR⟩
      simp only [hl_eq, hr_eq] at hL hR ⊢
      refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_append, hL.1, hR.1]
        constructor
        · rintro (⟨h1, h2, hQ⟩ | ⟨h1, h2, hQ⟩) <;> exact ⟨by omega, by omega, hQ⟩
        · rintro ⟨h1, h2, hQ⟩
          by_cases him : i ≤ mid
          · exact Or.inl ⟨h1, him, hQ⟩
          · exact Or.inr ⟨by omega, h2, hQ⟩
      · rw [List.nodup_append]
        refine ⟨hL.2.1, hR.2.1, fun i hiL j hjR heq ↦ ?_⟩
        subst heq
        have h1 := (hL.1 i).mp hiL; have h2 := (hR.1 i).mp hjR; omega
      · set d := max l.depth r.depth
        set K := transCount P₁ a' b' + transCount P₂ a' b'
        set KL := transCount P₁ a' mid + transCount P₂ a' mid
        set KR := transCount P₁ (mid + 1) b' + transCount P₂ (mid + 1) b'
        have hKL_KR : KL + KR ≤ K := by dsimp only [K, KL, KR]; omega
        have hmL : 2 * (l.depth + 1) * KL ≤ 2 * (d + 1) * KL :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (le_max_left _ _) 1))
        have hmR : 2 * (r.depth + 1) * KR ≤ 2 * (d + 1) * KR :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (le_max_right _ _) 1))
        have hsum_tr : 2 * (d + 1) * KL + 2 * (d + 1) * KR ≤ 2 * (d + 1) * K := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hKL_KR
        have hfinal : 2 + 2 * (d + 1) * K ≤ 2 * (d + 1 + 1) * K := by
          have : 2 * (d + 1 + 1) * K = 2 * (d + 1) * K + 2 * K := by ring
          omega
        omega
      · rw [List.length_append]
        have hmul : C * (1 + vL + vR) = C + C * vL + C * vR := by ring
        omega

/-- A nonempty list of `SegTree` subtrees contiguously partitioning `[ql, qr]` left-to-right. -/
@[expose] def Contiguous {α : Type*} : ℕ → ℕ → List (SegTree α) → Prop
  | _, _, [] => False
  | ql, qr, [S] => S.lo = ql ∧ S.hi = qr ∧ S.lo ≤ S.hi ∧ S.IsIntervalTree S.lo S.hi
  | ql, qr, S :: T :: rest =>
      S.lo = ql ∧ S.lo ≤ S.hi ∧ S.IsIntervalTree S.lo S.hi ∧
      Contiguous (S.hi + 1) qr (T :: rest)

lemma contiguous_le {α : Type*} :
    ∀ {L : List (SegTree α)} {ql qr : ℕ}, Contiguous ql qr L → ql ≤ qr
  | [], _, _, h => False.elim h
  | [_], _, _, ⟨h1, h2, h3, _⟩ => by omega
  | _ :: T :: rest, _, _, ⟨h1, h2, _, hrest⟩ => by
      have := contiguous_le hrest; omega

lemma contiguous_append {α : Type*} :
    ∀ {L₁ L₂ : List (SegTree α)} {ql m qr : ℕ},
      Contiguous ql m L₁ → Contiguous (m + 1) qr L₂ → Contiguous ql qr (L₁ ++ L₂)
  | [], _, _, _, _, h1, _ => False.elim h1
  | [S], L₂, ql, m, qr, h1, h2 => by
      cases L₂ with
      | nil => exact False.elim h2
      | cons T rest =>
        obtain ⟨hlo, hhi, hle, hit⟩ := h1
        exact ⟨hlo, hle, hit, hhi ▸ h2⟩
  | S :: T :: rest, L₂, ql, m, qr, h1, h2 => by
      obtain ⟨hlo, hle, hit, hrest⟩ := h1
      exact ⟨hlo, hle, hit, contiguous_append hrest h2⟩

/-- `T.rangeNodes ql qr` is a contiguous left-to-right partition of `[ql, qr]`. -/
lemma rangeNodes_contiguous {α : Type*} :
    ∀ (T : SegTree α) (a b ql qr : ℕ),
      T.IsIntervalTree a b → a ≤ ql → ql ≤ qr → qr ≤ b →
      Contiguous ql qr (T.rangeNodes ql qr) := by
  intro T
  induction T with
  | leaf idx v =>
    intro a b ql qr hit h1 h2 h3
    obtain ⟨ha, hb⟩ := hit; subst ha; subst hb
    have hql : ql = b := by omega
    have hqr : qr = b := by omega
    subst hql; subst hqr
    simp [rangeNodes, Contiguous, SegTree.lo, SegTree.hi, IsIntervalTree]
  | node a' b' v l r ihl ihr =>
    intro a b ql qr hit h1 h2 h3
    obtain ⟨ha, hb, hlt, mid, hmid1, hmid2, hl, hr⟩ := hit
    subst ha; subst hb
    simp only [rangeNodes]
    have hnot1 : ¬ (qr < a' ∨ b' < ql) := by omega
    simp only [hnot1, ↓reduceIte]
    split_ifs with hcov
    · have hql : ql = a' := by omega
      have hqr : qr = b' := by omega
      subst hql; subst hqr
      exact ⟨rfl, rfl, by simp only [SegTree.lo, SegTree.hi]; omega,
        ⟨rfl, rfl, hlt, mid, hmid1, hmid2, hl, hr⟩⟩
    · by_cases hleft : qr ≤ mid
      · have hremp : r.rangeNodes ql qr = [] := by
          cases r with
          | leaf idx' _ =>
            obtain ⟨h1', _⟩ := hr; simp only [rangeNodes]; split_ifs <;> [omega; rfl]
          | node x y _ _ _ =>
            obtain ⟨h1', _⟩ := hr; simp only [rangeNodes]
            simp only [show qr < x ∨ y < ql from Or.inl (by omega), ↓reduceIte]
        rw [hremp, List.append_nil]
        exact ihl a' mid ql qr hl h1 h2 hleft
      · by_cases hright : mid < ql
        · have hlemp : l.rangeNodes ql qr = [] := by
            cases l with
            | leaf idx' _ =>
              obtain ⟨_, h2'⟩ := hl; simp only [rangeNodes]; split_ifs <;> [omega; rfl]
            | node x y _ _ _ =>
              obtain ⟨_, h2', _⟩ := hl; simp only [rangeNodes]
              simp only [show qr < x ∨ y < ql from Or.inr (by omega), ↓reduceIte]
          rw [hlemp, List.nil_append]
          exact ihr (mid + 1) b' ql qr hr (by omega) h2 h3
        · rw [rangeNodes_eq_of_ge_right ql l a' mid hl qr mid (by omega) le_rfl,
              rangeNodes_eq_of_le_left qr r (mid + 1) b' hr ql (mid + 1) (by omega) le_rfl]
          exact contiguous_append (ihl a' mid ql mid hl h1 (by omega) le_rfl)
            (ihr (mid + 1) b' (mid + 1) qr hr le_rfl (by omega) h3)

/-- Every canonical subtree returned by `rangeNodes` inherits `ForallNodes P` and
depth `≤ T.depth`. -/
lemma rangeNodes_forall_sub {α : Type*} (P : ℕ → ℕ → α → Prop) :
    ∀ (T : SegTree α) (ql qr : ℕ), T.ForallNodes P →
      ∀ S ∈ T.rangeNodes ql qr, S.ForallNodes P ∧ S.depth ≤ T.depth := by
  intro T
  induction T with
  | leaf idx v =>
    intro ql qr hfn S hS
    simp only [rangeNodes] at hS
    split_ifs at hS with h
    · simp only [List.mem_singleton] at hS; subst hS; exact ⟨hfn, le_rfl⟩
    · simp at hS
  | node a b v l r ihl ihr =>
    intro ql qr hfn S hS
    simp only [rangeNodes] at hS
    split_ifs at hS with h1 h2
    · simp at hS
    · simp only [List.mem_singleton] at hS; subst hS; exact ⟨hfn, le_rfl⟩
    · rcases List.mem_append.mp hS with hL | hR
      · obtain ⟨hf, hd⟩ := ihl ql qr hfn.2.1 S hL
        exact ⟨hf, hd.trans (by simp only [depth]; omega)⟩
      · obtain ⟨hf, hd⟩ := ihr ql qr hfn.2.2 S hR
        exact ⟨hf, hd.trans (by simp only [depth]; omega)⟩

end SegTree

end Papers.arxiv_2404_04065
