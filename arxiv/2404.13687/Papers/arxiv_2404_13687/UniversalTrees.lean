module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hausmann, "Faster Game Solving by
   Fixpoint Acceleration", arXiv:2404.13687, https://arxiv.org/abs/2404.13687, DOI:
   https://doi.org/10.4204/EPTCS.435.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2404_13687.Fixpoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Ring

/-!
# Universal Trees and Oracle-Query Nested Fixpoint Evaluation

This module formalizes ordered trees, the Jurdziński–Lazić `(n, h)`-universal tree `T(n, h)`,
its combinatorial leaf-count bound and ordinal-signature universality theorem, and a genuine
black-box oracle computation model (`OracleComp`) implementing the universal-tree nested fixpoint
solver underlying Lemma `lem:pgtrick` (`main.tex:686-712`) of Daniel Hausmann,
*Faster Game Solving by Fixpoint Acceleration* (`arXiv:2404.13687`).

## Main definitions

* `Papers.arxiv_2404_13687.OrderedTree`, `Papers.arxiv_2404_13687.universalTree`:
  finite ordered trees of uniform height `h` and the Jurdziński–Lazić `(n, h)`-universal tree.
* `Papers.arxiv_2404_13687.OracleComp`: genuine black-box oracle computation tree with exact
  evaluation (`OracleComp.run`) and query counter (`OracleComp.queries`).
* `Papers.arxiv_2404_13687.solveNestedFixpointWithTree`: active-leaf progress-measure lifting
  algorithm evaluating any `2h`-nested fixpoint via black-box oracle queries to the step operator.

## Main results

* `Papers.arxiv_2404_13687.numLeaves_universalTree_le`:
  `|L(T(n, h))| ≤ 2 ^ Nat.log 2 n * Nat.choose (Nat.log 2 n + h) h` for `n ≥ 1`.
* `Papers.arxiv_2404_13687.exists_universalTree_embedding`: every set of at most `n` ordinal
  `h`-tuples embeds order-preservingly into the leaves of `T(n, h)`.
* `Papers.arxiv_2404_13687.run_solveNestedFixpointWithTree_universalTree`:
  `solveNestedFixpointWithTree (universalTree (Fintype.card U) h)` computes `evalFixpoint f`
  exactly for every monotone `f : (Fin (2 * h) → Set U) →o Set U`.
* `Papers.arxiv_2404_13687.queries_solveNestedFixpointWithTree_le`: exact upper bound
  `m² · |L(T)| + m` on the number of oracle queries issued.
-/

public section

namespace Papers.arxiv_2404_13687

universe u

/-! ### Ordered Trees and the Jurdziński–Lazić Universal Tree -/

/-- Leaf marker for height-`0` ordered trees. -/
inductive TreeLeaf : Type
  /-- The unique leaf of height `0`. -/
  | mk : TreeLeaf

/-- A finite ordered tree of uniform height `h`: height `0` is a single leaf (`TreeLeaf`),
and height `h + 1` is an ordered list of height-`h` subtrees. -/
@[expose] def OrderedTree : ℕ → Type
  | 0 => TreeLeaf
  | h + 1 => List (OrderedTree h)

namespace OrderedTree

/-- Single leaf of height `0`. -/
def leaf : OrderedTree 0 := TreeLeaf.mk

/-- Internal node of height `h + 1` with an ordered list of children of height `h`. -/
def node {h : ℕ} (cs : List (OrderedTree h)) : OrderedTree (h + 1) := cs

/-- Children list of an ordered tree of height `h + 1`. -/
def childrenOf {h : ℕ} (T : OrderedTree (h + 1)) : List (OrderedTree h) := T

/-- Number of leaves in an ordered tree. -/
def numLeaves : {h : ℕ} → OrderedTree h → ℕ
  | 0, _ => 1
  | h + 1, cs => (cs.map (numLeaves (h := h))).sum

@[simp]
theorem numLeaves_leaf : numLeaves OrderedTree.leaf = 1 := by rfl

@[simp]
theorem numLeaves_node {h : ℕ} (cs : List (OrderedTree h)) :
    numLeaves (OrderedTree.node cs) = (cs.map numLeaves).sum := by rfl

/-- Ordered list of leaf paths `Fin h → ℕ`, where coordinate `Fin.last` is the root child index
and coordinate `0` is the deepest branching index. -/
def leaves : {h : ℕ} → OrderedTree h → List (Fin h → ℕ)
  | 0, _ => [Fin.elim0]
  | h + 1, cs =>
    cs.zipIdx.flatMap fun p ↦
      (leaves (h := h) p.1).map (fun path ↦ Fin.snoc (α := fun _ ↦ ℕ) path p.2)

@[simp]
theorem leaves_leaf : leaves OrderedTree.leaf = [Fin.elim0] := by rfl

theorem length_leaves : {h : ℕ} → (T : OrderedTree h) → (leaves T).length = numLeaves T
  | 0, _ => rfl
  | h + 1, cs => by
    change (cs.zipIdx.flatMap fun p ↦
      (leaves p.1).map (fun path ↦ Fin.snoc (α := fun _ ↦ ℕ) path p.2)).length =
      (cs.map numLeaves).sum
    rw [List.length_flatMap]
    have haux : ∀ (l : List (OrderedTree h)) (k : ℕ),
        ((l.zipIdx k).map fun p ↦
          ((leaves p.1).map (fun path ↦ Fin.snoc (α := fun _ ↦ ℕ) path p.2)).length).sum =
          (l.map numLeaves).sum := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c rest ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_map,
          length_leaves c]
        congr 1
        simpa only [List.length_map] using ih (k + 1)
    exact haux cs 0

end OrderedTree

/-- Strict reverse-lexicographic comparison on coordinates `≥ r` of `ℕ`-tuples
(higher coordinate more significant). -/
def NatTruncLexLt {h : ℕ} (r : Fin h) (a b : Fin h → ℕ) : Prop :=
  ∃ s : Fin h, r ≤ s ∧ a s < b s ∧ ∀ t : Fin h, s < t → a t = b t

/-- Weak reverse-lexicographic comparison on coordinates `≥ r` of `ℕ`-tuples. -/
def NatTruncLexLe {h : ℕ} (r : Fin h) (a b : Fin h → ℕ) : Prop :=
  (∀ t : Fin h, r ≤ t → a t = b t) ∨ NatTruncLexLt r a b

theorem natTruncLexLe_refl {h : ℕ} (r : Fin h) (a : Fin h → ℕ) : NatTruncLexLe r a a :=
  Or.inl fun _ _ ↦ rfl

theorem natTruncLexLt_imp_le {h : ℕ} {r : Fin h} {a b : Fin h → ℕ} (h1 : NatTruncLexLt r a b) :
    NatTruncLexLe r a b :=
  Or.inr h1

theorem natTruncLexLe_mono {h : ℕ} {r₁ r₂ : Fin h} {a b : Fin h → ℕ} (hr : r₁ ≤ r₂)
    (h1 : NatTruncLexLe r₁ a b) : NatTruncLexLe r₂ a b := by
  rcases h1 with heq | ⟨s, hs, hlt, hag⟩
  · exact Or.inl fun t ht ↦ heq t (hr.trans ht)
  · by_cases h2 : r₂ ≤ s
    · exact Or.inr ⟨s, h2, hlt, hag⟩
    · exact Or.inl fun t ht ↦ hag t (lt_of_lt_of_le (not_le.mp h2) ht)

theorem natTruncLexLt_trans {h : ℕ} {r : Fin h} {a b c : Fin h → ℕ}
    (h1 : NatTruncLexLt r a b) (h2 : NatTruncLexLt r b c) : NatTruncLexLt r a c := by
  obtain ⟨s₁, hs₁, hlt₁, hag₁⟩ := h1
  obtain ⟨s₂, hs₂, hlt₂, hag₂⟩ := h2
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · refine ⟨s₂, hs₂, ?_, fun t ht ↦ (hag₁ t (hlt.trans ht)).trans (hag₂ t ht)⟩
    rw [hag₁ s₂ hlt]
    exact hlt₂
  · exact ⟨s₁, hs₁, hlt₁.trans hlt₂, fun t ht ↦ (hag₁ t ht).trans (hag₂ t ht)⟩
  · refine ⟨s₁, hs₁, ?_, fun t ht ↦ (hag₁ t ht).trans (hag₂ t (hgt.trans ht))⟩
    rw [← hag₂ s₁ hgt]
    exact hlt₁

theorem natTruncLexLe_trans_lt {h : ℕ} {r : Fin h} {a b c : Fin h → ℕ}
    (h1 : NatTruncLexLe r a b) (h2 : NatTruncLexLt r b c) : NatTruncLexLt r a c := by
  rcases h1 with heq | hlt1
  · obtain ⟨s, hs, hlt, hag⟩ := h2
    exact ⟨s, hs, (heq s hs).symm ▸ hlt, fun t ht ↦ (heq t (hs.trans ht.le)).trans (hag t ht)⟩
  · exact natTruncLexLt_trans hlt1 h2

theorem natTruncLexLt_trans_le {h : ℕ} {r : Fin h} {a b c : Fin h → ℕ}
    (h1 : NatTruncLexLt r a b) (h2 : NatTruncLexLe r b c) : NatTruncLexLt r a c := by
  rcases h2 with heq | hlt2
  · obtain ⟨s, hs, hlt, hag⟩ := h1
    exact ⟨s, hs, (heq s hs) ▸ hlt, fun t ht ↦ (hag t ht).trans (heq t (hs.trans ht.le))⟩
  · exact natTruncLexLt_trans h1 hlt2

theorem natTruncLexLe_trans {h : ℕ} {r : Fin h} {a b c : Fin h → ℕ}
    (h1 : NatTruncLexLe r a b) (h2 : NatTruncLexLe r b c) : NatTruncLexLe r a c := by
  rcases h1 with heq1 | hlt1
  · rcases h2 with heq2 | hlt2
    · exact Or.inl fun t ht ↦ (heq1 t ht).trans (heq2 t ht)
    · exact Or.inr (natTruncLexLe_trans_lt (Or.inl heq1) hlt2)
  · exact Or.inr (natTruncLexLt_trans_le hlt1 h2)

/-- Strict reverse-lexicographic order on `Fin h → ℕ` (highest coordinate most significant). -/
def NatRevLexLt {h : ℕ} (a b : Fin h → ℕ) : Prop :=
  ∃ s : Fin h, a s < b s ∧ ∀ t : Fin h, s < t → a t = b t

theorem natRevLexLt_imp_natTruncLexLe {h : ℕ} {a b : Fin h → ℕ} (hab : NatRevLexLt a b)
    (r : Fin h) : NatTruncLexLe r a b := by
  obtain ⟨s, hlt, hag⟩ := hab
  by_cases hrs : r ≤ s
  · exact Or.inr ⟨s, hrs, hlt, hag⟩
  · exact Or.inl fun t ht ↦ hag t (lt_of_lt_of_le (not_le.mp hrs) ht)

/-- Helper: `zipIdx` produces pairs `(l[j], k + j)`. -/
private theorem mem_zipIdx_iff {α : Type*} {l : List α} {k : ℕ} {p : α × ℕ} :
    p ∈ l.zipIdx k ↔ ∃ i : Fin l.length, p = (l[i], k + i.val) := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp⟩
      · exact ⟨i.succ, by simp [Nat.add_assoc, Nat.add_comm 1 i.val]⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro hi; left; simpa using hi
      · intro j hi
        right
        exact ⟨j, by simpa [Nat.add_assoc, Nat.add_comm 1 j.val] using hi⟩

/-- `T.leaves` is strictly sorted under `NatRevLexLt`. -/
theorem pairwise_natRevLexLt_leaves :
    {h : ℕ} → (T : OrderedTree h) → (T.leaves).Pairwise NatRevLexLt
  | 0, _ => List.pairwise_singleton _ _
  | h + 1, cs => by
    have haux : ∀ (l : List (OrderedTree h)) (k : ℕ),
        (l.zipIdx k |>.flatMap fun p ↦ p.1.leaves.map (fun path ↦ Fin.snoc path p.2)).Pairwise
          NatRevLexLt := by
      intro l
      induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons c rest ih =>
        intro k
        simp only [List.zipIdx_cons, List.flatMap_cons]
        refine List.pairwise_append.mpr ⟨?_, ih (k + 1), ?_⟩
        · refine (pairwise_natRevLexLt_leaves c).map _ fun a b hab ↦ ?_
          obtain ⟨s, hlt, hag⟩ := hab
          refine ⟨s.castSucc, by simpa [Fin.snoc_castSucc] using hlt, fun t ht ↦ ?_⟩
          revert ht
          refine Fin.lastCases ?_ ?_ t
          · intro _; simp
          · intro t' ht
            simp only [Fin.snoc_castSucc]
            exact hag t' (by rw [Fin.lt_def] at ht ⊢; exact ht)
        · intro x hx y hy
          rw [List.mem_map] at hx
          obtain ⟨px, _, rfl⟩ := hx
          rw [List.mem_flatMap] at hy
          obtain ⟨q, hq, hyq⟩ := hy
          rw [List.mem_map] at hyq
          obtain ⟨py, _, rfl⟩ := hyq
          rw [mem_zipIdx_iff] at hq
          obtain ⟨idx, rfl⟩ := hq
          refine ⟨Fin.last h, ?_, fun t ht ↦ absurd ht (not_lt.mpr (Fin.le_last t))⟩
          simp only [Fin.snoc_last]
          omega
    exact haux cs 0

/-- Indexing into `T.leaves` is monotone with respect to `NatTruncLexLe r` for every `r`. -/
theorem leaves_getElem_natTruncLexLe {h : ℕ} (T : OrderedTree h)
    {i j : Fin T.leaves.length} (hij : i ≤ j) (r : Fin h) :
    NatTruncLexLe r T.leaves[i] T.leaves[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact natTruncLexLe_refl r _
  · exact natRevLexLt_imp_natTruncLexLe
      (List.pairwise_iff_getElem.mp (pairwise_natRevLexLt_leaves T) i.val j.val i.isLt j.isLt hlt) r

/-- Recursive construction of the Jurdziński–Lazić `(n, h)`-universal tree `T(n, h)`. -/
def universalTree : (n : ℕ) → (h : ℕ) → OrderedTree h
  | _, 0 => OrderedTree.leaf
  | 0, _ + 1 => OrderedTree.node []
  | n + 1, h + 1 =>
    let half := universalTree ((n + 1) / 2) (h + 1)
    let mid := universalTree (n + 1) h
    OrderedTree.node (OrderedTree.childrenOf half ++ [mid] ++ OrderedTree.childrenOf half)
termination_by n h => (h, n)

theorem universalTree_zero_right (n : ℕ) : universalTree n 0 = OrderedTree.leaf := by
  unfold universalTree
  rfl

theorem universalTree_zero_left (h : ℕ) : universalTree 0 (h + 1) = OrderedTree.node [] := by
  unfold universalTree
  rfl

theorem universalTree_succ_succ (n h : ℕ) :
    universalTree (n + 1) (h + 1) =
      OrderedTree.node (OrderedTree.childrenOf (universalTree ((n + 1) / 2) (h + 1)) ++
        [universalTree (n + 1) h] ++
        OrderedTree.childrenOf (universalTree ((n + 1) / 2) (h + 1))) := by
  conv_lhs => unfold universalTree

/-- Exact leaf-count recurrence for `universalTree (n + 1) (h + 1)`. -/
theorem numLeaves_universalTree_succ_succ (n h : ℕ) :
    (universalTree (n + 1) (h + 1)).numLeaves =
      2 * (universalTree ((n + 1) / 2) (h + 1)).numLeaves +
        (universalTree (n + 1) h).numLeaves := by
  rw [universalTree_succ_succ, OrderedTree.numLeaves_node]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hchild : ∀ T : OrderedTree (h + 1),
      (OrderedTree.childrenOf T |>.map OrderedTree.numLeaves).sum = T.numLeaves :=
    fun _ ↦ rfl
  rw [hchild]
  omega

theorem numLeaves_universalTree_zero_left (h : ℕ) : (universalTree 0 (h + 1)).numLeaves = 0 := by
  rw [universalTree_zero_left]
  rfl

theorem numLeaves_universalTree_one_left (h : ℕ) : (universalTree 1 h).numLeaves = 1 := by
  induction h with
  | zero => rw [universalTree_zero_right]; rfl
  | succ h ih =>
    rw [numLeaves_universalTree_succ_succ 0 h]
    change 2 * (universalTree 0 (h + 1)).numLeaves + (universalTree 1 h).numLeaves = 1
    rw [numLeaves_universalTree_zero_left, ih]

theorem numLeaves_universalTree_pos {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    1 ≤ (universalTree n h).numLeaves := by
  cases h with
  | zero => rw [universalTree_zero_right]; exact le_rfl
  | succ h =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [numLeaves_universalTree_succ_succ]
    have ih := numLeaves_universalTree_pos hn h
    omega

/-- **Exact combinatorial size bound on `universalTree n h`**: for every `n ≥ 1` and `h : ℕ`,
`|L(T(n, h))| ≤ 2^(⌊log₂ n⌋) * choose (⌊log₂ n⌋ + h) h`. -/
theorem numLeaves_universalTree_le {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    (universalTree n h).numLeaves ≤ 2 ^ Nat.log 2 n * Nat.choose (Nat.log 2 n + h) h := by
  induction h generalizing n with
  | zero =>
    rw [universalTree_zero_right, OrderedTree.numLeaves_leaf, Nat.choose_zero_right, mul_one]
    exact Nat.one_le_pow _ _ (by omega)
  | succ h ih_h =>
    induction n using Nat.strongRecOn with
    | ind n ih_n =>
      by_cases hn1 : n = 1
      · subst hn1
        rw [numLeaves_universalTree_one_left, Nat.log_one_right, pow_zero, one_mul, zero_add,
          Nat.choose_self]
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [numLeaves_universalTree_succ_succ]
        have hhalf_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hhalf_pos : 1 ≤ (m + 1) / 2 := by omega
        have h1 := ih_n ((m + 1) / 2) hhalf_lt hhalf_pos
        have h2 := ih_h hn
        have hlog_pos : 1 ≤ Nat.log 2 (m + 1) := by
          have h1 : Nat.log 2 2 ≤ Nat.log 2 (m + 1) := Nat.log_mono_right hn2
          have h2 : Nat.log 2 2 = 1 := by decide
          omega
        have hlog_div : Nat.log 2 ((m + 1) / 2) = Nat.log 2 (m + 1) - 1 :=
          Nat.log_div_base 2 (m + 1)
        set d := Nat.log 2 (m + 1)
        have hd : d = (d - 1) + 1 := by omega
        rw [hlog_div] at h1
        calc 2 * (universalTree ((m + 1) / 2) (h + 1)).numLeaves +
              (universalTree (m + 1) h).numLeaves
            ≤ 2 * (2 ^ (d - 1) * Nat.choose (d - 1 + (h + 1)) (h + 1)) +
              2 ^ d * Nat.choose (d + h) h := by omega
          _ = 2 ^ d * Nat.choose (d + h) (h + 1) + 2 ^ d * Nat.choose (d + h) h := by
              have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
                conv_rhs => rw [hd, pow_succ, mul_comm]
              have hadd : d - 1 + (h + 1) = d + h := by omega
              rw [← mul_assoc, hpow, hadd]
          _ = 2 ^ d * (Nat.choose (d + h) h + Nat.choose (d + h) (h + 1)) := by ring
          _ = 2 ^ d * Nat.choose (d + (h + 1)) (h + 1) := by
              rw [show d + (h + 1) = (d + h) + 1 by omega, Nat.choose_succ_succ']

/-! ### Universality Proof: Embedding Any Finite Set of Ordinal `h`-Tuples into `universalTree` -/

/-- Helper: membership of a path `Fin.snoc path idx` in `leaves (.node cs)`. -/
private theorem snoc_mem_leaves_node {h : ℕ} {cs : List (OrderedTree h)} {idx : ℕ}
    (hidx : idx < cs.length) {path : Fin h → ℕ} (hpath : path ∈ cs[idx].leaves) :
    Fin.snoc (α := fun _ ↦ ℕ) path idx ∈ (OrderedTree.node cs).leaves := by
  change Fin.snoc (α := fun _ ↦ ℕ) path idx ∈
    cs.zipIdx.flatMap fun p ↦ p.1.leaves.map (fun q ↦ Fin.snoc (α := fun _ ↦ ℕ) q p.2)
  rw [List.mem_flatMap]
  refine ⟨(cs[idx], idx), ?_, List.mem_map.mpr ⟨path, hpath, rfl⟩⟩
  rw [mem_zipIdx_iff]
  exact ⟨⟨idx, hidx⟩, by simp⟩

/-- Helper: extract the child index and lower path from a member of `leaves (.node cs)`. -/
private theorem mem_leaves_node_iff {h : ℕ} {cs : List (OrderedTree h)} {p : Fin (h + 1) → ℕ} :
    p ∈ (OrderedTree.node cs).leaves ↔
      ∃ hi : p (Fin.last h) < cs.length, Fin.init p ∈ cs[p (Fin.last h)].leaves := by
  constructor
  · intro hp
    change p ∈ cs.zipIdx.flatMap
      (fun q ↦ q.1.leaves.map (fun path ↦ Fin.snoc (α := fun _ ↦ ℕ) path q.2)) at hp
    rw [List.mem_flatMap] at hp
    obtain ⟨⟨c, idx⟩, hmem, hmap⟩ := hp
    rw [mem_zipIdx_iff] at hmem
    obtain ⟨i, hi⟩ := hmem
    simp only [Nat.zero_add, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    rw [List.mem_map] at hmap
    obtain ⟨path, hpath, rfl⟩ := hmap
    refine ⟨by simp, ?_⟩
    simpa [Fin.snoc_last, Fin.init_snoc] using hpath
  · rintro ⟨hi, hinit⟩
    have heq : Fin.snoc (α := fun _ ↦ ℕ) (Fin.init p) (p (Fin.last h)) = p := Fin.snoc_init_self p
    rw [← heq]
    exact snoc_mem_leaves_node hi hinit

/-- **Universality Theorem**: Any finite set `S` of at most `n` ordinal `h`-tuples embeds into
the leaves of `universalTree n h` preserving both prefix equality and strict prefix order at
every coordinate `Fin h`. -/
theorem exists_universalTree_embedding :
    ∀ (h n : ℕ) (S : Finset (Fin h → Ordinal.{u})), S.card ≤ n →
      ∃ φ : (Fin h → Ordinal.{u}) → (Fin h → ℕ),
        (∀ a ∈ S, φ a ∈ (universalTree n h).leaves) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ r : Fin h,
          ((∀ s : Fin h, r < s → a s = b s) →
            (a r = b r → φ a r = φ b r) ∧ (a r < b r → φ a r < φ b r))) := by
  intro h
  induction h with
  | zero =>
    intro n S _
    refine ⟨fun _ ↦ Fin.elim0, fun _ _ ↦ by rw [universalTree_zero_right]; simp, ?_⟩
    intro _ _ _ _ r
    exact Fin.elim0 r
  | succ h ih_h =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih_n =>
      intro S hcard
      by_cases hS : S = ∅
      · subst hS
        exact ⟨fun _ _ ↦ 0, by simp, by simp⟩
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        have hn_pos : 1 ≤ n := by
          have := Finset.Nonempty.card_pos hSne
          omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        let nHalf := (m + 1) / 2
        have hhalf_lt : nHalf < m + 1 := Nat.div_lt_self (by omega) (by omega)
        let T_L := universalTree nHalf (h + 1)
        let T_M := universalTree (m + 1) h
        let csL := OrderedTree.childrenOf T_L
        have hT_eq : universalTree (m + 1) (h + 1) = OrderedTree.node (csL ++ [T_M] ++ csL) :=
          universalTree_succ_succ m h
        have hTL_node : universalTree nHalf (h + 1) = OrderedTree.node csL := rfl
        by_cases hsmall : S.card ≤ nHalf
        · obtain ⟨φL, hmemL, hordL⟩ := ih_n nHalf hhalf_lt S hsmall
          refine ⟨φL, fun a ha ↦ ?_, hordL⟩
          rw [hT_eq, mem_leaves_node_iff]
          have haL := hmemL a ha
          rw [hTL_node, mem_leaves_node_iff] at haL
          obtain ⟨hi, hinit⟩ := haL
          have hi' : φL a (Fin.last h) < (csL ++ [T_M] ++ csL).length := by
            simp only [List.length_append, List.length_singleton]
            omega
          refine ⟨hi', ?_⟩
          have hget : (csL ++ [T_M] ++ csL)[φL a (Fin.last h)]'hi' =
              csL[φL a (Fin.last h)]'hi := by
            rw [List.getElem_append_left
                (by simp only [List.length_append, List.length_singleton]; omega),
              List.getElem_append_left hi]
          rwa [hget]
        · -- Choose the least top ordinal `o*` whose lower-or-equal slice has card > nHalf.
          classical
          let topVals : Finset Ordinal.{u} := S.image (fun a ↦ a (Fin.last h))
          let heavy : Finset Ordinal.{u} :=
            topVals.filter fun o ↦ nHalf < (S.filter fun a ↦ a (Fin.last h) ≤ o).card
          have hheavy_ne : heavy.Nonempty := by
            have htop_ne : topVals.Nonempty := hSne.image _
            let oMax := topVals.max' htop_ne
            refine ⟨oMax, Finset.mem_filter.mpr ⟨Finset.max'_mem topVals htop_ne, ?_⟩⟩
            have hall : S.filter (fun a ↦ a (Fin.last h) ≤ oMax) = S := by
              rw [Finset.filter_eq_self]
              intro a ha
              exact Finset.le_max' topVals _ (Finset.mem_image_of_mem _ ha)
            rw [hall]
            omega
          let oStar := heavy.min' hheavy_ne
          have hoStar_mem : oStar ∈ heavy := Finset.min'_mem heavy hheavy_ne
          have hoStar_heavy : nHalf < (S.filter fun a ↦ a (Fin.last h) ≤ oStar).card :=
            (Finset.mem_filter.mp hoStar_mem).2
          let SL := S.filter fun a ↦ a (Fin.last h) < oStar
          let SM := S.filter fun a ↦ a (Fin.last h) = oStar
          let SR := S.filter fun a ↦ oStar < a (Fin.last h)
          have hSL_card : SL.card ≤ nHalf := by
            by_cases hSL : SL.Nonempty
            · let oPrev := (SL.image (fun a ↦ a (Fin.last h))).max' (hSL.image _)
              have hoPrev_mem : oPrev ∈ SL.image (fun a ↦ a (Fin.last h)) :=
                Finset.max'_mem _ (hSL.image _)
              obtain ⟨a₀, ha₀, ha₀_eq⟩ := Finset.mem_image.mp hoPrev_mem
              have ha₀_lt : a₀ (Fin.last h) < oStar := (Finset.mem_filter.mp ha₀).2
              have ha₀_top : a₀ (Fin.last h) ∈ topVals :=
                Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha₀).1
              have hnot_heavy : a₀ (Fin.last h) ∉ heavy := fun hmem ↦
                not_lt_of_ge (Finset.min'_le heavy _ hmem) ha₀_lt
              have hle_nHalf :
                  (S.filter fun a ↦ a (Fin.last h) ≤ a₀ (Fin.last h)).card ≤ nHalf := by
                by_contra hgt
                exact hnot_heavy (Finset.mem_filter.mpr ⟨ha₀_top, not_le.mp hgt⟩)
              have hsub : SL ⊆ S.filter fun a ↦ a (Fin.last h) ≤ a₀ (Fin.last h) := by
                intro a ha
                rw [Finset.mem_filter]
                refine ⟨(Finset.mem_filter.mp ha).1, ?_⟩
                rw [ha₀_eq]
                exact Finset.le_max' (SL.image fun a ↦ a (Fin.last h)) _
                  (Finset.mem_image_of_mem _ ha)
              exact (Finset.card_le_card hsub).trans hle_nHalf
            · rw [Finset.not_nonempty_iff_eq_empty.mp hSL, Finset.card_empty]
              exact Nat.zero_le _
          have hSR_card : SR.card ≤ nHalf := by
            have hdisj : Disjoint (S.filter fun a ↦ a (Fin.last h) ≤ oStar) SR := by
              rw [Finset.disjoint_left]
              intro a h1 h2
              exact not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            have hunion : (S.filter fun a ↦ a (Fin.last h) ≤ oStar) ∪ SR ⊆ S :=
              Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
            have hsum := Finset.card_le_card hunion
            rw [Finset.card_union_of_disjoint hdisj] at hsum
            omega
          let SM' := SM.image Fin.init
          have hSM'_card : SM'.card ≤ m + 1 :=
            Finset.card_image_le.trans <|
              (Finset.card_le_card (Finset.filter_subset _ S)).trans hcard
          obtain ⟨φL, hmemL, hordL⟩ := ih_n nHalf hhalf_lt SL hSL_card
          obtain ⟨φM, hmemM, hordM⟩ := ih_h (m + 1) SM' hSM'_card
          obtain ⟨φR, hmemR, hordR⟩ := ih_n nHalf hhalf_lt SR hSR_card
          let cL := csL.length
          let shiftR (p : Fin (h + 1) → ℕ) : Fin (h + 1) → ℕ :=
            Fin.snoc (Fin.init p) (cL + 1 + p (Fin.last h))
          let φ : (Fin (h + 1) → Ordinal.{u}) → (Fin (h + 1) → ℕ) := fun a ↦
            if a (Fin.last h) < oStar then φL a
            else if a (Fin.last h) = oStar then Fin.snoc (φM (Fin.init a)) cL
            else shiftR (φR a)
          have hφ_L : ∀ a ∈ SL, φ a = φL a := fun a ha ↦ by
            have hlt := (Finset.mem_filter.mp ha).2
            simp only [φ, hlt, ↓reduceIte]
          have hφ_M : ∀ a ∈ SM, φ a = Fin.snoc (α := fun _ ↦ ℕ) (φM (Fin.init a)) cL :=
            fun a ha ↦ by
            have heq := (Finset.mem_filter.mp ha).2
            have hnot : ¬ a (Fin.last h) < oStar := by rw [heq]; exact lt_irrefl _
            simp only [φ, hnot, ↓reduceIte]
            simp only [heq, ↓reduceIte]
          have hφ_R : ∀ a ∈ SR, φ a = shiftR (φR a) := fun a ha ↦ by
            have hgt := (Finset.mem_filter.mp ha).2
            have hnot1 : ¬ a (Fin.last h) < oStar := not_lt_of_ge hgt.le
            have hnot2 : ¬ a (Fin.last h) = oStar := ne_of_gt hgt
            simp only [φ, hnot1, hnot2, ↓reduceIte]
          have hlast_L : ∀ a ∈ SL, φ a (Fin.last h) < cL := fun a ha ↦ by
            rw [hφ_L a ha]
            have haL := hmemL a ha
            rw [hTL_node, mem_leaves_node_iff] at haL
            exact haL.1
          have hlast_M : ∀ a ∈ SM, φ a (Fin.last h) = cL := fun a ha ↦ by
            rw [hφ_M a ha, Fin.snoc_last]
          have hlast_R : ∀ a ∈ SR, φ a (Fin.last h) = cL + 1 + φR a (Fin.last h) := fun a ha ↦ by
            rw [hφ_R a ha]
            simp only [shiftR, Fin.snoc_last]
          refine ⟨φ, ?_, ?_⟩
          · intro a ha
            rw [hT_eq, mem_leaves_node_iff]
            rcases lt_trichotomy (a (Fin.last h)) oStar with hlt | heq | hgt
            · have haSL : a ∈ SL := Finset.mem_filter.mpr ⟨ha, hlt⟩
              rw [hφ_L a haSL]
              have haL := hmemL a haSL
              rw [hTL_node, mem_leaves_node_iff] at haL
              obtain ⟨hi, hinit⟩ := haL
              have hi' : φL a (Fin.last h) < (csL ++ [T_M] ++ csL).length := by
                simp only [List.length_append, List.length_singleton]; omega
              refine ⟨hi', ?_⟩
              have hget : (csL ++ [T_M] ++ csL)[φL a (Fin.last h)]'hi' =
                  csL[φL a (Fin.last h)]'hi := by
                rw [List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                  List.getElem_append_left hi]
              rwa [hget]
            · have haSM : a ∈ SM := Finset.mem_filter.mpr ⟨ha, heq⟩
              rw [hφ_M a haSM]
              have hi' : (Fin.snoc (α := fun _ ↦ ℕ) (φM (Fin.init a)) cL) (Fin.last h) <
                  (csL ++ [T_M] ++ csL).length := by
                simp only [Fin.snoc_last, List.length_append, List.length_singleton]
                omega
              refine ⟨hi', ?_⟩
              have hget : (csL ++ [T_M] ++ csL)[cL]'(by
                  simp only [List.length_append, List.length_singleton]; omega) = T_M := by
                rw [List.getElem_append_left
                    (by simp only [List.length_append, List.length_singleton]; omega),
                  List.getElem_append_right (le_refl cL)]
                simp [cL]
              simp only [Fin.snoc_last, Fin.init_snoc]
              rw [hget]
              exact hmemM (Fin.init a) (Finset.mem_image_of_mem _ haSM)
            · have haSR : a ∈ SR := Finset.mem_filter.mpr ⟨ha, hgt⟩
              rw [hφ_R a haSR]
              have haR := hmemR a haSR
              rw [hTL_node, mem_leaves_node_iff] at haR
              obtain ⟨hi, hinit⟩ := haR
              have hi' : shiftR (φR a) (Fin.last h) < (csL ++ [T_M] ++ csL).length := by
                simp only [shiftR, Fin.snoc_last, List.length_append, List.length_singleton]
                omega
              refine ⟨hi', ?_⟩
              have hget : (csL ++ [T_M] ++ csL)[cL + 1 + φR a (Fin.last h)]'(by
                  simp only [List.length_append, List.length_singleton]; omega) =
                  csL[φR a (Fin.last h)]'hi := by
                have hlen : (csL ++ [T_M]).length = cL + 1 := by simp [cL]
                rw [List.getElem_append_right (by omega)]
                simp only [hlen, Nat.add_sub_cancel_left]
              simp only [shiftR, Fin.snoc_last, Fin.init_snoc]
              rw [hget]
              exact hinit
          · intro a ha b hb r hag
            revert hag
            refine Fin.lastCases ?_ ?_ r
            · intro hag
              -- Coordinate `Fin.last h`: compare based on which of `SL`, `SM`, `SR` contain `a, b`.
              rcases lt_trichotomy (a (Fin.last h)) oStar with haL | haM | haR <;>
              rcases lt_trichotomy (b (Fin.last h)) oStar with hbL | hbM | hbR
              · have haSL : a ∈ SL := Finset.mem_filter.mpr ⟨ha, haL⟩
                have hbSL : b ∈ SL := Finset.mem_filter.mpr ⟨hb, hbL⟩
                rw [hφ_L a haSL, hφ_L b hbSL]
                exact hordL a haSL b hbSL (Fin.last h) hag
              · have haSL : a ∈ SL := Finset.mem_filter.mpr ⟨ha, haL⟩
                have hbSM : b ∈ SM := Finset.mem_filter.mpr ⟨hb, hbM⟩
                refine ⟨fun heq ↦ absurd (heq.trans hbM) (ne_of_lt haL), fun _ ↦ ?_⟩
                rw [hlast_M b hbSM]
                exact hlast_L a haSL
              · have haSL : a ∈ SL := Finset.mem_filter.mpr ⟨ha, haL⟩
                have hbSR : b ∈ SR := Finset.mem_filter.mpr ⟨hb, hbR⟩
                refine ⟨fun heq ↦ absurd (heq.symm.trans_lt haL |>.trans hbR) (lt_irrefl _),
                  fun _ ↦ ?_⟩
                have h1 := hlast_L a haSL
                rw [hlast_R b hbSR]
                omega
              · have hgt : b (Fin.last h) < a (Fin.last h) := haM.symm ▸ hbL
                exact ⟨fun heq ↦ absurd heq (ne_of_gt hgt),
                  fun hlt ↦ absurd hlt (not_lt.mpr hgt.le)⟩
              · have haSM : a ∈ SM := Finset.mem_filter.mpr ⟨ha, haM⟩
                have hbSM : b ∈ SM := Finset.mem_filter.mpr ⟨hb, hbM⟩
                rw [hlast_M a haSM, hlast_M b hbSM]
                exact ⟨fun _ ↦ rfl,
                  fun hlt ↦ absurd (haM.symm.trans_lt hlt |>.trans_eq hbM) (lt_irrefl _)⟩
              · have haSM : a ∈ SM := Finset.mem_filter.mpr ⟨ha, haM⟩
                have hbSR : b ∈ SR := Finset.mem_filter.mpr ⟨hb, hbR⟩
                refine ⟨fun heq ↦ absurd (heq.symm.trans haM) (ne_of_gt hbR), fun _ ↦ ?_⟩
                rw [hlast_M a haSM, hlast_R b hbSR]
                omega
              · have hgt : b (Fin.last h) < a (Fin.last h) := hbL.trans haR
                exact ⟨fun heq ↦ absurd heq (ne_of_gt hgt),
                  fun hlt ↦ absurd hlt (not_lt.mpr hgt.le)⟩
              · have hgt : b (Fin.last h) < a (Fin.last h) := hbM.symm ▸ haR
                exact ⟨fun heq ↦ absurd heq (ne_of_gt hgt),
                  fun hlt ↦ absurd hlt (not_lt.mpr hgt.le)⟩
              · have haSR : a ∈ SR := Finset.mem_filter.mpr ⟨ha, haR⟩
                have hbSR : b ∈ SR := Finset.mem_filter.mpr ⟨hb, hbR⟩
                rw [hlast_R a haSR, hlast_R b hbSR]
                obtain ⟨heqR, hltR⟩ := hordR a haSR b hbSR (Fin.last h) hag
                exact ⟨fun h1 ↦ congrArg (cL + 1 + ·) (heqR h1),
                  fun h1 ↦ Nat.add_lt_add_left (hltR h1) (cL + 1)⟩
            · -- Lower coordinate `r'.castSucc`: `a (last h) = b (last h)` by `hag`, so same slice!
              intro r' hag
              have htop_eq : a (Fin.last h) = b (Fin.last h) :=
                hag (Fin.last h) (Fin.castSucc_lt_last r')
              rcases lt_trichotomy (a (Fin.last h)) oStar with hlt | heq | hgt
              · have haSL : a ∈ SL := Finset.mem_filter.mpr ⟨ha, hlt⟩
                have hbSL : b ∈ SL := Finset.mem_filter.mpr ⟨hb, htop_eq ▸ hlt⟩
                rw [hφ_L a haSL, hφ_L b hbSL]
                exact hordL a haSL b hbSL r'.castSucc hag
              · have haSM : a ∈ SM := Finset.mem_filter.mpr ⟨ha, heq⟩
                have hbSM : b ∈ SM := Finset.mem_filter.mpr ⟨hb, htop_eq ▸ heq⟩
                rw [hφ_M a haSM, hφ_M b hbSM, Fin.snoc_castSucc, Fin.snoc_castSucc]
                have hag' : ∀ s : Fin h, r' < s → Fin.init a s = Fin.init b s := fun s hs ↦
                  hag s.castSucc (by rw [Fin.lt_def] at hs ⊢; exact hs)
                exact hordM (Fin.init a) (Finset.mem_image_of_mem _ haSM)
                  (Fin.init b) (Finset.mem_image_of_mem _ hbSM) r' hag'
              · have haSR : a ∈ SR := Finset.mem_filter.mpr ⟨ha, hgt⟩
                have hbSR : b ∈ SR := Finset.mem_filter.mpr ⟨hb, htop_eq ▸ hgt⟩
                rw [hφ_R a haSR, hφ_R b hbSR]
                simp only [shiftR, Fin.snoc_castSucc, Fin.init_def]
                exact hordR a haSR b hbSR r'.castSucc hag

/-! ### Genuine Black-Box Oracle Computation Model (`OracleComp`) -/

/-- A black-box oracle computation tree making queries of type `α`, receiving answers of type `β`,
and returning a value of type `γ`. -/
inductive OracleComp (α β γ : Type*) : Type _
  /-- Return a final answer without querying the oracle. -/
  | pure (val : γ) : OracleComp α β γ
  /-- Query the oracle on `arg` and continue with `cont (f arg)`. -/
  | query (arg : α) (cont : β → OracleComp α β γ) : OracleComp α β γ

namespace OracleComp

variable {α β γ δ : Type*}

/-- Execute an oracle computation against a concrete oracle function `f : α → β`. -/
def run (f : α → β) : OracleComp α β γ → γ
  | .pure v => v
  | .query a k => (k (f a)).run f

/-- Exact number of oracle queries issued during execution against `f : α → β`. -/
def queries (f : α → β) : OracleComp α β γ → ℕ
  | .pure _ => 0
  | .query a k => 1 + (k (f a)).queries f

/-- Sequential composition (`bind`) of oracle computations. -/
def bind : OracleComp α β γ → (γ → OracleComp α β δ) → OracleComp α β δ
  | .pure v, k => k v
  | .query a c, k => .query a (fun b ↦ (c b).bind k)

/-- Post-composition (`map`) of an oracle computation's output. -/
def map (g : γ → δ) (c : OracleComp α β γ) : OracleComp α β δ :=
  c.bind (fun v ↦ .pure (g v))

@[simp]
theorem run_pure (f : α → β) (v : γ) : (OracleComp.pure v : OracleComp α β γ).run f = v := by rfl

@[simp]
theorem queries_pure (f : α → β) (v : γ) :
    (OracleComp.pure v : OracleComp α β γ).queries f = 0 := by rfl

@[simp]
theorem run_query (f : α → β) (a : α) (k : β → OracleComp α β γ) :
    (OracleComp.query a k).run f = (k (f a)).run f := by rfl

@[simp]
theorem queries_query (f : α → β) (a : α) (k : β → OracleComp α β γ) :
    (OracleComp.query a k).queries f = 1 + (k (f a)).queries f := by rfl

@[simp]
theorem run_bind (f : α → β) (c : OracleComp α β γ) (k : γ → OracleComp α β δ) :
    (c.bind k).run f = (k (c.run f)).run f := by
  induction c with
  | pure v => rfl
  | query a cont ih => exact ih (f a)

@[simp]
theorem queries_bind (f : α → β) (c : OracleComp α β γ) (k : γ → OracleComp α β δ) :
    (c.bind k).queries f = c.queries f + (k (c.run f)).queries f := by
  induction c with
  | pure v => simp [bind]
  | query a cont ih =>
    change 1 + ((cont (f a)).bind k).queries f =
      1 + (cont (f a)).queries f + (k ((cont (f a)).run f)).queries f
    rw [ih (f a), Nat.add_assoc]

@[simp]
theorem run_map (f : α → β) (g : γ → δ) (c : OracleComp α β γ) :
    (c.map g).run f = g (c.run f) := by
  simp [map]

@[simp]
theorem queries_map (f : α → β) (g : γ → δ) (c : OracleComp α β γ) :
    (c.map g).queries f = c.queries f := by
  simp [map]

end OracleComp

/-! ### Active-Leaf Progress-Measure Oracle Solver for Nested Fixpoints -/

section ProgressTuple

variable {U : Type u}

/-- The `2 * h`-tuple of subsets `S(ρ, ℓ)` induced by a progress measure `ρ : U → Fin (N + 1)`
at leaf index `ℓ : Fin T.leaves.length`: even 0-based indices `j = 2a` (odd priority `2a + 1`, `μ`)
require `<_a`, odd indices `j = 2a + 1` with `a + 1 < h` (even priority `2a + 2`, `ν`) require
`≤_{a + 1}`, and the topmost even priority `2h` (`j = 2h - 1`) allows any finite-valued vertex. -/
def progressTuple {h : ℕ} (T : OrderedTree h) (ρ : U → Fin (T.leaves.length + 1))
    (ℓ : Fin T.leaves.length) : Fin (2 * h) → Set U :=
  fun j ↦
    if Even j.val then
      { u : U | ∃ hu : (ρ u).val < T.leaves.length,
          NatTruncLexLt ⟨j.val / 2, by omega⟩ T.leaves[(ρ u).val] T.leaves[ℓ.val] }
    else if hnext : j.val / 2 + 1 < h then
      { u : U | ∃ hu : (ρ u).val < T.leaves.length,
          NatTruncLexLe ⟨j.val / 2 + 1, hnext⟩ T.leaves[(ρ u).val] T.leaves[ℓ.val] }
    else
      { u : U | (ρ u).val < T.leaves.length }

/-- `progressTuple` is antitone in the progress measure `ρ`. -/
theorem progressTuple_anti_measure {h : ℕ} (T : OrderedTree h)
    {ρ₁ ρ₂ : U → Fin (T.leaves.length + 1)} (hρ : ∀ u, ρ₁ u ≤ ρ₂ u)
    (ℓ : Fin T.leaves.length) :
    progressTuple T ρ₂ ℓ ≤ progressTuple T ρ₁ ℓ := by
  intro j u hu
  dsimp only [progressTuple] at hu ⊢
  split_ifs at hu ⊢ with hev hnext
  · obtain ⟨hu2, hlt⟩ := hu
    have h12 : (ρ₁ u).val ≤ (ρ₂ u).val := hρ u
    have hu1 : (ρ₁ u).val < T.leaves.length := lt_of_le_of_lt h12 hu2
    refine ⟨hu1, natTruncLexLe_trans_lt ?_ hlt⟩
    exact leaves_getElem_natTruncLexLe T (i := ⟨(ρ₁ u).val, hu1⟩) (j := ⟨(ρ₂ u).val, hu2⟩)
      (Fin.le_def.mpr h12) ⟨j.val / 2, by omega⟩
  · obtain ⟨hu2, hle⟩ := hu
    have h12 : (ρ₁ u).val ≤ (ρ₂ u).val := hρ u
    have hu1 : (ρ₁ u).val < T.leaves.length := lt_of_le_of_lt h12 hu2
    refine ⟨hu1, natTruncLexLe_trans ?_ hle⟩
    exact leaves_getElem_natTruncLexLe T (i := ⟨(ρ₁ u).val, hu1⟩) (j := ⟨(ρ₂ u).val, hu2⟩)
      (Fin.le_def.mpr h12) ⟨j.val / 2 + 1, hnext⟩
  · exact lt_of_le_of_lt (Fin.le_def.mp (hρ u)) hu

/-- A progress measure `ρ` is a valid pre-fixed point for `f` if every finite-valued element `u`
is justified by `f (progressTuple T ρ (ρ u))`. -/
private def IsProgressPreFixed {h : ℕ} (T : OrderedTree h)
    (f : (Fin (2 * h) → Set U) →o Set U) (ρ : U → Fin (T.leaves.length + 1)) : Prop :=
  ∀ u : U, ∀ hu : (ρ u).val < T.leaves.length,
    u ∈ f (progressTuple T ρ ⟨(ρ u).val, hu⟩)

end ProgressTuple

section UniversalTreeSolver

variable {U : Type u} [Fintype U]

/-- Distinct active leaf indices currently occupied by some element `u : U` under `ρ`. -/
noncomputable def activeLeaves {h : ℕ} (T : OrderedTree h)
    (ρ : U → Fin (T.leaves.length + 1)) : List (Fin T.leaves.length) :=
  ((Finset.univ : Finset U).image ρ).toList.filterMap fun x ↦
    if hx : x.val < T.leaves.length then some ⟨x.val, hx⟩ else none

private theorem length_activeLeaves_le {h : ℕ} (T : OrderedTree h)
    (ρ : U → Fin (T.leaves.length + 1)) :
    (activeLeaves T ρ).length ≤ Fintype.card U := by
  classical
  unfold activeLeaves
  calc (((Finset.univ : Finset U).image ρ).toList.filterMap _).length
      ≤ ((Finset.univ : Finset U).image ρ).toList.length := List.length_filterMap_le _ _
    _ = ((Finset.univ : Finset U).image ρ).card := Finset.length_toList _
    _ ≤ (Finset.univ : Finset U).card := Finset.card_image_le
    _ = Fintype.card U := Finset.card_univ

private theorem mem_activeLeaves_of_lt {h : ℕ} (T : OrderedTree h)
    (ρ : U → Fin (T.leaves.length + 1)) (u : U) (hu : (ρ u).val < T.leaves.length) :
    ⟨(ρ u).val, hu⟩ ∈ activeLeaves T ρ := by
  classical
  unfold activeLeaves
  rw [List.mem_filterMap]
  refine ⟨ρ u, Finset.mem_toList.mpr (Finset.mem_image_of_mem ρ (Finset.mem_univ u)), ?_⟩
  simp only [hu, ↓reduceDIte]

/-- Scan a list of active leaves, making one oracle query per leaf until either an unsatisfied
vertex is found (and bumped by `1`) or all leaves in the list are verified satisfied. -/
noncomputable def scanActiveLeaves {h : ℕ} (T : OrderedTree h)
    (ρ : U → Fin (T.leaves.length + 1)) :
    List (Fin T.leaves.length) →
      OracleComp (Fin (2 * h) → Set U) (Set U) (Option (U → Fin (T.leaves.length + 1)))
  | [] => .pure none
  | ℓ :: rest =>
    .query (progressTuple T ρ ℓ) fun A ↦
      @ite _ (∃ u : U, (ρ u).val = ℓ.val ∧ u ∉ A) (Classical.propDecidable _)
        (.pure (some fun u ↦
          @ite _ ((ρ u).val = ℓ.val ∧ u ∉ A) (Classical.propDecidable _)
            ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (ρ u)))
        (scanActiveLeaves T ρ rest)

/-- Fuel-bounded active-leaf progress-measure lifting loop. -/
noncomputable def liftLoop {h : ℕ} (T : OrderedTree h) :
    ℕ → (U → Fin (T.leaves.length + 1)) →
      OracleComp (Fin (2 * h) → Set U) (Set U) (U → Fin (T.leaves.length + 1))
  | 0, ρ => .pure ρ
  | fuel + 1, ρ =>
    (scanActiveLeaves T ρ (activeLeaves T ρ)).bind fun
      | none => .pure ρ
      | some ρ' => liftLoop T fuel ρ'

/-- The genuine oracle-query nested fixpoint solver using an ordered tree `T` of height `h`. -/
noncomputable def solveNestedFixpointWithTree {h : ℕ} (T : OrderedTree h) :
    OracleComp (Fin (2 * h) → Set U) (Set U) (Set U) :=
  (liftLoop T (Fintype.card U * T.leaves.length + 1)
    (fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩)).map fun ρ ↦
    { u : U | (ρ u).val < T.leaves.length }

/-- Potential function `∑ u, (ρ u).val` measuring progress of lifting. -/
private def measurePotential {h : ℕ} (T : OrderedTree h)
    (ρ : U → Fin (T.leaves.length + 1)) : ℕ :=
  ∑ u : U, (ρ u).val

private theorem measurePotential_le {h : ℕ} (T : OrderedTree h)
    (ρ : U → Fin (T.leaves.length + 1)) :
    measurePotential T ρ ≤ Fintype.card U * T.leaves.length := by
  calc ∑ u : U, (ρ u).val
      ≤ ∑ _u : U, T.leaves.length := Finset.sum_le_sum fun u _ ↦ Nat.lt_succ_iff.mp (ρ u).isLt
    _ = Fintype.card U * T.leaves.length := by simp

private theorem scanActiveLeaves_spec {h : ℕ} (T : OrderedTree h)
    (f : (Fin (2 * h) → Set U) →o Set U) (ρ : U → Fin (T.leaves.length + 1))
    (ls : List (Fin T.leaves.length)) :
    (scanActiveLeaves T ρ ls).queries f ≤ ls.length ∧
    match (scanActiveLeaves T ρ ls).run f with
    | none => ∀ ℓ ∈ ls, ∀ u : U, (ρ u).val = ℓ.val → u ∈ f (progressTuple T ρ ℓ)
    | some ρ' =>
      (∀ u, ρ u ≤ ρ' u) ∧
      measurePotential T ρ + 1 ≤ measurePotential T ρ' ∧
      ∀ ρStar, IsProgressPreFixed T f ρStar → (∀ u, ρ u ≤ ρStar u) → ∀ u, ρ' u ≤ ρStar u := by
  classical
  induction ls with
  | nil =>
    exact ⟨le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons ℓ rest ih =>
    by_cases hex : ∃ u : U, (ρ u).val = ℓ.val ∧ u ∉ f (progressTuple T ρ ℓ)
    · have hq : (scanActiveLeaves T ρ (ℓ :: rest)).queries f = 1 := by
        unfold scanActiveLeaves
        simp [hex]
      have hr : (scanActiveLeaves T ρ (ℓ :: rest)).run f =
          some (fun u ↦
            @ite _ ((ρ u).val = ℓ.val ∧ u ∉ f (progressTuple T ρ ℓ)) (Classical.propDecidable _)
              ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (ρ u)) := by
        unfold scanActiveLeaves
        simp [hex]
      refine ⟨by rw [hq]; simp, ?_⟩
      rw [hr]
      refine ⟨?_, ?_, ?_⟩
      · intro u
        dsimp only
        split_ifs with hu
        · change (ρ u).val ≤ ℓ.val + 1; omega
        · exact le_rfl
      · obtain ⟨u₀, hu₀eq, hu₀not⟩ := hex
        have hle : ∀ u ∈ (Finset.univ : Finset U), (ρ u).val ≤
            (@ite _ ((ρ u).val = ℓ.val ∧ u ∉ f (progressTuple T ρ ℓ)) (Classical.propDecidable _)
              (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ : Fin (T.leaves.length + 1)) (ρ u)).val := by
          intro u _
          split_ifs with hu
          · dsimp only; omega
          · exact le_rfl
        have hlt : (ρ u₀).val <
            (@ite _ ((ρ u₀).val = ℓ.val ∧ u₀ ∉ f (progressTuple T ρ ℓ)) (Classical.propDecidable _)
              (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ : Fin (T.leaves.length + 1)) (ρ u₀)).val := by
          simp only [hu₀eq, hu₀not, not_false_eq_true, and_self, ↓reduceIte]
          omega
        exact Finset.sum_lt_sum hle ⟨u₀, Finset.mem_univ u₀, hlt⟩
      · intro ρStar hpre hle u
        dsimp only
        split_ifs with hu
        · change ℓ.val + 1 ≤ (ρStar u).val
          have h1 : ℓ.val ≤ (ρStar u).val := hu.1 ▸ hle u
          by_contra hnot
          have heq : (ρStar u).val = ℓ.val := by omega
          have hltStar : (ρStar u).val < T.leaves.length := heq.symm ▸ ℓ.isLt
          have hmemStar := hpre u hltStar
          have hfin_eq : (⟨(ρStar u).val, hltStar⟩ : Fin T.leaves.length) = ℓ := Fin.ext heq
          rw [hfin_eq] at hmemStar
          exact hu.2 (f.monotone (progressTuple_anti_measure T hle ℓ) hmemStar)
        · exact hle u
    · have hq : (scanActiveLeaves T ρ (ℓ :: rest)).queries f =
          1 + (scanActiveLeaves T ρ rest).queries f := by
        conv_lhs => unfold scanActiveLeaves
        simp [hex]
      have hr : (scanActiveLeaves T ρ (ℓ :: rest)).run f = (scanActiveLeaves T ρ rest).run f := by
        conv_lhs => unfold scanActiveLeaves
        simp [hex]
      refine ⟨by rw [hq]; simp only [List.length_cons]; have := ih.1; omega, ?_⟩
      rw [hr]
      cases hrun : (scanActiveLeaves T ρ rest).run f with
      | none =>
        have hih := ih.2
        rw [hrun] at hih
        intro ℓ' hℓ' u hu
        rcases List.mem_cons.mp hℓ' with rfl | hrest
        · by_contra hnot
          exact hex ⟨u, hu, hnot⟩
        · exact hih ℓ' hrest u hu
      | some ρ' =>
        have hih := ih.2
        rw [hrun] at hih
        exact hih

private theorem liftLoop_spec {h : ℕ} (T : OrderedTree h)
    (f : (Fin (2 * h) → Set U) →o Set U) (fuel : ℕ) (ρ : U → Fin (T.leaves.length + 1))
    (hfuel : Fintype.card U * T.leaves.length - measurePotential T ρ + 1 ≤ fuel) :
    (liftLoop T fuel ρ).queries f ≤
      (Fintype.card U * T.leaves.length - measurePotential T ρ + 1) * Fintype.card U ∧
    IsProgressPreFixed T f ((liftLoop T fuel ρ).run f) ∧
    ∀ ρStar, IsProgressPreFixed T f ρStar → (∀ u, ρ u ≤ ρStar u) →
      ∀ u, (liftLoop T fuel ρ).run f u ≤ ρStar u := by
  induction fuel generalizing ρ with
  | zero => omega
  | succ fuel ih =>
    unfold liftLoop
    rw [OracleComp.queries_bind, OracleComp.run_bind]
    obtain ⟨hq_scan, hscan⟩ := scanActiveLeaves_spec T f ρ (activeLeaves T ρ)
    have hlen : (activeLeaves T ρ).length ≤ Fintype.card U := length_activeLeaves_le T ρ
    cases hrun : (scanActiveLeaves T ρ (activeLeaves T ρ)).run f with
    | none =>
      rw [hrun] at hscan
      simp only [OracleComp.queries_pure, OracleComp.run_pure, add_zero]
      refine ⟨?_, ?_, fun _ _ hle ↦ hle⟩
      · calc (scanActiveLeaves T ρ (activeLeaves T ρ)).queries f
            ≤ Fintype.card U := hq_scan.trans hlen
          _ = 1 * Fintype.card U := (one_mul _).symm
          _ ≤ (Fintype.card U * T.leaves.length - measurePotential T ρ + 1) * Fintype.card U :=
              Nat.mul_le_mul_right _ (by omega)
      · intro u hu
        exact hscan ⟨(ρ u).val, hu⟩ (mem_activeLeaves_of_lt T ρ u hu) u rfl
    | some ρ' =>
      rw [hrun] at hscan
      obtain ⟨_, hpot_lt, hpres⟩ := hscan
      have hpot_le := measurePotential_le T ρ'
      have hsub_lt : Fintype.card U * T.leaves.length - measurePotential T ρ' + 1 ≤
          Fintype.card U * T.leaves.length - measurePotential T ρ := by omega
      obtain ⟨hq_rec, hpre_rec, hmin_rec⟩ := ih ρ' (by omega)
      refine ⟨?_, hpre_rec, fun ρStar hpreStar hle ↦
        hmin_rec ρStar hpreStar (hpres ρStar hpreStar hle)⟩
      calc (scanActiveLeaves T ρ (activeLeaves T ρ)).queries f + (liftLoop T fuel ρ').queries f
          ≤ Fintype.card U +
            (Fintype.card U * T.leaves.length - measurePotential T ρ' + 1) * Fintype.card U :=
            Nat.add_le_add (hq_scan.trans hlen) hq_rec
        _ = (1 + (Fintype.card U * T.leaves.length - measurePotential T ρ' + 1)) *
            Fintype.card U := by
            ring
        _ ≤ (Fintype.card U * T.leaves.length - measurePotential T ρ + 1) * Fintype.card U :=
            Nat.mul_le_mul_right _ (by omega)

end UniversalTreeSolver

/-- Soundness of any pre-fixed progress measure: every finite-valued element belongs to
`evalFixpoint f` (proved via a positional winning strategy in `fixpointGame f`). -/
private theorem mem_evalFixpoint_of_isProgressPreFixed {U : Type u} {h : ℕ} (T : OrderedTree h)
    (f : (Fin (2 * h) → Set U) →o Set U) {ρ : U → Fin (T.leaves.length + 1)}
    (hpre : IsProgressPreFixed T f ρ) {u₀ : U} (hu₀ : (ρ u₀).val < T.leaves.length) :
    u₀ ∈ evalFixpoint f := by
  let s : FixpointGameNode U (2 * h) → FixpointGameNode U (2 * h) := fun
    | .elem u =>
      if hu : (ρ u).val < T.leaves.length then
        .tuple (progressTuple T ρ ⟨(ρ u).val, hu⟩)
      else .elem u
    | x => x
  -- Embed `T.leaves[ρ u]` into `Fin (2 * h) → Ordinal` (even slots get leaf coords, odd get 0).
  let sig : U → Fin (2 * h) → Ordinal.{0} := fun u j ↦
    if hu : (ρ u).val < T.leaves.length then
      if Even j.val then ((T.leaves[(ρ u).val] ⟨j.val / 2, by omega⟩ : ℕ) : Ordinal.{0})
      else 0
    else 0
  have hstep_sig : ∀ u (hu : (ρ u).val < T.leaves.length) (j : Fin (2 * h)) u',
      u' ∈ progressTuple T ρ ⟨(ρ u).val, hu⟩ j →
      (ρ u').val < T.leaves.length ∧
      (Odd j.val → TruncLexLe j (sig u') (sig u)) ∧
      (Even j.val → TruncLexLt j (sig u') (sig u)) := by
    intro u hu j u' hu'
    dsimp only [progressTuple] at hu'
    have hliftLt : ∀ {r : Fin h} {hu'lt : (ρ u').val < T.leaves.length},
        NatTruncLexLt r T.leaves[(ρ u').val] T.leaves[(ρ u).val] →
        (∀ q : Fin h, r ≤ q → j.val ≤ 2 * q.val) →
        TruncLexLt j (sig u') (sig u) := by
      intro r hu'lt ⟨q, hrq, hlt, hag⟩ hle_j
      rw [truncLexLt_iff]
      refine ⟨⟨2 * q.val, by omega⟩, Fin.le_def.mpr (hle_j q hrq), ?_, ?_⟩
      · have hev : Even (2 * q.val) := ⟨q.val, by omega⟩
        simp only [sig, hu'lt, hu, ↓reduceDIte, hev, ↓reduceIte]
        have hdiv : (⟨(2 * q.val) / 2, by omega⟩ : Fin h) = q := Fin.ext (by dsimp; omega)
        rw [hdiv]
        exact Nat.cast_lt.mpr hlt
      · intro t ht
        simp only [sig, hu'lt, hu, ↓reduceDIte]
        split_ifs with hevt
        · have hqt : q < ⟨t.val / 2, by omega⟩ := by
            rw [Fin.lt_def] at ht ⊢
            dsimp only at ht ⊢
            obtain ⟨a, ha⟩ := hevt
            omega
          exact congrArg Nat.cast (hag ⟨t.val / 2, by omega⟩ hqt)
        · rfl
    split_ifs at hu' with hev hnext
    · obtain ⟨hu'lt, hlt⟩ := hu'
      have htl : TruncLexLt j (sig u') (sig u) :=
        hliftLt hlt fun q hq ↦ by
          obtain ⟨a, ha⟩ := hev; have := Fin.le_def.mp hq; dsimp at this; omega
      exact ⟨hu'lt, fun _ ↦ truncLexLt_imp_le htl, fun _ ↦ htl⟩
    · obtain ⟨hu'lt, hle⟩ := hu'
      refine ⟨hu'lt, fun hodd ↦ ?_, fun hev' ↦ absurd hev' hev⟩
      rcases hle with heq | hlt
      · rw [truncLexLe_iff]
        left
        intro t ht
        simp only [sig, hu'lt, hu, ↓reduceDIte]
        split_ifs with hevt
        · have hrt : (⟨j.val / 2 + 1, hnext⟩ : Fin h) ≤ ⟨t.val / 2, by omega⟩ := by
            rw [Fin.le_def] at ht ⊢
            obtain ⟨a, ha⟩ := hevt
            obtain ⟨b, hb⟩ := hodd
            dsimp only
            omega
          exact congrArg Nat.cast (heq ⟨t.val / 2, by omega⟩ hrt)
        · rfl
      · exact truncLexLt_imp_le (hliftLt hlt fun q hq ↦ by
          have := Fin.le_def.mp hq
          dsimp only at this
          omega)
    · have hu'lt : (ρ u').val < T.leaves.length := hu'
      refine ⟨hu'lt, fun hodd ↦ ?_, fun hev' ↦ absurd hev' hev⟩
      rw [truncLexLe_iff]
      left
      intro t ht
      simp only [sig, hu'lt, hu, ↓reduceDIte]
      split_ifs with hevt
      · obtain ⟨a, ha⟩ := hevt
        obtain ⟨b, hb⟩ := hodd
        have := Fin.le_def.mp ht
        omega
      · rfl
  rw [evalFixpoint_eq_winningRegion_fixpointGame, ParityGame.mem_winningRegion_iff,
    Arena.mem_winningRegion_iff]
  refine ⟨Arena.positionalToStrategy s, ?_⟩
  rw [Arena.isWinningStrategy_iff, Arena.isValidFrom_iff]
  refine ⟨?_, ?_⟩
  · intro hist node hpref hown
    have hinv : ∀ h' n, (fixpointGame f).arena.CompatiblePrefix .exists
        (Arena.positionalToStrategy s) (.elem u₀) h' n →
        match n with
        | .elem u => (ρ u).val < T.leaves.length
        | .tuple X => ∃ u, ∃ hu : (ρ u).val < T.leaves.length,
            X = progressTuple T ρ ⟨(ρ u).val, hu⟩
        | .pair u _ => (ρ u).val < T.leaves.length := by
      intro h' n hp
      induction hp with
      | start => exact hu₀
      | @step _ a b _ he hc ih =>
        rw [fixpointGame_edge_iff] at he
        cases a with
        | elem u =>
          have hbe : b = .tuple (progressTuple T ρ ⟨(ρ u).val, ih⟩) := by
            have h1 := hc (fixpointGame_owner_elem f u)
            rw [Arena.positionalToStrategy_apply] at h1
            simpa only [s, ih, ↓reduceDIte] using h1
          subst hbe
          exact ⟨u, ih, rfl⟩
        | tuple X =>
          cases b with
          | elem _ => exact False.elim he
          | tuple _ => exact False.elim he
          | pair u' j =>
            obtain ⟨u, hu, rfl⟩ := ih
            exact (hstep_sig u hu j u' he).1
        | pair u j =>
          cases b with
          | elem u' =>
            have hEq : u' = u := he
            subst hEq
            exact ih
          | tuple _ => exact False.elim he
          | pair _ _ => exact False.elim he
    have hn := hinv hist node hpref
    cases node with
    | elem u =>
      rw [Arena.positionalToStrategy_apply]
      simp only [s, hn, ↓reduceDIte, fixpointGame_edge_elem_tuple]
      exact hpre u hn
    | tuple _ => rw [fixpointGame_owner_tuple] at hown; cases hown
    | pair _ _ => rw [fixpointGame_owner_pair] at hown; cases hown
  · intro π hplay h0 hcomp
    rw [Arena.isCompatible_iff] at hcomp
    obtain ⟨u, X, idx, hu0, htri⟩ := fixpointGame_play_tripartite f hplay h0
    have hinv : ∀ r, ∃ hu : (ρ (u r)).val < T.leaves.length,
        X r = progressTuple T ρ ⟨(ρ (u r)).val, hu⟩ := by
      intro r
      induction r with
      | zero =>
        have hlt : (ρ (u 0)).val < T.leaves.length := hu0.symm ▸ hu₀
        refine ⟨hlt, ?_⟩
        have hc := hcomp 0 (by rw [(htri 0).1, fixpointGame_owner_elem])
        rw [(htri 0).1, (htri 0).2.1, Arena.positionalToStrategy_apply] at hc
        simp only [s, hlt, ↓reduceDIte] at hc
        exact FixpointGameNode.tuple.inj hc
      | succ r ih =>
        obtain ⟨hr, hXr⟩ := ih
        have hmem := (htri r).2.2.2.2
        rw [hXr] at hmem
        have hlt1 : (ρ (u (r + 1))).val < T.leaves.length := (hstep_sig (u r) hr (idx r) _ hmem).1
        refine ⟨hlt1, ?_⟩
        have hc := hcomp (3 * (r + 1)) (by rw [(htri (r + 1)).1, fixpointGame_owner_elem])
        rw [(htri (r + 1)).1, (htri (r + 1)).2.1, Arena.positionalToStrategy_apply] at hc
        simp only [s, hlt1, ↓reduceDIte] at hc
        exact FixpointGameNode.tuple.inj hc
    have htri' : ∀ r, π (3 * r) = .elem (u r) ∧ π (3 * r + 1) = .tuple (X r) ∧
        π (3 * r + 2) = .pair (u (r + 1)) (idx r) :=
      fun r ↦ ⟨(htri r).1, (htri r).2.1, (htri r).2.2.1⟩
    obtain ⟨p, hev, hinf, hmax⟩ := parity_of_ordSig_descent (sig := sig) (u := u) (idx := idx)
      (fun r hodd ↦ by
        obtain ⟨hr, hXr⟩ := hinv r
        have hmem := (htri r).2.2.2.2
        rw [hXr] at hmem
        exact (hstep_sig (u r) hr (idx r) (u (r + 1)) hmem).2.1 hodd)
      (fun r hev ↦ by
        obtain ⟨hr, hXr⟩ := hinv r
        have hmem := (htri r).2.2.2.2
        rw [hXr] at hmem
        exact (hstep_sig (u r) hr (idx r) (u (r + 1)) hmem).2.2 hev)
    have hp1 : 1 ≤ p := by
      obtain ⟨r, _, hr⟩ := Filter.frequently_atTop.mp hinf 0
      omega
    rw [ParityGame.objective_iff]
    refine ⟨p, hev, (fixpointGame_frequently_prio_iff f htri' hp1).mpr hinf, ?_⟩
    intro q hq hfq
    exact hmax q hq ((fixpointGame_frequently_prio_iff f htri' (by omega)).mp hfq)

/-- **Correctness of the universal-tree oracle solver**: for any monotone
`f : (Fin (2 * h) → Set U) →o Set U` on a finite type `U` of cardinality `m = Fintype.card U`,
running `solveNestedFixpointWithTree` with `universalTree m h` computes `evalFixpoint f`
exactly. -/
theorem run_solveNestedFixpointWithTree_universalTree {U : Type u} [Fintype U] {h : ℕ}
    (f : (Fin (2 * h) → Set U) →o Set U) :
    (solveNestedFixpointWithTree (U := U) (universalTree (Fintype.card U) h)).run f =
      evalFixpoint f := by
  classical
  let m := Fintype.card U
  let T := universalTree m h
  unfold solveNestedFixpointWithTree
  rw [OracleComp.run_map]
  have hpot0 :
      measurePotential T (fun _ : U ↦ (⟨0, Nat.zero_lt_succ _⟩ : Fin (T.leaves.length + 1))) = 0 :=
    by simp [measurePotential]
  have hspec := liftLoop_spec (U := U) T f (Fintype.card U * T.leaves.length + 1)
    (fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩) (by rw [hpot0]; omega)
  obtain ⟨_, hpre_fin, hmin_fin⟩ := hspec
  let ρFin := (liftLoop T (Fintype.card U * T.leaves.length + 1)
    (fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩)).run f
  ext u
  change (ρFin u).val < T.leaves.length ↔ u ∈ evalFixpoint f
  constructor
  · exact mem_evalFixpoint_of_isProgressPreFixed T f hpre_fin
  · intro hu
    -- Embed the canonical ordinal signatures of `evalFixpoint f` into `T.leaves`.
    let evenSig (x : U) : Fin h → Ordinal.{u} := fun r ↦ ordSig f x ⟨2 * r.val, by omega⟩
    let S : Finset (Fin h → Ordinal.{u}) :=
      ((Finset.univ : Finset U).filter (· ∈ evalFixpoint f)).image evenSig
    have hScard : S.card ≤ m :=
      Finset.card_image_le.trans <| (Finset.card_filter_le _ _).trans (by simp [m])
    obtain ⟨φ, hφ_mem, hφ_ord⟩ := exists_universalTree_embedding h m S hScard
    have hidx_ex :
        ∀ x ∈ evalFixpoint f, ∃ i : Fin T.leaves.length, T.leaves[i.val] = φ (evenSig x) := by
      intro x hx
      have hmem := hφ_mem (evenSig x)
        (Finset.mem_image_of_mem evenSig (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨i, hi⟩, heq⟩
    let ρStar : U → Fin (T.leaves.length + 1) := fun x ↦
      if hx : x ∈ evalFixpoint f then
        (Classical.choose (hidx_ex x hx)).castSucc
      else Fin.last T.leaves.length
    have hρStar_lt : ∀ x (hx : x ∈ evalFixpoint f), (ρStar x).val < T.leaves.length := fun x hx ↦ by
      simp only [ρStar, hx, ↓reduceDIte, Fin.val_castSucc]
      exact (Classical.choose (hidx_ex x hx)).isLt
    have hρStar_leaf : ∀ x (hx : x ∈ evalFixpoint f),
        T.leaves[(ρStar x).val]'(hρStar_lt x hx) = φ (evenSig x) := fun x hx ↦ by
      have h1 : (ρStar x).val = (Classical.choose (hidx_ex x hx)).val := by
        simp only [ρStar, hx, ↓reduceDIte, Fin.val_castSucc]
      simp_rw [h1]
      exact Classical.choose_spec (hidx_ex x hx)
    have hpreStar : IsProgressPreFixed T f ρStar := by
      intro x hxlt
      have hx : x ∈ evalFixpoint f := by
        by_contra hnot
        have : (ρStar x).val = T.leaves.length := by simp [ρStar, hnot]
        omega
      have hsub : ordWitnessTuple f x ≤ progressTuple T ρStar ⟨(ρStar x).val, hxlt⟩ := by
        intro j y hy
        obtain ⟨hy_mem, hle_ord, hlt_ord⟩ := (ordSig_spec f hx).2 j y hy
        have hy_lt : (ρStar y).val < T.leaves.length := hρStar_lt y hy_mem
        have hxS : evenSig x ∈ S :=
          Finset.mem_image_of_mem evenSig (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
        have hyS : evenSig y ∈ S :=
          Finset.mem_image_of_mem evenSig (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_mem⟩)
        have htrans_lt : ∀ {r : Fin h},
            (∃ q : Fin h, r ≤ q ∧ evenSig y q < evenSig x q ∧
              ∀ s : Fin h, q < s → evenSig y s = evenSig x s) →
            NatTruncLexLt r T.leaves[(ρStar y).val] T.leaves[(ρStar x).val] := by
          rintro r ⟨q, hrq, hqlt, hqag⟩
          rw [hρStar_leaf y hy_mem, hρStar_leaf x hx]
          refine ⟨q, hrq, (hφ_ord _ hyS _ hxS q hqag).2 hqlt, fun s hs ↦ ?_⟩
          exact (hφ_ord _ hyS _ hxS s fun t ht ↦ hqag t (hs.trans ht)).1 (hqag s hs)
        have htrans_eq : ∀ {r : Fin h},
            (∀ s : Fin h, r ≤ s → evenSig y s = evenSig x s) →
            ∀ s : Fin h, r ≤ s → T.leaves[(ρStar y).val] s = T.leaves[(ρStar x).val] s := by
          intro r heq s hs
          rw [hρStar_leaf y hy_mem, hρStar_leaf x hx]
          exact (hφ_ord _ hyS _ hxS s fun t ht ↦ heq t (hs.trans ht.le)).1 (heq s hs)
        dsimp only [progressTuple]
        split_ifs with hevj hnext
        · refine ⟨hy_lt, htrans_lt ?_⟩
          obtain ⟨q, hqj, hqlt, hqag⟩ := truncLexLt_iff.mp (hlt_ord hevj)
          have hqev : Even q.val := by
            by_contra hodd
            have hodd' : Odd q.val := Nat.not_even_iff_odd.mp hodd
            rw [ordSig_odd_eq_zero f y q hodd', ordSig_odd_eq_zero f x q hodd'] at hqlt
            exact lt_irrefl _ hqlt
          refine ⟨⟨q.val / 2, by omega⟩,
            Fin.le_def.mpr (by have := Fin.le_def.mp hqj; dsimp; omega), ?_, ?_⟩
          · have h2 : (⟨2 * (q.val / 2), by omega⟩ : Fin (2 * h)) = q := by
              obtain ⟨a, ha⟩ := hqev; exact Fin.ext (by dsimp; omega)
            simpa only [evenSig, h2] using hqlt
          · intro s hs
            have hqs : q < ⟨2 * s.val, by omega⟩ := by
              rw [Fin.lt_def] at hs ⊢; dsimp at hs ⊢; obtain ⟨a, ha⟩ := hqev; omega
            exact hqag ⟨2 * s.val, by omega⟩ hqs
        · refine ⟨hy_lt, ?_⟩
          have hoddj : Odd j.val := Nat.not_even_iff_odd.mp hevj
          rcases truncLexLe_iff.mp (hle_ord hoddj) with heq | hlt
          · left
            refine htrans_eq fun s hs ↦ ?_
            have hjs : j ≤ ⟨2 * s.val, by omega⟩ := by
              rw [Fin.le_def] at hs ⊢; dsimp at hs ⊢; obtain ⟨a, ha⟩ := hoddj; omega
            exact heq ⟨2 * s.val, by omega⟩ hjs
          · obtain ⟨q, hqj, hqlt, hqag⟩ := truncLexLt_iff.mp hlt
            have hqev : Even q.val := by
              by_contra hodd
              have hodd' : Odd q.val := Nat.not_even_iff_odd.mp hodd
              rw [ordSig_odd_eq_zero f y q hodd', ordSig_odd_eq_zero f x q hodd'] at hqlt
              exact lt_irrefl _ hqlt
            right
            refine htrans_lt ⟨⟨q.val / 2, by omega⟩,
              Fin.le_def.mpr (by
                have := Fin.le_def.mp hqj
                obtain ⟨a, ha⟩ := hoddj
                obtain ⟨b, hb⟩ := hqev
                dsimp; omega), ?_, ?_⟩
            · have h2 : (⟨2 * (q.val / 2), by omega⟩ : Fin (2 * h)) = q := by
                obtain ⟨a, ha⟩ := hqev; exact Fin.ext (by dsimp; omega)
              simpa only [evenSig, h2] using hqlt
            · intro s hs
              have hqs : q < ⟨2 * s.val, by omega⟩ := by
                rw [Fin.lt_def] at hs ⊢; dsimp at hs ⊢; obtain ⟨a, ha⟩ := hqev; omega
              exact hqag ⟨2 * s.val, by omega⟩ hqs
        · exact hy_lt
      exact f.monotone hsub (ordSig_spec f hx).1
    have hle := hmin_fin ρStar hpreStar (fun _ ↦ Fin.le_def.mpr (Nat.zero_le _)) u
    exact lt_of_le_of_lt hle (hρStar_lt u hu)

/-- Exact oracle-query upper bound for `solveNestedFixpointWithTree` on any ordered tree `T`:
at most `m² · |L(T)| + m` queries, where `m = Fintype.card U`. -/
theorem queries_solveNestedFixpointWithTree_le {U : Type u} [Fintype U] {h : ℕ} (T : OrderedTree h)
    (f : (Fin (2 * h) → Set U) →o Set U) :
    (solveNestedFixpointWithTree (U := U) T).queries f ≤
      Fintype.card U ^ 2 * T.numLeaves + Fintype.card U := by
  unfold solveNestedFixpointWithTree
  rw [OracleComp.queries_map]
  have hpot0 :
      measurePotential T (fun _ : U ↦ (⟨0, Nat.zero_lt_succ _⟩ : Fin (T.leaves.length + 1))) = 0 :=
    by simp [measurePotential]
  have hspec := (liftLoop_spec (U := U) T f (Fintype.card U * T.leaves.length + 1)
    (fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩) (by rw [hpot0]; omega)).1
  rw [hpot0, Nat.sub_zero] at hspec
  have hEq : (Fintype.card U * T.leaves.length + 1) * Fintype.card U =
      Fintype.card U ^ 2 * T.numLeaves + Fintype.card U := by
    rw [OrderedTree.length_leaves]
    ring
  exact hspec.trans_eq hEq

end Papers.arxiv_2404_13687
