module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiran Lyu, Raghavendra Sridharamurthy,
   Jeff M. Phillips, Bei Wang, "Fast Comparative Analysis of Merge Trees Using Locality
   Sensitive Hashing", arXiv:2409.08519, https://arxiv.org/abs/2409.08519, DOI:
   https://doi.org/10.1109/TVCG.2024.3456383. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08519.LSH
public import Papers.arxiv_2409_08519.MergeTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subpath Signatures, Modified DFS (`SS-VISIT`), and Subpath LSH (`s_S` / `d_S`)

This module formalizes Section 4.1 (`main.tex:357-386`), Section 4.3 (`main.tex:444-446`), and
Appendix A Algorithms 3 and 4 (`main.tex:940-982`) of Lyu, Sridharamurthy, Phillips, and Wang
(`arXiv:2409.08519`):

1. **Dummy-node chain padding (`padTree`)** (`main.tex:360, 972-973`): prepending `t - 1` distinct
   dummy nodes `d₁, ..., d_{t-1}` above the root of `T` so that every original vertex of `T`
   generates a root-directed subpath of exact length `t` (even when `|V(T)| = 1`).
2. **Declarative subpath multiset (`subpathMultiset`) and modified DFS (`ssVisit` / `ssAlgorithm`)**
   implementing Algorithms 3 and 4 with explicit stack `S`, `POP-PUSH(t, t - 1)`, and `REVERSE`,
   together with a full proof of exact equivalence `ssAlgorithm T t = subpathMultiset T t`.
3. **Exact `O(n · t)` runtime analysis** (`main.tex:383-385`): exact primitive stack/reversal
   operation count `ssAlgorithmSteps T t = T.size * (3 * t) + 2 * (t - 1) ≤ 5 * (T.size * t)`.
4. **Subpath LSH similarity `s_S` and distance `d_S = 1 - s_S`** (both set-support and
   multiset-exact via `bagToFinset`), proved via `Cslib.Probability.collisionProb_minHash`,
   `isLocalitySensitive_minHash`, and `orCollisionProb_andHash_minHash`.

## Main definitions

* `Papers.arxiv_2409_08519.SubpathSym`: alphabet `dummy idx | real val` for padded subpaths.
* `Papers.arxiv_2409_08519.padTree`: prepending `t - 1` dummy nodes to a rooted tree.
* `Papers.arxiv_2409_08519.subpathMultiset` and `Papers.arxiv_2409_08519.subpathFinset`:
  padded length-`t` subpath signature as a multiset and as a finite set.
* `Papers.arxiv_2409_08519.popPush`, `Papers.arxiv_2409_08519.ssVisit`, and
  `Papers.arxiv_2409_08519.ssAlgorithm`: operational modified DFS (Algorithms 3 & 4).
* `Papers.arxiv_2409_08519.subpathSim`, `Papers.arxiv_2409_08519.subpathDist`,
  `Papers.arxiv_2409_08519.subpathBagSim`, `Papers.arxiv_2409_08519.subpathBagDist`.

## Main results

* `Papers.arxiv_2409_08519.card_subpathMultiset` and
  `Papers.arxiv_2409_08519.length_mem_subpathMultiset`: every tree of size `n` yields exactly
  `n` subpaths, each of exact length `t`.
* `Papers.arxiv_2409_08519.ssAlgorithm_eq_subpathMultiset`: correctness of Algorithms 3 & 4.
* `Papers.arxiv_2409_08519.ssAlgorithmSteps_le`: `O(n · t)` linear-time complexity bound.
* `Papers.arxiv_2409_08519.collisionProb_minHash_subpathFinset`,
  `Papers.arxiv_2409_08519.collisionProb_minHash_subpathMultiset`, and
  `Papers.arxiv_2409_08519.orCollisionProb_banded_subpathFinset`: MinHash and banded LSH laws.
-/

public section

namespace Papers.arxiv_2409_08519

open Cslib.Probability

/-! ### Dummy-Node Padding and Declarative Subpath Multiset -/

/-- Symbols appearing along padded subpaths: either one of the `t - 1` dummy prefix nodes
`d₁, ..., d_{t-1}` (`main.tex:360, 972`) or an original vertex label from `α`. -/
inductive SubpathSym (α : Type*) : Type _
  | dummy (idx : ℕ) : SubpathSym α
  | real (val : α) : SubpathSym α
  deriving DecidableEq

section DeclarativeSubpaths

variable {α : Type*}

/-- The dummy ancestor chain `[d₁, ..., d_{t-1}]` of length `t - 1` leading to the root of `T`
(`main.tex:360, 972`). -/
def dummyPrefix (t : ℕ) : List (SubpathSym α) :=
  (List.range (t - 1)).map fun i => .dummy (i + 1)

/-- Length of `dummyPrefix t` is `t - 1`. -/
@[simp]
theorem length_dummyPrefix (t : ℕ) : (dummyPrefix (α := α) t).length = t - 1 := by
  simp [dummyPrefix]

/-- Prepend a chain of `k` dummy nodes numbered `start, start + 1, ..., start + k - 1` above `T`. -/
def prependDummiesAux (start : ℕ) : ℕ → LabeledTree α → LabeledTree (SubpathSym α)
  | 0, T => T.map SubpathSym.real
  | k + 1, T => .node (.dummy start) [prependDummiesAux (start + 1) k T]

/-- `ConcatenateDummyNodes(D, T)` from Algorithm 4 (`main.tex:972-973`): prepends `t - 1` dummy
nodes `d₁, ..., d_{t-1}` above the root of `T`. -/
def padTree (t : ℕ) (T : LabeledTree α) : LabeledTree (SubpathSym α) :=
  prependDummiesAux 1 (t - 1) T

/-- Prepending `k` dummy nodes increases tree size by `k`. -/
theorem size_prependDummiesAux (start k : ℕ) (T : LabeledTree α) :
    (prependDummiesAux start k T).size = k + T.size := by
  induction k generalizing start with
  | zero =>
    simp [prependDummiesAux, LabeledTree.size_map]
  | succ k ih =>
    rw [prependDummiesAux, LabeledTree.size_node]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
    omega

/-- `padTree t T` has exactly `(t - 1) + T.size` vertices. -/
theorem size_padTree (t : ℕ) (T : LabeledTree α) :
    (padTree t T).size = (t - 1) + T.size :=
  size_prependDummiesAux 1 (t - 1) T

/-- The length-`t` root-directed subpath ending at vertex label `x` with root-to-parent ancestor
label list `anc`. -/
def subpathOfAnc (t : ℕ) (anc : List (SubpathSym α)) (x : α) : List (SubpathSym α) :=
  let full := anc ++ [.real x]
  full.drop (full.length - t)

/-- Whenever `anc` has at least `t - 1` entries, `subpathOfAnc t anc x` has exact length `t`. -/
theorem length_subpathOfAnc {t : ℕ} {anc : List (SubpathSym α)} (hanc : t - 1 ≤ anc.length)
    (x : α) : (subpathOfAnc t anc x).length = t := by
  simp only [subpathOfAnc, List.length_drop, List.length_append, List.length_singleton]
  omega

/-- For `t ≥ 1`, the final symbol of `subpathOfAnc t anc x` is `some (SubpathSym.real x)`. -/
theorem getLast?_subpathOfAnc {t : ℕ} (ht : 1 ≤ t) (anc : List (SubpathSym α)) (x : α) :
    (subpathOfAnc t anc x).getLast? = some (SubpathSym.real x) := by
  simp only [subpathOfAnc]
  have hlt : (anc ++ [SubpathSym.real x]).length - t < (anc ++ [SubpathSym.real x]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hnot : ¬ (anc ++ [SubpathSym.real x]).length ≤ (anc ++ [SubpathSym.real x]).length - t := by
    omega
  rw [List.getLast?_drop]
  simp only [hnot, ↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton]

/-- Recursive helper computing the multiset of all length-`t` subpaths in subtree `T` given
ancestor prefix `anc`. -/
def subpathMultisetAux (t : ℕ) (anc : List (SubpathSym α)) :
    LabeledTree α → Multiset (List (SubpathSym α))
  | .node x cs => subpathOfAnc t anc x ::ₘ subpathMultisetList t (anc ++ [.real x]) cs
where
  /-- Sum of subpath multisets over a list of sibling subtrees. -/
  subpathMultisetList (t : ℕ) (anc : List (SubpathSym α)) :
      List (LabeledTree α) → Multiset (List (SubpathSym α))
    | [] => 0
    | c :: cs => subpathMultisetAux t anc c + subpathMultisetList t anc cs

/-- `subpathMultisetAux` equation at a node. -/
theorem subpathMultisetAux_node (t : ℕ) (anc : List (SubpathSym α)) (x : α)
    (cs : List (LabeledTree α)) :
    subpathMultisetAux t anc (.node x cs) =
      subpathOfAnc t anc x ::ₘ (cs.map (subpathMultisetAux t (anc ++ [.real x]))).sum := by
  suffices h : ∀ (l : List (LabeledTree α)) (a : List (SubpathSym α)),
      subpathMultisetAux.subpathMultisetList t a l = (l.map (subpathMultisetAux t a)).sum by
    rw [subpathMultisetAux, h]
  intro l a
  induction l with
  | nil => rfl
  | cons c cs ih => simp [subpathMultisetAux.subpathMultisetList, ih]

/-- The multiset `SP` of all length-`t` padded subpaths of a labeled tree `T`
(`main.tex:359-362, 970`). -/
def subpathMultiset (T : LabeledTree α) (t : ℕ) : Multiset (List (SubpathSym α)) :=
  subpathMultisetAux t (dummyPrefix t) T

/-- The underlying finite set of distinct length-`t` padded subpaths of `T` (`main.tex:351`). -/
def subpathFinset [DecidableEq α] (T : LabeledTree α) (t : ℕ) : Finset (List (SubpathSym α)) :=
  (subpathMultiset T t).toFinset

/-- Cardinality of `subpathMultisetAux` equals the vertex count `T.size`. -/
theorem card_subpathMultisetAux (t : ℕ) (anc : List (SubpathSym α)) (T : LabeledTree α) :
    (subpathMultisetAux t anc T).card = T.size := by
  cases T with
  | node x cs =>
    rw [subpathMultisetAux_node, LabeledTree.size_node, Multiset.card_cons]
    have hsum : ∀ l : List (LabeledTree α),
        (∀ c ∈ l, (subpathMultisetAux t (anc ++ [SubpathSym.real x]) c).card = c.size) →
        (l.map (subpathMultisetAux t (anc ++ [SubpathSym.real x]))).sum.card =
          (l.map LabeledTree.size).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, Multiset.card_add]
        rw [h a (List.mem_cons_self ..), ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    rw [hsum cs fun c _ => card_subpathMultisetAux t (anc ++ [.real x]) c]
    omega
termination_by sizeOf T

/-- Every labeled tree `T` generates exactly `|V(T)|` padded length-`t` subpaths
(`main.tex:359-362`). -/
theorem card_subpathMultiset (T : LabeledTree α) (t : ℕ) :
    (subpathMultiset T t).card = T.size :=
  card_subpathMultisetAux t (dummyPrefix t) T

/-- Every subpath in `subpathMultisetAux t anc T` has exact length `t` whenever
`t - 1 ≤ anc.length`. -/
theorem length_mem_subpathMultisetAux {t : ℕ} {anc : List (SubpathSym α)}
    (hanc : t - 1 ≤ anc.length) {T : LabeledTree α} {sp : List (SubpathSym α)}
    (hsp : sp ∈ subpathMultisetAux t anc T) : sp.length = t := by
  cases T with
  | node x cs =>
    rw [subpathMultisetAux_node, Multiset.mem_cons] at hsp
    rcases hsp with rfl | hmem
    · exact length_subpathOfAnc hanc x
    · have hanc' : t - 1 ≤ (anc ++ [SubpathSym.real x]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hlist : ∀ l : List (LabeledTree α),
          (∀ c ∈ l, ∀ s ∈ subpathMultisetAux t (anc ++ [SubpathSym.real x]) c, s.length = t) →
          ∀ s ∈ (l.map (subpathMultisetAux t (anc ++ [SubpathSym.real x]))).sum, s.length = t := by
        intro l
        induction l with
        | nil => intro _ s hs; simp at hs
        | cons a as ih =>
          intro h s hs
          simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hs
          rcases hs with hsa | hsas
          · exact h a (List.mem_cons_self ..) s hsa
          · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) s hsas
      exact hlist cs (fun c _ s hs => length_mem_subpathMultisetAux hanc' hs) sp hmem
termination_by sizeOf T

/-- **Uniform subpath length** (`main.tex:360`): every subpath in `subpathMultiset T t` has exact
length `t`, even when `T` consists of a single node. -/
theorem length_mem_subpathMultiset {T : LabeledTree α} {t : ℕ} {sp : List (SubpathSym α)}
    (hsp : sp ∈ subpathMultiset T t) : sp.length = t :=
  length_mem_subpathMultisetAux (by simp) hsp

/-- Mapping `List.getLast?` over `subpathMultisetAux` recovers all node labels of `T`. -/
theorem map_getLast?_subpathMultisetAux {t : ℕ} (ht : 1 ≤ t) (anc : List (SubpathSym α))
    (T : LabeledTree α) :
    (subpathMultisetAux t anc T).map List.getLast? =
      T.allLabels.map (fun x => some (SubpathSym.real x)) := by
  cases T with
  | node x cs =>
    rw [subpathMultisetAux_node, LabeledTree.allLabels_node, Multiset.map_cons,
      Multiset.map_cons, getLast?_subpathOfAnc ht anc x]
    congr 1
    have hlist : ∀ l : List (LabeledTree α),
        (∀ c ∈ l, (subpathMultisetAux t (anc ++ [.real x]) c).map List.getLast? =
          c.allLabels.map (fun y => some (SubpathSym.real y))) →
        (l.map (subpathMultisetAux t (anc ++ [.real x]))).sum.map List.getLast? =
          (l.map LabeledTree.allLabels).sum.map (fun y => some (SubpathSym.real y)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, Multiset.map_add]
        rw [h a (List.mem_cons_self ..), ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    exact hlist cs fun c _ => map_getLast?_subpathMultisetAux ht (anc ++ [.real x]) c
termination_by sizeOf T

/-- For `t ≥ 1`, equal padded subpath multisets imply equal vertex-label multisets. -/
theorem allLabels_eq_of_subpathMultiset_eq {T₁ T₂ : LabeledTree α} {t : ℕ} (ht : 1 ≤ t)
    (h : subpathMultiset T₁ t = subpathMultiset T₂ t) : T₁.allLabels = T₂.allLabels := by
  have hmap := congrArg (Multiset.map List.getLast?) h
  rw [subpathMultiset, subpathMultiset, map_getLast?_subpathMultisetAux ht,
    map_getLast?_subpathMultisetAux ht] at hmap
  have hinj : Function.Injective (fun x : α => some (SubpathSym.real x)) := by
    intro a b hab
    injection hab with hab'
    injection hab'
  exact Multiset.map_injective hinj hmap

/-- Equal padded subpath multisets imply equal tree sizes. -/
theorem size_eq_of_subpathMultiset_eq {T₁ T₂ : LabeledTree α} {t : ℕ}
    (h : subpathMultiset T₁ t = subpathMultiset T₂ t) : T₁.size = T₂.size := by
  rw [← card_subpathMultiset T₁ t, ← card_subpathMultiset T₂ t, h]

/-- Count of real (non-dummy) symbols in a subpath. -/
def realCount (sp : List (SubpathSym α)) : ℕ :=
  sp.countP fun s => match s with | .dummy _ => false | .real _ => true

/-- Helper: every subpath in `subpathMultisetAux t anc T` has strictly more real symbols than
`subpathOfAnc t anc` when `anc` already ends with at least one real symbol. -/
private theorem head?_ne_dummy_one_of_len_ge {t : ℕ} (ht : 2 ≤ t)
    {anc : List (SubpathSym α)} (hanc_len : t ≤ anc.length)
    (hdrop : ∀ i : ℕ, (anc.drop 1)[i]? ≠ some (SubpathSym.dummy 1)) (x : α) :
    (subpathOfAnc t anc x).head? ≠ some (SubpathSym.dummy 1) := by
  simp only [subpathOfAnc]
  have hpos : 1 ≤ (anc ++ [SubpathSym.real x]).length - t := by
    simp only [List.length_append, List.length_singleton]
    omega
  set k := (anc ++ [SubpathSym.real x]).length - t
  have hk_lt : k < (anc ++ [SubpathSym.real x]).length := by
    simp only [k, List.length_append, List.length_singleton]
    omega
  rw [List.head?_drop]
  by_cases hka : k < anc.length
  · rw [List.getElem?_append_left hka]
    have h1 : (anc.drop 1)[k - 1]? = anc[k]? := by
      rw [List.getElem?_drop]
      congr 1
      omega
    rw [← h1]
    exact hdrop (k - 1)
  · have hkeq : k = anc.length := by
      have hlen : (anc ++ [SubpathSym.real x]).length = anc.length + 1 := by simp
      have hk' : k = anc.length + 1 - t := by simp only [k, hlen]
      omega
    rw [hkeq, List.getElem?_append_right le_rfl]
    simp

/-- Helper: in `subpathMultisetAux t anc T` with `anc = dummyPrefix t ++ realTail` and
`realTail` nonempty (all real symbols), no subpath starts with `.dummy 1`. -/
private theorem head?_ne_dummy_one_in_subtree {t : ℕ} (ht : 2 ≤ t)
    {anc : List (SubpathSym α)} (hanc_len : t ≤ anc.length)
    (hdrop : ∀ i : ℕ, (anc.drop 1)[i]? ≠ some (SubpathSym.dummy 1))
    {T : LabeledTree α} {sp : List (SubpathSym α)}
    (hsp : sp ∈ subpathMultisetAux t anc T) :
    sp.head? ≠ some (SubpathSym.dummy 1) := by
  cases T with
  | node x cs =>
    rw [subpathMultisetAux_node, Multiset.mem_cons] at hsp
    rcases hsp with rfl | hmem
    · exact head?_ne_dummy_one_of_len_ge ht hanc_len hdrop x
    · have hanc_len' : t ≤ (anc ++ [SubpathSym.real x]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hdrop' : ∀ i : ℕ,
          ((anc ++ [SubpathSym.real x]).drop 1)[i]? ≠ some (SubpathSym.dummy 1) := by
        intro i
        rw [List.drop_append_of_le_length (by omega : 1 ≤ anc.length)]
        by_cases hi : i < (anc.drop 1).length
        · rw [List.getElem?_append_left hi]
          exact hdrop i
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)]
          cases hidx : i - (anc.drop 1).length with
          | zero => simp
          | succ m => simp
      have hlist : ∀ l : List (LabeledTree α),
          (∀ c ∈ l, ∀ s ∈ subpathMultisetAux t (anc ++ [SubpathSym.real x]) c,
            s.head? ≠ some (SubpathSym.dummy 1)) →
          ∀ s ∈ (l.map (subpathMultisetAux t (anc ++ [SubpathSym.real x]))).sum,
            s.head? ≠ some (SubpathSym.dummy 1) := by
        intro l
        induction l with
        | nil => intro _ s hs; simp at hs
        | cons a as ih =>
          intro h s hs
          simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hs
          rcases hs with hsa | hsas
          · exact h a (List.mem_cons_self ..) s hsa
          · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) s hsas
      exact hlist cs (fun c _ s hs => head?_ne_dummy_one_in_subtree ht hanc_len' hdrop' hs)
        sp hmem
termination_by sizeOf T

/-- For `t ≥ 2`, the unique subpath starting with `dummy 1` is
`dummyPrefix t ++ [.real T.rootLabel]`, so equal padded subpath multisets force equal root
labels. -/
theorem rootLabel_eq_of_subpathMultiset_eq {T₁ T₂ : LabeledTree α} {t : ℕ} (ht : 2 ≤ t)
    (h : subpathMultiset T₁ t = subpathMultiset T₂ t) : T₁.rootLabel = T₂.rootLabel := by
  have hmem₁ : dummyPrefix t ++ [SubpathSym.real T₁.rootLabel] ∈ subpathMultiset T₁ t := by
    cases T₁ with
    | node x cs =>
      rw [subpathMultiset, subpathMultisetAux_node, Multiset.mem_cons]
      left
      simp only [subpathOfAnc, List.length_append, length_dummyPrefix, List.length_singleton]
      have hsub : t - 1 + 1 - t = 0 := by omega
      rw [hsub, List.drop_zero]
      rfl
  rw [h] at hmem₁
  cases T₂ with
  | node y cs₂ =>
    rw [subpathMultiset, subpathMultisetAux_node, Multiset.mem_cons] at hmem₁
    rcases hmem₁ with hroot | hchild
    · simp only [subpathOfAnc, List.length_append, length_dummyPrefix,
        List.length_singleton] at hroot
      have hsub : t - 1 + 1 - t = 0 := by omega
      rw [hsub, List.drop_zero] at hroot
      have hlast := congrArg List.getLast? hroot
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hlast
      injection hlast with hlast'
      injection hlast'
    · exfalso
      have hhead : (dummyPrefix t ++ [SubpathSym.real T₁.rootLabel]).head? =
          some (SubpathSym.dummy 1) := by
        have ht1 : 0 < t - 1 := by omega
        obtain ⟨k, hk⟩ : ∃ k, t - 1 = k + 1 := ⟨t - 2, by omega⟩
        simp [dummyPrefix, hk, List.range_succ_eq_map]
      have hanc_len : t ≤ (dummyPrefix (α := α) t ++ [SubpathSym.real y]).length := by
        simp only [List.length_append, length_dummyPrefix, List.length_singleton]
        omega
      have hdrop : ∀ i : ℕ, ((dummyPrefix (α := α) t ++ [SubpathSym.real y]).drop 1)[i]? ≠
          some (SubpathSym.dummy 1) := by
        intro i
        rw [List.drop_append_of_le_length (by simp; omega)]
        by_cases hi : i < ((dummyPrefix (α := α) t).drop 1).length
        · rw [List.getElem?_append_left hi, List.getElem?_drop]
          simp only [dummyPrefix, List.getElem?_map]
          have hlt : 1 + i < (List.range (t - 1)).length := by
            simp only [List.length_drop, length_dummyPrefix] at hi
            simp only [List.length_range]
            omega
          rw [List.getElem?_eq_getElem hlt, List.getElem_range]
          simp only [Option.map_some, ne_eq, Option.some.injEq, SubpathSym.dummy.injEq]
          omega
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)]
          cases i - ((dummyPrefix (α := α) t).drop 1).length <;> simp
      have hlist : ∀ l : List (LabeledTree α),
          (∀ c ∈ l, ∀ s ∈ subpathMultisetAux t (dummyPrefix t ++ [.real y]) c,
            s.head? ≠ some (SubpathSym.dummy 1)) →
          ∀ s ∈ (l.map (subpathMultisetAux t (dummyPrefix t ++ [.real y]))).sum,
            s.head? ≠ some (SubpathSym.dummy 1) := by
        intro l
        induction l with
        | nil => intro _ s hs; simp at hs
        | cons a as ih =>
          intro h' s hs
          simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hs
          rcases hs with hsa | hsas
          · exact h' a (List.mem_cons_self ..) s hsa
          · exact ih (fun c hc => h' c (List.mem_cons_of_mem _ hc)) s hsas
      exact hlist cs₂ (fun c _ s hs => head?_ne_dummy_one_in_subtree ht hanc_len hdrop hs)
        _ hchild hhead

/-- Extract the root-to-node label list along a valid address `p` in `T`. -/
def pathLabels : LabeledTree α → List ℕ → List α
  | .node x _, [] => [x]
  | .node x cs, i :: rest =>
    match cs[i]? with
    | some c => x :: pathLabels c rest
    | none => [x]

/-- `pathLabels` at the root address `[]` is the singleton root label. -/
@[simp]
theorem pathLabels_nil (x : α) (cs : List (LabeledTree α)) :
    pathLabels (.node x cs) [] = [x] := by
  rfl

/-- Step equation for `pathLabels` along a valid child index. -/
theorem pathLabels_cons {x : α} {cs : List (LabeledTree α)} {i : ℕ} {rest : List ℕ}
    {c : LabeledTree α} (hget : cs[i]? = some c) :
    pathLabels (.node x cs) (i :: rest) = x :: pathLabels c rest := by
  simp [pathLabels, hget]

/-- Extract the real (non-dummy) vertex labels from a padded subpath in root-to-node order. -/
def filterReal : List (SubpathSym α) → List α
  | [] => []
  | .dummy _ :: xs => filterReal xs
  | .real a :: xs => a :: filterReal xs

/-- `filterReal` distributes over list concatenation. -/
theorem filterReal_append (xs ys : List (SubpathSym α)) :
    filterReal (xs ++ ys) = filterReal xs ++ filterReal ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | dummy _ => exact ih
    | real a => simp [filterReal, ih]

/-- `filterReal` recovers a real-symbol list. -/
@[simp]
theorem filterReal_map_real (xs : List α) : filterReal (xs.map SubpathSym.real) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [filterReal, ih]

/-- Dropping any prefix of `dummyPrefix t` contains no real labels. -/
theorem filterReal_drop_dummyPrefix (t k : ℕ) :
    filterReal ((dummyPrefix (α := α) t).drop k) = [] := by
  suffices h : ∀ l : List (SubpathSym α), (∀ s ∈ l, ∃ idx, s = .dummy idx) →
      filterReal l = [] by
    refine h _ fun s hs => ?_
    have hmem := List.mem_of_mem_drop hs
    simp only [dummyPrefix, List.mem_map] at hmem
    rcases hmem with ⟨i, _, rfl⟩
    exact ⟨i + 1, rfl⟩
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    obtain ⟨idx, rfl⟩ := h x (List.mem_cons_self ..)
    exact ih fun s hs => h s (List.mem_cons_of_mem _ hs)

/-- For a valid address `p`, `pathLabels T p` has length `p.length + 1`. -/
theorem length_pathLabels {T : LabeledTree α} {p : List ℕ} (hp : T.IsValidPos p) :
    (pathLabels T p).length = p.length + 1 := by
  induction p generalizing T with
  | nil =>
    cases T with
    | node x cs => rfl
  | cons i ps ih =>
    cases T with
    | node x cs =>
      obtain ⟨c, hget, hcval⟩ := LabeledTree.isValidPos_cons_iff.mp hp
      simp only [pathLabels, hget, List.length_cons, ih hcval]

/-- The length-`t` padded subpath ending at valid position `p` in `T`. -/
def subpathAtPos (T : LabeledTree α) (t : ℕ) (p : List ℕ) : List (SubpathSym α) :=
  let full := dummyPrefix t ++ (pathLabels T p).map SubpathSym.real
  full.drop (full.length - t)

/-- Filtering out dummy symbols from `subpathAtPos T t p` yields the length-`min t (p.length + 1)`
suffix of `pathLabels T p`. -/
theorem filterReal_subpathAtPos (T : LabeledTree α) {p : List ℕ}
    (hp : T.IsValidPos p) {t : ℕ} (ht : 1 ≤ t) :
    filterReal (subpathAtPos T t p) = (pathLabels T p).drop (p.length + 1 - t) := by
  unfold subpathAtPos
  dsimp only
  have hlen : (dummyPrefix (α := α) t ++ (pathLabels T p).map SubpathSym.real).length =
      (t - 1) + (p.length + 1) := by
    simp [length_pathLabels hp]
  rw [hlen]
  by_cases hle : p.length + 1 ≤ t
  · have hsub1 : (t - 1) + (p.length + 1) - t = p.length := by omega
    have hsub2 : p.length + 1 - t = 0 := by omega
    rw [hsub1, hsub2, List.drop_zero,
      List.drop_append_of_le_length (by rw [length_dummyPrefix]; omega),
      filterReal_append, filterReal_drop_dummyPrefix, filterReal_map_real, List.nil_append]
  · have hge : t ≤ p.length + 1 := Nat.le_of_not_le hle
    have hsub1 : (t - 1) + (p.length + 1) - t = (t - 1) + (p.length + 1 - t) := by omega
    rw [hsub1, List.drop_append]
    simp only [length_dummyPrefix, Nat.add_sub_cancel_left]
    have hdrop_d : (dummyPrefix (α := α) t).drop ((t - 1) + (p.length + 1 - t)) = [] :=
      List.drop_eq_nil_of_le (by rw [length_dummyPrefix]; omega)
    rw [hdrop_d, List.nil_append, ← List.map_drop, filterReal_map_real]

/-- Explicit child-order invariance of `subpathMultiset`: permuting children of any node yields
the exact same padded subpath multiset. -/
theorem subpathMultiset_node_perm (t : ℕ) (x : α) {cs₁ cs₂ : List (LabeledTree α)}
    (hp : cs₁.Perm cs₂) :
    subpathMultiset (.node x cs₁) t = subpathMultiset (.node x cs₂) t := by
  simp only [subpathMultiset, subpathMultisetAux_node]
  congr 1
  exact (hp.map _).sum_eq

/-- Helper: `subpathAtPos` relative to any ancestor prefix `anc` belongs to `subpathMultisetAux`. -/
private theorem subpathAtPosAux_mem (t : ℕ) (anc : List (SubpathSym α)) (T : LabeledTree α)
    {p : List ℕ} (hp : T.IsValidPos p) :
    (anc ++ (pathLabels T p).map SubpathSym.real).drop
      ((anc ++ (pathLabels T p).map SubpathSym.real).length - t) ∈
      subpathMultisetAux t anc T := by
  induction p generalizing T anc with
  | nil =>
    cases T with
    | node x cs =>
      rw [subpathMultisetAux_node, Multiset.mem_cons]
      left
      simp [pathLabels, subpathOfAnc]
  | cons i ps ih =>
    cases T with
    | node x cs =>
      obtain ⟨c, hget, hcval⟩ := LabeledTree.isValidPos_cons_iff.mp hp
      rw [subpathMultisetAux_node, Multiset.mem_cons]
      right
      have hmem : c ∈ cs := List.mem_of_getElem? hget
      have hrec := ih (anc ++ [SubpathSym.real x]) c hcval
      have hpath : pathLabels (.node x cs) (i :: ps) = x :: pathLabels c ps := by
        simp [pathLabels, hget]
      rw [hpath, List.map_cons]
      have hassoc : anc ++ SubpathSym.real x :: (pathLabels c ps).map SubpathSym.real =
          (anc ++ [SubpathSym.real x]) ++ (pathLabels c ps).map SubpathSym.real := by
        simp
      rw [hassoc]
      have hsum_mem : ∀ l : List (LabeledTree α), c ∈ l →
          ∀ s ∈ subpathMultisetAux t (anc ++ [SubpathSym.real x]) c,
            s ∈ (l.map (subpathMultisetAux t (anc ++ [SubpathSym.real x]))).sum := by
        intro l hcl s hs
        induction l with
        | nil => cases hcl
        | cons a as ih' =>
          simp only [List.mem_cons] at hcl
          simp only [List.map_cons, List.sum_cons, Multiset.mem_add]
          rcases hcl with rfl | htail
          · exact Or.inl hs
          · exact Or.inr (ih' htail)
      exact hsum_mem cs hmem _ hrec

/-- For every valid position `p` in `T`, `subpathAtPos T t p` belongs to `subpathMultiset T t`. -/
theorem subpathAtPos_mem_subpathMultiset {T : LabeledTree α} (t : ℕ) {p : List ℕ}
    (hp : T.IsValidPos p) : subpathAtPos T t p ∈ subpathMultiset T t :=
  subpathAtPosAux_mem t (dummyPrefix t) T hp

/-- Helper converse: every element of `subpathMultisetAux t anc T` arises from a valid address. -/
private theorem exists_validPos_of_mem_subpathMultisetAux (t : ℕ) (anc : List (SubpathSym α))
    (T : LabeledTree α) {sp : List (SubpathSym α)} (hsp : sp ∈ subpathMultisetAux t anc T) :
    ∃ p : List ℕ, T.IsValidPos p ∧
      sp = (anc ++ (pathLabels T p).map SubpathSym.real).drop
        ((anc ++ (pathLabels T p).map SubpathSym.real).length - t) := by
  cases T with
  | node x cs =>
    rw [subpathMultisetAux_node, Multiset.mem_cons] at hsp
    rcases hsp with rfl | hmem
    · exact ⟨[], LabeledTree.isValidPos_nil _, by simp [subpathOfAnc, pathLabels]⟩
    · have hex : ∀ l : List (LabeledTree α),
          ∀ s ∈ (l.map (subpathMultisetAux t (anc ++ [SubpathSym.real x]))).sum,
            ∃ idx : ℕ, ∃ c : LabeledTree α, l[idx]? = some c ∧
              s ∈ subpathMultisetAux t (anc ++ [SubpathSym.real x]) c := by
        intro l
        induction l with
        | nil => intro s hs; simp at hs
        | cons a as ih =>
          intro s hs
          simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hs
          rcases hs with hsa | hsas
          · exact ⟨0, a, rfl, hsa⟩
          · obtain ⟨idx, c, hget, hsc⟩ := ih s hsas
            exact ⟨idx + 1, c, by simpa using hget, hsc⟩
      obtain ⟨idx, c, hget, hsc⟩ := hex cs sp hmem
      have hmemc : c ∈ cs := List.mem_of_getElem? hget
      have hsz : sizeOf c < sizeOf (LabeledTree.node x cs) := by
        have h1 := List.sizeOf_lt_of_mem hmemc
        simp only [LabeledTree.node.sizeOf_spec]
        omega
      obtain ⟨q, hqval, hqeq⟩ :=
        exists_validPos_of_mem_subpathMultisetAux t (anc ++ [SubpathSym.real x]) c hsc
      refine ⟨idx :: q, LabeledTree.isValidPos_cons_iff.mpr ⟨c, hget, hqval⟩, ?_⟩
      have hpath : pathLabels (.node x cs) (idx :: q) = x :: pathLabels c q := by
        simp [pathLabels, hget]
      rw [hpath, List.map_cons]
      simpa [List.append_assoc] using hqeq
termination_by sizeOf T

/-- Every subpath in `subpathMultiset T t` equals `subpathAtPos T t p` for some valid address
`p`. -/
theorem exists_validPos_of_mem_subpathMultiset {T : LabeledTree α} {t : ℕ}
    {sp : List (SubpathSym α)} (hsp : sp ∈ subpathMultiset T t) :
    ∃ p : List ℕ, T.IsValidPos p ∧ sp = subpathAtPos T t p :=
  exists_validPos_of_mem_subpathMultisetAux t (dummyPrefix t) T hsp

end DeclarativeSubpaths

/-! ### Operational Modified DFS (`SS-VISIT`, Algorithms 3 & 4) and `O(n · t)` Runtime -/

section OperationalDFS

variable {α : Type*}

/-- The `POP-PUSH(t, t - 1)` stack operation from Section 4.1 (`main.tex:377, 957`): pops the top
`t` elements from stack `S` (head = top of stack) to form `sp`, and immediately pushes back the
`t - 1` unvisited elements (`popped.tail`). -/
def popPush {β : Type*} (t : ℕ) (S : List β) : List β × List β :=
  let popped := S.take t
  (popped, popped.tail ++ S.drop t)

/-- The popped segment is the top `t` elements of the stack. -/
theorem popPush_fst {β : Type*} (t : ℕ) (S : List β) : (popPush t S).1 = S.take t := by
  rfl

/-- When `t ≥ 1`, `POP-PUSH(t, t - 1)` on a nonempty stack `u :: S` pops `u` and restores `S`. -/
theorem popPush_snd_cons {β : Type*} {t : ℕ} (ht : 1 ≤ t) (u : β) (S : List β) :
    (popPush t (u :: S)).2 = S := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp [popPush]

/-- **Algorithm 3 (`SS-VISIT`, `main.tex:940-961`)**: modified depth-first search traversing the
dummy-padded tree with explicit stack `S` and multiset accumulator `SP`. At each node with stack
depth `≥ t` (i.e., every original node of `T`), executes `POP-PUSH(t, t - 1)` and `REVERSE` and
inserts the subpath into `SP`; at dummy prefix nodes (stack depth `< t`), pops the node. -/
def ssVisit (t : ℕ) : LabeledTree (SubpathSym α) →
    List (SubpathSym α) → Multiset (List (SubpathSym α)) →
    List (SubpathSym α) × Multiset (List (SubpathSym α))
  | .node u cs, S, SP =>
    let (S₁, SP₁) := ssVisitList t cs (u :: S) SP
    if t ≤ S₁.length then
      let (sp, S₂) := popPush t S₁
      (S₂, sp.reverse ::ₘ SP₁)
    else
      (S₁.tail, SP₁)
where
  /-- Sequential DFS traversal over a node's children. -/
  ssVisitList (t : ℕ) : List (LabeledTree (SubpathSym α)) →
      List (SubpathSym α) → Multiset (List (SubpathSym α)) →
      List (SubpathSym α) × Multiset (List (SubpathSym α))
    | [], S, SP => (S, SP)
    | c :: cs, S, SP =>
      let (S', SP') := ssVisit t c S SP
      ssVisitList t cs S' SP'

/-- **Algorithm 4 (`SS Signatures for Merge Trees`, `main.tex:963-982`)**: prepends `t - 1` dummy
nodes to `T` and invokes `SS-VISIT` from the root of `T'` with an empty stack. -/
def ssAlgorithm (T : LabeledTree α) (t : ℕ) : Multiset (List (SubpathSym α)) :=
  (ssVisit t (padTree t T) [] 0).2

/-- Taking the top `t` elements of a reversed list and reversing recovers the length-`t` suffix. -/
private theorem reverse_take_reverse' {β : Type*} (t : ℕ) (L : List β) :
    (L.reverse.take t).reverse = L.drop (L.length - t) := by
  by_cases hle : t ≤ L.length
  · set d := L.drop (L.length - t)
    have h1 : L.reverse = d.reverse ++ (L.take (L.length - t)).reverse := by
      rw [← List.reverse_append, List.take_append_drop]
    have hlen : d.reverse.length = t := by
      rw [List.length_reverse, List.length_drop]
      omega
    rw [h1, List.take_append_of_le_length hlen.ge]
    conv_lhs => rw [← hlen]
    rw [List.take_length, List.reverse_reverse]
  · have hsub : L.length - t = 0 := by omega
    rw [hsub, List.drop_zero, List.take_of_length_le (by rw [List.length_reverse]; omega),
      List.reverse_reverse]

/-- Exact stack-and-multiset invariant for `ssVisit` on any real subtree `T.map .real` when the
stack holds `anc.reverse` with `t - 1 ≤ anc.length`. -/
theorem ssVisit_real_spec {t : ℕ} (ht : 1 ≤ t) {anc : List (SubpathSym α)}
    (hanc : t - 1 ≤ anc.length) (T : LabeledTree α) (SP : Multiset (List (SubpathSym α))) :
    ssVisit t (T.map SubpathSym.real) anc.reverse SP =
      (anc.reverse, subpathMultisetAux t anc T + SP) := by
  cases T with
  | node x cs =>
    rw [LabeledTree.map_node, ssVisit, subpathMultisetAux_node]
    have hanc' : t - 1 ≤ (anc ++ [SubpathSym.real x]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hrev : SubpathSym.real x :: anc.reverse = (anc ++ [SubpathSym.real x]).reverse := by
      simp
    have hlist : ∀ (l : List (LabeledTree α)) (acc : Multiset (List (SubpathSym α))),
        (∀ c ∈ l, ∀ M, ssVisit t (c.map SubpathSym.real) (anc ++ [SubpathSym.real x]).reverse M =
          ((anc ++ [SubpathSym.real x]).reverse,
            subpathMultisetAux t (anc ++ [SubpathSym.real x]) c + M)) →
        ssVisit.ssVisitList t (l.map (LabeledTree.map SubpathSym.real))
          (anc ++ [SubpathSym.real x]).reverse acc =
          ((anc ++ [SubpathSym.real x]).reverse,
            (l.map (subpathMultisetAux t (anc ++ [SubpathSym.real x]))).sum + acc) := by
      intro l
      induction l with
      | nil =>
        intro acc _
        simp [ssVisit.ssVisitList]
      | cons a as ih =>
        intro acc hrec
        simp only [List.map_cons, ssVisit.ssVisitList, List.sum_cons]
        rw [hrec a (List.mem_cons_self ..) acc,
          ih (subpathMultisetAux t (anc ++ [SubpathSym.real x]) a + acc)
            (fun c hc => hrec c (List.mem_cons_of_mem _ hc))]
        congr 1
        abel
    rw [hrev, hlist cs SP fun c _ M => ssVisit_real_spec ht hanc' c M]
    have hlen : t ≤ (anc ++ [SubpathSym.real x]).reverse.length := by
      simp only [List.length_reverse, List.length_append, List.length_singleton]
      omega
    simp only [hlen, ↓reduceIte]
    have hpop : popPush t (anc ++ [SubpathSym.real x]).reverse =
        ((anc ++ [SubpathSym.real x]).reverse.take t, anc.reverse) := by
      rw [← hrev]
      exact Prod.ext (popPush_fst t _) (popPush_snd_cons ht _ _)
    rw [hpop]
    refine Prod.ext rfl ?_
    rw [reverse_take_reverse', Multiset.cons_add]
    rfl
termination_by sizeOf T

/-- Visiting a singleton child list is a single `ssVisit` call. -/
private theorem ssVisitList_singleton (t : ℕ) (c : LabeledTree (SubpathSym α))
    (S : List (SubpathSym α)) (SP : Multiset (List (SubpathSym α))) :
    ssVisit.ssVisitList t [c] S SP = ssVisit t c S SP := by
  simp [ssVisit.ssVisitList]

/-- Exact stack-and-multiset invariant for `ssVisit` over the `k` prepended dummy nodes. -/
private theorem ssVisit_prependDummiesAux {t : ℕ} (ht : 1 ≤ t) (start k : ℕ)
    (acc : List (SubpathSym α)) (hk : k + acc.length = t - 1) (T : LabeledTree α) :
    ssVisit t (prependDummiesAux start k T) acc.reverse 0 =
      (acc.reverse,
        subpathMultisetAux t (acc ++ (List.range k).map fun i => .dummy (start + i)) T) := by
  induction k generalizing start acc with
  | zero =>
    simp only [prependDummiesAux, List.range_zero, List.map_nil, List.append_nil]
    have hacc : t - 1 ≤ acc.length := by omega
    rw [ssVisit_real_spec ht hacc T 0, add_zero]
  | succ k ih =>
    rw [prependDummiesAux, ssVisit, ssVisitList_singleton]
    have hrev : SubpathSym.dummy start :: acc.reverse =
        (acc ++ [SubpathSym.dummy start]).reverse := by
      simp
    rw [hrev]
    have hk' : k + (acc ++ [SubpathSym.dummy start]).length = t - 1 := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [ih (start + 1) (acc ++ [SubpathSym.dummy start]) hk']
    have hnot : ¬ t ≤ (acc ++ [SubpathSym.dummy start]).reverse.length := by
      simp only [List.length_reverse, List.length_append, List.length_singleton]
      omega
    simp only [hnot, ↓reduceIte]
    simp only [← hrev, List.tail_cons]
    refine Prod.ext rfl ?_
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.append_assoc, List.singleton_append, Nat.add_zero]
    congr 2
    congr 1
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    congr 1
    omega

/-- **Correctness of Algorithms 3 & 4 (`main.tex:374-382, 940-982`)**: for every labeled tree `T`
and every subpath length `t ≥ 1`, the modified DFS `ssAlgorithm T t` produces the exact multiset
`subpathMultiset T t` of all length-`t` padded subpaths. -/
theorem ssAlgorithm_eq_subpathMultiset (T : LabeledTree α) {t : ℕ} (ht : 1 ≤ t) :
    ssAlgorithm T t = subpathMultiset T t := by
  unfold ssAlgorithm padTree subpathMultiset dummyPrefix
  have h := ssVisit_prependDummiesAux (α := α) ht 1 (t - 1) [] (by simp) T
  have h2 := congrArg Prod.snd h
  simp only [List.reverse_nil, List.nil_append] at h2
  rw [h2]
  congr 2
  ext i
  simp [Nat.add_comm]

/-- Primitive operation counter for `SS-VISIT` (`main.tex:383-385`): counts `1` stack push upon
entering `u`, recursive child operations, and upon finishing `u` either `(3 * t - 1)` operations
for `POP-PUSH(t, t - 1)` + `REVERSE` (when stack depth `depth + 1 ≥ t`) or `1` pop (at dummy
prefix nodes with stack depth `< t`). -/
def ssVisitSteps (t : ℕ) : LabeledTree (SubpathSym α) → ℕ → ℕ
  | .node _ cs, depth =>
    1 + ssVisitStepsList t cs (depth + 1) + (if t ≤ depth + 1 then 3 * t - 1 else 1)
where
  /-- Sum of primitive step counts across sibling subtrees. -/
  ssVisitStepsList (t : ℕ) : List (LabeledTree (SubpathSym α)) → ℕ → ℕ
    | [], _ => 0
    | c :: cs, d => ssVisitSteps t c d + ssVisitStepsList t cs d

/-- Total primitive operation count of Algorithm 4 (`SS Signatures for Merge Trees`) on `T`. -/
def ssAlgorithmSteps (T : LabeledTree α) (t : ℕ) : ℕ :=
  ssVisitSteps t (padTree t T) 0

/-- Exact step count on a real subtree at depth `≥ t - 1`: every vertex incurs exactly `3 * t`
primitive stack/reversal operations. -/
private theorem ssVisitSteps_real {t : ℕ} (ht : 1 ≤ t) {depth : ℕ} (hd : t - 1 ≤ depth)
    (T : LabeledTree α) : ssVisitSteps t (T.map SubpathSym.real) depth = T.size * (3 * t) := by
  cases T with
  | node x cs =>
    rw [LabeledTree.map_node, ssVisitSteps, LabeledTree.size_node]
    have hcond : t ≤ depth + 1 := by omega
    simp only [hcond, ↓reduceIte]
    have hlist : ∀ l : List (LabeledTree α),
        (∀ c ∈ l, ssVisitSteps t (c.map SubpathSym.real) (depth + 1) = c.size * (3 * t)) →
        ssVisitSteps.ssVisitStepsList t (l.map (LabeledTree.map SubpathSym.real)) (depth + 1) =
          (l.map LabeledTree.size).sum * (3 * t) := by
      intro l
      induction l with
      | nil => intro _; simp [ssVisitSteps.ssVisitStepsList]
      | cons a as ih =>
        intro h
        simp only [List.map_cons, ssVisitSteps.ssVisitStepsList, List.sum_cons, Nat.add_mul]
        rw [h a (List.mem_cons_self ..), ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    rw [hlist cs fun c _ => ssVisitSteps_real ht (by omega) c, Nat.add_mul, Nat.one_mul]
    omega
termination_by sizeOf T

/-- Exact step count over the `k` prepended dummy nodes. -/
private theorem ssVisitSteps_prependDummiesAux {t : ℕ} (ht : 1 ≤ t) (start k depth : ℕ)
    (hk : k + depth = t - 1) (T : LabeledTree α) :
    ssVisitSteps t (prependDummiesAux start k T) depth = T.size * (3 * t) + 2 * k := by
  induction k generalizing start depth with
  | zero =>
    simp only [prependDummiesAux, Nat.mul_zero, add_zero]
    exact ssVisitSteps_real ht (by omega) T
  | succ k ih =>
    rw [prependDummiesAux, ssVisitSteps, ssVisitSteps.ssVisitStepsList,
      ssVisitSteps.ssVisitStepsList, add_zero]
    have hnot : ¬ t ≤ depth + 1 := by omega
    simp only [hnot, ↓reduceIte]
    rw [ih (start + 1) (depth + 1) (by omega)]
    omega

/-- Exact primitive operation count of Algorithm 4 (`main.tex:383-385`):
`3 * n * t + 2 * (t - 1)`. -/
theorem ssAlgorithmSteps_eq (T : LabeledTree α) {t : ℕ} (ht : 1 ≤ t) :
    ssAlgorithmSteps T t = T.size * (3 * t) + 2 * (t - 1) := by
  unfold ssAlgorithmSteps padTree
  exact ssVisitSteps_prependDummiesAux ht 1 (t - 1) 0 (by omega) T

/-- **`O(n · t)` runtime complexity bound** (`main.tex:383-385`): for any tree `T` of size `n`
and any subpath length `t ≥ 1`, Algorithm 4 performs at most `5 * n * t` primitive operations. -/
theorem ssAlgorithmSteps_le (T : LabeledTree α) {t : ℕ} (ht : 1 ≤ t) :
    ssAlgorithmSteps T t ≤ 5 * (T.size * t) := by
  rw [ssAlgorithmSteps_eq T ht]
  have hn : 1 ≤ T.size := LabeledTree.size_pos T
  have h1 : t - 1 ≤ t := Nat.sub_le t 1
  have h2 : t ≤ T.size * t := Nat.le_mul_of_pos_left t hn
  have h3 : T.size * (3 * t) = 3 * (T.size * t) := by ring
  omega

end OperationalDFS

/-! ### Subpath Signature LSH Similarity `s_S` and Distance `d_S` -/

section SubpathLSH

variable {α : Type*} [DecidableEq α]

/-- Subpath-signature Jaccard similarity `s_S(T₁, T₂)` on distinct length-`t` subpaths
(`main.tex:333, 351`). -/
def subpathSim (T₁ T₂ : LabeledTree α) (t : ℕ) : ℝ :=
  (jaccard (subpathFinset T₁ t) (subpathFinset T₂ t) : ℝ)

/-- Subpath-signature distance `d_S(T₁, T₂) = 1 - s_S(T₁, T₂)` (`main.tex:334`). -/
def subpathDist (T₁ T₂ : LabeledTree α) (t : ℕ) : ℝ :=
  jaccardDistance (subpathFinset T₁ t) (subpathFinset T₂ t)

/-- `subpathDist` equals `1 - subpathSim`. -/
theorem subpathDist_eq_one_sub (T₁ T₂ : LabeledTree α) (t : ℕ) :
    subpathDist T₁ T₂ t = 1 - subpathSim T₁ T₂ t := by
  unfold subpathDist subpathSim
  exact jaccardDistance_eq_one_sub (subpathFinset T₁ t) (subpathFinset T₂ t)

/-- Multiset-exact subpath-signature Jaccard similarity on `subpathMultiset` (`main.tex:359`). -/
def subpathBagSim (T₁ T₂ : LabeledTree α) (t : ℕ) : ℝ :=
  (multisetJaccard (subpathMultiset T₁ t) (subpathMultiset T₂ t) : ℝ)

/-- Multiset-exact subpath-signature distance `1 - subpathBagSim`. -/
def subpathBagDist (T₁ T₂ : LabeledTree α) (t : ℕ) : ℝ :=
  1 - subpathBagSim T₁ T₂ t

/-- `subpathDist` is nonnegative. -/
theorem subpathDist_nonneg (T₁ T₂ : LabeledTree α) (t : ℕ) : 0 ≤ subpathDist T₁ T₂ t :=
  jaccardDistance_nonneg (subpathFinset T₁ t) (subpathFinset T₂ t)

/-- `subpathDist` of a tree to itself is `0`. -/
@[simp]
theorem subpathDist_self (T : LabeledTree α) (t : ℕ) : subpathDist T T t = 0 :=
  jaccardDistance_self (subpathFinset T t)

/-- `subpathDist` is symmetric. -/
theorem subpathDist_comm (T₁ T₂ : LabeledTree α) (t : ℕ) :
    subpathDist T₁ T₂ t = subpathDist T₂ T₁ t :=
  jaccardDistance_comm (subpathFinset T₁ t) (subpathFinset T₂ t)

/-- `subpathDist` satisfies the triangle inequality. -/
theorem subpathDist_triangle (T₁ T₂ T₃ : LabeledTree α) (t : ℕ) :
    subpathDist T₁ T₃ t ≤ subpathDist T₁ T₂ t + subpathDist T₂ T₃ t :=
  jaccardDistance_triangle (subpathFinset T₁ t) (subpathFinset T₂ t) (subpathFinset T₃ t)

/-- `subpathDist` vanishes iff the two trees have identical subpath finsets. -/
theorem subpathDist_eq_zero_iff {T₁ T₂ : LabeledTree α} {t : ℕ} :
    subpathDist T₁ T₂ t = 0 ↔ subpathFinset T₁ t = subpathFinset T₂ t :=
  jaccardDistance_eq_zero_iff

/-- `subpathBagDist` is nonnegative. -/
theorem subpathBagDist_nonneg (T₁ T₂ : LabeledTree α) (t : ℕ) : 0 ≤ subpathBagDist T₁ T₂ t := by
  rw [subpathBagDist, subpathBagSim]
  have h : (multisetJaccard (subpathMultiset T₁ t) (subpathMultiset T₂ t) : ℝ) ≤ 1 := by
    exact_mod_cast multisetJaccard_le_one _ _
  linarith

/-- `subpathBagDist` of a tree to itself is `0`. -/
@[simp]
theorem subpathBagDist_self (T : LabeledTree α) (t : ℕ) : subpathBagDist T T t = 0 := by
  simp [subpathBagDist, subpathBagSim]

/-- `subpathBagDist` is symmetric. -/
theorem subpathBagDist_comm (T₁ T₂ : LabeledTree α) (t : ℕ) :
    subpathBagDist T₁ T₂ t = subpathBagDist T₂ T₁ t := by
  simp only [subpathBagDist, subpathBagSim, multisetJaccard_comm]

/-- `subpathBagDist` satisfies the triangle inequality. -/
theorem subpathBagDist_triangle (T₁ T₂ T₃ : LabeledTree α) (t : ℕ) :
    subpathBagDist T₁ T₃ t ≤ subpathBagDist T₁ T₂ t + subpathBagDist T₂ T₃ t := by
  have h := multisetJaccard_triangle (subpathMultiset T₁ t) (subpathMultiset T₂ t)
    (subpathMultiset T₃ t)
  have hR : ((1 - multisetJaccard (subpathMultiset T₁ t) (subpathMultiset T₃ t) : ℚ) : ℝ) ≤
      (((1 - multisetJaccard (subpathMultiset T₁ t) (subpathMultiset T₂ t)) +
        (1 - multisetJaccard (subpathMultiset T₂ t) (subpathMultiset T₃ t)) : ℚ) : ℝ) := by
    exact_mod_cast h
  simp only [subpathBagDist, subpathBagSim]
  push_cast at hR
  exact hR

/-- `subpathBagDist` vanishes iff the two trees have identical subpath multisets. -/
theorem subpathBagDist_eq_zero_iff {T₁ T₂ : LabeledTree α} {t : ℕ} :
    subpathBagDist T₁ T₂ t = 0 ↔ subpathMultiset T₁ t = subpathMultiset T₂ t := by
  rw [subpathBagDist, subpathBagSim, sub_eq_zero, eq_comm, ← Rat.cast_one, Rat.cast_inj,
    multisetJaccard_eq_one_iff]

/-- **MinHash collision law for `s_S`** (`main.tex:351, 362`): applying a uniformly random
permutation MinHash on a finite ordered universe `U` embedded with `e` collides with probability
equal to `subpathSim T₁ T₂ t`. -/
theorem collisionProb_minHash_subpathFinset {U : Type*} [LinearOrder U] [Fintype U]
    (e : List (SubpathSym α) ↪ U) (t : ℕ) (T₁ T₂ : LabeledTree α) :
    collisionProb (PMF.uniformOfFintype (Equiv.Perm U))
      (fun σ T => minHash σ ((subpathFinset T t).map e)) T₁ T₂ = subpathSim T₁ T₂ t := by
  change collisionProb (PMF.uniformOfFintype (Equiv.Perm U)) minHash
      ((subpathFinset T₁ t).map e) ((subpathFinset T₂ t).map e) = subpathSim T₁ T₂ t
  rw [collisionProb_minHash, jaccard_map, subpathSim]

/-- **MinHash collision law for multiset-exact `s_S`** (`main.tex:359`): applying MinHash on the
multiplicity-encoded subpath bag `bagToFinset (subpathMultiset T t)` collides with probability
equal to `subpathBagSim T₁ T₂ t`. -/
theorem collisionProb_minHash_subpathMultiset {U : Type*} [LinearOrder U] [Fintype U]
    (e : List (SubpathSym α) × ℕ ↪ U) (t : ℕ) (T₁ T₂ : LabeledTree α) :
    collisionProb (PMF.uniformOfFintype (Equiv.Perm U))
      (fun σ T => minHash σ ((bagToFinset (subpathMultiset T t)).map e)) T₁ T₂ =
      subpathBagSim T₁ T₂ t := by
  change collisionProb (PMF.uniformOfFintype (Equiv.Perm U)) minHash
      ((bagToFinset (subpathMultiset T₁ t)).map e)
      ((bagToFinset (subpathMultiset T₂ t)).map e) = subpathBagSim T₁ T₂ t
  rw [collisionProb_minHash_bag, subpathBagSim]

/-- **Banded LSH collision law for `s_S`** (`main.tex:354, 362`): `b` bands of `r` independent
subpath MinHash rows collide in at least one band with probability
`sCurve r b (subpathSim T₁ T₂ t)`. -/
theorem orCollisionProb_banded_subpathFinset {U : Type*} [LinearOrder U] [Fintype U]
    (e : List (SubpathSym α) ↪ U) (t r b : ℕ) (T₁ T₂ : LabeledTree α) :
    orCollisionProb (PMF.iid (PMF.uniformOfFintype (Equiv.Perm U)) r)
      (andHash (fun σ T => minHash σ ((subpathFinset T t).map e)) r) b T₁ T₂ =
      sCurve r b (subpathSim T₁ T₂ t) := by
  rw [orCollisionProb_andHash, collisionProb_minHash_subpathFinset]

/-- **LSH sensitivity for `d_S`**: subpath MinHash is `(d₁, d₂, 1 - d₁, 1 - d₂)`-sensitive for
`subpathDist`. -/
theorem isLocalitySensitive_subpathFinset {U : Type*} [LinearOrder U] [Fintype U]
    (e : List (SubpathSym α) ↪ U) (t : ℕ) (d₁ d₂ : ℝ) :
    IsLocalitySensitive
      (collisionProb (PMF.uniformOfFintype (Equiv.Perm U))
        (fun σ T => minHash σ ((subpathFinset T t).map e)))
      (fun T₁ T₂ => subpathDist T₁ T₂ t ≤ d₁)
      (fun T₁ T₂ => d₂ ≤ subpathDist T₁ T₂ t) (1 - d₁) (1 - d₂) where
  le_of_near T₁ T₂ h := by
    rw [collisionProb_minHash_subpathFinset]
    rw [subpathDist_eq_one_sub] at h
    linarith
  le_of_far T₁ T₂ h := by
    rw [collisionProb_minHash_subpathFinset]
    rw [subpathDist_eq_one_sub] at h
    linarith

end SubpathLSH

/-! ### Non-Degenerate Witnesses -/

/-- Concrete non-degenerate witnesses verifying:
1. Even a single-node tree (`size = 1`) produces a subpath of exact length `t = 3` via `t - 1 = 2`
   dummy nodes (`main.tex:360`);
2. On a 4-node multi-label tree (modeled on Figure 5, `main.tex:362, 444-446`), `ssAlgorithm`
   agrees identically with `subpathMultiset`, generates `4` subpaths of length `3`, executes in
   `40` primitive operations (`≤ 60 = 5 * 4 * 3`), and separates distinct trees
   (`0 < subpathDist < 1`). -/
theorem subpathSignature_nonvacuity_witness :
    let single : LabeledTree (Finset (Fin 4)) := .node {0} []
    let T₁ : LabeledTree (Finset (Fin 4)) :=
      .node {2, 3} [.node {1} [.node {0} []], .node {3} []]
    let T₂ : LabeledTree (Finset (Fin 4)) :=
      .node {2, 3} [.node {1} [.node {0} []], .node {2} []]
    (subpathMultiset single 3).card = 1 ∧
      (∀ sp ∈ subpathMultiset single 3, sp.length = 3) ∧
      ssAlgorithm T₁ 3 = subpathMultiset T₁ 3 ∧
      (subpathMultiset T₁ 3).card = 4 ∧
      ssAlgorithmSteps T₁ 3 = 40 ∧
      0 < subpathDist T₁ T₂ 3 ∧
      subpathDist T₁ T₂ 3 < 1 := by
  intro single T₁ T₂
  have hdp3 : dummyPrefix (α := Finset (Fin 4)) 3 = [.dummy 1, .dummy 2] := by
    simp [dummyPrefix, List.range_succ]
  have hlen_single : ∀ sp ∈ subpathMultiset single 3, sp.length = 3 :=
    fun _ hsp => length_mem_subpathMultiset hsp
  have hcard_T₁ : (subpathMultiset T₁ 3).card = 4 := by
    rw [card_subpathMultiset]
    simp [T₁, LabeledTree.size_node]
  have hsteps_T₁ : ssAlgorithmSteps T₁ 3 = 40 := by
    rw [ssAlgorithmSteps_eq T₁ (by omega)]
    have hsz : T₁.size = 4 := by simp [T₁, LabeledTree.size_node]
    rw [hsz]
  have hvalid1 : T₁.IsValidPos [1] :=
    LabeledTree.isValidPos_cons_iff.mpr ⟨.node {3} [], rfl, LabeledTree.isValidPos_nil _⟩
  have hne : subpathFinset T₁ 3 ≠ subpathFinset T₂ 3 := by
    intro heq
    have hmem : [SubpathSym.dummy 2, SubpathSym.real {2, 3}, SubpathSym.real {3}] ∈
        subpathFinset T₁ 3 := by
      simp only [subpathFinset, Multiset.mem_toFinset]
      have h := subpathAtPos_mem_subpathMultiset (T := T₁) 3 (p := [1]) hvalid1
      simpa [subpathAtPos, hdp3, pathLabels, T₁] using h
    rw [heq] at hmem
    simp only [subpathFinset, Multiset.mem_toFinset] at hmem
    obtain ⟨p, hp, hpeq⟩ := exists_validPos_of_mem_subpathMultiset hmem
    cases p with
    | nil =>
      simp [subpathAtPos, hdp3, pathLabels, T₂] at hpeq
    | cons a rest =>
      cases a with
      | zero =>
        obtain ⟨c, hget, hcval⟩ := LabeledTree.isValidPos_cons_iff.mp hp
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        cases rest with
        | nil =>
          simp [subpathAtPos, hdp3, pathLabels, T₂] at hpeq
        | cons b rest' =>
          cases b with
          | zero =>
            obtain ⟨c', hget', hcval'⟩ := LabeledTree.isValidPos_cons_iff.mp hcval
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'
            subst hget'
            cases rest' with
            | nil =>
              simp [subpathAtPos, hdp3, pathLabels, T₂] at hpeq
            | cons d ds =>
              obtain ⟨_, hget'', _⟩ := LabeledTree.isValidPos_cons_iff.mp hcval'
              simp at hget''
          | succ b' =>
            obtain ⟨_, hget', _⟩ := LabeledTree.isValidPos_cons_iff.mp hcval
            simp at hget'
      | succ a' =>
        cases a' with
        | zero =>
          obtain ⟨c, hget, hcval⟩ := LabeledTree.isValidPos_cons_iff.mp hp
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          cases rest with
          | nil =>
            simp [subpathAtPos, hdp3, pathLabels, T₂] at hpeq
          | cons d ds =>
            obtain ⟨_, hget', _⟩ := LabeledTree.isValidPos_cons_iff.mp hcval
            simp at hget'
        | succ a'' =>
          obtain ⟨_, hget, _⟩ := LabeledTree.isValidPos_cons_iff.mp hp
          simp at hget
  have hpos : 0 < subpathDist T₁ T₂ 3 := by
    refine lt_of_le_of_ne (subpathDist_nonneg T₁ T₂ 3) ?_
    intro h0
    exact hne (subpathDist_eq_zero_iff.mp h0.symm)
  have hlt1 : subpathDist T₁ T₂ 3 < 1 := by
    rw [subpathDist_eq_one_sub, subpathSim]
    have hshared : [SubpathSym.dummy 1, SubpathSym.dummy 2, SubpathSym.real {2, 3}] ∈
        subpathFinset T₁ 3 ∩ subpathFinset T₂ 3 := by
      rw [Finset.mem_inter]
      constructor
      · simp only [subpathFinset, Multiset.mem_toFinset]
        have h := subpathAtPos_mem_subpathMultiset (T := T₁) 3 (p := [])
          (LabeledTree.isValidPos_nil _)
        simpa [subpathAtPos, hdp3, pathLabels, T₁] using h
      · simp only [subpathFinset, Multiset.mem_toFinset]
        have h := subpathAtPos_mem_subpathMultiset (T := T₂) 3 (p := [])
          (LabeledTree.isValidPos_nil _)
        simpa [subpathAtPos, hdp3, pathLabels, T₂] using h
    have hcard_inter : 0 < (subpathFinset T₁ 3 ∩ subpathFinset T₂ 3).card :=
      Finset.card_pos.mpr ⟨_, hshared⟩
    have hnonempty : (subpathFinset T₁ 3 ∪ subpathFinset T₂ 3).Nonempty :=
      ⟨_, Finset.inter_subset_union hshared⟩
    have hjac_pos : (0 : ℚ) < jaccard (subpathFinset T₁ 3) (subpathFinset T₂ 3) := by
      rw [jaccard_eq_div hnonempty]
      have hcard_union : 0 < (subpathFinset T₁ 3 ∪ subpathFinset T₂ 3).card :=
        Finset.card_pos.mpr hnonempty
      exact div_pos (Nat.cast_pos.mpr hcard_inter) (Nat.cast_pos.mpr hcard_union)
    have hjac_posR : (0 : ℝ) < (jaccard (subpathFinset T₁ 3) (subpathFinset T₂ 3) : ℝ) := by
      exact_mod_cast hjac_pos
    linarith
  exact ⟨by rw [card_subpathMultiset]; simp [single, LabeledTree.size_node], hlen_single,
    ssAlgorithm_eq_subpathMultiset T₁ (by omega), hcard_T₁, hsteps_T₁, hpos, hlt1⟩

end Papers.arxiv_2409_08519
