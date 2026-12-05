module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashob Kumar Roy, Md Hasibul Haque Moon, Md
   Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung, "Mining Sequential Patterns in
   Uncertain Databases Using Hierarchical Index Structure", arXiv:2404.01347,
   https://arxiv.org/abs/2404.01347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_01347.Database
public import Papers.arxiv_2404_01347.Defs
public import Papers.arxiv_2404_01347.SupCalc

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# `USeq-Trie` Hierarchical Index Structure, `SupCalc` Traversal, and Complexity

Formalization of the `USeq-Trie` data structure, depth-first `SupCalc` update, `O(N)`
false-positive pruning, and time-complexity bounds from Section 3.1 (`main.tex:326-386`) of
Roy et al. (`arXiv:2404.01347`).

## Main definitions

- `USeqTrie`: hierarchical prefix trie with edges labeled by `ExtStep ι` (`s-extension` or
  `i-extension`) and each node storing an accumulated support or `WES` value.
- `USeqTrie.lookup?`, `USeqTrie.contains`, `USeqTrie.insertSteps`, `USeqTrie.ofPatterns`,
  `USeqTrie.WellFormed`, `USeqTrie.AllZero`, `USeqTrie.nodeCount`, `USeqTrie.nonRootCount`.
- `USeqTrie.supCalcSeq`, `USeqTrie.supCalcDB`: depth-first `SupCalc` traversal updating every
  node in a `USeqTrie` against a single sequence `S` or a full database `DB`.
- `USeqTrie.extractFrequent`, `USeqTrie.pruneDead`: `O(N)` single-pass extraction of true
  frequent patterns and bottom-up dead-branch pruning.
- `USeqTrie.supCalcSeqWork`, `USeqTrie.supCalcDBWork`, `USeqTrie.extractFrequentWork`: exact
  DP cell-update and node-visit cost models.

## Main results

- `USeqTrie.supCalcSeq_lookup`, `USeqTrie.supCalcDB_lookup`,
  `USeqTrie.supCalcDB_lookup_of_allZero`, `USeqTrie.supCalcDB_unweighted_lookup`: exactness of
  `SupCalc` on any well-formed `USeqTrie` (weighted `WES` and unweighted `expSup`).
- `USeqTrie.mem_extractFrequent_supCalcDB_iff`, `USeqTrie.extractFrequent_pruneDead`: exactness
  of false-positive pruning while retaining frequent descendants.
- `USeqTrie.supCalcSeqWork_eq`, `USeqTrie.supCalcDBWork_le`,
  `USeqTrie.extractFrequentWork_eq`: the `O(N * |S|)`, `O(|DB| * N * k)`, and `O(N)` complexity
  bounds (`main.tex:381-384`).
-/

public section

namespace Papers.arxiv_2404_01347

universe u

/-- Hierarchical prefix trie (`USeq-Trie`) storing candidate uncertain sequential patterns along
root-to-node paths of `s-extension` / `i-extension` edges, with each node storing an accumulated
support or weighted expected support value (Section 3.1, `main.tex:326-364`). -/
public inductive USeqTrie (ι : Type u) : Type u where
  | node (val : ℝ) (children : List (ExtStep ι × USeqTrie ι)) : USeqTrie ι

namespace USeqTrie

variable {ι : Type u}

/-- The accumulated support/`WES` value stored at the root of `T`. -/
public def val : USeqTrie ι → ℝ
  | .node v _ => v

/-- The labeled outgoing extension edges from the root of `T`. -/
public def children : USeqTrie ι → List (ExtStep ι × USeqTrie ι)
  | .node _ cs => cs

/-- Empty `USeq-Trie` containing only the root node with value `0`. -/
public def empty : USeqTrie ι := .node 0 []

/-- Number of non-root nodes in a child forest. -/
private def nodeCountChildren : List (ExtStep ι × USeqTrie ι) → ℕ
  | [] => 0
  | (_, .node _ cs) :: tail => 1 + nodeCountChildren cs + nodeCountChildren tail

/-- Total number of nodes (including the root) in a `USeqTrie`. -/
public def nodeCount : USeqTrie ι → ℕ
  | .node _ cs => 1 + nodeCountChildren cs

/-- Number `N` of non-root pattern nodes stored in a `USeqTrie`. -/
public def nonRootCount : USeqTrie ι → ℕ
  | .node _ cs => nodeCountChildren cs

/-- `nodeCount T = 1 + nonRootCount T`. -/
public theorem nodeCount_eq_one_add_nonRootCount (T : USeqTrie ι) :
    T.nodeCount = 1 + T.nonRootCount := by
  cases T; rfl

/-- Look up the value stored at the node reached by `steps` from the root of `T`. -/
public def lookup? [DecidableEq ι] (T : USeqTrie ι) : List (ExtStep ι) → Option ℝ
  | [] => some T.val
  | s :: rest => (T.children.lookup s).bind (fun child ↦ child.lookup? rest)

/-- Whether a path `steps` is present in `T`. -/
public def contains [DecidableEq ι] (T : USeqTrie ι) (steps : List (ExtStep ι)) : Prop :=
  (T.lookup? steps).isSome

/-- Insert a path into a child list, creating zero-initialized nodes along new branches while
preserving existing nodes and values. -/
private def insertIntoChildren [DecidableEq ι]
    (ins : USeqTrie ι → USeqTrie ι) (s : ExtStep ι) :
    List (ExtStep ι × USeqTrie ι) → List (ExtStep ι × USeqTrie ι)
  | [] => [(s, ins USeqTrie.empty)]
  | (s', child) :: tail =>
    if s' = s then (s', ins child) :: tail
    else (s', child) :: insertIntoChildren ins s tail

/-- Insert a canonical extension step list into a `USeqTrie` with initial value `0`. -/
public def insertSteps [DecidableEq ι] (T : USeqTrie ι) : List (ExtStep ι) → USeqTrie ι
  | [] => T
  | s :: rest =>
    match T with
    | .node v cs => .node v (insertIntoChildren (fun c ↦ insertSteps c rest) s cs)

/-- Build a zero-initialized `USeqTrie` containing all patterns in `ps`. -/
public def ofPatterns [LinearOrder ι] (ps : List (Pattern ι)) : USeqTrie ι :=
  ps.foldl (fun T α ↦ T.insertSteps α.toSteps) USeqTrie.empty

/-- Recursive well-formedness predicate on a child forest under prefix `pref`: every reachable
path is canonical (`Pattern.IsCanonicalSteps`) and sibling edge labels are duplicate-free. -/
private def WellFormedChildren [LinearOrder ι] (pref : List (ExtStep ι)) :
    List (ExtStep ι × USeqTrie ι) → Prop
  | [] => True
  | (s, .node _ cs) :: tail =>
    Pattern.IsCanonicalSteps (pref ++ [s]) ∧ (cs.map Prod.fst).Nodup ∧
      WellFormedChildren (pref ++ [s]) cs ∧ WellFormedChildren pref tail

/-- A `USeqTrie` is well-formed if sibling edges have distinct labels at every node and every
root-to-node path is a canonical step list (`Pattern.IsCanonicalSteps`). -/
public def WellFormed [LinearOrder ι] : USeqTrie ι → Prop
  | .node _ cs => (cs.map Prod.fst).Nodup ∧ WellFormedChildren [] cs

/-- Every non-root node in a child forest has value `0`. -/
private def AllZeroChildren : List (ExtStep ι × USeqTrie ι) → Prop
  | [] => True
  | (_, .node v cs) :: tail => v = 0 ∧ AllZeroChildren cs ∧ AllZeroChildren tail

/-- Every non-root pattern node in `T` is initialized to value `0`. -/
public def AllZero : USeqTrie ι → Prop
  | .node _ cs => AllZeroChildren cs

private theorem lookup_insertIntoChildren_self [DecidableEq ι]
    (ins : USeqTrie ι → USeqTrie ι) (s : ExtStep ι)
    (cs : List (ExtStep ι × USeqTrie ι)) :
    (insertIntoChildren ins s cs).lookup s =
      some (ins ((cs.lookup s).getD USeqTrie.empty)) := by
  induction cs with
  | nil => simp [insertIntoChildren, List.lookup]
  | cons p tail ih =>
    rcases p with ⟨s', child⟩
    unfold insertIntoChildren
    by_cases h : s' = s
    · subst h
      simp [List.lookup]
    · have hne : (s == s') = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [h, ↓reduceIte, List.lookup, hne]
      exact ih

private theorem lookup_insertIntoChildren_ne [DecidableEq ι]
    (ins : USeqTrie ι → USeqTrie ι) {s t : ExtStep ι} (hne : t ≠ s)
    (cs : List (ExtStep ι × USeqTrie ι)) :
    (insertIntoChildren ins s cs).lookup t = cs.lookup t := by
  induction cs with
  | nil =>
    have hbeq : (t == s) = false := beq_eq_false_iff_ne.mpr hne
    simp [insertIntoChildren, List.lookup, hbeq]
  | cons p tail ih =>
    rcases p with ⟨s', child⟩
    unfold insertIntoChildren
    by_cases h : s' = s
    · subst h
      have hbeq : (t == s') = false := beq_eq_false_iff_ne.mpr hne
      simp [List.lookup, hbeq]
    · simp only [h, ↓reduceIte, List.lookup]
      cases ht : (t == s')
      · exact ih
      · rfl

private theorem nodup_insertIntoChildren [DecidableEq ι]
    (ins : USeqTrie ι → USeqTrie ι) (s : ExtStep ι)
    {cs : List (ExtStep ι × USeqTrie ι)} (hnd : (cs.map Prod.fst).Nodup) :
    ((insertIntoChildren ins s cs).map Prod.fst).Nodup := by
  induction cs with
  | nil => simp [insertIntoChildren]
  | cons p tail ih =>
    rcases p with ⟨s', child⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold insertIntoChildren
    by_cases h : s' = s
    · subst h
      simp [List.nodup_cons, hnd.1, hnd.2]
    · simp only [h, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      have hsub : ∀ l : List (ExtStep ι × USeqTrie ι),
          ∀ x ∈ (insertIntoChildren ins s l).map Prod.fst, x = s ∨ x ∈ l.map Prod.fst := by
        intro l x hx
        induction l with
        | nil =>
          simp only [insertIntoChildren, List.map_cons, List.map_nil, List.mem_singleton] at hx
          left; exact hx
        | cons q qt ihq =>
          rcases q with ⟨q1, q2⟩
          unfold insertIntoChildren at hx
          by_cases hq : q1 = s
          · simp only [hq, ↓reduceIte, List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | htail
            · left; rfl
            · right; exact List.mem_cons_of_mem _ htail
          · simp only [hq, ↓reduceIte, List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | htail
            · right; exact List.mem_cons_self
            · rcases ihq htail with rfl | hmem'
              · left; rfl
              · right; exact List.mem_cons_of_mem _ hmem'
      rcases hsub tail s' hmem with heq | hmem'
      · exact h heq
      · exact hnd.1 hmem'

/-- Inserting a step path into `T` makes it contained in `T`. -/
public theorem contains_insertSteps_self [DecidableEq ι] (T : USeqTrie ι)
    (steps : List (ExtStep ι)) : (T.insertSteps steps).contains steps := by
  induction steps generalizing T with
  | nil => simp [contains, insertSteps, lookup?]
  | cons s rest ih =>
    cases T with
    | node v cs =>
      simp only [contains, insertSteps, lookup?, children, lookup_insertIntoChildren_self,
        Option.bind_some]
      exact ih _

/-- Inserting `steps'` preserves every previously contained path `steps`. -/
public theorem contains_insertSteps_of_contains [DecidableEq ι] {T : USeqTrie ι}
    {steps steps' : List (ExtStep ι)} (h : T.contains steps) :
    (T.insertSteps steps').contains steps := by
  induction steps' generalizing T steps with
  | nil => exact h
  | cons s' rest' ih =>
    cases T with
    | node v cs =>
      cases steps with
      | nil => simp [contains, insertSteps, lookup?]
      | cons s rest =>
        simp only [contains, insertSteps, lookup?, children] at h ⊢
        by_cases heq : s = s'
        · subst heq
          rw [lookup_insertIntoChildren_self]
          cases hlu : cs.lookup s with
          | none => simp [hlu] at h
          | some child =>
            simp only [hlu, Option.bind_some] at h
            simp only [Option.bind_some, Option.getD_some]
            exact ih h
        · rw [lookup_insertIntoChildren_ne _ heq]
          exact h

/-- Every path contained in `T.insertSteps steps'` was either already in `T` or is a prefix of
`steps'`. -/
public theorem contains_insertSteps_iff [DecidableEq ι] (T : USeqTrie ι)
    (steps steps' : List (ExtStep ι)) :
    (T.insertSteps steps').contains steps ↔ T.contains steps ∨ steps <+: steps' := by
  induction steps' generalizing T steps with
  | nil =>
    cases steps with
    | nil => simp [contains, insertSteps, lookup?]
    | cons _ _ => simp [insertSteps]
  | cons s' rest' ih =>
    cases T with
    | node v cs =>
      cases steps with
      | nil => simp [contains, insertSteps, lookup?]
      | cons s rest =>
        simp only [contains, insertSteps, lookup?, children]
        by_cases heq : s = s'
        · subst heq
          rw [lookup_insertIntoChildren_self, Option.bind_some]
          cases hlu : cs.lookup s with
          | none =>
            simp only [Option.getD_none, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
              false_or]
            have hih := ih USeqTrie.empty rest
            simp only [contains] at hih
            rw [hih]
            have hempty : (USeqTrie.empty.lookup? rest).isSome = true ↔ rest = [] := by
              cases rest with
              | nil => simp [lookup?, empty]
              | cons _ _ => simp [lookup?, empty, children]
            rw [hempty]
            constructor
            · rintro (rfl | hpre)
              · exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
              · exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
            · intro hpre
              right
              exact (List.cons_prefix_cons.mp hpre).2
          | some child =>
            simp only [Option.getD_some, Option.bind_some]
            have hih := ih child rest
            simp only [contains] at hih
            rw [hih, List.cons_prefix_cons]
            simp
        · rw [lookup_insertIntoChildren_ne _ heq]
          constructor
          · intro h; left; exact h
          · rintro (h | hpre)
            · exact h
            · exact (heq (List.cons_prefix_cons.mp hpre).1).elim

/-- The empty `USeqTrie` is well-formed. -/
public theorem wellFormed_empty [LinearOrder ι] : (USeqTrie.empty : USeqTrie ι).WellFormed := by
  simp [empty, WellFormed, WellFormedChildren]

/-- The empty `USeqTrie` has all non-root values equal to `0`. -/
public theorem allZero_empty : (USeqTrie.empty : USeqTrie ι).AllZero := by
  simp [empty, AllZero, AllZeroChildren]

private theorem wellFormedFrom_insertSteps [LinearOrder ι]
    (pref : List (ExtStep ι)) (T : USeqTrie ι) (steps : List (ExtStep ι))
    (hT : (T.children.map Prod.fst).Nodup ∧ WellFormedChildren pref T.children)
    (hcan : Pattern.IsCanonicalSteps (pref ++ steps)) :
    ((T.insertSteps steps).children.map Prod.fst).Nodup ∧
      WellFormedChildren pref (T.insertSteps steps).children := by
  induction steps generalizing pref T with
  | nil => exact hT
  | cons s rest ih =>
    cases T with
    | node v cs =>
      simp only [insertSteps, children] at hT ⊢
      refine ⟨nodup_insertIntoChildren _ s hT.1, ?_⟩
      have hcan_s : Pattern.IsCanonicalSteps (pref ++ [s]) :=
        Pattern.isCanonicalSteps_of_prefix ⟨rest, by simp⟩ hcan
      have hcan_rest : Pattern.IsCanonicalSteps ((pref ++ [s]) ++ rest) := by
        simpa [List.append_assoc] using hcan
      have hrec : ∀ child : USeqTrie ι,
          (child.children.map Prod.fst).Nodup ∧ WellFormedChildren (pref ++ [s]) child.children →
          ((child.insertSteps rest).children.map Prod.fst).Nodup ∧
            WellFormedChildren (pref ++ [s]) (child.insertSteps rest).children :=
        fun child hc ↦ ih (pref ++ [s]) child hc hcan_rest
      have hins : ∀ l : List (ExtStep ι × USeqTrie ι),
          WellFormedChildren pref l →
          WellFormedChildren pref (insertIntoChildren (fun c ↦ c.insertSteps rest) s l) := by
        intro l hl
        induction l with
        | nil =>
          unfold insertIntoChildren
          have h0 := hrec USeqTrie.empty
            ⟨List.nodup_nil, by simp [empty, children, WellFormedChildren]⟩
          cases heq : USeqTrie.empty.insertSteps rest with
          | node v' cs' =>
            rw [heq] at h0
            simp only [WellFormedChildren]
            exact ⟨hcan_s, h0.1, h0.2, trivial⟩
        | cons p tail ihl =>
          rcases p with ⟨s', child⟩
          cases child with
          | node cv ccs =>
            simp only [WellFormedChildren] at hl
            rcases hl with ⟨hc1, hc2, hc3, hc4⟩
            unfold insertIntoChildren
            by_cases h : s' = s
            · subst h
              have h0 := hrec (.node cv ccs) ⟨hc2, hc3⟩
              cases heq : (USeqTrie.node cv ccs).insertSteps rest with
              | node v' cs' =>
                rw [heq] at h0
                simp only [↓reduceIte, WellFormedChildren]
                exact ⟨hcan_s, h0.1, h0.2, hc4⟩
            · simp only [h, ↓reduceIte, WellFormedChildren]
              exact ⟨hc1, hc2, hc3, ihl hc4⟩
      exact hins cs hT.2

/-- Inserting a canonical step list preserves `WellFormed`. -/
public theorem wellFormed_insertSteps [LinearOrder ι] {T : USeqTrie ι} {steps : List (ExtStep ι)}
    (hT : T.WellFormed) (hcan : Pattern.IsCanonicalSteps steps) :
    (T.insertSteps steps).WellFormed := by
  cases T with
  | node v cs =>
    have h := wellFormedFrom_insertSteps [] (.node v cs) steps hT (by simpa using hcan)
    cases heq : (USeqTrie.node v cs).insertSteps steps with
    | node v' cs' =>
      rw [heq] at h
      exact h

private theorem allZero_insertSteps_aux [DecidableEq ι] (T : USeqTrie ι) (steps : List (ExtStep ι))
    (hT : T.AllZero) : (T.insertSteps steps).AllZero := by
  induction steps generalizing T with
  | nil => exact hT
  | cons s rest ih =>
    cases T with
    | node v cs =>
      simp only [insertSteps, AllZero] at hT ⊢
      have hins : ∀ l : List (ExtStep ι × USeqTrie ι),
          AllZeroChildren l →
          AllZeroChildren (insertIntoChildren (fun c ↦ c.insertSteps rest) s l) := by
        intro l hl
        induction l with
        | nil =>
          unfold insertIntoChildren
          have hv : (USeqTrie.empty.insertSteps rest).val = 0 := by
            cases rest <;> rfl
          have hz := ih USeqTrie.empty allZero_empty
          cases heq : USeqTrie.empty.insertSteps rest with
          | node v' cs' =>
            rw [heq] at hv hz
            simp only [AllZeroChildren]
            exact ⟨hv, hz, trivial⟩
        | cons p tail ihl =>
          rcases p with ⟨s', child⟩
          cases child with
          | node cv ccs =>
            simp only [AllZeroChildren] at hl
            rcases hl with ⟨hcv, hccs, htail⟩
            unfold insertIntoChildren
            by_cases h : s' = s
            · subst h
              have hv : ((USeqTrie.node cv ccs).insertSteps rest).val = cv := by
                cases rest <;> rfl
              have hz := ih (.node cv ccs) hccs
              cases heq : (USeqTrie.node cv ccs).insertSteps rest with
              | node v' cs' =>
                rw [heq] at hv hz
                simp only [↓reduceIte, AllZeroChildren]
                exact ⟨hv.trans hcv, hz, htail⟩
            · simp only [h, ↓reduceIte, AllZeroChildren]
              exact ⟨hcv, hccs, ihl htail⟩
      exact hins cs hT

/-- Inserting any path preserves `AllZero`. -/
public theorem allZero_insertSteps [DecidableEq ι] {T : USeqTrie ι} (hT : T.AllZero)
    (steps : List (ExtStep ι)) : (T.insertSteps steps).AllZero :=
  allZero_insertSteps_aux T steps hT

/-- `USeqTrie.ofPatterns ps` is always well-formed. -/
public theorem wellFormed_ofPatterns [LinearOrder ι] (ps : List (Pattern ι)) :
    (USeqTrie.ofPatterns ps).WellFormed := by
  unfold ofPatterns
  suffices ∀ (T : USeqTrie ι) (l : List (Pattern ι)),
      T.WellFormed → (l.foldl (fun acc α ↦ acc.insertSteps α.toSteps) T).WellFormed from
    this USeqTrie.empty ps wellFormed_empty
  intro T l hT
  induction l generalizing T with
  | nil => exact hT
  | cons α rest ih =>
    exact ih (T.insertSteps α.toSteps)
      (wellFormed_insertSteps hT (Pattern.isCanonicalSteps_toSteps α))

/-- `USeqTrie.ofPatterns ps` is zero-initialized at all non-root nodes. -/
public theorem allZero_ofPatterns [LinearOrder ι] (ps : List (Pattern ι)) :
    (USeqTrie.ofPatterns ps).AllZero := by
  unfold ofPatterns
  suffices ∀ (T : USeqTrie ι) (l : List (Pattern ι)),
      T.AllZero → (l.foldl (fun acc α ↦ acc.insertSteps α.toSteps) T).AllZero from
    this USeqTrie.empty ps allZero_empty
  intro T l hT
  induction l generalizing T with
  | nil => exact hT
  | cons α rest ih => exact ih (T.insertSteps α.toSteps) (allZero_insertSteps hT α.toSteps)

/-- Every pattern `α ∈ ps` is contained in `USeqTrie.ofPatterns ps`. -/
public theorem contains_ofPatterns_of_mem [LinearOrder ι] {ps : List (Pattern ι)}
    {α : Pattern ι} (hmem : α ∈ ps) :
    (USeqTrie.ofPatterns ps).contains α.toSteps := by
  unfold ofPatterns
  suffices ∀ (T : USeqTrie ι) (l : List (Pattern ι)),
      (T.contains α.toSteps ∨ α ∈ l) →
        (l.foldl (fun acc β ↦ acc.insertSteps β.toSteps) T).contains α.toSteps from
    this USeqTrie.empty ps (Or.inr hmem)
  intro T l h
  induction l generalizing T with
  | nil =>
    rcases h with hT | hnil
    · exact hT
    · simp at hnil
  | cons β rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with hT | hmem'
    · left; exact contains_insertSteps_of_contains hT
    · rcases List.mem_cons.mp hmem' with rfl | hrest
      · left; exact contains_insertSteps_self T α.toSteps
      · right; exact hrest

/-- Every nonempty path contained in `USeqTrie.ofPatterns ps` is a prefix extension of some
pattern in `ps`. -/
public theorem contains_ofPatterns_iff [LinearOrder ι] (ps : List (Pattern ι))
    {steps : List (ExtStep ι)} (hne : steps ≠ []) :
    (USeqTrie.ofPatterns ps).contains steps ↔ ∃ α ∈ ps, steps <+: α.toSteps := by
  unfold ofPatterns
  suffices ∀ (T : USeqTrie ι) (l : List (Pattern ι)),
      (l.foldl (fun acc β ↦ acc.insertSteps β.toSteps) T).contains steps ↔
        T.contains steps ∨ ∃ α ∈ l, steps <+: α.toSteps by
    rw [this USeqTrie.empty ps]
    have hempty : ¬ USeqTrie.empty.contains steps := by
      cases steps with
      | nil => exact (hne rfl).elim
      | cons _ _ => simp [contains, lookup?, empty, children]
    simp [hempty]
  intro T l
  induction l generalizing T with
  | nil => simp
  | cons β rest ih =>
    simp only [List.foldl_cons, ih, contains_insertSteps_iff, List.mem_cons]
    constructor
    · rintro ((hT | hpre) | ⟨α, hα, hpre⟩)
      · left; exact hT
      · right; exact ⟨β, Or.inl rfl, hpre⟩
      · right; exact ⟨α, Or.inr hα, hpre⟩
    · rintro (hT | ⟨α, rfl | hrest, hpre⟩)
      · left; left; exact hT
      · left; right; exact hpre
      · right; exact ⟨α, hrest, hpre⟩

/-! ### `SupCalc` Depth-First Traversal on `USeqTrie` (Section 3.1, `main.tex:366-380`) -/

/-- Depth-first `SupCalc` update across a child forest of a `USeqTrie` against sequence `S`. -/
private noncomputable def supCalcChildren [LinearOrder ι]
    (S : UncertainSeq ι) (w : ι → ℝ) (pref : Pattern ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) :
    List (ExtStep ι × USeqTrie ι) → List (ExtStep ι × USeqTrie ι)
  | [] => []
  | (s, .node v cs) :: tail =>
    let childPat := pref.extend s
    let childArr := supCalcStep S isRoot parentArr s
    let childMax := listMaxReal ((List.finRange S.events.length).map childArr)
    let newVal := v + childMax * sWeight w childPat
    let newCs := supCalcChildren S w childPat false childArr cs
    (s, .node newVal newCs) :: supCalcChildren S w pref isRoot parentArr tail

/-- **`SupCalc` single-sequence update** (Section 3.1, `main.tex:366-378`): updates the stored
weighted expected support of every pattern node in `T` against uncertain sequence `S` in a single
depth-first pass. (Setting `w := fun _ ↦ 1` computes unweighted `expSup`.) -/
public noncomputable def supCalcSeq [LinearOrder ι] (S : UncertainSeq ι) (w : ι → ℝ) :
    USeqTrie ι → USeqTrie ι
  | .node v cs => .node v (supCalcChildren S w Pattern.empty true (fun _ ↦ 1) cs)

/-- **`SupCalc` full-database scan**: updates every pattern node in `T` by scanning all sequences
`S ∈ DB` one by one (`main.tex:366`). -/
public noncomputable def supCalcDB [LinearOrder ι] (DB : UncertainDB ι) (w : ι → ℝ)
    (T : USeqTrie ι) : USeqTrie ι :=
  DB.foldl (fun acc S ↦ supCalcSeq S w acc) T

private theorem map_fst_supCalcChildren [LinearOrder ι]
    (S : UncertainSeq ι) (w : ι → ℝ) (pref : Pattern ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) (cs : List (ExtStep ι × USeqTrie ι)) :
    (supCalcChildren S w pref isRoot parentArr cs).map Prod.fst = cs.map Prod.fst := by
  induction cs with
  | nil => simp [supCalcChildren]
  | cons p tail ih =>
    rcases p with ⟨s, c⟩
    cases c with
    | node v ccs =>
      simp only [supCalcChildren, List.map_cons, ih]

private theorem nodeCountChildren_supCalcChildren [LinearOrder ι]
    (S : UncertainSeq ι) (w : ι → ℝ) (pref : Pattern ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) :
    ∀ cs : List (ExtStep ι × USeqTrie ι),
      nodeCountChildren (supCalcChildren S w pref isRoot parentArr cs) = nodeCountChildren cs
  | [] => by simp [supCalcChildren]
  | (s, .node _ ccs) :: tail => by
    simp only [supCalcChildren, nodeCountChildren]
    rw [nodeCountChildren_supCalcChildren S w (pref.extend s) false _ ccs,
      nodeCountChildren_supCalcChildren S w pref isRoot parentArr tail]

/-- `supCalcSeq` preserves the number of non-root nodes `N` in the trie. -/
public theorem nonRootCount_supCalcSeq [LinearOrder ι] (S : UncertainSeq ι) (w : ι → ℝ)
    (T : USeqTrie ι) : (supCalcSeq S w T).nonRootCount = T.nonRootCount := by
  cases T with
  | node v cs => exact nodeCountChildren_supCalcChildren S w Pattern.empty true (fun _ ↦ 1) cs

/-- `supCalcDB` preserves the number of non-root nodes `N` in the trie. -/
public theorem nonRootCount_supCalcDB [LinearOrder ι] (DB : UncertainDB ι) (w : ι → ℝ)
    (T : USeqTrie ι) : (supCalcDB DB w T).nonRootCount = T.nonRootCount := by
  unfold supCalcDB
  induction DB generalizing T with
  | nil => rfl
  | cons S rest ih =>
    simp only [List.foldl_cons]
    rw [ih, nonRootCount_supCalcSeq]

private theorem wellFormedChildren_supCalcChildren [LinearOrder ι]
    (S : UncertainSeq ι) (w : ι → ℝ) (pref : Pattern ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) :
    ∀ (cs : List (ExtStep ι × USeqTrie ι)),
      WellFormedChildren pref.toSteps cs →
      WellFormedChildren pref.toSteps (supCalcChildren S w pref isRoot parentArr cs)
  | [], _ => by simp [supCalcChildren, WellFormedChildren]
  | (s, .node _ ccs) :: tail, hwf => by
    simp only [WellFormedChildren] at hwf
    rcases hwf with ⟨hcan, hnd, hccs, htail⟩
    simp only [supCalcChildren, WellFormedChildren]
    have hts : (pref.extend s).toSteps = pref.toSteps ++ [s] :=
      Pattern.toSteps_extend_of_canonical pref s hcan
    refine ⟨hcan, ?_, ?_, wellFormedChildren_supCalcChildren S w pref isRoot parentArr tail htail⟩
    · rw [map_fst_supCalcChildren]; exact hnd
    · rw [← hts]
      exact wellFormedChildren_supCalcChildren S w (pref.extend s) false _ ccs (hts ▸ hccs)

/-- `supCalcSeq` preserves `WellFormed`. -/
public theorem wellFormed_supCalcSeq [LinearOrder ι] (S : UncertainSeq ι) (w : ι → ℝ)
    {T : USeqTrie ι} (hT : T.WellFormed) : (supCalcSeq S w T).WellFormed := by
  cases T with
  | node v cs =>
    rcases hT with ⟨hnd, hwf⟩
    refine ⟨?_, ?_⟩
    · rw [map_fst_supCalcChildren]; exact hnd
    · have := wellFormedChildren_supCalcChildren S w Pattern.empty true (fun _ ↦ 1) cs
        (by simpa [Pattern.toSteps_empty] using hwf)
      simpa [Pattern.toSteps_empty] using this

/-- `supCalcDB` preserves `WellFormed`. -/
public theorem wellFormed_supCalcDB [LinearOrder ι] (DB : UncertainDB ι) (w : ι → ℝ)
    {T : USeqTrie ι} (hT : T.WellFormed) : (supCalcDB DB w T).WellFormed := by
  unfold supCalcDB
  induction DB generalizing T with
  | nil => exact hT
  | cons S rest ih =>
    simp only [List.foldl_cons]
    exact ih (wellFormed_supCalcSeq S w hT)

private theorem lookup_supCalcChildren [LinearOrder ι]
    (S : UncertainSeq ι) (w : ι → ℝ) (pref : Pattern ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) :
    ∀ (cs : List (ExtStep ι × USeqTrie ι)),
      WellFormedChildren pref.toSteps cs →
      isRoot = decide (pref.toSteps = []) →
      parentArr = supCalcDP S pref.toSteps →
      ∀ (s : ExtStep ι) (rest : List (ExtStep ι)),
        (((supCalcChildren S w pref isRoot parentArr cs).lookup s).bind
          (fun c ↦ c.lookup? rest)) =
        ((cs.lookup s).bind (fun c ↦ c.lookup? rest)).map
          (fun v ↦ v +
            S.maxPrSeq (Pattern.ofSteps (pref.toSteps ++ s :: rest)) *
              sWeight w (Pattern.ofSteps (pref.toSteps ++ s :: rest)))
  | [], _, _, _, _, _ => by simp [supCalcChildren, List.lookup]
  | (s', .node v ccs) :: tail, hwf, hisRoot, harr, s, rest => by
    simp only [WellFormedChildren] at hwf
    rcases hwf with ⟨hcan, _, hccs, htail⟩
    simp only [supCalcChildren, List.lookup]
    by_cases heq : s = s'
    · subst heq
      simp only [beq_self_eq_true, Option.bind_some]
      have hts : (pref.extend s).toSteps = pref.toSteps ++ [s] :=
        Pattern.toSteps_extend_of_canonical pref s hcan
      have hchildArr :
          supCalcStep S isRoot parentArr s = supCalcDP S (pref.extend s).toSteps := by
        rw [hts, harr, hisRoot]
        by_cases hnil : pref.toSteps = []
        · simp [hnil, supCalcDP_singleton, supCalcDP_nil]
        · rw [decide_eq_false hnil, supCalcDP_append_singleton S hnil s]
      have hchildNe_ts : (pref.extend s).toSteps ≠ [] := by rw [hts]; simp
      have hchildNe : (pref.extend s).Nonempty := (Pattern.toSteps_ne_nil_iff _).mp hchildNe_ts
      cases rest with
      | nil =>
        simp only [lookup?, val, Option.map_some]
        have hmax :
            listMaxReal ((List.finRange S.events.length).map (supCalcStep S isRoot parentArr s)) =
              S.maxPrSeq (pref.extend s) := by
          rw [hchildArr]
          exact supCalcDP_max_eq_maxPrSeq S hchildNe
        have hpat : Pattern.ofSteps (pref.toSteps ++ [s]) = pref.extend s := by
          rw [← hts, Pattern.ofSteps_toSteps]
        rw [hmax, hpat]
      | cons s₂ rest₂ =>
        simp only [lookup?, children]
        have ih := lookup_supCalcChildren S w (pref.extend s) false
          (supCalcStep S isRoot parentArr s) ccs (hts ▸ hccs)
          (by rw [decide_eq_false hchildNe_ts]) hchildArr s₂ rest₂
        have hcat : (pref.extend s).toSteps ++ s₂ :: rest₂ = pref.toSteps ++ s :: s₂ :: rest₂ := by
          rw [hts, List.append_assoc]; rfl
        rw [hcat] at ih
        exact ih
    · have hbeq : (s == s') = false := beq_eq_false_iff_ne.mpr heq
      simp only [hbeq]
      exact lookup_supCalcChildren S w pref isRoot parentArr tail htail hisRoot harr s rest

/-- **Single-sequence `SupCalc` exactness** (Section 3.1, `main.tex:366-378`):
for any well-formed `USeqTrie` `T` and nonempty path `steps`, updating `T` against `S` adds
`S.maxPrSeq (ofSteps steps) * sWeight w (ofSteps steps)` to the stored value at `steps`. -/
public theorem supCalcSeq_lookup [LinearOrder ι] (S : UncertainSeq ι) (w : ι → ℝ)
    {T : USeqTrie ι} (hT : T.WellFormed) {steps : List (ExtStep ι)} (hne : steps ≠ []) :
    (supCalcSeq S w T).lookup? steps =
      (T.lookup? steps).map
        (fun v ↦ v + S.maxPrSeq (Pattern.ofSteps steps) * sWeight w (Pattern.ofSteps steps)) := by
  cases T with
  | node v cs =>
    cases steps with
    | nil => exact (hne rfl).elim
    | cons s rest =>
      have hwf : WellFormedChildren (Pattern.empty (ι := ι)).toSteps cs := by
        simpa [Pattern.toSteps_empty] using hT.2
      have h := lookup_supCalcChildren S w Pattern.empty true (fun _ ↦ 1) cs hwf
        (by simp [Pattern.toSteps_empty]) (by simp [Pattern.toSteps_empty]) s rest
      simpa [supCalcSeq, lookup?, children, Pattern.toSteps_empty] using h

/-- **Full-database `SupCalc` exactness** (Section 3.1, `main.tex:366-380`):
scanning `DB` adds exact `WES DB w (ofSteps steps)` to every nonempty node in a well-formed
`USeqTrie`. -/
public theorem supCalcDB_lookup [LinearOrder ι] (DB : UncertainDB ι) (w : ι → ℝ)
    {T : USeqTrie ι} (hT : T.WellFormed) {steps : List (ExtStep ι)} (hne : steps ≠ []) :
    (supCalcDB DB w T).lookup? steps =
      (T.lookup? steps).map (fun v ↦ v + WES DB w (Pattern.ofSteps steps)) := by
  unfold supCalcDB
  induction DB generalizing T with
  | nil =>
    simp only [List.foldl_nil, wes_eq, expSup_eq, List.map_nil, List.sum_nil, zero_mul, add_zero]
    cases T.lookup? steps <;> rfl
  | cons S rest ih =>
    simp only [List.foldl_cons]
    rw [ih (wellFormed_supCalcSeq S w hT), supCalcSeq_lookup S w hT hne, Option.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply, wes_eq, expSup_eq, List.map_cons, List.sum_cons]
    ring

private theorem lookup_allZeroChildren [DecidableEq ι] :
    ∀ (cs : List (ExtStep ι × USeqTrie ι)),
      AllZeroChildren cs →
      ∀ (s : ExtStep ι) (rest : List (ExtStep ι)) (v : ℝ),
        ((cs.lookup s).bind (fun c ↦ c.lookup? rest)) = some v → v = 0
  | [], _, _, _, _, h => by simp [List.lookup] at h
  | (s', .node cv ccs) :: tail, hz, s, rest, v, h => by
    simp only [AllZeroChildren] at hz
    rcases hz with ⟨hcv, hccs, htail⟩
    simp only [List.lookup] at h
    by_cases heq : s = s'
    · subst heq
      simp only [beq_self_eq_true, Option.bind_some] at h
      cases rest with
      | nil =>
        simp only [lookup?, val, Option.some.injEq] at h
        rw [← h, hcv]
      | cons s₂ rest₂ =>
        simp only [lookup?, children] at h
        exact lookup_allZeroChildren ccs hccs s₂ rest₂ v h
    · have hbeq : (s == s') = false := beq_eq_false_iff_ne.mpr heq
      simp only [hbeq] at h
      exact lookup_allZeroChildren tail htail s rest v h

/-- In a zero-initialized `USeqTrie`, every contained nonempty path stores `0`. -/
public theorem lookup_eq_zero_of_allZero [DecidableEq ι] {T : USeqTrie ι} (h0 : T.AllZero)
    {steps : List (ExtStep ι)} (hne : steps ≠ []) (hmem : T.contains steps) :
    T.lookup? steps = some 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmem
  cases T with
  | node rv cs =>
    cases steps with
    | nil => exact (hne rfl).elim
    | cons s rest =>
      have hv0 := lookup_allZeroChildren cs h0 s rest v (by simpa [lookup?, children] using hv)
      rw [hv, hv0]

/-- On a zero-initialized well-formed `USeqTrie`, `supCalcDB DB w T` stores exact
`WES DB w (Pattern.ofSteps steps)` at every contained nonempty path. -/
public theorem supCalcDB_lookup_of_allZero [LinearOrder ι] (DB : UncertainDB ι) (w : ι → ℝ)
    {T : USeqTrie ι} (hT : T.WellFormed) (h0 : T.AllZero)
    {steps : List (ExtStep ι)} (hne : steps ≠ []) (hmem : T.contains steps) :
    (supCalcDB DB w T).lookup? steps = some (WES DB w (Pattern.ofSteps steps)) := by
  rw [supCalcDB_lookup DB w hT hne, lookup_eq_zero_of_allZero h0 hne hmem]
  simp

private theorem canonical_of_containsChildren [LinearOrder ι]
    (pref : List (ExtStep ι)) :
    ∀ (cs : List (ExtStep ι × USeqTrie ι)),
      WellFormedChildren pref cs →
      ∀ (s : ExtStep ι) (rest : List (ExtStep ι)),
        ((cs.lookup s).bind (fun c ↦ c.lookup? rest)).isSome →
        Pattern.IsCanonicalSteps (pref ++ s :: rest)
  | [], _, _, _, h => by simp [List.lookup] at h
  | (s', .node _ ccs) :: tail, hwf, s, rest, h => by
    simp only [WellFormedChildren] at hwf
    rcases hwf with ⟨hcan_s, _, hccs, htail⟩
    simp only [List.lookup] at h
    by_cases heq : s = s'
    · subst heq
      simp only [beq_self_eq_true, Option.bind_some] at h
      cases rest with
      | nil => exact hcan_s
      | cons s₂ rest₂ =>
        simp only [lookup?, children] at h
        have hrec := canonical_of_containsChildren (pref ++ [s]) ccs hccs s₂ rest₂ h
        simpa [List.append_assoc] using hrec
    · have hbeq : (s == s') = false := beq_eq_false_iff_ne.mpr heq
      simp only [hbeq] at h
      exact canonical_of_containsChildren pref tail htail s rest h

/-- Every path contained in a well-formed `USeqTrie` is canonical (`Pattern.IsCanonicalSteps`). -/
public theorem canonical_of_contains [LinearOrder ι] {T : USeqTrie ι} (hT : T.WellFormed)
    {steps : List (ExtStep ι)} (hmem : T.contains steps) :
    Pattern.IsCanonicalSteps steps := by
  cases T with
  | node _ cs =>
    cases steps with
    | nil => exact Pattern.isCanonicalSteps_nil
    | cons s rest =>
      have h := canonical_of_containsChildren [] cs hT.2 s rest
        (by simpa [contains, lookup?, children] using hmem)
      simpa using h

/-- Unweighted `SupCalc` (`w = fun _ ↦ 1`): on a zero-initialized well-formed `USeqTrie`,
`supCalcDB DB (fun _ ↦ 1) T` stores exact `expSup DB (Pattern.ofSteps steps)` at every
contained nonempty path. -/
public theorem supCalcDB_unweighted_lookup [LinearOrder ι] (DB : UncertainDB ι)
    {T : USeqTrie ι} (hT : T.WellFormed) (h0 : T.AllZero)
    {steps : List (ExtStep ι)} (hne : steps ≠ []) (hmem : T.contains steps) :
    (supCalcDB DB (fun _ ↦ 1) T).lookup? steps = some (expSup DB (Pattern.ofSteps steps)) := by
  rw [supCalcDB_lookup_of_allZero DB (fun _ ↦ 1) hT h0 hne hmem]
  congr 1
  have hcan : Pattern.IsCanonicalSteps steps := canonical_of_contains hT hmem
  have hpat_ne : (Pattern.ofSteps steps).Nonempty := by
    rw [← Pattern.toSteps_ne_nil_iff, Pattern.toSteps_ofSteps hcan]
    exact hne
  rw [wes_eq, sWeight_eq]
  have hlen_pos : (0 : ℝ) < ((Pattern.ofSteps steps).itemLength : ℝ) :=
    Nat.cast_pos.mpr ((Pattern.itemLength_pos_iff _).mpr hpat_ne)
  have hnum :
      ((Pattern.ofSteps steps).events.map (fun e ↦ ∑ _i ∈ e, (1 : ℝ))).sum =
        ((Pattern.ofSteps steps).itemLength : ℝ) := by
    rw [Pattern.itemLength_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    induction (Pattern.ofSteps steps).events with
    | nil => simp
    | cons e es ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  rw [hnum, div_self (ne_of_gt hlen_pos), mul_one]

/-! ### `O(N)` Frequent-Pattern Extraction and Dead-Branch Pruning (`main.tex:384`) -/

/-- DFS extraction of all nodes in a child forest whose stored value is `≥ threshold`. -/
private noncomputable def extractFrequentChildren [LinearOrder ι]
    (pref : Pattern ι) (threshold : ℝ) :
    List (ExtStep ι × USeqTrie ι) → List (Pattern ι × ℝ)
  | [] => []
  | (s, .node v cs) :: tail =>
    let childPat := pref.extend s
    let here := by
      classical
      exact if threshold ≤ v then [(childPat, v)] else []
    here ++ extractFrequentChildren childPat threshold cs ++
      extractFrequentChildren pref threshold tail

/-- Extract all nonempty patterns stored in `T` with value `≥ threshold` in a single `O(N)`
DFS pass (Section 3.1, `main.tex:384`). -/
public noncomputable def extractFrequent [LinearOrder ι] (T : USeqTrie ι) (threshold : ℝ) :
    List (Pattern ι × ℝ) :=
  match T with
  | .node _ cs => extractFrequentChildren Pattern.empty threshold cs

/-- Bottom-up `O(N)` pruning of dead branches from a child forest: deletes any subtree containing
no node with value `≥ threshold`, while preserving routing ancestors of frequent descendants. -/
private noncomputable def pruneDeadChildren (threshold : ℝ) :
    List (ExtStep ι × USeqTrie ι) → List (ExtStep ι × USeqTrie ι)
  | [] => []
  | (s, .node v cs) :: tail =>
    let prunedCs := pruneDeadChildren threshold cs
    let rest := pruneDeadChildren threshold tail
    by
      classical
      exact if threshold ≤ v ∨ !prunedCs.isEmpty then (s, .node v prunedCs) :: rest else rest

/-- Bottom-up `O(N)` dead-branch pruning on a `USeqTrie` (`main.tex:384`). -/
public noncomputable def pruneDead (T : USeqTrie ι) (threshold : ℝ) : USeqTrie ι :=
  match T with
  | .node v cs => .node v (pruneDeadChildren threshold cs)

private theorem mem_extractFrequentChildren_iff [LinearOrder ι]
    (pref : Pattern ι) (threshold : ℝ) :
    ∀ (cs : List (ExtStep ι × USeqTrie ι)),
      (cs.map Prod.fst).Nodup →
      WellFormedChildren pref.toSteps cs →
      ∀ (α : Pattern ι) (v : ℝ),
        (α, v) ∈ extractFrequentChildren pref threshold cs ↔
          ∃ (s : ExtStep ι) (rest : List (ExtStep ι)),
            α.toSteps = pref.toSteps ++ s :: rest ∧
            ((cs.lookup s).bind (fun c ↦ c.lookup? rest)) = some v ∧
            threshold ≤ v
  | [], _, _, _, _ => by
    simp [extractFrequentChildren, List.lookup]
  | (s', .node cv ccs) :: tail, hnd, hwf, α, v => by
    classical
    simp only [WellFormedChildren] at hwf
    rcases hwf with ⟨hcan_s', hnd_c, hccs, htail⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hts : (pref.extend s').toSteps = pref.toSteps ++ [s'] :=
      Pattern.toSteps_extend_of_canonical pref s' hcan_s'
    have ih_c := mem_extractFrequentChildren_iff (pref.extend s') threshold ccs hnd_c
      (hts ▸ hccs) α v
    have ih_t := mem_extractFrequentChildren_iff pref threshold tail hnd.2 htail α v
    simp only [extractFrequentChildren, List.mem_append]
    constructor
    · rintro ((hhere | hc) | ht)
      · split_ifs at hhere with hge
        · simp only [List.mem_singleton, Prod.mk.injEq] at hhere
          rcases hhere with ⟨rfl, rfl⟩
          refine ⟨s', [], hts, ?_, hge⟩
          simp [List.lookup, lookup?, val]
        · simp at hhere
      · rcases ih_c.mp hc with ⟨s₂, rest₂, hαts, hlu, hge⟩
        refine ⟨s', s₂ :: rest₂, ?_, ?_, hge⟩
        · rw [hαts, hts, List.append_assoc]; rfl
        · simpa [List.lookup, lookup?, children] using hlu
      · rcases ih_t.mp ht with ⟨s, rest, hαts, hlu, hge⟩
        have hne : s ≠ s' := by
          intro heq
          subst heq
          have hmem_k : s ∈ tail.map Prod.fst := by
            have hmem_lu : ∀ {l : List (ExtStep ι × USeqTrie ι)} {c : USeqTrie ι},
                l.lookup s = some c → s ∈ l.map Prod.fst := by
              intro l
              induction l with
              | nil => intro _ hl; simp [List.lookup] at hl
              | cons q qt ihq =>
                intro c hl
                rcases q with ⟨q1, q2⟩
                simp only [List.lookup] at hl
                by_cases hq : s = q1
                · subst hq; exact List.mem_cons_self
                · have hbeq : (s == q1) = false := beq_eq_false_iff_ne.mpr hq
                  simp only [hbeq] at hl
                  exact List.mem_cons_of_mem _ (ihq hl)
            cases hlu' : tail.lookup s with
            | none => simp [hlu'] at hlu
            | some c => exact hmem_lu hlu'
          exact hnd.1 hmem_k
        refine ⟨s, rest, hαts, ?_, hge⟩
        have hbeq : (s == s') = false := beq_eq_false_iff_ne.mpr hne
        simp only [List.lookup, hbeq]
        exact hlu
    · rintro ⟨s, rest, hαts, hlu, hge⟩
      simp only [List.lookup] at hlu
      by_cases heq : s = s'
      · subst heq
        simp only [beq_self_eq_true, Option.bind_some] at hlu
        cases rest with
        | nil =>
          left; left
          simp only [lookup?, val, Option.some.injEq] at hlu
          subst hlu
          have hαeq : α = pref.extend s := Pattern.toSteps_injective (by rw [hαts, hts])
          subst hαeq
          simp [hge]
        | cons s₂ rest₂ =>
          left; right
          apply ih_c.mpr
          refine ⟨s₂, rest₂, ?_, ?_, hge⟩
          · rw [hαts, hts, List.append_assoc]; rfl
          · simpa [lookup?, children] using hlu
      · right
        have hbeq : (s == s') = false := beq_eq_false_iff_ne.mpr heq
        simp only [hbeq] at hlu
        exact ih_t.mpr ⟨s, rest, hαts, hlu, hge⟩

/-- Exact characterization of `extractFrequent` on any well-formed `USeqTrie`. -/
public theorem mem_extractFrequent_iff [LinearOrder ι] {T : USeqTrie ι} (hT : T.WellFormed)
    (threshold : ℝ) (α : Pattern ι) (v : ℝ) :
    (α, v) ∈ T.extractFrequent threshold ↔
      α.Nonempty ∧ T.lookup? α.toSteps = some v ∧ threshold ≤ v := by
  cases T with
  | node rv cs =>
    have hwf : WellFormedChildren (Pattern.empty (ι := ι)).toSteps cs := by
      simpa [Pattern.toSteps_empty] using hT.2
    have h := mem_extractFrequentChildren_iff Pattern.empty threshold cs hT.1 hwf α v
    simp only [extractFrequent, Pattern.toSteps_empty, List.nil_append] at h ⊢
    rw [h]
    constructor
    · rintro ⟨s, rest, hts, hlu, hge⟩
      have hne : α.Nonempty := (Pattern.toSteps_ne_nil_iff α).mp (by rw [hts]; simp)
      refine ⟨hne, ?_, hge⟩
      rw [hts]
      exact hlu
    · rintro ⟨hne, hlu, hge⟩
      cases hts : α.toSteps with
      | nil => exact ((Pattern.toSteps_ne_nil_iff α).mpr hne hts).elim
      | cons s rest =>
        rw [hts] at hlu
        exact ⟨s, rest, rfl, hlu, hge⟩

/-- **End-to-end `SupCalc` + `extractFrequent` soundness and completeness**:
running `supCalcDB DB w T` on a zero-initialized well-formed `USeqTrie` `T` and extracting
nodes `≥ threshold` yields precisely the nonempty patterns stored in `T` whose exact
`WES DB w α ≥ threshold`. -/
public theorem mem_extractFrequent_supCalcDB_iff [LinearOrder ι] (DB : UncertainDB ι) (w : ι → ℝ)
    {T : USeqTrie ι} (hT : T.WellFormed) (h0 : T.AllZero) (threshold : ℝ) (α : Pattern ι) :
    α ∈ ((supCalcDB DB w T).extractFrequent threshold).map Prod.fst ↔
      α.Nonempty ∧ T.contains α.toSteps ∧ threshold ≤ WES DB w α := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨β, v⟩, hmem, rfl⟩
    obtain ⟨hne, hlu, hge⟩ := (mem_extractFrequent_iff (wellFormed_supCalcDB DB w hT)
      threshold β v).mp hmem
    have hts_ne : β.toSteps ≠ [] := (Pattern.toSteps_ne_nil_iff β).mpr hne
    have hsup := supCalcDB_lookup DB w hT hts_ne
    rw [hlu] at hsup
    cases hTlu : T.lookup? β.toSteps with
    | none => simp [hTlu] at hsup
    | some v0 =>
      have hcont : T.contains β.toSteps := by simp [contains, hTlu]
      have hv0 := lookup_eq_zero_of_allZero h0 hts_ne hcont
      rw [hv0] at hsup
      simp only [Option.map_some, zero_add, Pattern.ofSteps_toSteps, Option.some.injEq] at hsup
      rw [hsup] at hge
      exact ⟨hne, hcont, hge⟩
  · rintro ⟨hne, hcont, hge⟩
    have hts_ne : α.toSteps ≠ [] := (Pattern.toSteps_ne_nil_iff α).mpr hne
    have hlu := supCalcDB_lookup_of_allZero DB w hT h0 hts_ne hcont
    rw [Pattern.ofSteps_toSteps] at hlu
    exact ⟨(α, WES DB w α),
      (mem_extractFrequent_iff (wellFormed_supCalcDB DB w hT) threshold α _).mpr ⟨hne, hlu, hge⟩,
      rfl⟩

private theorem extractFrequentChildren_pruneDeadChildren [LinearOrder ι]
    (pref : Pattern ι) (threshold : ℝ) :
    ∀ cs : List (ExtStep ι × USeqTrie ι),
      extractFrequentChildren pref threshold (pruneDeadChildren threshold cs) =
        extractFrequentChildren pref threshold cs
  | [] => by simp [pruneDeadChildren]
  | (s, .node v ccs) :: tail => by
    classical
    simp only [pruneDeadChildren]
    have ih_c := extractFrequentChildren_pruneDeadChildren (pref.extend s) threshold ccs
    have ih_t := extractFrequentChildren_pruneDeadChildren pref threshold tail
    by_cases hkeep : threshold ≤ v ∨ !(pruneDeadChildren threshold ccs).isEmpty
    · simp only [hkeep, ↓reduceIte, extractFrequentChildren, ih_c, ih_t]
    · simp only [hkeep, ↓reduceIte, extractFrequentChildren, ih_t]
      push Not at hkeep
      have hlt : ¬ threshold ≤ v := not_le.mpr hkeep.1
      have hemp : pruneDeadChildren threshold ccs = [] := by
        cases hp : pruneDeadChildren threshold ccs with
        | nil => rfl
        | cons _ _ => simp [hp] at hkeep
      have hc_nil : extractFrequentChildren (pref.extend s) threshold ccs = [] := by
        rw [← ih_c, hemp]
        simp [extractFrequentChildren]
      simp [hlt, hc_nil]

/-- Dead-branch pruning preserves the exact list of frequent patterns extracted from `T`. -/
public theorem extractFrequent_pruneDead [LinearOrder ι] (T : USeqTrie ι) (threshold : ℝ) :
    (T.pruneDead threshold).extractFrequent threshold = T.extractFrequent threshold := by
  cases T with
  | node _ cs => exact extractFrequentChildren_pruneDeadChildren Pattern.empty threshold cs

private theorem nodeCountChildren_pruneDeadChildren_le (threshold : ℝ) :
    ∀ cs : List (ExtStep ι × USeqTrie ι),
      nodeCountChildren (pruneDeadChildren threshold cs) ≤ nodeCountChildren cs
  | [] => by simp [pruneDeadChildren]
  | (s, .node v ccs) :: tail => by
    classical
    simp only [pruneDeadChildren]
    have ih_c := nodeCountChildren_pruneDeadChildren_le threshold ccs
    have ih_t := nodeCountChildren_pruneDeadChildren_le threshold tail
    split_ifs
    · simp only [nodeCountChildren]; omega
    · simp only [nodeCountChildren]; omega

/-- Dead-branch pruning never increases the number of non-root nodes in `T`. -/
public theorem nonRootCount_pruneDead_le (T : USeqTrie ι) (threshold : ℝ) :
    (T.pruneDead threshold).nonRootCount ≤ T.nonRootCount := by
  cases T with
  | node _ cs => exact nodeCountChildren_pruneDeadChildren_le threshold cs

/-! ### Exact Time-Complexity Bounds of `SupCalc` and Pruning (`main.tex:381-385`) -/

/-- Exact DP array cell updates performed by `supCalcChildren` on a child forest against a
sequence of length `n`: each non-root node computes `n` array entries (one per event in `S`). -/
private def supCalcSeqWorkChildren (n : ℕ) : List (ExtStep ι × USeqTrie ι) → ℕ
  | [] => 0
  | (_, .node _ cs) :: tail => n + supCalcSeqWorkChildren n cs + supCalcSeqWorkChildren n tail

/-- Total DP cell updates of `SupCalc` updating trie `T` against a single sequence `S`. -/
public def supCalcSeqWork (S : UncertainSeq ι) : USeqTrie ι → ℕ
  | .node _ cs => supCalcSeqWorkChildren S.events.length cs

/-- Total DP cell updates of `SupCalc` updating trie `T` across an entire database `DB`. -/
public def supCalcDBWork (DB : UncertainDB ι) (T : USeqTrie ι) : ℕ :=
  (DB.map (fun S ↦ supCalcSeqWork S T)).sum

/-- Total node visits performed by a single-pass `extractFrequent` or `pruneDead` traversal. -/
private def visitWorkChildren : List (ExtStep ι × USeqTrie ι) → ℕ
  | [] => 0
  | (_, .node _ cs) :: tail => 1 + visitWorkChildren cs + visitWorkChildren tail

/-- Exact node visits of `extractFrequent` / `pruneDead` on `T`. -/
public def extractFrequentWork : USeqTrie ι → ℕ
  | .node _ cs => 1 + visitWorkChildren cs

private theorem supCalcSeqWorkChildren_eq (n : ℕ) :
    ∀ cs : List (ExtStep ι × USeqTrie ι),
      supCalcSeqWorkChildren n cs = nodeCountChildren cs * n
  | [] => by simp [supCalcSeqWorkChildren, nodeCountChildren]
  | (_, .node _ ccs) :: tail => by
    simp only [supCalcSeqWorkChildren, nodeCountChildren]
    rw [supCalcSeqWorkChildren_eq n ccs, supCalcSeqWorkChildren_eq n tail]
    ring

/-- **`SupCalc` single-sequence complexity (`O(N * |S|)`, `main.tex:382`)**:
updating `N = T.nonRootCount` nodes against `S` performs exactly `N * S.events.length` cell
updates. -/
public theorem supCalcSeqWork_eq (S : UncertainSeq ι) (T : USeqTrie ι) :
    supCalcSeqWork S T = T.nonRootCount * S.events.length := by
  cases T with
  | node _ cs => exact supCalcSeqWorkChildren_eq S.events.length cs

/-- **`SupCalc` full-database complexity (`O(|DB| * N * k)`, `main.tex:382-383`)**:
if every sequence in `DB` has at most `k` events, scanning all of `DB` against a trie with
`N = T.nonRootCount` non-root nodes performs at most `DB.length * N * k` DP cell updates. -/
public theorem supCalcDBWork_le (DB : UncertainDB ι) (T : USeqTrie ι) {k : ℕ}
    (hk : ∀ S ∈ DB, S.events.length ≤ k) :
    supCalcDBWork DB T ≤ DB.length * T.nonRootCount * k := by
  unfold supCalcDBWork
  induction DB with
  | nil => simp
  | cons S rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hS : supCalcSeqWork S T ≤ T.nonRootCount * k := by
      rw [supCalcSeqWork_eq]
      exact Nat.mul_le_mul_left T.nonRootCount (hk S List.mem_cons_self)
    have hrest := ih fun S' hS' ↦ hk S' (List.mem_cons_of_mem S hS')
    calc
      supCalcSeqWork S T + (rest.map (fun S' ↦ supCalcSeqWork S' T)).sum
          ≤ T.nonRootCount * k + rest.length * T.nonRootCount * k := Nat.add_le_add hS hrest
      _ = (rest.length + 1) * T.nonRootCount * k := by ring

private theorem visitWorkChildren_eq :
    ∀ cs : List (ExtStep ι × USeqTrie ι), visitWorkChildren cs = nodeCountChildren cs
  | [] => by simp [visitWorkChildren, nodeCountChildren]
  | (_, .node _ ccs) :: tail => by
    simp only [visitWorkChildren, nodeCountChildren]
    rw [visitWorkChildren_eq ccs, visitWorkChildren_eq tail]

/-- **False-positive pruning complexity (`O(N)`, `main.tex:384`)**:
extracting frequent patterns and removing false positives visits each node of `T` exactly once
(`1 + N` total node visits). -/
public theorem extractFrequentWork_eq (T : USeqTrie ι) :
    extractFrequentWork T = T.nodeCount := by
  cases T with
  | node _ cs => simp [extractFrequentWork, nodeCount, visitWorkChildren_eq]

end USeqTrie

end Papers.arxiv_2404_01347
