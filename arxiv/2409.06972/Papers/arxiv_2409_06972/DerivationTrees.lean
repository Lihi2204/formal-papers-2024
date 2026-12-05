module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06972.Grammars
public import Papers.arxiv_2409_06972.OrderedTrees

/-!
# Derivation Trees, Neighboring Paths, and Slow-Branching Trees

This module formalizes grammar-labeled derivation trees (Definitions 1, 4, 5, and 6 of
`arXiv:2409.06972`), nonterminal neighboring paths, slow-branching trees and their
relaxed variant, context-dependent node pair restrictions (Conditions 1–2 of
Theorem 1), and the exact equivalence between derivations in linear core general grammars and their
derivation trees.

## Main definitions

* `LabeledOrderedTree.IsNonterminalNode`, `LabeledOrderedTree.IsTerminalNode`,
  `LabeledOrderedTree.nonEpsLeaves`, `LabeledOrderedTree.frontier`.
* `LabeledOrderedTree.IsNonterminalNeighboringPaths`: Definition 1 items 1–4.
* `LabeledOrderedTree.IsBranchingNonterminal`, `LabeledOrderedTree.branchingDegree`,
  `LabeledOrderedTree.IsSlowBranching`, `LabeledOrderedTree.IsSlowBranchingOfDegree`,
  `LabeledOrderedTree.IsAltSlowBranching`: Definitions 5 and 6.
* `ruleTree`, `DerivationTree`, `IsDerivationTree`: Definition 4.
* `DerivationTree.CtxBoundOnNeighboring`, `DerivationTree.CtxOnlyOnNeighboring`.

## Main results

* `derives_of_isDerivationTree`, `exists_derivationTree_of_derives`,
  `mem_language_iff_exists_derivationTree`: correspondence between derivations and derivation trees.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

namespace LabeledOrderedTree

variable {T : Type u} {N : Type v}

/-- `t.IsNonterminalNode v` holds when `v` is a node of `t` labeled with a nonterminal. -/
def IsNonterminalNode (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) : Prop :=
  ∃ A : N, t.labelAt v = some (some (.nonterminal A))

/-- `t.IsTerminalNode v` holds when `v` is a node of `t` labeled with a terminal or `ε` (`none`).
Matches Example 2 of `arXiv:2409.06972`, where `ε`-leaves are square terminal nodes. -/
def IsTerminalNode (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) : Prop :=
  (∃ a : T, t.labelAt v = some (some (.terminal a))) ∨ t.labelAt v = some none

/-- `t.IsEpsNode v` holds when `v` is labeled with `ε` (`none`). -/
def IsEpsNode (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) : Prop :=
  t.labelAt v = some none

theorem isNonterminalNode_iff (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    t.IsNonterminalNode v ↔ ∃ A : N, t.labelAt v = some (some (.nonterminal A)) := by rfl

theorem isTerminalNode_iff (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    t.IsTerminalNode v ↔
      (∃ a : T, t.labelAt v = some (some (.terminal a))) ∨ t.labelAt v = some none := by rfl

theorem isEpsNode_iff (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    t.IsEpsNode v ↔ t.labelAt v = some none := by rfl

theorem isNode_of_isNonterminalNode {t : LabeledOrderedTree (Option (Symbol T N))} {v : TreeAddr}
    (h : t.IsNonterminalNode v) : t.IsNode v := by
  rcases h with ⟨A, hA⟩
  rw [isNode_iff]
  rw [labelAt_iff] at hA
  cases hs : t.subtreeAt v with
  | none => simp [hs] at hA
  | some _ => rfl

theorem isNode_of_isTerminalNode {t : LabeledOrderedTree (Option (Symbol T N))} {v : TreeAddr}
    (h : t.IsTerminalNode v) : t.IsNode v := by
  rw [isNode_iff]
  rcases h with ⟨a, ha⟩ | he
  · rw [labelAt_iff] at ha
    cases hs : t.subtreeAt v with
    | none => simp [hs] at ha
    | some _ => rfl
  · rw [labelAt_iff] at he
    cases hs : t.subtreeAt v with
    | none => simp [hs] at he
    | some _ => rfl

theorem not_isTerminalNode_of_isNonterminalNode {t : LabeledOrderedTree (Option (Symbol T N))}
    {v : TreeAddr} (h : t.IsNonterminalNode v) : ¬ t.IsTerminalNode v := by
  rcases h with ⟨A, hA⟩
  rintro (⟨a, ha⟩ | he)
  · rw [hA] at ha; cases ha
  · rw [hA] at he; cases he

theorem isNonterminalNode_or_isTerminalNode {t : LabeledOrderedTree (Option (Symbol T N))}
    {v : TreeAddr} (hv : t.IsNode v) : t.IsNonterminalNode v ∨ t.IsTerminalNode v := by
  rw [isNode_iff] at hv
  cases hs : t.subtreeAt v with
  | none => simp [hs] at hv
  | some s =>
    cases hl : s.label with
    | none => exact Or.inr (Or.inr (by simp [labelAt_iff, hs, hl]))
    | some sym =>
      cases sym with
      | terminal a => exact Or.inr (Or.inl ⟨a, by simp [labelAt_iff, hs, hl]⟩)
      | nonterminal A => exact Or.inl ⟨A, by simp [labelAt_iff, hs, hl]⟩

mutual
/-- Left-to-right list of non-`ε` leaf addresses of `t`. -/
def nonEpsLeaves : LabeledOrderedTree (Option (Symbol T N)) → List TreeAddr
  | .node a [] => match a with | none => [] | some _ => [[]]
  | .node _ (c :: cs) => nonEpsLeavesGo 0 (c :: cs)

/-- Auxiliary recursion over child lists for `nonEpsLeaves`. -/
def nonEpsLeavesGo (idx : ℕ) : List (LabeledOrderedTree (Option (Symbol T N))) → List TreeAddr
  | [] => []
  | c :: rest => (nonEpsLeaves c).map (idx :: ·) ++ nonEpsLeavesGo (idx + 1) rest
end

mutual
/-- Frontier (yield) of a derivation tree: left-to-right concatenation of non-`ε` leaf labels. -/
def frontier : LabeledOrderedTree (Option (Symbol T N)) → List (Symbol T N)
  | .node a [] => match a with | none => [] | some s => [s]
  | .node _ (c :: cs) => frontierGo (c :: cs)

/-- Auxiliary recursion over child lists for `frontier`. -/
def frontierGo : List (LabeledOrderedTree (Option (Symbol T N))) → List (Symbol T N)
  | [] => []
  | c :: rest => frontier c ++ frontierGo rest
end

theorem frontierGo_eq_flatMap (cs : List (LabeledOrderedTree (Option (Symbol T N)))) :
    frontierGo cs = cs.flatMap frontier := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [frontierGo, ih]

theorem nonEpsLeaves_node_cons (a : Option (Symbol T N))
    (c : LabeledOrderedTree (Option (Symbol T N)))
    (cs : List (LabeledOrderedTree (Option (Symbol T N)))) :
    (node a (c :: cs)).nonEpsLeaves = nonEpsLeavesGo 0 (c :: cs) := by rfl

theorem frontier_node_nil_none :
    (node (none : Option (Symbol T N)) []).frontier = [] := by rfl

theorem frontier_node_nil_some (s : Symbol T N) :
    (node (some s) []).frontier = [s] := by rfl

theorem frontier_node_cons (a : Option (Symbol T N))
    (c : LabeledOrderedTree (Option (Symbol T N)))
    (cs : List (LabeledOrderedTree (Option (Symbol T N)))) :
    (node a (c :: cs)).frontier = (c :: cs).flatMap frontier := by
  simp only [frontier, frontierGo_eq_flatMap]

private theorem mem_nonEpsLeavesGo (cs : List (LabeledOrderedTree (Option (Symbol T N))))
    (idx : ℕ) (v : TreeAddr) :
    v ∈ nonEpsLeavesGo idx cs ↔
      ∃ (k : ℕ) (hk : k < cs.length) (rest : TreeAddr),
        v = (idx + k) :: rest ∧ rest ∈ nonEpsLeaves cs[k] := by
  induction cs generalizing idx with
  | nil => simp [nonEpsLeavesGo]
  | cons c rest ih =>
    simp only [nonEpsLeavesGo, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨k, hk, r, rfl, hr⟩)
      · exact ⟨0, Nat.zero_lt_succ _, r, by simp, hr⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, r, by simp [Nat.add_assoc, Nat.add_comm 1], hr⟩
    · rintro ⟨k, hk, r, rfl, hr⟩
      cases k with
      | zero => exact Or.inl ⟨r, hr, by simp⟩
      | succ k' =>
        exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, r,
          by simp [Nat.add_assoc, Nat.add_comm 1], hr⟩

theorem mem_nonEpsLeaves_iff (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    v ∈ t.nonEpsLeaves ↔ t.IsLeaf v ∧ ¬ t.IsEpsNode v := by
  induction t using ind generalizing v with
  | hnode a cs ih =>
    cases cs with
    | nil =>
      cases a with
      | none =>
        simp only [nonEpsLeaves, List.not_mem_nil, false_iff, not_and, not_not]
        intro hv
        rcases (isLeaf_iff_subtreeAt _ _).mp hv with ⟨b, hb⟩
        cases v with
        | nil => simp [IsEpsNode, labelAt_iff, subtreeAt_nil, label_node]
        | cons _ _ => simp [subtreeAt_cons] at hb
      | some s =>
        cases v with
        | nil =>
          simp [nonEpsLeaves, isLeaf_iff_subtreeAt, subtreeAt_nil, IsEpsNode, labelAt_iff,
            label_node]
        | cons _ _ =>
          simp [nonEpsLeaves, isLeaf_iff_subtreeAt, subtreeAt_cons]
    | cons c rest =>
      cases v with
      | nil =>
        simp only [nonEpsLeaves_node_cons, isLeaf_iff_subtreeAt, subtreeAt_nil,
          Option.some.injEq, node.injEq, reduceCtorEq, and_false, exists_false, false_and,
          iff_false]
        intro h
        rcases (mem_nonEpsLeavesGo (c :: rest) 0 []).mp h with ⟨_, _, _, heq, _⟩
        cases heq
      | cons i r =>
        simp only [nonEpsLeaves_node_cons, mem_nonEpsLeavesGo, Nat.zero_add,
          isLeaf_iff_subtreeAt, IsEpsNode, labelAt_iff, subtreeAt_cons]
        constructor
        · rintro ⟨k, hk, r', heq, hr'⟩
          rcases List.cons.inj heq with ⟨rfl, rfl⟩
          rw [List.getElem?_eq_getElem hk, Option.bind_some]
          have hsub := (ih (c :: rest)[i] (List.getElem_mem hk) r).mp hr'
          exact ⟨(isLeaf_iff_subtreeAt _ _).mp hsub.1,
            by simpa [IsEpsNode, labelAt_iff] using hsub.2⟩
        · rintro ⟨⟨b, hb⟩, hne⟩
          cases hcs : (c :: rest)[i]? with
          | none => simp [hcs] at hb
          | some ch =>
            rcases List.getElem?_eq_some_iff.mp hcs with ⟨hi, rfl⟩
            simp only [hcs, Option.bind_some] at hb hne
            exact ⟨i, hi, r, rfl, (ih _ (List.getElem_mem hi) r).mpr
              ⟨(isLeaf_iff_subtreeAt _ _).mpr ⟨b, hb⟩, by simpa [IsEpsNode, labelAt_iff] using hne⟩⟩

theorem nonEpsLeaves_pairwise_addrLt (t : LabeledOrderedTree (Option (Symbol T N))) :
    t.nonEpsLeaves.Pairwise addrLt := by
  induction t using ind with
  | hnode a cs ih =>
    cases cs with
    | nil => cases a <;> simp [nonEpsLeaves]
    | cons c rest =>
      rw [nonEpsLeaves_node_cons]
      have hgo : ∀ (l : List (LabeledOrderedTree (Option (Symbol T N)))) (idx : ℕ),
          (∀ ch ∈ l, ch.nonEpsLeaves.Pairwise addrLt) →
          (nonEpsLeavesGo idx l).Pairwise addrLt := by
        intro l idx hl
        induction l generalizing idx with
        | nil => simp [nonEpsLeavesGo]
        | cons ch rs ihr =>
          simp only [nonEpsLeavesGo, List.pairwise_append]
          refine ⟨?_, ihr (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem ch hx)), ?_⟩
          · exact (hl ch List.mem_cons_self).map (idx :: ·)
              (fun _ _ h => (addrLt_cons_iff idx idx _ _).mpr (Or.inr ⟨rfl, h⟩))
          · intro u hu v hv
            rcases List.mem_map.mp hu with ⟨ru, _, rfl⟩
            rcases (mem_nonEpsLeavesGo rs (idx + 1) v).mp hv with ⟨k, _, rv, rfl, _⟩
            exact (addrLt_cons_iff idx (idx + 1 + k) ru rv).mpr (Or.inl (by omega))
      exact hgo (c :: rest) 0 ih

theorem nonEpsLeaves_nodup (t : LabeledOrderedTree (Option (Symbol T N))) :
    t.nonEpsLeaves.Nodup :=
  (nonEpsLeaves_pairwise_addrLt t).imp (fun {a b} (h : addrLt a b) (heq : a = b) =>
    addrLt_irrefl a (heq ▸ h))

theorem frontier_length_eq_nonEpsLeaves_length (t : LabeledOrderedTree (Option (Symbol T N))) :
    t.frontier.length = t.nonEpsLeaves.length := by
  induction t using ind with
  | hnode a cs ih =>
    cases cs with
    | nil => cases a <;> rfl
    | cons c rest =>
      rw [frontier_node_cons, nonEpsLeaves_node_cons]
      have hgo : ∀ (l : List (LabeledOrderedTree (Option (Symbol T N)))) (idx : ℕ),
          (∀ ch ∈ l, ch.frontier.length = ch.nonEpsLeaves.length) →
          (l.flatMap frontier).length = (nonEpsLeavesGo idx l).length := by
        intro l idx hl
        induction l generalizing idx with
        | nil => rfl
        | cons ch rs ihr =>
          simp only [List.flatMap_cons, nonEpsLeavesGo, List.length_append, List.length_map]
          rw [hl ch List.mem_cons_self,
            ihr (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem ch hx))]
      exact hgo (c :: rest) 0 ih

private theorem flatMap_frontier_length_eq_nonEpsLeavesGo
    (l : List (LabeledOrderedTree (Option (Symbol T N)))) (idx : ℕ) :
    (l.flatMap frontier).length = (nonEpsLeavesGo idx l).length := by
  induction l generalizing idx with
  | nil => rfl
  | cons ch rs ihr =>
    simp only [List.flatMap_cons, nonEpsLeavesGo, List.length_append, List.length_map,
      frontier_length_eq_nonEpsLeaves_length, ihr (idx + 1)]

private lemma nonEpsLeaves_ind
    {P : ∀ t : LabeledOrderedTree (Option (Symbol T N)), ∀ i, i < t.nonEpsLeaves.length → Prop}
    (hleaf : ∀ s, P (node (some s) []) 0 (by simp [nonEpsLeaves]))
    (hcons : ∀ a c rest,
      (∀ ch ∈ c :: rest, ∀ j (hj : j < ch.nonEpsLeaves.length), P ch j hj) →
      ∀ i (hi : i < (node a (c :: rest)).nonEpsLeaves.length), P (node a (c :: rest)) i hi) :
    ∀ t i (hi : i < t.nonEpsLeaves.length), P t i hi := by
  intro t
  induction t using ind with
  | hnode a cs ih =>
    cases cs with
    | nil =>
      intro i hi
      cases a with
      | none => simp [nonEpsLeaves] at hi
      | some s =>
        simp only [nonEpsLeaves, List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact hleaf s
    | cons c rest =>
      exact hcons a c rest ih

private lemma nonEpsLeavesGo_getElem_lt
    (ch : LabeledOrderedTree (Option (Symbol T N)))
    (rs : List (LabeledOrderedTree (Option (Symbol T N)))) (idx k : ℕ)
    (hk : k < (nonEpsLeavesGo idx (ch :: rs)).length) (hlt : k < ch.nonEpsLeaves.length) :
    (nonEpsLeavesGo idx (ch :: rs))[k] = (idx + 0) :: ch.nonEpsLeaves[k] := by
  have hlt' : k < (ch.nonEpsLeaves.map (idx :: ·)).length := by simpa using hlt
  simp only [nonEpsLeavesGo]
  rw [List.getElem_append_left hlt', List.getElem_map, Nat.add_zero]

private lemma nonEpsLeavesGo_getElem_ge
    (ch : LabeledOrderedTree (Option (Symbol T N)))
    (rs : List (LabeledOrderedTree (Option (Symbol T N)))) (idx k m : ℕ) (r : TreeAddr)
    (hk : k < (nonEpsLeavesGo idx (ch :: rs)).length) (hge : ch.nonEpsLeaves.length ≤ k)
    (hk' : k - ch.nonEpsLeaves.length < (nonEpsLeavesGo (idx + 1) rs).length)
    (haddr : (nonEpsLeavesGo (idx + 1) rs)[k - ch.nonEpsLeaves.length] = (idx + 1 + m) :: r) :
    (nonEpsLeavesGo idx (ch :: rs))[k] = (idx + (m + 1)) :: r := by
  have hge' : (ch.nonEpsLeaves.map (idx :: ·)).length ≤ k := by simpa using hge
  have hget : (nonEpsLeavesGo idx (ch :: rs))[k]? = some ((idx + (m + 1)) :: r) := by
    simp only [nonEpsLeavesGo]
    rw [List.getElem?_append_right hge', List.length_map,
      List.getElem?_eq_getElem hk', haddr, Nat.add_assoc, Nat.add_comm 1 m]
  rw [List.getElem?_eq_getElem hk] at hget
  exact Option.some.inj hget

/-- The `i`-th entry of `t.frontier` matches the label at `t.nonEpsLeaves[i]`. -/
theorem labelAt_nonEpsLeaves_getElem (t : LabeledOrderedTree (Option (Symbol T N)))
    (i : ℕ) (hi : i < t.nonEpsLeaves.length) :
    t.labelAt t.nonEpsLeaves[i] =
      some (some (t.frontier[i]'(by rw [frontier_length_eq_nonEpsLeaves_length]; exact hi))) := by
  refine nonEpsLeaves_ind (P := fun t i hi =>
    t.labelAt t.nonEpsLeaves[i] =
      some (some (t.frontier[i]'(by rw [frontier_length_eq_nonEpsLeaves_length]; exact hi))))
    (fun s => by simp [nonEpsLeaves, frontier, labelAt_iff, subtreeAt_nil, label_node])
    (fun a c rest ih i hi => ?_) t i hi
  have hgo : ∀ (l : List (LabeledOrderedTree (Option (Symbol T N)))) (idx k : ℕ)
      (hk : k < (nonEpsLeavesGo idx l).length),
      (∀ ch ∈ l, ∀ j (hj : j < ch.nonEpsLeaves.length),
        ch.labelAt ch.nonEpsLeaves[j] =
          some (some (ch.frontier[j]'(by
            rw [frontier_length_eq_nonEpsLeaves_length]; exact hj)))) →
      ∃ (m : ℕ) (hm : m < l.length) (r : TreeAddr),
        (nonEpsLeavesGo idx l)[k] = (idx + m) :: r ∧
        l[m].labelAt r = some (some ((l.flatMap frontier)[k]'(by
          rw [flatMap_frontier_length_eq_nonEpsLeavesGo l idx]; exact hk))) := by
    intro l idx k hk hl
    induction l generalizing idx k with
    | nil => simp [nonEpsLeavesGo] at hk
    | cons ch rs ihr =>
      by_cases hlt : k < ch.nonEpsLeaves.length
      · refine ⟨0, Nat.zero_lt_succ _, ch.nonEpsLeaves[k],
          nonEpsLeavesGo_getElem_lt ch rs idx k hk hlt, ?_⟩
        simp only [List.getElem_cons_zero, List.flatMap_cons]
        rw [List.getElem_append_left
          (by rw [frontier_length_eq_nonEpsLeaves_length]; exact hlt)]
        exact hl ch List.mem_cons_self k hlt
      · push Not at hlt
        have hk' : k - ch.nonEpsLeaves.length < (nonEpsLeavesGo (idx + 1) rs).length := by
          simp only [nonEpsLeavesGo, List.length_append, List.length_map] at hk; omega
        rcases ihr (idx + 1) (k - ch.nonEpsLeaves.length) hk'
          (fun x hx => hl x (List.mem_cons_of_mem ch hx)) with ⟨m, hm, r, haddr, hlab⟩
        refine ⟨m + 1, Nat.succ_lt_succ hm, r,
          nonEpsLeavesGo_getElem_ge ch rs idx k m r hk hlt hk' haddr, ?_⟩
        have hge_f : ch.frontier.length ≤ k := by
          rw [frontier_length_eq_nonEpsLeaves_length]; exact hlt
        have hget : ((ch :: rs).flatMap frontier)[k]? =
            some ((rs.flatMap frontier)[k - ch.nonEpsLeaves.length]'(by
              rw [flatMap_frontier_length_eq_nonEpsLeavesGo rs (idx + 1)]; exact hk')) := by
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right hge_f, frontier_length_eq_nonEpsLeaves_length,
            List.getElem?_eq_getElem (by
              rw [flatMap_frontier_length_eq_nonEpsLeavesGo rs (idx + 1)]; exact hk')]
        have hget' : ((ch :: rs).flatMap frontier)[k]? =
            some (((ch :: rs).flatMap frontier)[k]'(by
              rw [flatMap_frontier_length_eq_nonEpsLeavesGo (ch :: rs) idx]; exact hk)) :=
          List.getElem?_eq_getElem _
        rw [hget'] at hget
        rw [Option.some.inj hget]
        exact hlab
  have hi' : i < (nonEpsLeavesGo 0 (c :: rest)).length := hi
  rcases hgo (c :: rest) 0 i hi' ih with ⟨m, hm, r, haddr, hlab⟩
  have haddr' : (node a (c :: rest)).nonEpsLeaves[i]'hi = m :: r := by
    simpa [nonEpsLeaves_node_cons, Nat.zero_add] using haddr
  rw [haddr', labelAt_iff, subtreeAt_cons, List.getElem?_eq_getElem hm, Option.bind_some]
  rw [← labelAt_iff]
  refine hlab.trans ?_
  congr 2
  have hget : (List.flatMap frontier (c :: rest))[i]? = (node a (c :: rest)).frontier[i]? := by
    rw [frontier_node_cons]
  rw [List.getElem?_eq_getElem
      (by rw [flatMap_frontier_length_eq_nonEpsLeavesGo _ 0]; exact hi'),
    List.getElem?_eq_getElem
      (by rw [frontier_length_eq_nonEpsLeaves_length]; exact hi)] at hget
  exact Option.some.inj hget

/-- Replacing the `i`-th non-`ε` leaf of `t` with `sub` splices `sub.frontier` in place of the
`i`-th symbol of `t.frontier`. -/
theorem frontier_replaceAt_nonEpsLeaf (t sub : LabeledOrderedTree (Option (Symbol T N)))
    (i : ℕ) (hi : i < t.nonEpsLeaves.length) :
    (t.replaceAt t.nonEpsLeaves[i] sub).frontier =
      t.frontier.take i ++ sub.frontier ++ t.frontier.drop (i + 1) := by
  refine nonEpsLeaves_ind (P := fun t i hi =>
    (t.replaceAt t.nonEpsLeaves[i] sub).frontier =
      t.frontier.take i ++ sub.frontier ++ t.frontier.drop (i + 1))
    (fun s => by simp [nonEpsLeaves, replaceAt_nil, frontier])
    (fun a c rest ih i hi => ?_) t i hi
  have hgo : ∀ (l : List (LabeledOrderedTree (Option (Symbol T N)))) (idx k : ℕ)
      (hk : k < (nonEpsLeavesGo idx l).length),
      (∀ ch ∈ l, ∀ j (hj : j < ch.nonEpsLeaves.length),
        (ch.replaceAt ch.nonEpsLeaves[j] sub).frontier =
          ch.frontier.take j ++ sub.frontier ++ ch.frontier.drop (j + 1)) →
      ∃ (m : ℕ) (hm : m < l.length) (r : TreeAddr),
        (nonEpsLeavesGo idx l)[k] = (idx + m) :: r ∧
        (listModify l m fun ch => ch.replaceAt r sub).flatMap frontier =
          (l.flatMap frontier).take k ++ sub.frontier ++
            (l.flatMap frontier).drop (k + 1) := by
    intro l idx k hk hl
    induction l generalizing idx k with
    | nil => simp [nonEpsLeavesGo] at hk
    | cons ch rs ihr =>
      by_cases hlt : k < ch.nonEpsLeaves.length
      · refine ⟨0, Nat.zero_lt_succ _, ch.nonEpsLeaves[k],
          nonEpsLeavesGo_getElem_lt ch rs idx k hk hlt, ?_⟩
        have hlt' : k < ch.frontier.length := by
          rw [frontier_length_eq_nonEpsLeaves_length]; exact hlt
        rw [listModify_cons_zero]
        simp only [List.flatMap_cons]
        rw [hl ch List.mem_cons_self k hlt,
          List.take_append_of_le_length (Nat.le_of_lt hlt'),
          List.drop_append_of_le_length (Nat.succ_le_of_lt hlt'),
          List.append_assoc, List.append_assoc]
      · push Not at hlt
        have hk' : k - ch.nonEpsLeaves.length < (nonEpsLeavesGo (idx + 1) rs).length := by
          simp only [nonEpsLeavesGo, List.length_append, List.length_map] at hk; omega
        rcases ihr (idx + 1) (k - ch.nonEpsLeaves.length) hk'
          (fun x hx => hl x (List.mem_cons_of_mem ch hx)) with ⟨m, hm, r, haddr, hflat⟩
        refine ⟨m + 1, Nat.succ_lt_succ hm, r,
          nonEpsLeavesGo_getElem_ge ch rs idx k m r hk hlt hk' haddr, ?_⟩
        have hge' : ch.frontier.length ≤ k := by
          rw [frontier_length_eq_nonEpsLeaves_length]; exact hlt
        rw [listModify_cons_succ]
        simp only [List.flatMap_cons]
        rw [hflat, List.take_append, List.take_of_length_le hge',
          List.drop_append,
          List.drop_eq_nil_of_le (by omega : ch.frontier.length ≤ k + 1), List.nil_append,
          frontier_length_eq_nonEpsLeaves_length,
          show k + 1 - ch.nonEpsLeaves.length = k - ch.nonEpsLeaves.length + 1 by omega]
        simp [List.append_assoc]
  have hi' : i < (nonEpsLeavesGo 0 (c :: rest)).length := hi
  rcases hgo (c :: rest) 0 i hi' ih with ⟨m, hm, r, haddr, hflat⟩
  have haddr' : (node a (c :: rest)).nonEpsLeaves[i]'hi = m :: r := by
    simpa [nonEpsLeaves_node_cons, Nat.zero_add] using haddr
  rw [haddr', replaceAt_cons, frontier_node_cons]
  have hne : listModify (c :: rest) m (fun ch => ch.replaceAt r sub) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [listModify_length] at this
  rcases List.exists_cons_of_ne_nil hne with ⟨c', rest', hmod⟩
  rw [hmod] at hflat ⊢
  rw [frontier_node_cons]
  exact hflat

/-- Replacing the `i`-th non-`ε` leaf `u` of `t` with `sub` splices `sub.nonEpsLeaves` (prefixed
by `u`) in place of `u` in `t.nonEpsLeaves`. -/
theorem nonEpsLeaves_replaceAt_nonEpsLeaf (t sub : LabeledOrderedTree (Option (Symbol T N)))
    (i : ℕ) (hi : i < t.nonEpsLeaves.length) :
    (t.replaceAt t.nonEpsLeaves[i] sub).nonEpsLeaves =
      t.nonEpsLeaves.take i ++ sub.nonEpsLeaves.map (t.nonEpsLeaves[i] ++ ·) ++
        t.nonEpsLeaves.drop (i + 1) := by
  refine nonEpsLeaves_ind (P := fun t i hi =>
    (t.replaceAt t.nonEpsLeaves[i] sub).nonEpsLeaves =
      t.nonEpsLeaves.take i ++ sub.nonEpsLeaves.map (t.nonEpsLeaves[i] ++ ·) ++
        t.nonEpsLeaves.drop (i + 1))
    (fun s => by simp [nonEpsLeaves, replaceAt_nil])
    (fun a c rest ih i hi => ?_) t i hi
  have hgo : ∀ (l : List (LabeledOrderedTree (Option (Symbol T N)))) (idx k : ℕ)
      (hk : k < (nonEpsLeavesGo idx l).length),
      (∀ ch ∈ l, ∀ j (hj : j < ch.nonEpsLeaves.length),
        (ch.replaceAt ch.nonEpsLeaves[j] sub).nonEpsLeaves =
          ch.nonEpsLeaves.take j ++
            sub.nonEpsLeaves.map (ch.nonEpsLeaves[j] ++ ·) ++
            ch.nonEpsLeaves.drop (j + 1)) →
      ∃ (m : ℕ) (hm : m < l.length) (r : TreeAddr),
        (nonEpsLeavesGo idx l)[k] = (idx + m) :: r ∧
        nonEpsLeavesGo idx (listModify l m fun ch => ch.replaceAt r sub) =
          (nonEpsLeavesGo idx l).take k ++
            sub.nonEpsLeaves.map (((idx + m) :: r) ++ ·) ++
            (nonEpsLeavesGo idx l).drop (k + 1) := by
    intro l idx k hk hl
    induction l generalizing idx k with
    | nil => simp [nonEpsLeavesGo] at hk
    | cons ch rs ihr =>
      by_cases hlt : k < ch.nonEpsLeaves.length
      · refine ⟨0, Nat.zero_lt_succ _, ch.nonEpsLeaves[k],
          nonEpsLeavesGo_getElem_lt ch rs idx k hk hlt, ?_⟩
        rw [listModify_cons_zero]
        simp only [nonEpsLeavesGo, Nat.add_zero]
        rw [hl ch List.mem_cons_self k hlt, List.map_append, List.map_append,
          List.map_map,
          List.take_append_of_le_length (by simp; omega),
          List.drop_append_of_le_length (by simp; omega),
          List.map_take, List.map_drop]
        simp [List.append_assoc, Function.comp_def]
      · push Not at hlt
        have hk' : k - ch.nonEpsLeaves.length < (nonEpsLeavesGo (idx + 1) rs).length := by
          simp only [nonEpsLeavesGo, List.length_append, List.length_map] at hk; omega
        rcases ihr (idx + 1) (k - ch.nonEpsLeaves.length) hk'
          (fun x hx => hl x (List.mem_cons_of_mem ch hx)) with ⟨m, hm, r, haddr, hrec⟩
        refine ⟨m + 1, Nat.succ_lt_succ hm, r,
          nonEpsLeavesGo_getElem_ge ch rs idx k m r hk hlt hk' haddr, ?_⟩
        rw [listModify_cons_succ]
        simp only [nonEpsLeavesGo]
        have htk : (ch.nonEpsLeaves.map (idx :: ·)).take k =
            ch.nonEpsLeaves.map (idx :: ·) :=
          List.take_of_length_le (by simp; omega)
        have hdr : (ch.nonEpsLeaves.map (idx :: ·)).drop (k + 1) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [hrec, List.take_append, htk, List.drop_append, hdr, List.nil_append,
          List.length_map,
          show k + 1 - ch.nonEpsLeaves.length = k - ch.nonEpsLeaves.length + 1 by omega,
          Nat.add_assoc, Nat.add_comm 1 m]
        simp [List.append_assoc]
  have hi' : i < (nonEpsLeavesGo 0 (c :: rest)).length := hi
  rcases hgo (c :: rest) 0 i hi' ih with ⟨m, hm, r, haddr, hrec⟩
  have haddr' : (node a (c :: rest)).nonEpsLeaves[i]'hi = m :: r := by
    simpa [nonEpsLeaves_node_cons, Nat.zero_add] using haddr
  rw [haddr', replaceAt_cons, nonEpsLeaves_node_cons]
  have hne : listModify (c :: rest) m (fun ch => ch.replaceAt r sub) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [listModify_length] at this
  rcases List.exists_cons_of_ne_nil hne with ⟨c', rest', hmod⟩
  rw [hmod] at hrec ⊢
  rw [nonEpsLeaves_node_cons]
  simpa [Nat.zero_add] using hrec

/-! ### Nonterminal neighboring paths (Definition 1 items 1–4) -/

/-- **Definition 1 (`\label{Tree}`, items 1–4):** `α` and `β` are *nonterminal neighboring paths*
in `t` (`α` left neighboring to `β`). -/
def IsNonterminalNeighboringPaths (t : LabeledOrderedTree (Option (Symbol T N)))
    (α β : List TreeAddr) : Prop :=
  t.IsPath α ∧ t.IsPath β ∧
  2 ≤ α.length ∧ 2 ≤ β.length ∧
  (∃ (hα : 1 < α.length) (hβ : 1 < β.length),
    α[0] = β[0] ∧ t.IsDirectLeftSibling α[1] β[1]) ∧
  (∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 1 < α.length),
    t.IsNonterminalNode α[i] ∧ ∀ w, t.IsLeftSibling α[i] w → t.IsTerminalNode w) ∧
  (∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j + 1 < β.length),
    t.IsNonterminalNode β[j] ∧ ∀ w, t.IsLeftSibling w β[j] → t.IsTerminalNode w) ∧
  (∀ (hα : 0 < α.length),
    (t.IsTerminalNode α[α.length - 1] →
      ∀ w, t.IsSibling α[α.length - 1] w → t.IsTerminalNode w) ∧
    (¬ t.IsTerminalNode α[α.length - 1] →
      ∀ w, t.IsLeftSibling α[α.length - 1] w → t.IsTerminalNode w)) ∧
  (∀ (hβ : 0 < β.length),
    (t.IsTerminalNode β[β.length - 1] →
      ∀ w, t.IsSibling β[β.length - 1] w → t.IsTerminalNode w) ∧
    (¬ t.IsTerminalNode β[β.length - 1] →
      ∀ w, t.IsLeftSibling w β[β.length - 1] → t.IsTerminalNode w))

/-- Unfolding characterization of `IsNonterminalNeighboringPaths`. -/
theorem isNonterminalNeighboringPaths_iff (t : LabeledOrderedTree (Option (Symbol T N)))
    (α β : List TreeAddr) :
    t.IsNonterminalNeighboringPaths α β ↔
      t.IsPath α ∧ t.IsPath β ∧ 2 ≤ α.length ∧ 2 ≤ β.length ∧
      (∃ (hα : 1 < α.length) (hβ : 1 < β.length),
        α[0] = β[0] ∧ t.IsDirectLeftSibling α[1] β[1]) ∧
      (∀ (i : ℕ), 2 ≤ i → ∀ (hi2 : i + 1 < α.length),
        t.IsNonterminalNode α[i] ∧ ∀ w, t.IsLeftSibling α[i] w → t.IsTerminalNode w) ∧
      (∀ (j : ℕ), 2 ≤ j → ∀ (hj2 : j + 1 < β.length),
        t.IsNonterminalNode β[j] ∧ ∀ w, t.IsLeftSibling w β[j] → t.IsTerminalNode w) ∧
      (∀ (hα : 0 < α.length),
        (t.IsTerminalNode α[α.length - 1] →
          ∀ w, t.IsSibling α[α.length - 1] w → t.IsTerminalNode w) ∧
        (¬ t.IsTerminalNode α[α.length - 1] →
          ∀ w, t.IsLeftSibling α[α.length - 1] w → t.IsTerminalNode w)) ∧
      (∀ (hβ : 0 < β.length),
        (t.IsTerminalNode β[β.length - 1] →
          ∀ w, t.IsSibling β[β.length - 1] w → t.IsTerminalNode w) ∧
        (¬ t.IsTerminalNode β[β.length - 1] →
          ∀ w, t.IsLeftSibling w β[β.length - 1] → t.IsTerminalNode w)) := Iff.rfl

/-! ### Branching nodes and slow-branching trees (Definitions 5 and 6) -/

/-- A node `v` is a *branching nonterminal node* (Definition 4, L446) if it is labeled with a
nonterminal and has two nonterminal children. -/
def IsBranchingNonterminal (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) : Prop :=
  t.IsNonterminalNode v ∧
    ∃ (c₁ c₂ : LabeledOrderedTree (Option (Symbol T N))) (B C : N),
      t.childrenAt v = [c₁, c₂] ∧
      c₁.label = some (.nonterminal B) ∧ c₂.label = some (.nonterminal C)

/-- Unfolding characterization of `IsBranchingNonterminal`. -/
theorem isBranchingNonterminal_iff (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    t.IsBranchingNonterminal v ↔
      t.IsNonterminalNode v ∧
        ∃ (c₁ c₂ : LabeledOrderedTree (Option (Symbol T N))) (B C : N),
          t.childrenAt v = [c₁, c₂] ∧
          c₁.label = some (.nonterminal B) ∧ c₂.label = some (.nonterminal C) := Iff.rfl

/-- Characterization of `IsBranchingNonterminal` in terms of `outDegree` and child labels. -/
theorem isBranchingNonterminal_iff_outDegree (t : LabeledOrderedTree (Option (Symbol T N)))
    (v : TreeAddr) :
    t.IsBranchingNonterminal v ↔
      t.IsNonterminalNode v ∧ t.outDegree v = 2 ∧
        t.IsNonterminalNode (v ++ [0]) ∧ t.IsNonterminalNode (v ++ [1]) := by
  constructor
  · rintro ⟨hv, c₁, c₂, B, C, hch, hB, hC⟩
    have hsub : ∃ a, t.subtreeAt v = some (.node a [c₁, c₂]) := by
      rw [childrenAt_iff] at hch
      cases hs : t.subtreeAt v with
      | none => simp [hs] at hch
      | some s =>
        cases s with
        | node a cs =>
          simp only [hs, Option.map_some, children_node, Option.getD_some] at hch
          exact ⟨a, by rw [hch]⟩
    rcases hsub with ⟨a, ha⟩
    refine ⟨hv, ?_, ?_, ?_⟩
    · rw [outDegree_iff, hch]; rfl
    · rw [isNonterminalNode_iff]
      exact ⟨B, by
        rw [labelAt_iff, subtreeAt_append, ha, Option.bind_some, subtreeAt_cons]
        simp [subtreeAt_nil, hB]⟩
    · rw [isNonterminalNode_iff]
      exact ⟨C, by
        rw [labelAt_iff, subtreeAt_append, ha, Option.bind_some, subtreeAt_cons]
        simp [subtreeAt_nil, hC]⟩
  · rintro ⟨hv, hdeg, h0, h1⟩
    rw [outDegree_iff] at hdeg
    rcases List.length_eq_two.mp hdeg with ⟨c₁, c₂, hch⟩
    have hsub : ∃ a, t.subtreeAt v = some (.node a [c₁, c₂]) := by
      rw [childrenAt_iff] at hch
      cases hs : t.subtreeAt v with
      | none => simp [hs] at hch
      | some s =>
        cases s with
        | node a cs =>
          simp only [hs, Option.map_some, children_node, Option.getD_some] at hch
          exact ⟨a, by rw [hch]⟩
    rcases hsub with ⟨a, ha⟩
    rcases (isNonterminalNode_iff t (v ++ [0])).mp h0 with ⟨B, hB⟩
    rcases (isNonterminalNode_iff t (v ++ [1])).mp h1 with ⟨C, hC⟩
    rw [labelAt_iff, subtreeAt_append, ha, Option.bind_some, subtreeAt_cons] at hB hC
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some,
      subtreeAt_nil, Option.map_some, Option.some.injEq] at hB hC
    exact ⟨hv, c₁, c₂, B, C, hch, hB, hC⟩

/-- Decidable Boolean test for `IsBranchingNonterminal`. -/
def isBranchingNonterminalBool (t : LabeledOrderedTree (Option (Symbol T N)))
    (v : TreeAddr) : Bool :=
  match t.subtreeAt v with
  | some (.node (some (.nonterminal _))
      [.node (some (.nonterminal _)) _, .node (some (.nonterminal _)) _]) => true
  | _ => false

theorem isBranchingNonterminalBool_eq_true_iff
    (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    t.isBranchingNonterminalBool v = true ↔ t.IsBranchingNonterminal v := by
  unfold isBranchingNonterminalBool IsBranchingNonterminal IsNonterminalNode
  rw [labelAt_iff, childrenAt_iff]
  cases h : t.subtreeAt v with
  | none => simp
  | some s =>
    cases s with
    | node a cs =>
      cases a with
      | none => simp [label_node]
      | some sym =>
        cases sym with
        | terminal _ => simp [label_node]
        | nonterminal A =>
          cases cs with
          | nil => simp [children_node]
          | cons c₁ rest =>
            cases rest with
            | nil => simp [children_node]
            | cons c₂ tail =>
              cases tail with
              | cons _ _ => simp [children_node]
              | nil =>
                cases c₁ with
                | node l₁ cs₁ =>
                  cases c₂ with
                  | node l₂ cs₂ =>
                    cases l₁ with
                    | none => simp [label_node, children_node]
                    | some s₁ =>
                      cases s₁ with
                      | terminal _ => simp [label_node, children_node]
                      | nonterminal B =>
                        cases l₂ with
                        | none => simp [label_node, children_node]
                        | some s₂ =>
                          cases s₂ with
                          | terminal _ => simp [label_node, children_node]
                          | nonterminal C =>
                            simp [label_node, children_node]

/-- List of all branching nonterminal node addresses of `t` (without duplicates). -/
def branchingNodes (t : LabeledOrderedTree (Option (Symbol T N))) : List TreeAddr :=
  t.allNodes.filter (t.isBranchingNonterminalBool ·)

/-- Number of branching nonterminal nodes in `t`. -/
def branchingDegree (t : LabeledOrderedTree (Option (Symbol T N))) : ℕ :=
  (t.branchingNodes).length

/-- Equation lemma for `branchingDegree`. -/
theorem branchingDegree_eq (t : LabeledOrderedTree (Option (Symbol T N))) :
    t.branchingDegree = t.branchingNodes.length := by rfl

theorem mem_branchingNodes_iff (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    v ∈ t.branchingNodes ↔ t.IsBranchingNonterminal v := by
  simp only [branchingNodes, List.mem_filter, mem_allNodes_iff,
    isBranchingNonterminalBool_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨isNode_of_isNonterminalNode h.1, h⟩⟩

theorem branchingNodes_nodup (t : LabeledOrderedTree (Option (Symbol T N))) :
    t.branchingNodes.Nodup :=
  (allNodes_nodup t).filter _

/-- **Definition 6 (`\label{def:alt}`, relaxed slow-branching):** every pair of nonterminal
neighboring paths contains at most two branching nonterminal nodes. -/
def IsAltSlowBranching (t : LabeledOrderedTree (Option (Symbol T N))) : Prop :=
  ∀ α β, t.IsNonterminalNeighboringPaths α β →
    (t.branchingNodes.filter fun v => v ∈ α ∨ v ∈ β).length ≤ 2

/-- Unfolding characterization of `IsAltSlowBranching`. -/
theorem isAltSlowBranching_iff (t : LabeledOrderedTree (Option (Symbol T N))) :
    t.IsAltSlowBranching ↔
      ∀ α β, t.IsNonterminalNeighboringPaths α β →
        (t.branchingNodes.filter fun v => v ∈ α ∨ v ∈ β).length ≤ 2 := Iff.rfl

/-- **Definition 5 (slow-branching):** `t` is slow-branching if every pair of nonterminal
neighboring paths contains at most two branching nonterminal nodes, and no node on the path from
the root to any branching nonterminal node has a terminal child. -/
def IsSlowBranching (t : LabeledOrderedTree (Option (Symbol T N))) : Prop :=
  t.IsAltSlowBranching ∧
    ∀ b, t.IsBranchingNonterminal b →
      ∀ u, u <+: b → ∀ c, t.IsParentOf u c → ¬ t.IsTerminalNode c

/-- Unfolding characterization of `IsSlowBranching`. -/
theorem isSlowBranching_iff (t : LabeledOrderedTree (Option (Symbol T N))) :
    t.IsSlowBranching ↔
      t.IsAltSlowBranching ∧
        ∀ b, t.IsBranchingNonterminal b →
          ∀ u, u <+: b → ∀ c, t.IsParentOf u c → ¬ t.IsTerminalNode c := Iff.rfl

/-- Slow-branching tree of exact degree `k` (Definition 5, `k` branching nonterminal nodes). -/
def IsSlowBranchingOfDegree (t : LabeledOrderedTree (Option (Symbol T N))) (k : ℕ) : Prop :=
  t.IsSlowBranching ∧ t.branchingDegree = k

/-- Unfolding characterization of `IsSlowBranchingOfDegree`. -/
theorem isSlowBranchingOfDegree_iff (t : LabeledOrderedTree (Option (Symbol T N))) (k : ℕ) :
    t.IsSlowBranchingOfDegree k ↔ t.IsSlowBranching ∧ t.branchingDegree = k := Iff.rfl

/-- Slow-branching tree of degree at most `k`. -/
def IsSlowBranchingOfDegreeLe (t : LabeledOrderedTree (Option (Symbol T N))) (k : ℕ) : Prop :=
  t.IsSlowBranching ∧ t.branchingDegree ≤ k

/-- Unfolding characterization of `IsSlowBranchingOfDegreeLe`. -/
theorem isSlowBranchingOfDegreeLe_iff (t : LabeledOrderedTree (Option (Symbol T N))) (k : ℕ) :
    t.IsSlowBranchingOfDegreeLe k ↔ t.IsSlowBranching ∧ t.branchingDegree ≤ k := Iff.rfl

/-- Relaxed slow-branching tree (Definition 6) of exact degree `k`. -/
def IsAltSlowBranchingOfDegree (t : LabeledOrderedTree (Option (Symbol T N))) (k : ℕ) : Prop :=
  t.IsAltSlowBranching ∧ t.branchingDegree = k

/-- Unfolding characterization of `IsAltSlowBranchingOfDegree`. -/
theorem isAltSlowBranchingOfDegree_iff (t : LabeledOrderedTree (Option (Symbol T N))) (k : ℕ) :
    t.IsAltSlowBranchingOfDegree k ↔ t.IsAltSlowBranching ∧ t.branchingDegree = k := Iff.rfl

end LabeledOrderedTree

/-! ### Rule trees and derivation trees for linear core general grammars (Definition 4) -/

variable {T : Type u} {N : Type v}

/-- Rule tree `A⟨x⟩` representing a context-free rule `A → x` (Definition 4 item 1).
When `x = []` (`A → ε`), the root `A` has a single `ε`-leaf (`none`). -/
def ruleTree (A : N) (rhs : List (Symbol T N)) : LabeledOrderedTree (Option (Symbol T N)) :=
  match rhs with
  | [] => .node (some (.nonterminal A)) [.node none []]
  | s :: rest =>
    .node (some (.nonterminal A)) ((s :: rest).map fun sym => .node (some sym) [])

theorem ruleTree_label (A : N) (rhs : List (Symbol T N)) :
    (ruleTree A rhs).label = some (.nonterminal A) := by
  cases rhs <;> simp [ruleTree, LabeledOrderedTree.label_node]

theorem ruleTree_nil (A : N) :
    ruleTree (T := T) A [] = .node (some (.nonterminal A)) [.node none []] := by rfl

theorem ruleTree_cons (A : N) (s : Symbol T N) (rest : List (Symbol T N)) :
    ruleTree A (s :: rest) =
      .node (some (.nonterminal A)) ((s :: rest).map fun sym => .node (some sym) []) := by rfl

theorem ruleTree_frontier (A : N) (rhs : List (Symbol T N)) :
    (ruleTree A rhs).frontier = rhs := by
  cases rhs with
  | nil => rfl
  | cons s rest =>
    rw [ruleTree, List.map_cons, LabeledOrderedTree.frontier_node_cons, List.flatMap_cons,
      List.flatMap_map]
    have hflat : ∀ (l : List (Symbol T N)),
        l.flatMap (fun sym => (LabeledOrderedTree.node (some sym) []).frontier) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, ih]
        rfl
    exact congrArg (s :: ·) (hflat rest)

theorem ruleTree_nonEpsLeaves_nil (A : N) :
    (ruleTree (T := T) A []).nonEpsLeaves = [] := by rfl

theorem ruleTree_nonEpsLeaves_cons (A : N) (s : Symbol T N) (rest : List (Symbol T N)) :
    (ruleTree A (s :: rest)).nonEpsLeaves =
      (List.range (rest.length + 1)).map fun k => [k] := by
  have hgo : ∀ (l : List (Symbol T N)) (idx : ℕ),
      LabeledOrderedTree.nonEpsLeavesGo idx (l.map fun sym => .node (some sym) []) =
        (List.range l.length).map fun k => [idx + k] := by
    intro l idx
    induction l generalizing idx with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, LabeledOrderedTree.nonEpsLeavesGo,
        LabeledOrderedTree.nonEpsLeaves, List.length_cons, List.range_succ_eq_map,
        List.map_map, Function.comp_def, Nat.add_zero]
      rw [ih (idx + 1)]
      simp only [List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro k _
      simp [Nat.add_assoc, Nat.add_comm 1]
  simpa [ruleTree, LabeledOrderedTree.nonEpsLeaves_node_cons] using hgo (s :: rest) 0

/-- A derivation tree for a linear core general grammar consists of a labeled ordered tree together
with the chronological list of context-dependent node pairs `(u, v)` introduced by `AB → CD`
steps (Definition 4). -/
@[ext]
structure DerivationTree (T : Type u) (N : Type v) where
  /-- The underlying labeled ordered tree of optional grammar symbols (`none` represents `ε`). -/
  tree : LabeledOrderedTree (Option (Symbol T N))
  /-- Chronological list of context-dependent node pairs `(u, v)` introduced by `AB → CD` rules. -/
  ctxPairs : List (TreeAddr × TreeAddr)

namespace DerivationTree

/-- Frontier of a derivation tree. -/
def frontier (d : DerivationTree T N) : List (Symbol T N) :=
  d.tree.frontier

/-- Equation lemma for `DerivationTree.frontier`. -/
theorem frontier_eq (d : DerivationTree T N) : d.frontier = d.tree.frontier := by rfl

/-- Non-`ε` leaves of a derivation tree. -/
def nonEpsLeaves (d : DerivationTree T N) : List TreeAddr :=
  d.tree.nonEpsLeaves

/-- Equation lemma for `DerivationTree.nonEpsLeaves`. -/
theorem nonEpsLeaves_eq (d : DerivationTree T N) : d.nonEpsLeaves = d.tree.nonEpsLeaves := by rfl

/-- Two nodes `u, v` are *context-dependent* in `d` (Definition 4, L428) if `(u, v)` is recorded
as a context-dependent pair from an `AB → CD` derivation step. -/
def IsContextDependent (d : DerivationTree T N) (u v : TreeAddr) : Prop :=
  (u, v) ∈ d.ctxPairs

/-- Unfolding characterization of `DerivationTree.IsContextDependent`. -/
theorem isContextDependent_iff (d : DerivationTree T N) (u v : TreeAddr) :
    d.IsContextDependent u v ↔ (u, v) ∈ d.ctxPairs := Iff.rfl

/-- **Condition 1 of Theorem 1:** any pair of nonterminal neighboring paths
in `d` contains at most `u` context-dependent pairs of nodes. -/
def CtxBoundOnNeighboring (d : DerivationTree T N) (u : ℕ) : Prop :=
  ∀ α β, d.tree.IsNonterminalNeighboringPaths α β →
    (d.ctxPairs.filter fun p => decide (p.1 ∈ α ∧ p.2 ∈ β)).length ≤ u

/-- Unfolding characterization of `DerivationTree.CtxBoundOnNeighboring`. -/
theorem ctxBoundOnNeighboring_iff (d : DerivationTree T N) (u : ℕ) :
    d.CtxBoundOnNeighboring u ↔
      ∀ α β, d.tree.IsNonterminalNeighboringPaths α β →
        (d.ctxPairs.filter fun p => decide (p.1 ∈ α ∧ p.2 ∈ β)).length ≤ u := Iff.rfl

/-- **Condition 2 of Theorem 1:** every context-dependent pair of nodes
occurs on some pair of nonterminal neighboring paths (i.e., pairs not occurring on neighboring
paths are context-independent). -/
def CtxOnlyOnNeighboring (d : DerivationTree T N) : Prop :=
  ∀ p ∈ d.ctxPairs, ∃ α β, d.tree.IsNonterminalNeighboringPaths α β ∧ p.1 ∈ α ∧ p.2 ∈ β

/-- Unfolding characterization of `DerivationTree.CtxOnlyOnNeighboring`. -/
theorem ctxOnlyOnNeighboring_iff (d : DerivationTree T N) :
    d.CtxOnlyOnNeighboring ↔
      ∀ p ∈ d.ctxPairs, ∃ α β, d.tree.IsNonterminalNeighboringPaths α β ∧ p.1 ∈ α ∧ p.2 ∈ β :=
  Iff.rfl

end DerivationTree

/-- **Definition 4:** recursive definition of the derivation
trees representing derivations `X ⇒* frontier(d)` in a linear core general grammar `G`. -/
inductive IsDerivationTree (G : GeneralGrammar T N) (X : Symbol T N) :
    DerivationTree T N → Prop where
  | single :
      IsDerivationTree G X ⟨.node (some X) [], []⟩
  | cfStep {d : DerivationTree T N}
      (hd : IsDerivationTree G X d)
      (r : GeneralRule T N) (hr : r ∈ G.rules) (hcf : r.IsContextFree)
      (A : N) (hl : r.lhs = [.nonterminal A])
      (i : ℕ) (hi : i < d.tree.nonEpsLeaves.length)
      (hlab : d.tree.labelAt d.tree.nonEpsLeaves[i] = some (some (.nonterminal A))) :
      IsDerivationTree G X
        ⟨d.tree.replaceAt d.tree.nonEpsLeaves[i] (ruleTree A r.rhs), d.ctxPairs⟩
  | csStep {d : DerivationTree T N}
      (hd : IsDerivationTree G X d)
      (r : GeneralRule T N) (hr : r ∈ G.rules)
      (A B C D : N) (hl : r.lhs = [.nonterminal A, .nonterminal B])
      (hrhs : r.rhs = [.nonterminal C, .nonterminal D])
      (i : ℕ) (hi : i + 1 < d.tree.nonEpsLeaves.length)
      (hlabA : d.tree.labelAt d.tree.nonEpsLeaves[i] = some (some (.nonterminal A)))
      (hlabB : d.tree.labelAt d.tree.nonEpsLeaves[i + 1] = some (some (.nonterminal B))) :
      IsDerivationTree G X
        ⟨(d.tree.replaceAt d.tree.nonEpsLeaves[i] (ruleTree A [.nonterminal C])).replaceAt
            d.tree.nonEpsLeaves[i + 1] (ruleTree B [.nonterminal D]),
          d.ctxPairs ++ [(d.tree.nonEpsLeaves[i], d.tree.nonEpsLeaves[i + 1])]⟩

/-- Every derivation tree `d` of `G` starting from `X` represents a valid derivation
`X ⇒* d.frontier` in `G`. -/
theorem derives_of_isDerivationTree {G : GeneralGrammar T N} {X : Symbol T N}
    {d : DerivationTree T N} (hd : IsDerivationTree G X d) :
    G.Derives [X] d.frontier := by
  induction hd with
  | single => exact .refl _ _
  | @cfStep d _ r hr _ A hl i hi hlab ih =>
    have hfront : (d.tree.replaceAt d.tree.nonEpsLeaves[i] (ruleTree A r.rhs)).frontier =
        d.tree.frontier.take i ++ r.rhs ++ d.tree.frontier.drop (i + 1) := by
      rw [LabeledOrderedTree.frontier_replaceAt_nonEpsLeaf d.tree (ruleTree A r.rhs) i hi,
        ruleTree_frontier]
    have hi_f : i < d.tree.frontier.length := by
      rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi
    have hget : d.tree.frontier[i] = .nonterminal A := by
      have h1 := LabeledOrderedTree.labelAt_nonEpsLeaves_getElem d.tree i hi
      rw [hlab] at h1
      exact (Option.some.inj (Option.some.inj h1)).symm
    have hsplit : d.tree.frontier =
        d.tree.frontier.take i ++ [.nonterminal A] ++ d.tree.frontier.drop (i + 1) := by
      have h := List.take_append_drop i d.tree.frontier
      rw [← List.cons_getElem_drop_succ (h := hi_f), hget] at h
      simpa [List.append_assoc] using h.symm
    have hstep : G.Produces d.tree.frontier
        (d.tree.replaceAt d.tree.nonEpsLeaves[i] (ruleTree A r.rhs)).frontier := by
      refine GeneralGrammar.produces_iff.mpr
        ⟨r, hr, GeneralRule.rewrites_iff.mpr
          ⟨d.tree.frontier.take i, d.tree.frontier.drop (i + 1), ?_, ?_⟩⟩
      · rw [hl]; exact hsplit
      · exact hfront
    exact ih.tail hstep
  | @csStep d _ r hr A B C D hl hrhs i hi hlabA hlabB ih =>
    have hi0 : i < d.tree.nonEpsLeaves.length := Nat.lt_of_succ_lt hi
    set u := d.tree.nonEpsLeaves[i]
    set v := d.tree.nonEpsLeaves[i + 1]
    set t₁ := d.tree.replaceAt u (ruleTree A [.nonterminal C])
    have ht1_leaves : t₁.nonEpsLeaves =
        d.tree.nonEpsLeaves.take i ++ [u ++ [0]] ++ d.tree.nonEpsLeaves.drop (i + 1) := by
      simpa [t₁, u, ruleTree_nonEpsLeaves_cons] using
        LabeledOrderedTree.nonEpsLeaves_replaceAt_nonEpsLeaf d.tree
          (ruleTree A [.nonterminal C]) i hi0
    have hi1_t1 : i + 1 < t₁.nonEpsLeaves.length := by
      rw [ht1_leaves]
      simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
      omega
    have hv_t1 : t₁.nonEpsLeaves[i + 1] = v := by
      have hlen : (d.tree.nonEpsLeaves.take i ++ [u ++ [0]]).length = i + 1 := by
        simp [Nat.min_eq_left (Nat.le_of_lt hi0)]
      have hget : t₁.nonEpsLeaves[i + 1]? = some v := by
        rw [ht1_leaves, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
          List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi]
      have hget' : t₁.nonEpsLeaves[i + 1]? = some t₁.nonEpsLeaves[i + 1] :=
        List.getElem?_eq_getElem hi1_t1
      rw [hget'] at hget
      exact Option.some.inj hget
    have ht1_front : t₁.frontier =
        d.tree.frontier.take i ++ [.nonterminal C] ++ d.tree.frontier.drop (i + 1) := by
      rw [LabeledOrderedTree.frontier_replaceAt_nonEpsLeaf d.tree
        (ruleTree A [.nonterminal C]) i hi0, ruleTree_frontier]
    have ht2_front : (t₁.replaceAt v (ruleTree B [.nonterminal D])).frontier =
        t₁.frontier.take (i + 1) ++ [.nonterminal D] ++ t₁.frontier.drop (i + 2) := by
      rw [← hv_t1, LabeledOrderedTree.frontier_replaceAt_nonEpsLeaf t₁
        (ruleTree B [.nonterminal D]) (i + 1) hi1_t1, ruleTree_frontier]
    have hi_f : i + 1 < d.tree.frontier.length := by
      rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi
    have hgetA : d.tree.frontier[i]'(Nat.lt_of_succ_lt hi_f) = .nonterminal A := by
      have h1 := LabeledOrderedTree.labelAt_nonEpsLeaves_getElem d.tree i hi0
      rw [hlabA] at h1
      exact (Option.some.inj (Option.some.inj h1)).symm
    have hgetB : d.tree.frontier[i + 1]'hi_f = .nonterminal B := by
      have h1 := LabeledOrderedTree.labelAt_nonEpsLeaves_getElem d.tree (i + 1) hi
      rw [hlabB] at h1
      exact (Option.some.inj (Option.some.inj h1)).symm
    have hsplit : d.tree.frontier =
        d.tree.frontier.take i ++ [.nonterminal A, .nonterminal B] ++
          d.tree.frontier.drop (i + 2) := by
      have h1 := List.take_append_drop i d.tree.frontier
      rw [← List.cons_getElem_drop_succ (h := Nat.lt_of_succ_lt hi_f), hgetA,
        ← List.cons_getElem_drop_succ (h := hi_f), hgetB] at h1
      simpa [List.append_assoc] using h1.symm
    have ht2_simp : (t₁.replaceAt v (ruleTree B [.nonterminal D])).frontier =
        d.tree.frontier.take i ++ [.nonterminal C, .nonterminal D] ++
          d.tree.frontier.drop (i + 2) := by
      rw [ht2_front, ht1_front]
      have hlen_ti : (d.tree.frontier.take i).length = i :=
        List.length_take_of_le (by omega)
      have htake : (d.tree.frontier.take i ++ [Symbol.nonterminal C] ++
          d.tree.frontier.drop (i + 1)).take (i + 1) =
          d.tree.frontier.take i ++ [Symbol.nonterminal C] := by
        rw [List.take_left' (by simp [hlen_ti])]
      have hdrop : (d.tree.frontier.take i ++ [Symbol.nonterminal C] ++
          d.tree.frontier.drop (i + 1)).drop (i + 2) =
          d.tree.frontier.drop (i + 2) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hlen_ti]), List.nil_append]
        simp only [List.length_append, hlen_ti, List.length_singleton,
          show i + 2 - (i + 1) = 1 by omega, List.drop_drop]
      rw [htake, hdrop]
      simp [List.append_assoc]
    have hstep : G.Produces d.tree.frontier
        (t₁.replaceAt v (ruleTree B [.nonterminal D])).frontier := by
      refine GeneralGrammar.produces_iff.mpr
        ⟨r, hr, GeneralRule.rewrites_iff.mpr
          ⟨d.tree.frontier.take i, d.tree.frontier.drop (i + 2), ?_, ?_⟩⟩
      · rw [hl]; exact hsplit
      · rw [hrhs]; exact ht2_simp
    exact ih.tail hstep

/-- Every derivation `X ⇒* s` in a linear core general grammar `G` is represented by some
derivation tree `d` with `d.frontier = s`. -/
theorem exists_derivationTree_of_derives {G : GeneralGrammar T N} (hlc : G.IsLinearCore)
    {X : Symbol T N} {s : List (Symbol T N)} (hder : G.Derives [X] s) :
    ∃ d : DerivationTree T N, IsDerivationTree G X d ∧ d.frontier = s := by
  have h' := GeneralGrammar.derives_iff.mp hder
  clear hder
  induction h' with
  | refl => exact ⟨⟨.node (some X) [], []⟩, .single, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨d, hd, hfront⟩
    rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, hpq, rfl⟩
    rw [← hfront] at hpq
    simp only [DerivationTree.frontier] at hpq
    rcases GeneralRule.isLinearCore_iff.mp ((GeneralGrammar.isLinearCore_iff.mp hlc) r hr) with
      hbin | hbr | hlin
    · rcases GeneralRule.isBinaryNonCF_iff.mp hbin with ⟨A, B, C, D, hl, hrhs⟩
      rw [hl] at hpq
      have hi : p.length + 1 < d.tree.nonEpsLeaves.length := by
        rw [← LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]
        have := congrArg List.length hpq
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hi0 : p.length < d.tree.nonEpsLeaves.length := Nat.lt_of_succ_lt hi
      have hlabA : d.tree.labelAt d.tree.nonEpsLeaves[p.length] = some (some (.nonterminal A)) := by
        rw [LabeledOrderedTree.labelAt_nonEpsLeaves_getElem d.tree p.length hi0]
        congr 2
        have hget : d.tree.frontier[p.length]? = some (.nonterminal A) := by
          rw [hpq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hget' : d.tree.frontier[p.length]? =
            some (d.tree.frontier[p.length]'(by
              rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi0)) :=
          List.getElem?_eq_getElem _
        rw [hget'] at hget
        exact Option.some.inj hget
      have hlabB : d.tree.labelAt d.tree.nonEpsLeaves[p.length + 1] =
          some (some (.nonterminal B)) := by
        rw [LabeledOrderedTree.labelAt_nonEpsLeaves_getElem d.tree (p.length + 1) hi]
        congr 2
        have hget : d.tree.frontier[p.length + 1]? = some (.nonterminal B) := by
          rw [hpq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
            show p.length + 1 - p.length = 1 by omega]; rfl
        have hget' : d.tree.frontier[p.length + 1]? =
            some (d.tree.frontier[p.length + 1]'(by
              rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi)) :=
          List.getElem?_eq_getElem _
        rw [hget'] at hget
        exact Option.some.inj hget
      refine ⟨_, .csStep hd r hr A B C D hl hrhs p.length hi hlabA hlabB, ?_⟩
      set u := d.tree.nonEpsLeaves[p.length]
      set v := d.tree.nonEpsLeaves[p.length + 1]
      set t₁ := d.tree.replaceAt u (ruleTree A [.nonterminal C])
      have ht1_leaves : t₁.nonEpsLeaves =
          d.tree.nonEpsLeaves.take p.length ++ [u ++ [0]] ++
            d.tree.nonEpsLeaves.drop (p.length + 1) := by
        simpa [t₁, u, ruleTree_nonEpsLeaves_cons] using
          LabeledOrderedTree.nonEpsLeaves_replaceAt_nonEpsLeaf d.tree
            (ruleTree A [.nonterminal C]) p.length hi0
      have hi1_t1 : p.length + 1 < t₁.nonEpsLeaves.length := by
        rw [ht1_leaves]
        simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
        omega
      have hv_t1 : t₁.nonEpsLeaves[p.length + 1] = v := by
        have hlen : (d.tree.nonEpsLeaves.take p.length ++ [u ++ [0]]).length = p.length + 1 := by
          simp [Nat.min_eq_left (Nat.le_of_lt hi0)]
        have hget : t₁.nonEpsLeaves[p.length + 1]? = some v := by
          rw [ht1_leaves, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
            List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi]
        have hget' : t₁.nonEpsLeaves[p.length + 1]? = some t₁.nonEpsLeaves[p.length + 1] :=
          List.getElem?_eq_getElem hi1_t1
        rw [hget'] at hget
        exact Option.some.inj hget
      have ht1_front : t₁.frontier =
          d.tree.frontier.take p.length ++ [.nonterminal C] ++
            d.tree.frontier.drop (p.length + 1) := by
        rw [LabeledOrderedTree.frontier_replaceAt_nonEpsLeaf d.tree
          (ruleTree A [.nonterminal C]) p.length hi0, ruleTree_frontier]
      have htake_p : d.tree.frontier.take p.length = p := by
        rw [hpq, List.append_assoc, List.take_left]
      have hdrop_p1 : d.tree.frontier.drop (p.length + 1) = .nonterminal B :: q := by
        rw [hpq, List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append,
          show p.length + 1 - p.length = 1 by omega]
        rfl
      simp only [DerivationTree.frontier]
      rw [← hv_t1, LabeledOrderedTree.frontier_replaceAt_nonEpsLeaf t₁
        (ruleTree B [.nonterminal D]) (p.length + 1) hi1_t1, ruleTree_frontier,
        ht1_front, htake_p, hdrop_p1, hrhs]
      rw [List.take_left' (by simp), List.drop_append,
        List.drop_eq_nil_of_le (by simp), List.nil_append]
      simp [List.append_assoc]
    · rcases GeneralRule.isBranching_iff.mp hbr with ⟨A, B, C, hl, _⟩
      have hcf : r.IsContextFree := GeneralRule.isContextFree_iff.mpr ⟨A, hl⟩
      rw [hl] at hpq
      have hi : p.length < d.tree.nonEpsLeaves.length := by
        rw [← LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]
        have := congrArg List.length hpq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hlab : d.tree.labelAt d.tree.nonEpsLeaves[p.length] = some (some (.nonterminal A)) := by
        rw [LabeledOrderedTree.labelAt_nonEpsLeaves_getElem d.tree p.length hi]
        congr 2
        have hget : d.tree.frontier[p.length]? = some (.nonterminal A) := by
          rw [hpq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hget' : d.tree.frontier[p.length]? =
            some (d.tree.frontier[p.length]'(by
              rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi)) :=
          List.getElem?_eq_getElem _
        rw [hget'] at hget
        exact Option.some.inj hget
      refine ⟨_, .cfStep hd r hr hcf A hl p.length hi hlab, ?_⟩
      simp only [DerivationTree.frontier]
      rw [LabeledOrderedTree.frontier_replaceAt_nonEpsLeaf d.tree (ruleTree A r.rhs) p.length hi,
        ruleTree_frontier]
      have htake_p : d.tree.frontier.take p.length = p := by
        rw [hpq, List.append_assoc, List.take_left]
      have hdrop_p : d.tree.frontier.drop (p.length + 1) = q := by
        rw [hpq, List.drop_left' (by simp)]
      rw [htake_p, hdrop_p]
    · rcases GeneralRule.isLinearRule_iff.mp hlin with ⟨A, _, _, _, hl, _⟩
      have hcf : r.IsContextFree := GeneralRule.isContextFree_iff.mpr ⟨A, hl⟩
      rw [hl] at hpq
      have hi : p.length < d.tree.nonEpsLeaves.length := by
        rw [← LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]
        have := congrArg List.length hpq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hlab : d.tree.labelAt d.tree.nonEpsLeaves[p.length] = some (some (.nonterminal A)) := by
        rw [LabeledOrderedTree.labelAt_nonEpsLeaves_getElem d.tree p.length hi]
        congr 2
        have hget : d.tree.frontier[p.length]? = some (.nonterminal A) := by
          rw [hpq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hget' : d.tree.frontier[p.length]? =
            some (d.tree.frontier[p.length]'(by
              rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi)) :=
          List.getElem?_eq_getElem _
        rw [hget'] at hget
        exact Option.some.inj hget
      refine ⟨_, .cfStep hd r hr hcf A hl p.length hi hlab, ?_⟩
      simp only [DerivationTree.frontier]
      rw [LabeledOrderedTree.frontier_replaceAt_nonEpsLeaf d.tree (ruleTree A r.rhs) p.length hi,
        ruleTree_frontier]
      have htake_p : d.tree.frontier.take p.length = p := by
        rw [hpq, List.append_assoc, List.take_left]
      have hdrop_p : d.tree.frontier.drop (p.length + 1) = q := by
        rw [hpq, List.drop_left' (by simp)]
      rw [htake_p, hdrop_p]

/-- A word `w` belongs to `L(G)` for a linear core general grammar `G` iff there exists a
derivation tree starting from `G.initial` whose frontier is `w`. -/
theorem mem_language_iff_exists_derivationTree {G : GeneralGrammar T N} (hlc : G.IsLinearCore)
    (w : List T) :
    w ∈ G.language ↔
      ∃ d : DerivationTree T N,
        IsDerivationTree G (.nonterminal G.initial) d ∧
        d.frontier = w.map Symbol.terminal := by
  rw [GeneralGrammar.mem_language_iff]
  exact ⟨exists_derivationTree_of_derives hlc,
    fun ⟨_, hd, hf⟩ => hf ▸ derives_of_isDerivationTree hd⟩

end Papers.arxiv_2409_06972
