module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972v1, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06972.DerivationTrees

/-!
# Structural Properties of Linear Core Derivation Trees

This module establishes the structural invariants of derivation trees (`IsDerivationTree`) for
linear core general grammars:

* Longest common prefixes of Gorn addresses (`addrLcp`) and lexicographic order comparisons.
* Inductive invariants (`TreeInv`) covering node-rule classification (`NodeRuleAt`), slot
  disjointness, chronological ordering of `ctxPairs`, the Terminal-Barrier Property, and the
  Propagating-Barrier Property.

## Main results

* `treeInv_of_isDerivationTree`: every derivation tree of a linear core general grammar satisfies
  `TreeInv`.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

/-! ### Longest common prefix of Gorn addresses -/

/-- Longest common prefix of two Gorn addresses. -/
def addrLcp : TreeAddr → TreeAddr → TreeAddr
  | i :: is, j :: js => if i = j then i :: addrLcp is js else []
  | _, _ => []

theorem addrLcp_prefix_left (u v : TreeAddr) : addrLcp u v <+: u := by
  induction u generalizing v with
  | nil => simp [addrLcp]
  | cons i is ih =>
    cases v with
    | nil => simp [addrLcp]
    | cons j js =>
      simp only [addrLcp]
      split_ifs with h
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih js⟩
      · exact List.nil_prefix

theorem addrLcp_prefix_right (u v : TreeAddr) : addrLcp u v <+: v := by
  induction u generalizing v with
  | nil => simp [addrLcp]
  | cons i is ih =>
    cases v with
    | nil => simp [addrLcp]
    | cons j js =>
      simp only [addrLcp]
      split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih js⟩
      · exact List.nil_prefix

theorem prefix_addrLcp_iff (p u v : TreeAddr) :
    p <+: addrLcp u v ↔ p <+: u ∧ p <+: v := by
  constructor
  · intro hp
    exact ⟨hp.trans (addrLcp_prefix_left u v), hp.trans (addrLcp_prefix_right u v)⟩
  · rintro ⟨hu, hv⟩
    induction p generalizing u v with
    | nil => exact List.nil_prefix
    | cons k ks ih =>
      cases u with
      | nil => rcases hu with ⟨w, hw⟩; cases hw
      | cons i is =>
        cases v with
        | nil => rcases hv with ⟨w, hw⟩; cases hw
        | cons j js =>
          rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu'⟩
          rcases List.cons_prefix_cons.mp hv with ⟨rfl, hv'⟩
          simp only [addrLcp, ↓reduceIte]
          exact List.cons_prefix_cons.mpr ⟨rfl, ih is js hu' hv'⟩

theorem addrLcp_split_of_incomparable {u v : TreeAddr} (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ∃ (i j : ℕ) (u' v' : TreeAddr),
      i ≠ j ∧ u = addrLcp u v ++ i :: u' ∧ v = addrLcp u v ++ j :: v' := by
  induction u generalizing v with
  | nil => exact (h1 List.nil_prefix).elim
  | cons i is ih =>
    cases v with
    | nil => exact (h2 List.nil_prefix).elim
    | cons j js =>
      by_cases hij : i = j
      · subst hij
        have h1' : ¬ is <+: js := fun h => h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have h2' : ¬ js <+: is := fun h => h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        rcases ih h1' h2' with ⟨a, b, u', v', hab, hu', hv'⟩
        refine ⟨a, b, u', v', hab, ?_, ?_⟩
        · simp only [addrLcp, ↓reduceIte, List.cons_append]; exact congrArg (i :: ·) hu'
        · simp only [addrLcp, ↓reduceIte, List.cons_append]; exact congrArg (i :: ·) hv'
      · exact ⟨i, j, is, js, hij, by simp [addrLcp, hij], by simp [addrLcp, hij]⟩

theorem addrLt_append_iff {p u v : TreeAddr} :
    addrLt (p ++ u) (p ++ v) ↔ addrLt u v := by
  induction p with
  | nil => simp
  | cons k ks ih =>
    simp only [List.cons_append, addrLt_cons_iff, Nat.lt_irrefl, true_and, false_or, ih]

theorem addrLt_of_append_cons_lt {p u v : TreeAddr} {i j : ℕ} (hij : i < j) :
    addrLt (p ++ i :: u) (p ++ j :: v) :=
  addrLt_append_iff.mpr ((addrLt_cons_iff i j u v).mpr (Or.inl hij))

theorem addrLt_of_prefix_not_prefix {u v : TreeAddr} (hpre : u <+: v) (hne : u ≠ v) :
    addrLt u v := by
  rcases hpre with ⟨w, rfl⟩
  cases w with
  | nil => exact (hne (by simp)).elim
  | cons k ks =>
    have h1 : addrLt (u ++ []) (u ++ k :: ks) := addrLt_append_iff.mpr (addrLt_nil_cons k ks)
    simpa using h1

theorem lt_of_addrLt_append_cons {p u v : TreeAddr} {i j : ℕ} (hne : i ≠ j)
    (hlt : addrLt (p ++ i :: u) (p ++ j :: v)) : i < j := by
  rw [addrLt_append_iff, addrLt_cons_iff] at hlt
  rcases hlt with h | ⟨heq, _⟩
  · exact h
  · exact (hne heq).elim

theorem addrLcp_split_of_addrLt {u v : TreeAddr} (h1 : ¬ u <+: v) (h2 : ¬ v <+: u)
    (hlt : addrLt u v) :
    ∃ (i j : ℕ) (u' v' : TreeAddr),
      i < j ∧ u = addrLcp u v ++ i :: u' ∧ v = addrLcp u v ++ j :: v' := by
  rcases addrLcp_split_of_incomparable h1 h2 with ⟨i, j, u', v', hne, hu, hv⟩
  set o := addrLcp u v
  rw [hu, hv] at hlt
  exact ⟨i, j, u', v', lt_of_addrLt_append_cons hne hlt, hu, hv⟩

theorem addrLt_of_incomparable_extend_left {u v w : TreeAddr}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) (hlt : addrLt u v) :
    addrLt (u ++ w) v := by
  rcases addrLcp_split_of_addrLt h1 h2 hlt with ⟨i, j, u', v', hij, hu, hv⟩
  set o := addrLcp u v
  rw [hu, hv, List.append_assoc, List.cons_append]
  exact addrLt_of_append_cons_lt hij

theorem addrLt_of_incomparable_extend_right {u v w : TreeAddr}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) (hlt : addrLt u v) :
    addrLt u (v ++ w) := by
  rcases addrLcp_split_of_addrLt h1 h2 hlt with ⟨i, j, u', v', hij, hu, hv⟩
  set o := addrLcp u v
  rw [hu, hv, List.append_assoc, List.cons_append]
  exact addrLt_of_append_cons_lt hij

theorem addrLcp_eq_of_prefix_split {o u' v' : TreeAddr} {i j : ℕ} (hne : i ≠ j) :
    addrLcp (o ++ i :: u') (o ++ j :: v') = o := by
  induction o with
  | nil => simp [addrLcp, hne]
  | cons k ks ih => simp [addrLcp, ih]

theorem prefix_or_prefix_of_prefix_same {p₁ p₂ v : TreeAddr} (h1 : p₁ <+: v) (h2 : p₂ <+: v) :
    p₁ <+: p₂ ∨ p₂ <+: p₁ := by
  induction p₁ generalizing p₂ v with
  | nil => exact Or.inl List.nil_prefix
  | cons a as ih =>
    cases p₂ with
    | nil => exact Or.inr List.nil_prefix
    | cons b bs =>
      cases v with
      | nil => rcases h1 with ⟨w, hw⟩; cases hw
      | cons c cs =>
        rcases List.cons_prefix_cons.mp h1 with ⟨rfl, h1'⟩
        rcases List.cons_prefix_cons.mp h2 with ⟨rfl, h2'⟩
        rcases ih h1' h2' with h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

/-! ### Structural invariants of linear core derivation trees -/

variable {T : Type u} {N : Type v}

/-- Local expansion classification of an internal nonterminal node `v` (labeled `A`) in a
derivation tree `d` of a linear core general grammar `G`. -/
def NodeRuleAt (G : GeneralGrammar T N) (d : DerivationTree T N) (v : TreeAddr) (A : N) : Prop :=
  -- Branching rule `A → B C`
  ((∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) ∧
    ∃ B C : N, d.tree.outDegree v = 2 ∧
      d.tree.labelAt (v ++ [0]) = some (some (.nonterminal B)) ∧
      d.tree.labelAt (v ++ [1]) = some (some (.nonterminal C)) ∧
      ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B, .nonterminal C]) ∨
  -- Linear rule with one nonterminal child `A → x E y`
  ((∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) ∧
    ∃ (x y : List T) (E : N), d.tree.outDegree v = x.length + 1 + y.length ∧
      (∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k]))) ∧
      d.tree.labelAt (v ++ [x.length]) = some (some (.nonterminal E)) ∧
      (∀ (k : ℕ) (hk : k < y.length),
        d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k]))) ∧
      ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧
        r.rhs = x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal) ∨
  -- Terminating linear rule `A → x` (including `A → ε`)
  ((∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) ∧
    ∃ x : List T,
      (x = [] → d.tree.outDegree v = 1 ∧ d.tree.labelAt (v ++ [0]) = some none) ∧
      (x ≠ [] → d.tree.outDegree v = x.length ∧
        ∀ (k : ℕ) (hk : k < x.length),
          d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k]))) ∧
      ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal) ∨
  -- Context-dependent node (left or right half of `AB → CD`)
  (((∃ w, (v, w) ∈ d.ctxPairs) ∨ (∃ u, (u, v) ∈ d.ctxPairs)) ∧
    d.tree.outDegree v = 1 ∧
    ∃ C : N, d.tree.labelAt (v ++ [0]) = some (some (.nonterminal C)))

/-- Unfolding characterization of `NodeRuleAt`. -/
theorem nodeRuleAt_iff (G : GeneralGrammar T N) (d : DerivationTree T N) (v : TreeAddr) (A : N) :
    NodeRuleAt G d v A ↔
      ((∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) ∧
        ∃ B C : N, d.tree.outDegree v = 2 ∧
          d.tree.labelAt (v ++ [0]) = some (some (.nonterminal B)) ∧
          d.tree.labelAt (v ++ [1]) = some (some (.nonterminal C)) ∧
          ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧
            r.rhs = [.nonterminal B, .nonterminal C]) ∨
      ((∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) ∧
        ∃ (x y : List T) (E : N), d.tree.outDegree v = x.length + 1 + y.length ∧
          (∀ (k : ℕ) (hk : k < x.length),
            d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k]))) ∧
          d.tree.labelAt (v ++ [x.length]) = some (some (.nonterminal E)) ∧
          (∀ (k : ℕ) (hk : k < y.length),
            d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k]))) ∧
          ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧
            r.rhs = x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal) ∨
      ((∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) ∧
        ∃ x : List T,
          (x = [] → d.tree.outDegree v = 1 ∧ d.tree.labelAt (v ++ [0]) = some none) ∧
          (x ≠ [] → d.tree.outDegree v = x.length ∧
            ∀ (k : ℕ) (hk : k < x.length),
              d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k]))) ∧
          ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal) ∨
      (((∃ w, (v, w) ∈ d.ctxPairs) ∨ (∃ u, (u, v) ∈ d.ctxPairs)) ∧
        d.tree.outDegree v = 1 ∧
        ∃ C : N, d.tree.labelAt (v ++ [0]) = some (some (.nonterminal C))) := by rfl

/-- Comprehensive inductive invariant of a derivation tree `d` of a linear core GG `G`. -/
structure TreeInv (G : GeneralGrammar T N) (d : DerivationTree T N) : Prop where
  internal_nonterm : ∀ v, d.tree.IsNode v → ¬ d.tree.IsLeaf v → d.tree.IsNonterminalNode v
  term_isLeaf : ∀ v, d.tree.IsTerminalNode v → d.tree.IsLeaf v
  no_eps_of_prop : G.IsPropagating → ∀ v, d.tree.IsNode v → ¬ d.tree.IsEpsNode v
  node_rule : ∀ v A, d.tree.IsNode v → ¬ d.tree.IsLeaf v →
    d.tree.labelAt v = some (some (.nonterminal A)) → NodeRuleAt G d v A
  ctx_props : ∀ p ∈ d.ctxPairs,
    d.tree.IsNode p.1 ∧ ¬ d.tree.IsLeaf p.1 ∧ d.tree.IsNode p.2 ∧ ¬ d.tree.IsLeaf p.2 ∧
    ¬ p.1 <+: p.2 ∧ ¬ p.2 <+: p.1 ∧ addrLt p.1 p.2 ∧
    ∃ A B C D : N,
      d.tree.labelAt p.1 = some (some (.nonterminal A)) ∧
      d.tree.labelAt p.2 = some (some (.nonterminal B)) ∧
      d.tree.outDegree p.1 = 1 ∧ d.tree.labelAt (p.1 ++ [0]) = some (some (.nonterminal C)) ∧
      d.tree.outDegree p.2 = 1 ∧ d.tree.labelAt (p.2 ++ [0]) = some (some (.nonterminal D)) ∧
      ∃ r ∈ G.rules, r.lhs = [.nonterminal A, .nonterminal B] ∧
        r.rhs = [.nonterminal C, .nonterminal D]
  ctx_nodup : d.ctxPairs.Nodup
  ctx_slots : ∀ p₁ ∈ d.ctxPairs, ∀ p₂ ∈ d.ctxPairs,
    (p₁.1 = p₂.1 → p₁ = p₂) ∧ (p₁.2 = p₂.2 → p₁ = p₂) ∧ p₁.1 ≠ p₂.2
  ctx_chrono : ∀ (i j : ℕ) (hij : i < j) (hj : j < d.ctxPairs.length),
    ¬ d.ctxPairs[j].1 <+: d.ctxPairs[i].1 ∧ ¬ d.ctxPairs[j].1 <+: d.ctxPairs[i].2 ∧
    ¬ d.ctxPairs[j].2 <+: d.ctxPairs[i].1 ∧ ¬ d.ctxPairs[j].2 <+: d.ctxPairs[i].2
  ctx_term_barrier : ∀ p ∈ d.ctxPairs, ∀ q z,
    d.tree.IsParentOf q z → ((q <+: p.1 ∧ q ≠ p.1) ∨ (q <+: p.2 ∧ q ≠ p.2)) →
    (∃ a : T, d.tree.labelAt z = some (some (.terminal a))) →
    ¬ (addrLt p.1 z ∧ addrLt z p.2)
  ctx_prop_barrier : G.IsPropagating → ∀ p ∈ d.ctxPairs, ∀ q z,
    d.tree.IsParentOf q z → ((q <+: p.1 ∧ q ≠ p.1) ∨ (q <+: p.2 ∧ q ≠ p.2)) →
    ¬ z <+: p.1 → ¬ z <+: p.2 → ¬ (addrLt p.1 z ∧ addrLt z p.2)

private theorem exists_leaf_below {L : Type u} {t : LabeledOrderedTree L} {v : TreeAddr}
    (hv : t.IsNode v) : ∃ w, t.IsLeaf (v ++ w) := by
  rw [LabeledOrderedTree.isNode_iff] at hv
  cases hs : t.subtreeAt v with
  | none => simp [hs] at hv
  | some sub =>
    have hex : ∀ s : LabeledOrderedTree L, ∃ w, s.IsLeaf w := by
      intro s
      induction s using LabeledOrderedTree.ind with
      | hnode a cs ih =>
        cases cs with
        | nil =>
          exact ⟨[], (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
            ⟨a, LabeledOrderedTree.subtreeAt_nil _⟩⟩
        | cons c rest =>
          rcases ih c List.mem_cons_self with ⟨w, hw⟩
          rcases (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hw with ⟨b, hb⟩
          exact ⟨0 :: w, (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
            ⟨b, by simp [LabeledOrderedTree.subtreeAt_cons, hb]⟩⟩
    rcases hex sub with ⟨w, hw⟩
    rcases (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hw with ⟨b, hb⟩
    exact ⟨w, (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
      ⟨b, by rw [LabeledOrderedTree.subtreeAt_append, hs, Option.bind_some, hb]⟩⟩

private theorem no_nonEpsLeaf_between {t : LabeledOrderedTree (Option (Symbol T N))}
    (i : ℕ) (hi : i + 1 < t.nonEpsLeaves.length) (z : TreeAddr)
    (hz : z ∈ t.nonEpsLeaves) :
    ¬ (addrLt t.nonEpsLeaves[i] z ∧ addrLt z t.nonEpsLeaves[i + 1]) := by
  rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
  rintro ⟨h1, h2⟩
  have hpw := t.nonEpsLeaves_pairwise_addrLt
  rw [List.pairwise_iff_getElem] at hpw
  by_cases hji : j ≤ i
  · by_cases heq : j = i
    · subst heq; exact addrLt_irrefl _ h1
    · exact addrLt_irrefl _ (addrLt_trans (hpw j i hj (Nat.lt_of_succ_lt hi) (by omega)) h1)
  · push Not at hji
    by_cases heq : j = i + 1
    · subst heq; exact addrLt_irrefl _ h2
    · exact addrLt_irrefl _ (addrLt_trans h2 (hpw (i + 1) j hi hj (by omega)))

private theorem isLeaf_replaceAt_iff {L : Type u} {t sub : LabeledOrderedTree L} {u v : TreeAddr}
    (hu : t.IsLeaf u) :
    (t.replaceAt u sub).IsLeaf v ↔
      (t.IsLeaf v ∧ v ≠ u) ∨ ∃ w, v = u ++ w ∧ sub.IsLeaf w := by
  constructor
  · intro hv
    by_cases h1 : u <+: v
    · rcases h1 with ⟨w, rfl⟩
      rw [LabeledOrderedTree.isLeaf_iff_subtreeAt, LabeledOrderedTree.subtreeAt_append,
        LabeledOrderedTree.subtreeAt_replaceAt_self t u sub
          (LabeledOrderedTree.isNode_of_isLeaf hu),
        Option.bind_some] at hv
      exact Or.inr ⟨w, rfl, (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr hv⟩
    · have hne : v ≠ u := fun h => h1 (h ▸ List.prefix_refl u)
      by_cases h2 : v <+: u
      · exfalso
        rcases h2 with ⟨w, rfl⟩
        cases w with
        | nil => exact hne (by simp)
        | cons k ws =>
          rcases (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hv with ⟨a, ha⟩
          have hnode : (t.replaceAt (v ++ k :: ws) sub).IsNode (v ++ k :: ws) := by
            rw [LabeledOrderedTree.isNode_iff,
              LabeledOrderedTree.subtreeAt_replaceAt_self t _ sub
                (LabeledOrderedTree.isNode_of_isLeaf hu)]; rfl
          rw [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_append, ha] at hnode
          simp [LabeledOrderedTree.subtreeAt_cons] at hnode
      · rw [LabeledOrderedTree.isLeaf_iff_subtreeAt,
          LabeledOrderedTree.subtreeAt_replaceAt_of_incomparable t u v sub h1 h2] at hv
        exact Or.inl ⟨(LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr hv, hne⟩
  · rintro (⟨hv, hne⟩ | ⟨w, rfl, hw⟩)
    · have h1 : ¬ u <+: v :=
        LabeledOrderedTree.not_prefix_of_isLeaf hu (LabeledOrderedTree.isNode_of_isLeaf hv)
          (Ne.symm hne)
      have h2 : ¬ v <+: u :=
        LabeledOrderedTree.not_prefix_of_isLeaf hv (LabeledOrderedTree.isNode_of_isLeaf hu) hne
      rw [LabeledOrderedTree.isLeaf_iff_subtreeAt,
        LabeledOrderedTree.subtreeAt_replaceAt_of_incomparable t u v sub h1 h2]
      exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hv
    · rw [LabeledOrderedTree.isLeaf_iff_subtreeAt, LabeledOrderedTree.subtreeAt_append,
        LabeledOrderedTree.subtreeAt_replaceAt_self t u sub
          (LabeledOrderedTree.isNode_of_isLeaf hu), Option.bind_some]
      exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hw

private theorem outDegree_replaceAt_of_ne {L : Type u} {t sub : LabeledOrderedTree L}
    {u v : TreeAddr} (hu : t.IsLeaf u) (hv : t.IsNode v) (hne : v ≠ u) :
    (t.replaceAt u sub).outDegree v = t.outDegree v := by
  rw [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.outDegree_iff]
  exact LabeledOrderedTree.childrenAt_replaceAt_length_of_ne hu hv hne

private theorem ruleTree_outDegree (A : N) (rhs : List (Symbol T N)) :
    (ruleTree A rhs).outDegree [] = if rhs = [] then 1 else rhs.length := by
  cases rhs with
  | nil =>
    simp [ruleTree_nil, LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff,
      LabeledOrderedTree.subtreeAt_nil, LabeledOrderedTree.children_node]
  | cons s rs =>
    simp [ruleTree_cons, LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff,
      LabeledOrderedTree.subtreeAt_nil, LabeledOrderedTree.children_node]

private theorem ruleTree_not_isLeaf (A : N) (rhs : List (Symbol T N)) :
    ¬ (ruleTree A rhs).IsLeaf [] := by
  rw [LabeledOrderedTree.isLeaf_iff, ruleTree_outDegree]
  cases rhs <;> simp

private theorem ruleTree_isNode_iff (A : N) (rhs : List (Symbol T N)) (w : TreeAddr) :
    (ruleTree A rhs).IsNode w ↔
      w = [] ∨
      (rhs = [] ∧ w = [0]) ∨
      (rhs ≠ [] ∧ ∃ k < rhs.length, w = [k]) := by
  cases rhs with
  | nil =>
    rw [ruleTree_nil]
    cases w with
    | nil => simp [LabeledOrderedTree.isNode_nil]
    | cons i rest =>
      cases rest with
      | nil =>
        cases i with
        | zero => simp [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons,
            LabeledOrderedTree.subtreeAt_nil]
        | succ k => simp [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons]
      | cons j rs =>
        cases i <;> simp [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons]
  | cons s rs =>
    rw [ruleTree_cons]
    cases w with
    | nil => simp [LabeledOrderedTree.isNode_nil]
    | cons i rest =>
      cases rest with
      | nil =>
        simp only [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons,
          List.getElem?_map, reduceCtorEq, List.cons.injEq, and_true, false_and, false_or, ne_eq,
          not_false_eq_true, true_and, exists_eq_right']
        cases h : (s :: rs)[i]? with
        | none =>
          simp only [Option.map_none, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
            false_iff, not_lt]
          exact List.getElem?_eq_none_iff.mp h
        | some sym =>
          simp only [Option.map_some, Option.bind_some, LabeledOrderedTree.subtreeAt_nil,
            Option.isSome_some, true_iff]
          exact (List.getElem?_eq_some_iff.mp h).1
      | cons j r' =>
        simp only [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons,
          List.getElem?_map, reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and]
        cases (s :: rs)[i]? with
        | none => simp
        | some sym => simp [LabeledOrderedTree.subtreeAt_cons]

private theorem ruleTree_labelAt_child_cons (A : N) (s : Symbol T N) (rs : List (Symbol T N))
    (k : ℕ) (hk : k < (s :: rs).length) :
    (ruleTree A (s :: rs)).labelAt [k] = some (some (s :: rs)[k]) := by
  simp only [ruleTree_cons, LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_cons,
    List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.bind_some,
    LabeledOrderedTree.subtreeAt_nil, LabeledOrderedTree.label_node]

private theorem ruleTree_labelAt_child_nil (A : N) :
    (ruleTree (T := T) A []).labelAt [0] = some none := by
  simp [ruleTree_nil, LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_cons,
    LabeledOrderedTree.subtreeAt_nil, LabeledOrderedTree.label_node]

private theorem ruleTree_child_isLeaf (A : N) (rhs : List (Symbol T N)) (k : ℕ)
    (hk : (ruleTree A rhs).IsNode [k]) : (ruleTree A rhs).IsLeaf [k] := by
  rcases (ruleTree_isNode_iff A rhs [k]).mp hk with h | ⟨rfl, heq⟩ | ⟨hne, j, hj, heq⟩
  · cases h
  · rcases List.cons.inj heq with ⟨rfl, _⟩
    exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
      ⟨none, by simp [ruleTree_nil, LabeledOrderedTree.subtreeAt_cons,
        LabeledOrderedTree.subtreeAt_nil]⟩
  · rcases List.cons.inj heq with ⟨rfl, _⟩
    cases rhs with
    | nil => exact (hne rfl).elim
    | cons s rs =>
      exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
        ⟨some (s :: rs)[k], by
          rw [ruleTree_cons, LabeledOrderedTree.subtreeAt_cons,
            List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.bind_some,
            LabeledOrderedTree.subtreeAt_nil]⟩

private theorem nodeRuleAt_preserved_by_leaf_replace {G : GeneralGrammar T N}
    {d : DerivationTree T N} {u v : TreeAddr} {A : N}
    {sub : LabeledOrderedTree (Option (Symbol T N))} {extra : List (TreeAddr × TreeAddr)}
    (hu : d.tree.IsLeaf u) (hlab_u : d.tree.labelAt u = some sub.label)
    (hv : d.tree.IsNode v) (hv_nl : ¬ d.tree.IsLeaf v)
    (hextra : ∀ p ∈ extra, p.1 ≠ v ∧ p.2 ≠ v)
    (hrule : NodeRuleAt G d v A) :
    NodeRuleAt G ⟨d.tree.replaceAt u sub, d.ctxPairs ++ extra⟩ v A := by
  have hne : v ≠ u := fun h => hv_nl (h ▸ hu)
  have hdeg : (d.tree.replaceAt u sub).outDegree v = d.tree.outDegree v :=
    outDegree_replaceAt_of_ne hu hv hne
  have hch_lab : ∀ k, k < d.tree.outDegree v →
      (d.tree.replaceAt u sub).labelAt (v ++ [k]) = d.tree.labelAt (v ++ [k]) := by
    intro k hk
    have hk_node : d.tree.IsNode (v ++ [k]) := by
      rw [LabeledOrderedTree.isNode_iff] at hv
      cases hs : d.tree.subtreeAt v with
      | none => simp [hs] at hv
      | some s =>
        cases s with
        | node a cs =>
          rw [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff, hs] at hk
          simp only [Option.map_some, LabeledOrderedTree.children_node, Option.getD_some] at hk
          exact (LabeledOrderedTree.isNode_child_iff hs k).mpr hk
    exact LabeledOrderedTree.labelAt_replaceAt_leaf hu hlab_u hk_node
  have hno_ctx : (∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) →
      ∀ p ∈ d.ctxPairs ++ extra, p.1 ≠ v ∧ p.2 ≠ v := by
    intro h p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h p hp
    · exact hextra p hp
  rcases hrule with ⟨hnc, B, C, hd2, h0, h1, hr⟩ |
      ⟨hnc, x, y, E, hdl, hx, hE, hy, hr⟩ |
      ⟨hnc, x, hnil, hcons, hr⟩ |
      ⟨hctx, hd1, C, h0⟩
  · exact Or.inl ⟨hno_ctx hnc, B, C, by dsimp only; rw [hdeg, hd2],
      by dsimp only; rw [hch_lab 0 (by omega), h0],
      by dsimp only; rw [hch_lab 1 (by omega), h1], hr⟩
  · refine Or.inr (Or.inl ⟨hno_ctx hnc, x, y, E, by dsimp only; rw [hdeg, hdl], ?_, ?_, ?_, hr⟩)
    · intro k hk; dsimp only; rw [hch_lab k (by omega), hx k hk]
    · dsimp only; rw [hch_lab x.length (by omega), hE]
    · intro k hk; dsimp only; rw [hch_lab (x.length + 1 + k) (by omega), hy k hk]
  · refine Or.inr (Or.inr (Or.inl ⟨hno_ctx hnc, x, ?_, ?_, hr⟩))
    · intro hx0
      rcases hnil hx0 with ⟨hd1, h0⟩
      exact ⟨by dsimp only; rw [hdeg, hd1], by dsimp only; rw [hch_lab 0 (by omega), h0]⟩
    · intro hxne
      rcases hcons hxne with ⟨hdl, hk⟩
      exact ⟨by dsimp only; rw [hdeg, hdl],
        fun k hkl => by dsimp only; rw [hch_lab k (by omega), hk k hkl]⟩
  · refine Or.inr (Or.inr (Or.inr ⟨?_, by dsimp only; rw [hdeg, hd1],
      C, by dsimp only; rw [hch_lab 0 (by omega), h0]⟩))
    rcases hctx with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨w, List.mem_append_left _ hw⟩
    · exact Or.inr ⟨w, List.mem_append_left _ hw⟩

/-- Every derivation tree of a linear core general grammar satisfies all structural invariants in
`TreeInv`. -/
theorem treeInv_of_isDerivationTree {G : GeneralGrammar T N} (hlc : G.IsLinearCore)
    {X : Symbol T N} {d : DerivationTree T N} (hd : IsDerivationTree G X d) :
    TreeInv G d := by
  induction hd with
  | single =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hnl
      exfalso; apply hnl
      cases v with
      | nil =>
        exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
          ⟨some X, LabeledOrderedTree.subtreeAt_nil _⟩
      | cons _ _ => simp [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons] at hv
    · intro v hv
      have hvn := LabeledOrderedTree.isNode_of_isTerminalNode hv
      cases v with
      | nil =>
        exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
          ⟨some X, LabeledOrderedTree.subtreeAt_nil _⟩
      | cons _ _ => simp [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons] at hvn
    · intro _ v hv heps
      cases v with
      | nil =>
        simp [LabeledOrderedTree.isEpsNode_iff, LabeledOrderedTree.labelAt_iff,
          LabeledOrderedTree.subtreeAt_nil, LabeledOrderedTree.label_node] at heps
      | cons _ _ => simp [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons] at hv
    · intro v A hv hnl _
      exfalso; apply hnl
      cases v with
      | nil =>
        exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mpr
          ⟨some X, LabeledOrderedTree.subtreeAt_nil _⟩
      | cons _ _ => simp [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_cons] at hv
    · intro _ hp; cases hp
    · exact List.nodup_nil
    · intro _ hp; cases hp
    · intro _ _ _ hj; simp at hj
    · intro _ hp; cases hp
    · intro _ _ hp; cases hp
  | @cfStep d _ r hr hcf A hl i hi hlab ih =>
    set u := d.tree.nonEpsLeaves[i]
    set sub := ruleTree A r.rhs
    have hu_leaf : d.tree.IsLeaf u :=
      ((LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree u).mp (List.getElem_mem hi)).1
    have hu_node : d.tree.IsNode u := LabeledOrderedTree.isNode_of_isLeaf hu_leaf
    have hlab_u : d.tree.labelAt u = some sub.label := by
      rw [hlab, ruleTree_label]
    have hu_not_ctx : ∀ p ∈ d.ctxPairs, p.1 ≠ u ∧ p.2 ≠ u := by
      intro p hp
      rcases ih.ctx_props p hp with ⟨_, hnl1, _, hnl2, _⟩
      exact ⟨fun h => hnl1 (h ▸ hu_leaf), fun h => hnl2 (h ▸ hu_leaf)⟩
    have hchild_new : ∀ w, u ++ w ≠ u → sub.IsNode w →
        (d.tree.replaceAt u sub).IsLeaf (u ++ w) ∧
        (d.tree.replaceAt u sub).labelAt (u ++ w) = sub.labelAt w := by
      intro w hne hw
      rcases (ruleTree_isNode_iff A r.rhs w).mp hw with rfl | ⟨hr0, rfl⟩ | ⟨hrne, k, hk, rfl⟩
      · exact (hne (by simp)).elim
      · refine ⟨(isLeaf_replaceAt_iff hu_leaf).mpr
          (Or.inr ⟨[0], rfl, ruleTree_child_isLeaf A r.rhs 0 hw⟩), ?_⟩
        rw [LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_append,
          LabeledOrderedTree.subtreeAt_replaceAt_self d.tree u sub hu_node, Option.bind_some,
          ← LabeledOrderedTree.labelAt_iff]
      · refine ⟨(isLeaf_replaceAt_iff hu_leaf).mpr
          (Or.inr ⟨[k], rfl, ruleTree_child_isLeaf A r.rhs k hw⟩), ?_⟩
        rw [LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_append,
          LabeledOrderedTree.subtreeAt_replaceAt_self d.tree u sub hu_node, Option.bind_some,
          ← LabeledOrderedTree.labelAt_iff]
    have hu_rule : NodeRuleAt G ⟨d.tree.replaceAt u sub, d.ctxPairs⟩ u A := by
      have hdeg_u : (d.tree.replaceAt u sub).outDegree u = sub.outDegree [] := by
        simp [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff,
          LabeledOrderedTree.subtreeAt_replaceAt_self d.tree u sub hu_node,
          LabeledOrderedTree.subtreeAt_nil]
      have hlab_ch : ∀ k, (d.tree.replaceAt u sub).labelAt (u ++ [k]) = sub.labelAt [k] := by
        intro k
        rw [LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_append,
          LabeledOrderedTree.subtreeAt_replaceAt_self d.tree u sub hu_node, Option.bind_some,
          ← LabeledOrderedTree.labelAt_iff]
      rcases GeneralRule.isLinearCore_iff.mp ((GeneralGrammar.isLinearCore_iff.mp hlc) r hr)
        with hbin | hbr | hlin
      · rcases GeneralRule.isBinaryNonCF_iff.mp hbin with ⟨_, _, _, _, hl2, _⟩
        rw [hl] at hl2; cases hl2
      · rcases GeneralRule.isBranching_iff.mp hbr with ⟨A', C₁, C₂, hl', hrhs'⟩
        rw [hl] at hl'
        have hA' : A = A' := Symbol.nonterminal.inj (List.cons.inj hl').1
        subst hA'
        refine Or.inl ⟨hu_not_ctx, C₁, C₂, ?_, ?_, ?_, r, hr, hl, hrhs'⟩
        · dsimp only; rw [hdeg_u, ruleTree_outDegree, hrhs']; rfl
        · dsimp only; rw [hlab_ch 0]; simp [sub, hrhs', ruleTree_labelAt_child_cons]
        · dsimp only; rw [hlab_ch 1]; simp [sub, hrhs', ruleTree_labelAt_child_cons]
      · rcases GeneralRule.isLinearRule_iff.mp hlin with ⟨A', x, y, E, hl', hrhs'⟩
        rw [hl] at hl'
        have hA' : A = A' := Symbol.nonterminal.inj (List.cons.inj hl').1
        subst hA'
        cases E with
        | none =>
          simp only [Option.map_none, Option.toList_none, List.append_nil,
            ← List.map_append] at hrhs'
          refine Or.inr (Or.inr (Or.inl ⟨hu_not_ctx, x ++ y, ?_, ?_, r, hr, hl, hrhs'⟩))
          · intro hxy0
            refine ⟨by dsimp only; rw [hdeg_u, ruleTree_outDegree, hrhs', hxy0]; rfl, ?_⟩
            dsimp only; rw [hlab_ch 0]; simp [sub, hrhs', hxy0, ruleTree_labelAt_child_nil]
          · intro hxyne
            have hne_rhs : r.rhs ≠ [] := by rw [hrhs', ne_eq, List.map_eq_nil_iff]; exact hxyne
            refine ⟨by dsimp only; rw [hdeg_u, ruleTree_outDegree]
                       simp only [hne_rhs, ↓reduceIte]; rw [hrhs', List.length_map], ?_⟩
            intro k hk
            dsimp only; rw [hlab_ch k]
            rcases List.exists_cons_of_ne_nil hxyne with ⟨a, as, hxy⟩
            have hk_a : k < (a :: as).length := hxy ▸ hk
            have heq_r : r.rhs = Symbol.terminal a :: as.map Symbol.terminal := by
              rw [hrhs', hxy, List.map_cons]
            have hk' : k < (Symbol.terminal (N := N) a :: as.map Symbol.terminal).length := by
              simpa using hk_a
            have h1 := ruleTree_labelAt_child_cons A (.terminal a) (as.map Symbol.terminal) k hk'
            simp only [sub, heq_r, h1]
            congr 2
            have hget : (Symbol.terminal (N := N) a :: as.map Symbol.terminal)[k]? =
                some (.terminal (x ++ y)[k]) := by
              rw [← List.map_cons, ← hxy, List.getElem?_map, List.getElem?_eq_getElem hk,
                Option.map_some]
            rw [List.getElem?_eq_getElem hk'] at hget
            exact Option.some.inj hget
        | some E₀ =>
          simp only [Option.map_some, Option.toList_some] at hrhs'
          have hne_rhs : r.rhs ≠ [] := by rw [hrhs']; simp
          rcases List.exists_cons_of_ne_nil hne_rhs with ⟨s₀, rs₀, hs0⟩
          refine Or.inr (Or.inl ⟨hu_not_ctx, x, y, E₀, ?_, ?_, ?_, ?_, r, hr, hl, hrhs'⟩)
          · dsimp only
            rw [hdeg_u, ruleTree_outDegree]
            simp only [hne_rhs, ↓reduceIte]
            rw [hrhs']
            simp only [List.length_append, List.length_map, List.length_singleton]
          · intro k hk
            dsimp only; rw [hlab_ch k]
            have hk_r : k < (s₀ :: rs₀).length := by rw [← hs0, hrhs']; simp; omega
            simp only [sub, hs0, ruleTree_labelAt_child_cons A s₀ rs₀ k hk_r]
            congr 2
            have hget : (s₀ :: rs₀)[k]? = some (.terminal x[k]) := by
              rw [← hs0, hrhs', List.append_assoc,
                List.getElem?_append_left (by simp [hk]), List.getElem?_map,
                List.getElem?_eq_getElem hk, Option.map_some]
            rw [List.getElem?_eq_getElem hk_r] at hget
            exact Option.some.inj hget
          · dsimp only; rw [hlab_ch x.length]
            have hk_r : x.length < (s₀ :: rs₀).length := by rw [← hs0, hrhs']; simp
            simp only [sub, hs0, ruleTree_labelAt_child_cons A s₀ rs₀ x.length hk_r]
            congr 2
            have hget : (s₀ :: rs₀)[x.length]? = some (.nonterminal E₀) := by
              rw [← hs0, hrhs', List.append_assoc,
                List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
            rw [List.getElem?_eq_getElem hk_r] at hget
            exact Option.some.inj hget
          · intro k hk
            dsimp only; rw [hlab_ch (x.length + 1 + k)]
            have hk_r : x.length + 1 + k < (s₀ :: rs₀).length := by
              rw [← hs0, hrhs']; simp; omega
            simp only [sub, hs0, ruleTree_labelAt_child_cons A s₀ rs₀ (x.length + 1 + k) hk_r]
            congr 2
            have hget : (s₀ :: rs₀)[x.length + 1 + k]? = some (.terminal y[k]) := by
              rw [← hs0, hrhs', List.getElem?_append_right (by simp),
                List.length_append, List.length_map, List.length_singleton,
                Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hk,
                Option.map_some]
            rw [List.getElem?_eq_getElem hk_r] at hget
            exact Option.some.inj hget
    refine ⟨?_, ?_, ?_, ?_, ?_, ih.ctx_nodup, ih.ctx_slots, ih.ctx_chrono, ?_, ?_⟩
    · -- internal_nonterm
      intro v hv hnl
      rcases (LabeledOrderedTree.isNode_replaceAt_iff hu_leaf).mp hv with hv0 | ⟨w, rfl, hw⟩
      · by_cases heq : v = u
        · subst heq
          exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr
            ⟨A, by rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hu_node, hlab]⟩
        · have hnl0 : ¬ d.tree.IsLeaf v := fun hl0 =>
            hnl ((isLeaf_replaceAt_iff hu_leaf).mpr (Or.inl ⟨hl0, heq⟩))
          rcases (LabeledOrderedTree.isNonterminalNode_iff _ _).mp
            (ih.internal_nonterm v hv0 hnl0) with ⟨B, hB⟩
          exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr
            ⟨B, by rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hv0, hB]⟩
      · by_cases hw0 : w = []
        · subst hw0
          simp only [List.append_nil]
          exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr
            ⟨A, by rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hu_node, hlab]⟩
        · exact (hnl (hchild_new w (by simp [hw0]) hw).1).elim
    · -- term_isLeaf
      intro v hv
      have hvn := LabeledOrderedTree.isNode_of_isTerminalNode hv
      rcases (LabeledOrderedTree.isNode_replaceAt_iff hu_leaf).mp hvn with hv0 | ⟨w, rfl, hw⟩
      · have hlab_eq := LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hv0
        have hv_t0 : d.tree.IsTerminalNode v := by
          rcases (LabeledOrderedTree.isTerminalNode_iff _ _).mp hv with ⟨a, ha⟩ | he
          · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨a, hlab_eq ▸ ha⟩)
          · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inr (hlab_eq ▸ he))
        have hv_l0 := ih.term_isLeaf v hv_t0
        have hne : v ≠ u := by
          intro heq; subst heq
          exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hlab⟩) hv_t0
        exact (isLeaf_replaceAt_iff hu_leaf).mpr (Or.inl ⟨hv_l0, hne⟩)
      · by_cases hw0 : w = []
        · subst hw0; exfalso
          simp only [List.append_nil] at hv
          have hlab_eq := LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hu_node
          rw [hlab] at hlab_eq
          exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hlab_eq⟩) hv
        · exact (hchild_new w (by simp [hw0]) hw).1
    · -- no_eps_of_prop
      intro hprop v hv heps
      rcases (LabeledOrderedTree.isNode_replaceAt_iff hu_leaf).mp hv with hv0 | ⟨w, rfl, hw⟩
      · have hlab_eq := LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hv0
        exact ih.no_eps_of_prop hprop v hv0
          ((LabeledOrderedTree.isEpsNode_iff _ _).mpr
            (by rw [← hlab_eq]; exact (LabeledOrderedTree.isEpsNode_iff _ _).mp heps))
      · by_cases hw0 : w = []
        · subst hw0
          simp only [List.append_nil] at heps
          rw [LabeledOrderedTree.isEpsNode_iff,
            LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hu_node, hlab] at heps
          cases heps
        · have hrne : r.rhs ≠ [] :=
            GeneralRule.isPropagating_iff.mp ((GeneralGrammar.isPropagating_iff.mp hprop) r hr)
          have hcl := (hchild_new w (by simp [hw0]) hw).2
          rw [LabeledOrderedTree.isEpsNode_iff, hcl] at heps
          rcases (ruleTree_isNode_iff A r.rhs w).mp hw with rfl | ⟨hr0, _⟩ | ⟨_, k, hk, rfl⟩
          · exact hw0 rfl
          · exact hrne hr0
          · cases hre : r.rhs with
            | nil => exact hrne hre
            | cons s rs =>
              rw [hre] at hk
              simp only [sub, hre, ruleTree_labelAt_child_cons A s rs k hk] at heps
              cases heps
    · -- node_rule
      intro v B hv hnl hlabB
      rcases (LabeledOrderedTree.isNode_replaceAt_iff hu_leaf).mp hv with hv0 | ⟨w, rfl, hw⟩
      · by_cases heq : v = u
        · subst heq
          rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hu_node, hlab] at hlabB
          have hAB : A = B := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj hlabB))
          subst hAB
          exact hu_rule
        · have hnl0 : ¬ d.tree.IsLeaf v := fun hl0 =>
            hnl ((isLeaf_replaceAt_iff hu_leaf).mpr (Or.inl ⟨hl0, heq⟩))
          rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hv0] at hlabB
          have hnr := nodeRuleAt_preserved_by_leaf_replace hu_leaf hlab_u hv0 hnl0
            (extra := []) (by intro _ hp; cases hp) (ih.node_rule v B hv0 hnl0 hlabB)
          simpa using hnr
      · by_cases hw0 : w = []
        · subst hw0
          simp only [List.append_nil] at hlabB ⊢
          rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hu_node, hlab] at hlabB
          have hAB : A = B := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj hlabB))
          subst hAB
          exact hu_rule
        · exact (hnl (hchild_new w (by simp [hw0]) hw).1).elim
    · -- ctx_props
      intro p hp
      rcases ih.ctx_props p hp with
        ⟨hn1, hnl1, hn2, hnl2, hnp1, hnp2, hlt, A', B', C', D', hA', hB', hd1, hC', hd2, hD', hr'⟩
      have hne1 : p.1 ≠ u := fun h => hnl1 (h ▸ hu_leaf)
      have hne2 : p.2 ≠ u := fun h => hnl2 (h ▸ hu_leaf)
      have hch1 : d.tree.IsNode (p.1 ++ [0]) :=
        LabeledOrderedTree.isNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨C', hC'⟩)
      have hch2 : d.tree.IsNode (p.2 ++ [0]) :=
        LabeledOrderedTree.isNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨D', hD'⟩)
      refine ⟨LabeledOrderedTree.isNode_replaceAt_of_isNode hu_leaf hn1,
        fun hl1 => by
          rcases (isLeaf_replaceAt_iff hu_leaf).mp hl1 with ⟨hl0, _⟩ | ⟨w, hw, _⟩
          · exact hnl1 hl0
          · exact hnl1 (by
              have : u = p.1 := by
                cases w with
                | nil => simpa using hw.symm
                | cons k ws =>
                  exfalso
                  exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn1 (Ne.symm hne1)
                    ⟨k :: ws, hw.symm⟩
              exact this ▸ hu_leaf),
        LabeledOrderedTree.isNode_replaceAt_of_isNode hu_leaf hn2,
        fun hl2 => by
          rcases (isLeaf_replaceAt_iff hu_leaf).mp hl2 with ⟨hl0, _⟩ | ⟨w, hw, _⟩
          · exact hnl2 hl0
          · exact hnl2 (by
              have : u = p.2 := by
                cases w with
                | nil => simpa using hw.symm
                | cons k ws =>
                  exfalso
                  exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn2 (Ne.symm hne2)
                    ⟨k :: ws, hw.symm⟩
              exact this ▸ hu_leaf),
        hnp1, hnp2, hlt, A', B', C', D',
        by rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hn1, hA'],
        by rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hn2, hB'],
        by rw [outDegree_replaceAt_of_ne hu_leaf hn1 hne1, hd1],
        by rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hch1, hC'],
        by rw [outDegree_replaceAt_of_ne hu_leaf hn2 hne2, hd2],
        by rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hch2, hD'],
        hr'⟩
    · -- ctx_term_barrier
      intro p hp q z hpar hq_anc hterm
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar with ⟨hz, k, rfl⟩
      rcases ih.ctx_props p hp with ⟨hn1, _, hn2, _, _⟩
      have hz0 : d.tree.IsNode (q ++ [k]) := by
        rcases (LabeledOrderedTree.isNode_replaceAt_iff hu_leaf).mp hz with hz0 | ⟨w, hw, _⟩
        · exact hz0
        · cases w with
          | nil => simp only [List.append_nil] at hw; exact hw ▸ hu_node
          | cons j js =>
            exfalso
            have hlen : u.length ≤ q.length := by
              have := congrArg List.length hw; simp at this; omega
            have hqu : u <+: q := by
              have hpre : u <+: q ++ [k] := ⟨j :: js, hw.symm⟩
              rcases hpre with ⟨t, ht⟩
              have htake := congrArg (List.take u.length) ht
              rw [List.take_left, List.take_append_of_le_length hlen] at htake
              exact ⟨q.drop u.length, by
                rw [htake, List.length_take_of_le hlen, List.take_append_drop]⟩
            rcases hq_anc with ⟨hpre, hne⟩ | ⟨hpre, hne⟩
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn1
                (fun h => by
                  rcases hpre with ⟨t', ht'⟩
                  have hle : u.length ≤ q.length := hqu.length_le
                  have hlt' : t' = [] := List.eq_nil_of_length_eq_zero (by
                    have := congrArg List.length ht'; rw [← h] at this; simp at this; omega)
                  rw [hlt', List.append_nil] at ht'; exact hne ht') (hqu.trans hpre)
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn2
                (fun h => by
                  rcases hpre with ⟨t', ht'⟩
                  have hle : u.length ≤ q.length := hqu.length_le
                  have hlt' : t' = [] := List.eq_nil_of_length_eq_zero (by
                    have := congrArg List.length ht'; rw [← h] at this; simp at this; omega)
                  rw [hlt', List.append_nil] at ht'; exact hne ht') (hqu.trans hpre)
      have hterm0 : ∃ a : T, d.tree.labelAt (q ++ [k]) = some (some (.terminal a)) := by
        rcases hterm with ⟨a, ha⟩
        rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hz0] at ha
        exact ⟨a, ha⟩
      exact ih.ctx_term_barrier p hp q (q ++ [k])
        ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hz0, k, rfl⟩) hq_anc hterm0
    · -- ctx_prop_barrier
      intro hprop p hp q z hpar hq_anc hnp1 hnp2
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar with ⟨hz, k, rfl⟩
      rcases ih.ctx_props p hp with ⟨hn1, _, hn2, _, _⟩
      have hz0 : d.tree.IsNode (q ++ [k]) := by
        rcases (LabeledOrderedTree.isNode_replaceAt_iff hu_leaf).mp hz with hz0 | ⟨w, hw, _⟩
        · exact hz0
        · cases w with
          | nil => simp only [List.append_nil] at hw; exact hw ▸ hu_node
          | cons j js =>
            exfalso
            have hlen : u.length ≤ q.length := by
              have := congrArg List.length hw; simp at this; omega
            have hqu : u <+: q := by
              have hpre : u <+: q ++ [k] := ⟨j :: js, hw.symm⟩
              rcases hpre with ⟨t, ht⟩
              have htake := congrArg (List.take u.length) ht
              rw [List.take_left, List.take_append_of_le_length hlen] at htake
              exact ⟨q.drop u.length, by
                rw [htake, List.length_take_of_le hlen, List.take_append_drop]⟩
            rcases hq_anc with ⟨hpre, hne⟩ | ⟨hpre, hne⟩
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn1
                (fun h => by
                  rcases hpre with ⟨t', ht'⟩
                  have hle : u.length ≤ q.length := hqu.length_le
                  have hlt' : t' = [] := List.eq_nil_of_length_eq_zero (by
                    have := congrArg List.length ht'; rw [← h] at this; simp at this; omega)
                  rw [hlt', List.append_nil] at ht'; exact hne ht') (hqu.trans hpre)
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn2
                (fun h => by
                  rcases hpre with ⟨t', ht'⟩
                  have hle : u.length ≤ q.length := hqu.length_le
                  have hlt' : t' = [] := List.eq_nil_of_length_eq_zero (by
                    have := congrArg List.length ht'; rw [← h] at this; simp at this; omega)
                  rw [hlt', List.append_nil] at ht'; exact hne ht') (hqu.trans hpre)
      exact ih.ctx_prop_barrier hprop p hp q (q ++ [k])
        ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hz0, k, rfl⟩) hq_anc hnp1 hnp2
  | @csStep d _ r hr A B C D hl hrhs i hi hlabA hlabB ih =>
    have hi0 : i < d.tree.nonEpsLeaves.length := Nat.lt_of_succ_lt hi
    set u := d.tree.nonEpsLeaves[i]
    set v := d.tree.nonEpsLeaves[i + 1]
    set subA := ruleTree (T := T) A [.nonterminal C]
    set subB := ruleTree (T := T) B [.nonterminal D]
    set t₁ := d.tree.replaceAt u subA
    set t₂ := t₁.replaceAt v subB
    have hu_leaf : d.tree.IsLeaf u :=
      ((LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree u).mp (List.getElem_mem hi0)).1
    have hv_leaf : d.tree.IsLeaf v :=
      ((LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree v).mp (List.getElem_mem hi)).1
    have hu_node : d.tree.IsNode u := LabeledOrderedTree.isNode_of_isLeaf hu_leaf
    have hv_node : d.tree.IsNode v := LabeledOrderedTree.isNode_of_isLeaf hv_leaf
    have huv_lt : addrLt u v := by
      have hpw := d.tree.nonEpsLeaves_pairwise_addrLt
      rw [List.pairwise_iff_getElem] at hpw
      exact hpw i (i + 1) hi0 hi (Nat.lt_succ_self i)
    have huv_ne : u ≠ v := fun h => addrLt_irrefl u (h ▸ huv_lt)
    have hnp_uv : ¬ u <+: v := LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hv_node huv_ne
    have hnp_vu : ¬ v <+: u :=
      LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf hu_node (Ne.symm huv_ne)
    have hlab_u : d.tree.labelAt u = some subA.label := by rw [hlabA, ruleTree_label]
    have hv_leaf1 : t₁.IsLeaf v :=
      (isLeaf_replaceAt_iff hu_leaf).mpr (Or.inl ⟨hv_leaf, Ne.symm huv_ne⟩)
    have hv_node1 : t₁.IsNode v := LabeledOrderedTree.isNode_of_isLeaf hv_leaf1
    have hlab_v1 : t₁.labelAt v = some subB.label := by
      rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hv_node, hlabB, ruleTree_label]
    have hpres_node : ∀ x, d.tree.IsNode x → t₂.IsNode x := fun x hx =>
      LabeledOrderedTree.isNode_replaceAt_of_isNode hv_leaf1
        (LabeledOrderedTree.isNode_replaceAt_of_isNode hu_leaf hx)
    have hpres_lab : ∀ x, d.tree.IsNode x → t₂.labelAt x = d.tree.labelAt x := fun x hx => by
      rw [LabeledOrderedTree.labelAt_replaceAt_leaf hv_leaf1 hlab_v1
            (LabeledOrderedTree.isNode_replaceAt_of_isNode hu_leaf hx),
          LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u hx]
    have hnode_t2_iff : ∀ x, t₂.IsNode x ↔
        d.tree.IsNode x ∨ x = u ++ [0] ∨ x = v ++ [0] := by
      intro x
      rw [LabeledOrderedTree.isNode_replaceAt_iff hv_leaf1,
        LabeledOrderedTree.isNode_replaceAt_iff hu_leaf]
      constructor
      · rintro ((hx | ⟨w, rfl, hw⟩) | ⟨w, rfl, hw⟩)
        · exact Or.inl hx
        · rcases (ruleTree_isNode_iff A [.nonterminal C] w).mp hw with
            rfl | ⟨h, _⟩ | ⟨_, k, hk, rfl⟩
          · exact Or.inl (by simpa using hu_node)
          · simp at h
          · simp only [List.length_singleton] at hk
            have hk0 : k = 0 := by omega
            subst hk0; exact Or.inr (Or.inl rfl)
        · rcases (ruleTree_isNode_iff B [.nonterminal D] w).mp hw with
            rfl | ⟨h, _⟩ | ⟨_, k, hk, rfl⟩
          · exact Or.inl (by simpa using hv_node)
          · simp at h
          · simp only [List.length_singleton] at hk
            have hk0 : k = 0 := by omega
            subst hk0; exact Or.inr (Or.inr rfl)
      · rintro (hx | rfl | rfl)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr ⟨[0], rfl, (ruleTree_isNode_iff A [.nonterminal C] [0]).mpr
            (Or.inr (Or.inr ⟨by simp, 0, by simp, rfl⟩))⟩)
        · exact Or.inr ⟨[0], rfl, (ruleTree_isNode_iff B [.nonterminal D] [0]).mpr
            (Or.inr (Or.inr ⟨by simp, 0, by simp, rfl⟩))⟩
    have hleaf_t2_iff : ∀ x, t₂.IsLeaf x ↔
        (d.tree.IsLeaf x ∧ x ≠ u ∧ x ≠ v) ∨ x = u ++ [0] ∨ x = v ++ [0] := by
      intro x
      rw [isLeaf_replaceAt_iff hv_leaf1, isLeaf_replaceAt_iff hu_leaf]
      constructor
      · rintro (⟨⟨hl, hnu⟩ | ⟨w, rfl, hw⟩, hnv⟩ | ⟨w, rfl, hw⟩)
        · exact Or.inl ⟨hl, hnu, hnv⟩
        · rcases (ruleTree_isNode_iff A [.nonterminal C] w).mp
            (LabeledOrderedTree.isNode_of_isLeaf hw) with
            rfl | ⟨h, _⟩ | ⟨_, k, hk, rfl⟩
          · exact (ruleTree_not_isLeaf A [.nonterminal C] hw).elim
          · simp at h
          · simp only [List.length_singleton] at hk
            have hk0 : k = 0 := by omega
            subst hk0; exact Or.inr (Or.inl rfl)
        · rcases (ruleTree_isNode_iff B [.nonterminal D] w).mp
            (LabeledOrderedTree.isNode_of_isLeaf hw) with
            rfl | ⟨h, _⟩ | ⟨_, k, hk, rfl⟩
          · exact (ruleTree_not_isLeaf B [.nonterminal D] hw).elim
          · simp at h
          · simp only [List.length_singleton] at hk
            have hk0 : k = 0 := by omega
            subst hk0; exact Or.inr (Or.inr rfl)
      · rintro (⟨hl, hnu, hnv⟩ | rfl | rfl)
        · exact Or.inl ⟨Or.inl ⟨hl, hnu⟩, hnv⟩
        · refine Or.inl ⟨Or.inr ⟨[0], rfl, ruleTree_child_isLeaf A [.nonterminal C] 0
            ((ruleTree_isNode_iff A [.nonterminal C] [0]).mpr
              (Or.inr (Or.inr ⟨by simp, 0, by simp, rfl⟩)))⟩, ?_⟩
          intro heq; exact hnp_uv ⟨[0], heq⟩
        · exact Or.inr ⟨[0], rfl, ruleTree_child_isLeaf B [.nonterminal D] 0
            ((ruleTree_isNode_iff B [.nonterminal D] [0]).mpr
              (Or.inr (Or.inr ⟨by simp, 0, by simp, rfl⟩)))⟩
    have hlab_u0 : t₂.labelAt (u ++ [0]) = some (some (.nonterminal C)) := by
      have h1 : t₁.labelAt (u ++ [0]) = some (some (.nonterminal C)) := by
        rw [LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_append,
          LabeledOrderedTree.subtreeAt_replaceAt_self d.tree u subA hu_node, Option.bind_some,
          ← LabeledOrderedTree.labelAt_iff]
        exact ruleTree_labelAt_child_cons A (.nonterminal C) [] 0 (by simp)
      have hn1 : t₁.IsNode (u ++ [0]) :=
        LabeledOrderedTree.isNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨C, h1⟩)
      rw [LabeledOrderedTree.labelAt_replaceAt_leaf hv_leaf1 hlab_v1 hn1, h1]
    have hlab_v0 : t₂.labelAt (v ++ [0]) = some (some (.nonterminal D)) := by
      rw [LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_append,
        LabeledOrderedTree.subtreeAt_replaceAt_self t₁ v subB hv_node1, Option.bind_some,
        ← LabeledOrderedTree.labelAt_iff]
      exact ruleTree_labelAt_child_cons B (.nonterminal D) [] 0 (by simp)
    have hdeg_u : t₂.outDegree u = 1 := by
      rw [outDegree_replaceAt_of_ne hv_leaf1
        (LabeledOrderedTree.isNode_replaceAt_of_isNode hu_leaf hu_node) huv_ne,
        LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff]
      dsimp only [t₁]
      rw [LabeledOrderedTree.subtreeAt_replaceAt_self d.tree u subA hu_node]
      simp [subA, ruleTree_cons, LabeledOrderedTree.children_node]
    have hdeg_v : t₂.outDegree v = 1 := by
      rw [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff]
      dsimp only [t₂]
      rw [LabeledOrderedTree.subtreeAt_replaceAt_self t₁ v subB hv_node1]
      simp [subB, ruleTree_cons, LabeledOrderedTree.children_node]
    have huv_not_in_old : ∀ p ∈ d.ctxPairs, p.1 ≠ u ∧ p.2 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ v := by
      intro p hp
      rcases ih.ctx_props p hp with ⟨_, hnl1, _, hnl2, _⟩
      exact ⟨fun h => hnl1 (h ▸ hu_leaf), fun h => hnl2 (h ▸ hu_leaf),
        fun h => hnl1 (h ▸ hv_leaf), fun h => hnl2 (h ▸ hv_leaf)⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- internal_nonterm
      intro x hx hnl
      rcases (hnode_t2_iff x).mp hx with hx0 | rfl | rfl
      · by_cases hxu : x = u
        · subst hxu
          exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr
            ⟨A, by rw [hpres_lab u hu_node, hlabA]⟩
        · by_cases hxv : x = v
          · subst hxv
            exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr
              ⟨B, by rw [hpres_lab v hv_node, hlabB]⟩
          · have hnl0 : ¬ d.tree.IsLeaf x := fun hl0 =>
              hnl ((hleaf_t2_iff x).mpr (Or.inl ⟨hl0, hxu, hxv⟩))
            rcases (LabeledOrderedTree.isNonterminalNode_iff _ _).mp
              (ih.internal_nonterm x hx0 hnl0) with ⟨E, hE⟩
            exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr
              ⟨E, by rw [hpres_lab x hx0, hE]⟩
      · exact (hnl ((hleaf_t2_iff _).mpr (Or.inr (Or.inl rfl)))).elim
      · exact (hnl ((hleaf_t2_iff _).mpr (Or.inr (Or.inr rfl)))).elim
    · -- term_isLeaf
      intro x hx
      have hxn := LabeledOrderedTree.isNode_of_isTerminalNode hx
      rcases (hnode_t2_iff x).mp hxn with hx0 | rfl | rfl
      · have hlab_eq := hpres_lab x hx0
        have hxt0 : d.tree.IsTerminalNode x := by
          rcases (LabeledOrderedTree.isTerminalNode_iff _ _).mp hx with ⟨a, ha⟩ | he
          · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨a, hlab_eq ▸ ha⟩)
          · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inr (hlab_eq ▸ he))
        have hxl0 := ih.term_isLeaf x hxt0
        have hxu : x ≠ u := fun h =>
          LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hlabA⟩) (h ▸ hxt0)
        have hxv : x ≠ v := fun h =>
          LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B, hlabB⟩) (h ▸ hxt0)
        exact (hleaf_t2_iff x).mpr (Or.inl ⟨hxl0, hxu, hxv⟩)
      · exact (LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨C, hlab_u0⟩) hx).elim
      · exact (LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨D, hlab_v0⟩) hx).elim
    · -- no_eps_of_prop
      intro hprop x hx heps
      rcases (hnode_t2_iff x).mp hx with hx0 | rfl | rfl
      · exact ih.no_eps_of_prop hprop x hx0
          ((LabeledOrderedTree.isEpsNode_iff _ _).mpr
            (by rw [← hpres_lab x hx0]; exact (LabeledOrderedTree.isEpsNode_iff _ _).mp heps))
      · rw [LabeledOrderedTree.isEpsNode_iff, hlab_u0] at heps; cases heps
      · rw [LabeledOrderedTree.isEpsNode_iff, hlab_v0] at heps; cases heps
    · -- node_rule
      intro x E hx hnl hlabE
      rcases (hnode_t2_iff x).mp hx with hx0 | rfl | rfl
      · by_cases hxu : x = u
        · subst hxu
          exact Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨v, List.mem_append_right _ (by simp)⟩,
            hdeg_u, C, hlab_u0⟩))
        · by_cases hxv : x = v
          · subst hxv
            exact Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨u, List.mem_append_right _ (by simp)⟩,
              hdeg_v, D, hlab_v0⟩))
          · have hnl0 : ¬ d.tree.IsLeaf x := fun hl0 =>
              hnl ((hleaf_t2_iff x).mpr (Or.inl ⟨hl0, hxu, hxv⟩))
            rw [hpres_lab x hx0] at hlabE
            have h1 := nodeRuleAt_preserved_by_leaf_replace hu_leaf hlab_u hx0 hnl0
              (extra := []) (by intro _ hp; cases hp) (ih.node_rule x E hx0 hnl0 hlabE)
            simp only [List.append_nil] at h1
            have hx1 : t₁.IsNode x := LabeledOrderedTree.isNode_replaceAt_of_isNode hu_leaf hx0
            have hnl1 : ¬ t₁.IsLeaf x := by
              intro hl1
              rcases (isLeaf_replaceAt_iff hu_leaf).mp hl1 with ⟨hl0, _⟩ | ⟨w, hw, _⟩
              · exact hnl0 hl0
              · cases w with
                | nil => exact hxu (by simpa using hw)
                | cons k ws =>
                  exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hx0
                    (Ne.symm hxu) ⟨k :: ws, hw.symm⟩
            exact nodeRuleAt_preserved_by_leaf_replace (d := ⟨t₁, d.ctxPairs⟩)
              hv_leaf1 hlab_v1 hx1 hnl1 (extra := [(u, v)])
              (by
                intro p hp
                simp only [List.mem_singleton] at hp
                subst hp
                exact ⟨Ne.symm hxu, Ne.symm hxv⟩)
              h1
      · exact (hnl ((hleaf_t2_iff _).mpr (Or.inr (Or.inl rfl)))).elim
      · exact (hnl ((hleaf_t2_iff _).mpr (Or.inr (Or.inr rfl)))).elim
    · -- ctx_props
      intro p hp
      rcases List.mem_append.mp hp with hp_old | hp_new
      · rcases ih.ctx_props p hp_old with
          ⟨hn1, hnl1, hn2, hnl2, hnp1, hnp2, hlt, A', B', C', D', hA', hB', hd1, hC', hd2, hD', hr'⟩
        rcases huv_not_in_old p hp_old with ⟨h1u, h2u, h1v, h2v⟩
        have hch1 : d.tree.IsNode (p.1 ++ [0]) :=
          LabeledOrderedTree.isNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨C', hC'⟩)
        have hch2 : d.tree.IsNode (p.2 ++ [0]) :=
          LabeledOrderedTree.isNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨D', hD'⟩)
        have hnl_t2 : ∀ y, d.tree.IsNode y → ¬ d.tree.IsLeaf y → y ≠ u → y ≠ v → ¬ t₂.IsLeaf y := by
          intro y hy hnl hnu hnv hly
          rcases (hleaf_t2_iff y).mp hly with ⟨hl0, _⟩ | rfl | rfl
          · exact hnl hl0
          · exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hy (Ne.symm hnu) ⟨[0], rfl⟩
          · exact LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf hy (Ne.symm hnv) ⟨[0], rfl⟩
        have hdeg_eq : ∀ y, d.tree.IsNode y → y ≠ u → y ≠ v →
            t₂.outDegree y = d.tree.outDegree y := by
          intro y hy hnu hnv
          rw [outDegree_replaceAt_of_ne hv_leaf1
            (LabeledOrderedTree.isNode_replaceAt_of_isNode hu_leaf hy) hnv,
            outDegree_replaceAt_of_ne hu_leaf hy hnu]
        exact ⟨hpres_node _ hn1, hnl_t2 _ hn1 hnl1 h1u h1v,
          hpres_node _ hn2, hnl_t2 _ hn2 hnl2 h2u h2v,
          hnp1, hnp2, hlt, A', B', C', D',
          by rw [hpres_lab _ hn1, hA'], by rw [hpres_lab _ hn2, hB'],
          by rw [hdeg_eq _ hn1 h1u h1v, hd1], by rw [hpres_lab _ hch1, hC'],
          by rw [hdeg_eq _ hn2 h2u h2v, hd2], by rw [hpres_lab _ hch2, hD'], hr'⟩
      · simp only [List.mem_singleton] at hp_new
        subst hp_new
        refine ⟨hpres_node u hu_node, ?_, hpres_node v hv_node, ?_,
          hnp_uv, hnp_vu, huv_lt, A, B, C, D,
          by rw [hpres_lab u hu_node, hlabA], by rw [hpres_lab v hv_node, hlabB],
          hdeg_u, hlab_u0, hdeg_v, hlab_v0, r, hr, hl, hrhs⟩
        · intro hl; rcases (hleaf_t2_iff u).mp hl with ⟨_, hnu, _⟩ | heq | heq
          · exact hnu rfl
          · have := congrArg List.length heq; simp at this
          · exact hnp_vu ⟨[0], heq.symm⟩
        · intro hl; rcases (hleaf_t2_iff v).mp hl with ⟨_, _, hnv⟩ | heq | heq
          · exact hnv rfl
          · exact hnp_uv ⟨[0], heq.symm⟩
          · have := congrArg List.length heq; simp at this
    · -- ctx_nodup
      rw [List.nodup_append]
      refine ⟨ih.ctx_nodup, List.nodup_singleton _, ?_⟩
      intro p hp q hq heq
      simp only [List.mem_singleton] at hq
      subst hq; subst heq
      exact (huv_not_in_old _ hp).1 rfl
    · -- ctx_slots
      intro p₁ hp₁ p₂ hp₂
      rcases List.mem_append.mp hp₁ with h1 | h1 <;> rcases List.mem_append.mp hp₂ with h2 | h2
      · exact ih.ctx_slots p₁ h1 p₂ h2
      · simp only [List.mem_singleton] at h2; subst h2
        rcases huv_not_in_old p₁ h1 with ⟨h1u, h2u, h1v, h2v⟩
        exact ⟨fun h => (h1u h).elim, fun h => (h2v h).elim, h1v⟩
      · simp only [List.mem_singleton] at h1; subst h1
        rcases huv_not_in_old p₂ h2 with ⟨h1u, h2u, h1v, h2v⟩
        exact ⟨fun h => (h1u h.symm).elim, fun h => (h2v h.symm).elim, Ne.symm h2u⟩
      · simp only [List.mem_singleton] at h1 h2; subst h1; subst h2
        exact ⟨fun _ => rfl, fun _ => rfl, huv_ne⟩
    · -- ctx_chrono
      intro idx₁ idx₂ hlt_idx hlen_idx
      simp only [List.length_append, List.length_singleton] at hlen_idx
      have hidx₁ : idx₁ < d.ctxPairs.length := by omega
      rw [List.getElem_append_left hidx₁]
      by_cases hidx₂ : idx₂ < d.ctxPairs.length
      · rw [List.getElem_append_left hidx₂]
        exact ih.ctx_chrono idx₁ idx₂ hlt_idx hidx₂
      · have heq_idx : idx₂ = d.ctxPairs.length := by omega
        subst heq_idx
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        set p := d.ctxPairs[idx₁]
        have hp_mem : p ∈ d.ctxPairs := List.getElem_mem hidx₁
        rcases ih.ctx_props p hp_mem with ⟨hn1, _, hn2, _, _⟩
        rcases huv_not_in_old p hp_mem with ⟨h1u, h2u, h1v, h2v⟩
        exact ⟨LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn1 (Ne.symm h1u),
          LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn2 (Ne.symm h2u),
          LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf hn1 (Ne.symm h1v),
          LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf hn2 (Ne.symm h2v)⟩
    · -- ctx_term_barrier
      intro p hp q z hpar hq_anc hterm
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar with ⟨hz, k, rfl⟩
      have hz0 : d.tree.IsNode (q ++ [k]) := by
        rcases (hnode_t2_iff (q ++ [k])).mp hz with hz0 | heq | heq
        · exact hz0
        · exfalso; rcases hterm with ⟨a, ha⟩; rw [heq, hlab_u0] at ha; cases ha
        · exfalso; rcases hterm with ⟨a, ha⟩; rw [heq, hlab_v0] at ha; cases ha
      rcases List.mem_append.mp hp with hp_old | hp_new
      · have hterm0 : ∃ a : T, d.tree.labelAt (q ++ [k]) = some (some (.terminal a)) := by
          rcases hterm with ⟨a, ha⟩; rw [hpres_lab _ hz0] at ha; exact ⟨a, ha⟩
        exact ih.ctx_term_barrier p hp_old q (q ++ [k])
          ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hz0, k, rfl⟩) hq_anc hterm0
      · simp only [List.mem_singleton] at hp_new; subst hp_new
        rcases hterm with ⟨a, ha⟩
        rw [hpres_lab _ hz0] at ha
        have hzt : d.tree.IsTerminalNode (q ++ [k]) :=
          (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨a, ha⟩)
        have hzl : d.tree.IsLeaf (q ++ [k]) := ih.term_isLeaf _ hzt
        have hne_eps : ¬ d.tree.IsEpsNode (q ++ [k]) := by
          rw [LabeledOrderedTree.isEpsNode_iff, ha]; simp
        have hmem := (LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree _).mpr ⟨hzl, hne_eps⟩
        exact no_nonEpsLeaf_between i hi (q ++ [k]) hmem
    · -- ctx_prop_barrier
      intro hprop p hp q z hpar hq_anc hnp1 hnp2
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar with ⟨hz, k, rfl⟩
      have hz0 : d.tree.IsNode (q ++ [k]) := by
        rcases (hnode_t2_iff (q ++ [k])).mp hz with hz0 | heq | heq
        · exact hz0
        · exfalso
          have hqu : q = u := by
            have := congrArg List.dropLast heq; simpa using this
          subst hqu
          rcases List.mem_append.mp hp with hp_old | hp_new
          · rcases ih.ctx_props p hp_old with ⟨hn1, _, hn2, _, _⟩
            rcases hq_anc with ⟨hpre, hne⟩ | ⟨hpre, hne⟩
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn1 hne hpre
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hn2 hne hpre
          · simp only [List.mem_singleton] at hp_new; subst hp_new
            rcases hq_anc with ⟨_, hne⟩ | ⟨hpre, _⟩
            · exact hne rfl
            · exact hnp_uv hpre
        · exfalso
          have hqv : q = v := by
            have := congrArg List.dropLast heq; simpa using this
          subst hqv
          rcases List.mem_append.mp hp with hp_old | hp_new
          · rcases ih.ctx_props p hp_old with ⟨hn1, _, hn2, _, _⟩
            rcases hq_anc with ⟨hpre, hne⟩ | ⟨hpre, hne⟩
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf hn1 hne hpre
            · exact LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf hn2 hne hpre
          · simp only [List.mem_singleton] at hp_new; subst hp_new
            rcases hq_anc with ⟨hpre, _⟩ | ⟨_, hne⟩
            · exact hnp_vu hpre
            · exact hne rfl
      rcases List.mem_append.mp hp with hp_old | hp_new
      · exact ih.ctx_prop_barrier hprop p hp_old q (q ++ [k])
          ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hz0, k, rfl⟩) hq_anc hnp1 hnp2
      · simp only [List.mem_singleton] at hp_new; subst hp_new
        rintro ⟨hlt1, hlt2⟩
        rcases exists_leaf_below hz0 with ⟨w, hwl⟩
        have hw_mem : (q ++ [k]) ++ w ∈ d.tree.nonEpsLeaves :=
          (LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree _).mpr
            ⟨hwl, ih.no_eps_of_prop hprop _ (LabeledOrderedTree.isNode_of_isLeaf hwl)⟩
        have hnp_uz : ¬ u <+: q ++ [k] :=
          LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf hz0
            (fun heq => addrLt_irrefl _ (heq ▸ hlt1))
        have hnp_vz : ¬ v <+: q ++ [k] :=
          LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf hz0
            (fun heq => addrLt_irrefl _ (heq ▸ hlt2))
        exact no_nonEpsLeaf_between i hi ((q ++ [k]) ++ w) hw_mem
          ⟨addrLt_of_incomparable_extend_right hnp_uz hnp1 hlt1,
            addrLt_of_incomparable_extend_left hnp2 hnp_vz hlt2⟩

end Papers.arxiv_2409_06972
