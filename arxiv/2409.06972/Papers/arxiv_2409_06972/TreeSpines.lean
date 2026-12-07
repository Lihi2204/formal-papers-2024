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

public import Papers.arxiv_2409_06972.TreeProperties

/-!
# Spines, Neighboring Paths, and Propagating Context Locality

This module establishes the spine geometry of linear core derivation trees:

* Basic tree-address and complete-frontier lemmas (`prefix_step_of_strict_prefix`,
  `prefix_of_prefix_append_singleton`, `not_isLeaf_of_isNonterminalNode_of_terminal_frontier`).
* Branching LCA theorem (`addrLcp_ctx_branching`): every context-dependent pair `(u, v)` has
  branching LCA `o = addrLcp u v` with `o ++ [0] <+: u` and `o ++ [1] <+: v`.
* Right and left spines (`OnRightSpine`, `OnLeftSpine`), the prefix-chain lemma showing nonterminal
  nodes on a spine are linearly ordered by `<+:`, and `pathFrom` neighboring-path construction.
* **Propagating Context-Locality Lemma** (`propagating_ctxOnlyOnNeighboring`, L896 of
  `arXiv:2409.06972v1`): in a propagating linear core general grammar, every context-dependent pair
  automatically occurs on a pair of nonterminal neighboring paths.
* Converse spine characterization (`onSpines_of_mem_neighboringPaths`,
  `onSpines_of_ctxOnlyOnNeighboring`).
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

variable {T : Type u} {N : Type v}

/-! ### Auxiliary list and prefix helpers -/

/-- Partition additivity for `List.filter` length. -/
theorem filter_length_eq_add_of_partition {α : Type*} (l : List α)
    (P Q R : α → Bool)
    (hcov : ∀ x ∈ l, P x = true ↔ Q x = true ∨ R x = true)
    (hdisj : ∀ x ∈ l, ¬ (Q x = true ∧ R x = true)) :
    (l.filter P).length = (l.filter Q).length + (l.filter R).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun x hx => hcov x (List.mem_cons_of_mem a hx))
      (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    have ha := hcov a List.mem_cons_self
    have hd := hdisj a List.mem_cons_self
    cases hP : P a <;> cases hQ : Q a <;> cases hR : R a <;>
      simp [hP, hQ, hR] at ha hd ⊢ <;> omega

/-- Monotonicity of `List.filter` length under predicate implication. -/
theorem filter_length_le_of_imp {α : Type*} (l : List α) (P Q : α → Bool)
    (himp : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun x hx => himp x (List.mem_cons_of_mem a hx))
    have ha := himp a List.mem_cons_self
    cases hP : P a <;> cases hQ : Q a <;> simp [hP, hQ] at ha ⊢ <;> omega

/-- Congruence of `List.filter` for predicates agreeing on all elements of `l`. -/
theorem filter_eq_filter_of_iff {α : Type*} (l : List α) (P Q : α → Bool)
    (hiff : ∀ x ∈ l, P x = true ↔ Q x = true) :
    l.filter P = l.filter Q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ih' := ih (fun x hx => hiff x (List.mem_cons_of_mem a hx))
    have ha := hiff a List.mem_cons_self
    cases hP : P a <;> cases hQ : Q a <;> simp [hP, hQ, ih'] at ha ⊢

/-- If `a ∈ l` (with `l.Nodup`) satisfies `P`, fails `Q`, agrees with `Q` on all other elements,
and appears no later than any other element satisfying `P`, then `l.filter P = a :: l.filter Q`. -/
theorem filter_eq_cons_of_earliest {α : Type*} (l : List α) (a : α)
    (P Q : α → Bool) (hnodup : l.Nodup) (ha_mem : a ∈ l) (hPa : P a = true)
    (hQa : Q a = false)
    (hrest : ∀ x ∈ l, x ≠ a → (P x = true ↔ Q x = true))
    (hearly : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      l[i] = a → P l[j] = true → i ≤ j) :
    l.filter P = a :: l.filter Q := by
  induction l with
  | nil => cases ha_mem
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hx_not, hxs_nodup⟩
    rcases List.mem_cons.mp ha_mem with rfl | ha_xs
    · simp only [List.filter_cons, hPa, hQa, ↓reduceIte, Bool.false_eq_true]
      congr 1
      apply filter_eq_filter_of_iff
      intro y hy
      exact hrest y (List.mem_cons_of_mem a hy) (fun h => hx_not (h ▸ hy))
    · have hxa : x ≠ a := fun h => hx_not (h ▸ ha_xs)
      have hPx : P x = false := by
        cases hPx' : P x with
        | false => rfl
        | true =>
          exfalso
          rcases List.mem_iff_getElem.mp ha_xs with ⟨k, hk, hka⟩
          have hle := hearly (k + 1) 0 (Nat.succ_lt_succ hk) (Nat.zero_lt_succ _)
            (by simpa using hka) (by simpa using hPx')
          omega
      have hQx : Q x = false := by
        cases hQx' : Q x with
        | false => rfl
        | true =>
          have := (hrest x List.mem_cons_self hxa).mpr hQx'
          rw [hPx] at this; cases this
      simp only [List.filter_cons, hPx, hQx, Bool.false_eq_true, ↓reduceIte]
      exact ih hxs_nodup ha_xs
        (fun y hy => hrest y (List.mem_cons_of_mem x hy))
        (fun i j hi hj ha_eq hPj => by
          have := hearly (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (by simpa using ha_eq) (by simpa using hPj)
          omega)

/-- If `o <+: v`, `o ≠ v`, `v <+: u`, and `o ++ [c] <+: u`, then `o ++ [c] <+: v`. -/
theorem prefix_step_of_strict_prefix {o v u : TreeAddr} {c : ℕ}
    (hov : o <+: v) (hne : o ≠ v) (hvu : v <+: u) (hoc : o ++ [c] <+: u) :
    o ++ [c] <+: v := by
  rcases hov with ⟨w, rfl⟩
  cases w with
  | nil => exact (hne (by simp)).elim
  | cons k ks =>
    have h0 : o ++ [k] <+: o ++ k :: ks := ⟨ks, by simp⟩
    have h1 : o ++ [k] <+: u := h0.trans hvu
    rcases h1 with ⟨a, ha⟩
    rcases hoc with ⟨b, hb⟩
    have h2 : o ++ k :: a = o ++ c :: b := by simpa [List.append_assoc] using ha.trans hb.symm
    have hkc : k = c := (List.cons.inj (List.append_cancel_left h2)).1
    subst hkc
    exact ⟨ks, by simp⟩

/-- If `o <+: v ++ [k]` and `o ≠ v ++ [k]`, then `o <+: v`. -/
theorem prefix_of_prefix_append_singleton {o v : TreeAddr} {k : ℕ}
    (h : o <+: v ++ [k]) (hne : o ≠ v ++ [k]) : o <+: v := by
  rcases h with ⟨w, hw⟩
  cases w with
  | nil => exact (hne (by simpa using hw)).elim
  | cons a as =>
    have hlen : o.length ≤ v.length := by
      have := congrArg List.length hw; simp at this; omega
    have htake := congrArg (List.take o.length) hw
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    exact ⟨v.drop o.length, by rw [htake, List.length_take_of_le hlen, List.take_append_drop]⟩

/-! ### Basic tree and complete-frontier helpers -/

/-- If `v ++ [k]` is a node of `t`, then `k < t.outDegree v`. -/
theorem lt_outDegree_of_isNode_child {L : Type u} {t : LabeledOrderedTree L}
    {v : TreeAddr} {k : ℕ} (hk : t.IsNode (v ++ [k])) : k < t.outDegree v := by
  rw [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_append] at hk
  rw [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff]
  cases hs : t.subtreeAt v with
  | none => simp [hs] at hk
  | some s =>
    cases s with
    | node a cs =>
      simp only [hs, Option.bind_some, LabeledOrderedTree.subtreeAt_cons, Option.map_some,
        LabeledOrderedTree.children_node, Option.getD_some] at hk ⊢
      cases hget : cs[k]? with
      | none => simp [hget] at hk
      | some c => exact (List.getElem?_eq_some_iff.mp hget).1

/-- If `k < t.outDegree v`, then `v ++ [k]` is a node of `t`. -/
theorem isNode_child_of_lt_outDegree {L : Type u} {t : LabeledOrderedTree L}
    {v : TreeAddr} {k : ℕ} (hk : k < t.outDegree v) : t.IsNode (v ++ [k]) := by
  rw [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff] at hk
  rw [LabeledOrderedTree.isNode_iff, LabeledOrderedTree.subtreeAt_append]
  cases hs : t.subtreeAt v with
  | none => simp [hs] at hk
  | some s =>
    cases s with
    | node a cs =>
      simp only [hs, Option.map_some, LabeledOrderedTree.children_node, Option.getD_some] at hk
      simp only [Option.bind_some, LabeledOrderedTree.subtreeAt_cons,
        List.getElem?_eq_getElem hk, Option.bind_some, LabeledOrderedTree.subtreeAt_nil,
        Option.isSome_some]

/-- Every prefix of a tree node is a tree node. -/
theorem isNode_of_prefix {L : Type u} {t : LabeledOrderedTree L} {u v : TreeAddr}
    (hpre : u <+: v) (hv : t.IsNode v) : t.IsNode u :=
  LabeledOrderedTree.isNode_of_prefix hpre hv

/-- If `v ++ [k]` is a node of `t`, then `v` is not a leaf. -/
theorem not_isLeaf_of_isNode_child {L : Type u} {t : LabeledOrderedTree L}
    {v : TreeAddr} {k : ℕ} (hk : t.IsNode (v ++ [k])) : ¬ t.IsLeaf v := by
  rw [LabeledOrderedTree.isLeaf_iff]
  have hlt := lt_outDegree_of_isNode_child hk
  omega

/-- If `u` is a proper prefix of a node `v`, then `u` is not a leaf. -/
theorem not_isLeaf_of_strict_prefix {L : Type u} {t : LabeledOrderedTree L}
    {u v : TreeAddr} (hpre : u <+: v) (hne : u ≠ v) (hv : t.IsNode v) : ¬ t.IsLeaf u := by
  rcases hpre with ⟨w, rfl⟩
  cases w with
  | nil => exact (hne (by simp)).elim
  | cons k ks =>
    exact not_isLeaf_of_isNode_child (k := k) (isNode_of_prefix ⟨ks, by simp⟩ hv)

/-- In a complete derivation tree whose frontier is a terminal word `w.map .terminal`, every
nonterminal node is internal (not a leaf). -/
theorem not_isLeaf_of_isNonterminalNode_of_terminal_frontier
    {t : LabeledOrderedTree (Option (Symbol T N))} {w : List T}
    (hfront : t.frontier = w.map Symbol.terminal) {v : TreeAddr}
    (hnt : t.IsNonterminalNode v) : ¬ t.IsLeaf v := by
  intro hl
  rcases (LabeledOrderedTree.isNonterminalNode_iff t v).mp hnt with ⟨A, hA⟩
  have hne_eps : ¬ t.IsEpsNode v := by
    rw [LabeledOrderedTree.isEpsNode_iff, hA]; simp
  have hmem : v ∈ t.nonEpsLeaves :=
    (LabeledOrderedTree.mem_nonEpsLeaves_iff t v).mpr ⟨hl, hne_eps⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
  have hlab := LabeledOrderedTree.labelAt_nonEpsLeaves_getElem t i hi
  rw [hA] at hlab
  have hsym : t.frontier[i]'(by
      rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi) =
      .nonterminal A := (Option.some.inj (Option.some.inj hlab)).symm
  have hget : t.frontier[i]? = some (.nonterminal A) := by
    rw [List.getElem?_eq_getElem
      (by rw [LabeledOrderedTree.frontier_length_eq_nonEpsLeaves_length]; exact hi), hsym]
  rw [hfront, List.getElem?_map] at hget
  cases hwi : w[i]? with
  | none => simp [hwi] at hget
  | some a => simp [hwi] at hget

/-! ### Branching LCA of every context-dependent pair -/

/-- For every context-dependent pair `p = (p.1, p.2) ∈ d.ctxPairs` in a linear core derivation
tree, `o = addrLcp p.1 p.2` is a branching nonterminal node with `o ++ [0] <+: p.1` and
`o ++ [1] <+: p.2`. -/
theorem addrLcp_ctx_branching {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {p : TreeAddr × TreeAddr} (hp : p ∈ d.ctxPairs) :
    d.tree.IsBranchingNonterminal (addrLcp p.1 p.2) ∧
      addrLcp p.1 p.2 ++ [0] <+: p.1 ∧ addrLcp p.1 p.2 ++ [1] <+: p.2 := by
  rcases inv.ctx_props p hp with
    ⟨hn1, _, hn2, _, hnp1, hnp2, hlt, A₁, B₁, _, _, hA₁, hB₁, _⟩
  rcases addrLcp_split_of_addrLt hnp1 hnp2 hlt with ⟨i, j, u', v', hij, hp1, hp2⟩
  set o := addrLcp p.1 p.2
  have hi_pre : o ++ [i] <+: p.1 := ⟨u', by simpa [List.append_assoc] using hp1.symm⟩
  have hj_pre : o ++ [j] <+: p.2 := ⟨v', by simpa [List.append_assoc] using hp2.symm⟩
  have hi_node : d.tree.IsNode (o ++ [i]) := isNode_of_prefix hi_pre hn1
  have hj_node : d.tree.IsNode (o ++ [j]) := isNode_of_prefix hj_pre hn2
  have ho_node : d.tree.IsNode o := isNode_of_prefix ⟨[i], rfl⟩ hi_node
  have ho_nl : ¬ d.tree.IsLeaf o := not_isLeaf_of_isNode_child hi_node
  have hi_lt : i < d.tree.outDegree o := lt_outDegree_of_isNode_child hi_node
  have hj_lt : j < d.tree.outDegree o := lt_outDegree_of_isNode_child hj_node
  have hi_nt : d.tree.IsNonterminalNode (o ++ [i]) := by
    cases u' with
    | nil =>
      rw [← hp1]; exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A₁, hA₁⟩
    | cons k ks =>
      exact inv.internal_nonterm (o ++ [i]) hi_node
        (not_isLeaf_of_isNode_child (k := k) (isNode_of_prefix ⟨ks, by
          simpa [List.append_assoc] using hp1.symm⟩ hn1))
  have hj_nt : d.tree.IsNonterminalNode (o ++ [j]) := by
    cases v' with
    | nil =>
      rw [← hp2]; exact (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B₁, hB₁⟩
    | cons k ks =>
      exact inv.internal_nonterm (o ++ [j]) hj_node
        (not_isLeaf_of_isNode_child (k := k) (isNode_of_prefix ⟨ks, by
          simpa [List.append_assoc] using hp2.symm⟩ hn2))
  rcases (LabeledOrderedTree.isNonterminalNode_iff _ _).mp
    (inv.internal_nonterm o ho_node ho_nl) with ⟨Ao, hAo⟩
  rcases (nodeRuleAt_iff G d o Ao).mp (inv.node_rule o Ao ho_node ho_nl hAo) with
    ⟨_, B, C, hdeg, h0, h1, _⟩ | ⟨_, x, y, E, hdeg, hx, _, hy, _⟩ |
    ⟨_, x, hnil, hcons, _⟩ | ⟨_, hdeg, _⟩
  · have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    refine ⟨(LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
      ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Ao, hAo⟩, hdeg,
        (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B, h0⟩,
        (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨C, h1⟩⟩, hi_pre, hj_pre⟩
  · exfalso
    have not_term_i := LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hi_nt
    have not_term_j := LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hj_nt
    have hi_eq : i = x.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact not_term_i ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨x[i], hx i h⟩))
      · have hky : i - (x.length + 1) < y.length := by omega
        have heq : x.length + 1 + (i - (x.length + 1)) = i := by omega
        exact not_term_i ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨y[i - (x.length + 1)], heq ▸ hy (i - (x.length + 1)) hky⟩))
    have hj_eq : j = x.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact not_term_j ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨x[j], hx j h⟩))
      · have hky : j - (x.length + 1) < y.length := by omega
        have heq : x.length + 1 + (j - (x.length + 1)) = j := by omega
        exact not_term_j ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨y[j - (x.length + 1)], heq ▸ hy (j - (x.length + 1)) hky⟩))
    omega
  · exfalso
    by_cases hx0 : x = []
    · rcases hnil hx0 with ⟨hdeg, _⟩; omega
    · rcases hcons hx0 with ⟨hdeg, hlab⟩
      exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hi_nt
        ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨x[i]'(by omega), hlab i (by omega)⟩))
  · exfalso; omega

/-! ### Right and left spines and neighboring paths -/

/-- `OnRightSpine t u v` holds when `v` lies in the subtree at `u` and every right sibling of
every node strictly below `u` along the path from `u` down to `v` is a terminal node. -/
def OnRightSpine (t : LabeledOrderedTree (Option (Symbol T N))) (u v : TreeAddr) : Prop :=
  t.IsNode v ∧ u <+: v ∧
    ∀ p k, p ++ [k] <+: v → u <+: p → ∀ j, k < j →
      t.IsNode (p ++ [j]) → t.IsTerminalNode (p ++ [j])

/-- `OnLeftSpine t u v` holds when `v` lies in the subtree at `u` and every left sibling of
every node strictly below `u` along the path from `u` down to `v` is a terminal node. -/
def OnLeftSpine (t : LabeledOrderedTree (Option (Symbol T N))) (u v : TreeAddr) : Prop :=
  t.IsNode v ∧ u <+: v ∧
    ∀ p k, p ++ [k] <+: v → u <+: p → ∀ j, j < k →
      t.IsNode (p ++ [j]) → t.IsTerminalNode (p ++ [j])

/-- Unfolding characterization of `OnRightSpine`. -/
theorem onRightSpine_iff (t : LabeledOrderedTree (Option (Symbol T N))) (u v : TreeAddr) :
    OnRightSpine t u v ↔
      t.IsNode v ∧ u <+: v ∧
        ∀ p k, p ++ [k] <+: v → u <+: p → ∀ j, k < j →
          t.IsNode (p ++ [j]) → t.IsTerminalNode (p ++ [j]) := Iff.rfl

/-- Unfolding characterization of `OnLeftSpine`. -/
theorem onLeftSpine_iff (t : LabeledOrderedTree (Option (Symbol T N))) (u v : TreeAddr) :
    OnLeftSpine t u v ↔
      t.IsNode v ∧ u <+: v ∧
        ∀ p k, p ++ [k] <+: v → u <+: p → ∀ j, j < k →
          t.IsNode (p ++ [j]) → t.IsTerminalNode (p ++ [j]) := Iff.rfl

/-- Nonterminal nodes on a right spine from `u` are linearly ordered by `<+:`. -/
theorem prefix_or_prefix_of_onRightSpine {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {u x y : TreeAddr}
    (hx : OnRightSpine d.tree u x) (hy : OnRightSpine d.tree u y)
    (hx_nt : d.tree.IsNonterminalNode x) (hy_nt : d.tree.IsNonterminalNode y) :
    x <+: y ∨ y <+: x := by
  by_contra h
  push Not at h
  rcases h with ⟨hxy, hyx⟩
  rcases addrLcp_split_of_incomparable hxy hyx with ⟨i, j, x', y', hij, hx_eq, hy_eq⟩
  set m := addrLcp x y
  have hum : u <+: m := (prefix_addrLcp_iff u x y).mpr ⟨hx.2.1, hy.2.1⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hm_i : m ++ [i] <+: x := ⟨x', by simpa [List.append_assoc] using hx_eq.symm⟩
    have hm_j : m ++ [j] <+: y := ⟨y', by simpa [List.append_assoc] using hy_eq.symm⟩
    have hterm : d.tree.IsTerminalNode (m ++ [j]) :=
      hx.2.2 m i hm_i hum j hlt (isNode_of_prefix hm_j hy.1)
    have hleaf := inv.term_isLeaf (m ++ [j]) hterm
    have heq : m ++ [j] = y := by
      by_contra hne
      exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hy.1 hne hm_j
    exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hy_nt (heq ▸ hterm)
  · have hm_j : m ++ [j] <+: y := ⟨y', by simpa [List.append_assoc] using hy_eq.symm⟩
    have hm_i : m ++ [i] <+: x := ⟨x', by simpa [List.append_assoc] using hx_eq.symm⟩
    have hterm : d.tree.IsTerminalNode (m ++ [i]) :=
      hy.2.2 m j hm_j hum i hgt (isNode_of_prefix hm_i hx.1)
    have hleaf := inv.term_isLeaf (m ++ [i]) hterm
    have heq : m ++ [i] = x := by
      by_contra hne
      exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hx.1 hne hm_i
    exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hx_nt (heq ▸ hterm)

/-- Nonterminal nodes on a left spine from `u` are linearly ordered by `<+:`. -/
theorem prefix_or_prefix_of_onLeftSpine {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {u x y : TreeAddr}
    (hx : OnLeftSpine d.tree u x) (hy : OnLeftSpine d.tree u y)
    (hx_nt : d.tree.IsNonterminalNode x) (hy_nt : d.tree.IsNonterminalNode y) :
    x <+: y ∨ y <+: x := by
  by_contra h
  push Not at h
  rcases h with ⟨hxy, hyx⟩
  rcases addrLcp_split_of_incomparable hxy hyx with ⟨i, j, x', y', hij, hx_eq, hy_eq⟩
  set m := addrLcp x y
  have hum : u <+: m := (prefix_addrLcp_iff u x y).mpr ⟨hx.2.1, hy.2.1⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hm_j : m ++ [j] <+: y := ⟨y', by simpa [List.append_assoc] using hy_eq.symm⟩
    have hm_i : m ++ [i] <+: x := ⟨x', by simpa [List.append_assoc] using hx_eq.symm⟩
    have hterm : d.tree.IsTerminalNode (m ++ [i]) :=
      hy.2.2 m j hm_j hum i hlt (isNode_of_prefix hm_i hx.1)
    have hleaf := inv.term_isLeaf (m ++ [i]) hterm
    have heq : m ++ [i] = x := by
      by_contra hne
      exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hx.1 hne hm_i
    exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hx_nt (heq ▸ hterm)
  · have hm_i : m ++ [i] <+: x := ⟨x', by simpa [List.append_assoc] using hx_eq.symm⟩
    have hm_j : m ++ [j] <+: y := ⟨y', by simpa [List.append_assoc] using hy_eq.symm⟩
    have hterm : d.tree.IsTerminalNode (m ++ [j]) :=
      hx.2.2 m i hm_i hum j hgt (isNode_of_prefix hm_j hy.1)
    have hleaf := inv.term_isLeaf (m ++ [j]) hterm
    have heq : m ++ [j] = y := by
      by_contra hne
      exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hy.1 hne hm_j
    exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hy_nt (heq ▸ hterm)

/-- The sequence of addresses starting at `base` and descending along `steps`. -/
def pathFrom (base : TreeAddr) : TreeAddr → List TreeAddr
  | [] => [base]
  | k :: ks => base :: pathFrom (base ++ [k]) ks

theorem pathFrom_length (base steps : TreeAddr) :
    (pathFrom base steps).length = steps.length + 1 := by
  induction steps generalizing base with
  | nil => rfl
  | cons k ks ih => simp [pathFrom, ih]

theorem pathFrom_getElem (base steps : TreeAddr) (i : ℕ)
    (hi : i < (pathFrom base steps).length) :
    (pathFrom base steps)[i] = base ++ steps.take i := by
  induction steps generalizing base i with
  | nil =>
    simp only [pathFrom, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [pathFrom]
  | cons k ks ih =>
    cases i with
    | zero => simp [pathFrom]
    | succ i' =>
      simp only [pathFrom, List.getElem_cons_succ, List.take_succ_cons]
      rw [ih (base ++ [k]) i' (by simpa [pathFrom] using hi), List.append_assoc]
      rfl

theorem mem_pathFrom_iff (base steps x : TreeAddr) :
    x ∈ pathFrom base steps ↔ base <+: x ∧ x <+: base ++ steps := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [pathFrom_getElem]
    exact ⟨⟨steps.take i, rfl⟩,
      ⟨steps.drop i, by rw [List.append_assoc, List.take_append_drop]⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    rw [List.append_assoc] at hb
    have hab : a ++ b = steps := List.append_cancel_left hb
    refine ⟨a.length, ?_, ?_⟩
    · rw [pathFrom_length, ← hab, List.length_append]; omega
    · rw [pathFrom_getElem, ← hab, List.take_left]

theorem isPath_pathFrom {L : Type u} {t : LabeledOrderedTree L} {base steps : TreeAddr}
    (hnode : t.IsNode (base ++ steps)) : t.IsPath (pathFrom base steps) := by
  rw [LabeledOrderedTree.isPath_iff]
  refine ⟨by cases steps <;> simp [pathFrom], ?_, ?_⟩
  · intro v hv
    rcases (mem_pathFrom_iff base steps v).mp hv with ⟨_, hpre⟩
    exact isNode_of_prefix hpre hnode
  · intro i hi
    rw [pathFrom_getElem, pathFrom_getElem]
    rw [pathFrom_length] at hi
    have hi' : i < steps.length := by omega
    rw [List.take_succ_eq_append_getElem hi', ← List.append_assoc]
    refine (LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨?_, steps[i], rfl⟩
    refine isNode_of_prefix ?_ hnode
    rw [List.append_assoc, ← List.take_succ_eq_append_getElem hi']
    exact ⟨steps.drop (i + 1), by rw [List.append_assoc, List.take_append_drop]⟩

/-- Construct a pair of nonterminal neighboring paths from a branching node `o` through two
unary nonterminal endpoints `o ++ 0 :: u'` (on the right spine of `o ++ [0]`) and
`o ++ 1 :: v'` (on the left spine of `o ++ [1]`), ending at their unique children. -/
theorem isNonterminalNeighboringPaths_of_spines {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {o : TreeAddr} {u' v' : TreeAddr}
    (hu_spine : OnRightSpine d.tree (o ++ [0]) (o ++ 0 :: u'))
    (hv_spine : OnLeftSpine d.tree (o ++ [1]) (o ++ 1 :: v'))
    (hu_nt : d.tree.IsNonterminalNode (o ++ 0 :: u'))
    (hv_nt : d.tree.IsNonterminalNode (o ++ 1 :: v'))
    (hu_deg : d.tree.outDegree (o ++ 0 :: u') = 1)
    (hv_deg : d.tree.outDegree (o ++ 1 :: v') = 1) :
    d.tree.IsNonterminalNeighboringPaths
      (pathFrom o ((0 :: u') ++ [0])) (pathFrom o ((1 :: v') ++ [0])) := by
  set α := pathFrom o ((0 :: u') ++ [0])
  set β := pathFrom o ((1 :: v') ++ [0])
  have hu0_node : d.tree.IsNode ((o ++ 0 :: u') ++ [0]) :=
    isNode_child_of_lt_outDegree (by omega)
  have hv0_node : d.tree.IsNode ((o ++ 1 :: v') ++ [0]) :=
    isNode_child_of_lt_outDegree (by omega)
  have hα_node : d.tree.IsNode (o ++ ((0 :: u') ++ [0])) := by
    simpa [List.append_assoc] using hu0_node
  have hβ_node : d.tree.IsNode (o ++ ((1 :: v') ++ [0])) := by
    simpa [List.append_assoc] using hv0_node
  have hα_len : α.length = u'.length + 3 := by simp [α, pathFrom_length]
  have hβ_len : β.length = v'.length + 3 := by simp [β, pathFrom_length]
  have hα1_eq : α[1]'(by omega) = o ++ [0] := by simp [α, pathFrom_getElem]
  have hβ1_eq : β[1]'(by omega) = o ++ [1] := by simp [β, pathFrom_getElem]
  rw [LabeledOrderedTree.isNonterminalNeighboringPaths_iff]
  refine ⟨isPath_pathFrom hα_node, isPath_pathFrom hβ_node, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · simp [α, β, pathFrom_getElem]
    · rw [LabeledOrderedTree.isDirectLeftSibling_iff]
      refine ⟨by rw [hα1_eq]; exact isNode_of_prefix hu_spine.2.1 hu_spine.1,
        by rw [hβ1_eq]; exact isNode_of_prefix hv_spine.2.1 hv_spine.1,
        o, 0, hα1_eq, hβ1_eq⟩
  · intro i hi1 hi2
    have hi_lt : i < u'.length + 2 := by omega
    have hαi : α[i] = o ++ (0 :: u').take i := by
      rw [pathFrom_getElem, List.take_append_of_le_length (by simp; omega)]
    have hpre_u : α[i] <+: o ++ 0 :: u' := by
      rw [hαi]; exact ⟨(0 :: u').drop i, by rw [List.append_assoc, List.take_append_drop]⟩
    have hnt_i : d.tree.IsNonterminalNode α[i] := by
      by_cases heq : α[i] = o ++ 0 :: u'
      · exact heq ▸ hu_nt
      · exact inv.internal_nonterm _ (isNode_of_prefix hpre_u hu_spine.1)
          (not_isLeaf_of_strict_prefix hpre_u heq hu_spine.1)
    refine ⟨hnt_i, fun w hw => ?_⟩
    rcases (LabeledOrderedTree.isLeftSibling_iff _ _ _).mp hw with
      ⟨_, hwn, q, k, j, hkj, hqk, rfl⟩
    have hi_u : i - 1 < (0 :: u').length := by simp; omega
    have hαi_split : α[i] = o ++ (0 :: u').take (i - 1) ++ [(0 :: u')[i - 1]] := by
      have htk := List.take_succ_eq_append_getElem hi_u
      rw [show i - 1 + 1 = i by omega] at htk
      rw [hαi, htk, List.append_assoc]
    have hq_eq : q = o ++ (0 :: u').take (i - 1) ∧ k = (0 :: u')[i - 1] := by
      have h1 : q ++ [k] = o ++ (0 :: u').take (i - 1) ++ [(0 :: u')[i - 1]] :=
        hqk.symm.trans hαi_split
      have hlen : q.length = (o ++ (0 :: u').take (i - 1)).length := by
        have := congrArg List.length h1
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      have h2 := List.append_inj h1 hlen
      exact ⟨h2.1, List.cons.inj h2.2 |>.1⟩
    rcases hq_eq with ⟨rfl, rfl⟩
    have ho0_q : o ++ [0] <+: o ++ (0 :: u').take (i - 1) := by
      have htk : ∃ t, (0 :: u').take (i - 1) = 0 :: t := by
        cases h : i - 1 with
        | zero => omega
        | succ m => exact ⟨u'.take m, rfl⟩
      rcases htk with ⟨t, ht⟩
      rw [ht]; exact ⟨t, by simp [List.append_assoc]⟩
    exact hu_spine.2.2 (o ++ (0 :: u').take (i - 1)) (0 :: u')[i - 1]
      (by rw [← hαi_split]; exact hpre_u) ho0_q j hkj hwn
  · intro j hj1 hj2
    have hj_lt : j < v'.length + 2 := by omega
    have hβj : β[j] = o ++ (1 :: v').take j := by
      rw [pathFrom_getElem, List.take_append_of_le_length (by simp; omega)]
    have hpre_v : β[j] <+: o ++ 1 :: v' := by
      rw [hβj]; exact ⟨(1 :: v').drop j, by rw [List.append_assoc, List.take_append_drop]⟩
    have hnt_j : d.tree.IsNonterminalNode β[j] := by
      by_cases heq : β[j] = o ++ 1 :: v'
      · exact heq ▸ hv_nt
      · exact inv.internal_nonterm _ (isNode_of_prefix hpre_v hv_spine.1)
          (not_isLeaf_of_strict_prefix hpre_v heq hv_spine.1)
    refine ⟨hnt_j, fun w hw => ?_⟩
    rcases (LabeledOrderedTree.isLeftSibling_iff _ _ _).mp hw with
      ⟨hwn, _, q, l, k, hlk, rfl, hqk⟩
    have hj_v : j - 1 < (1 :: v').length := by simp; omega
    have hβj_split : β[j] = o ++ (1 :: v').take (j - 1) ++ [(1 :: v')[j - 1]] := by
      have htk := List.take_succ_eq_append_getElem hj_v
      rw [show j - 1 + 1 = j by omega] at htk
      rw [hβj, htk, List.append_assoc]
    have hq_eq : q = o ++ (1 :: v').take (j - 1) ∧ k = (1 :: v')[j - 1] := by
      have h1 : q ++ [k] = o ++ (1 :: v').take (j - 1) ++ [(1 :: v')[j - 1]] :=
        hqk.symm.trans hβj_split
      have hlen : q.length = (o ++ (1 :: v').take (j - 1)).length := by
        have := congrArg List.length h1
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      have h2 := List.append_inj h1 hlen
      exact ⟨h2.1, List.cons.inj h2.2 |>.1⟩
    rcases hq_eq with ⟨rfl, rfl⟩
    have ho1_q : o ++ [1] <+: o ++ (1 :: v').take (j - 1) := by
      have htk : ∃ t, (1 :: v').take (j - 1) = 1 :: t := by
        cases h : j - 1 with
        | zero => omega
        | succ m => exact ⟨v'.take m, rfl⟩
      rcases htk with ⟨t, ht⟩
      rw [ht]; exact ⟨t, by simp [List.append_assoc]⟩
    exact hv_spine.2.2 (o ++ (1 :: v').take (j - 1)) (1 :: v')[j - 1]
      (by rw [← hβj_split]; exact hpre_v) ho1_q l hlk hwn
  · intro hα0
    have hlast : α[α.length - 1] = (o ++ 0 :: u') ++ [0] := by
      rw [pathFrom_getElem, List.take_of_length_le (by simp [hα_len]), List.append_assoc]
    have hno_sib : ∀ w, ¬ d.tree.IsSibling α[α.length - 1] w := by
      intro w hw
      rw [hlast, LabeledOrderedTree.isSibling_iff] at hw
      rcases hw with ⟨_, hwn, q, k, l, hkl, hqk, rfl⟩
      have hlen : (o ++ 0 :: u').length = q.length := by
        have := congrArg List.length hqk
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      rcases List.append_inj hqk hlen with ⟨rfl, hk0⟩
      have hk_eq : 0 = k := List.cons.inj hk0 |>.1
      have hl_lt := lt_outDegree_of_isNode_child hwn
      omega
    exact ⟨fun _ w hw => (hno_sib w hw).elim,
      fun _ w hw => (hno_sib w (by
        rcases (LabeledOrderedTree.isLeftSibling_iff _ _ _).mp hw with
          ⟨h1, h2, q, k, l, hkl, h3, h4⟩
        exact (LabeledOrderedTree.isSibling_iff _ _ _).mpr
          ⟨h1, h2, q, k, l, Nat.ne_of_lt hkl, h3, h4⟩)).elim⟩
  · intro hβ0
    have hlast : β[β.length - 1] = (o ++ 1 :: v') ++ [0] := by
      rw [pathFrom_getElem, List.take_of_length_le (by simp [hβ_len]), List.append_assoc]
    have hno_sib : ∀ w, ¬ d.tree.IsSibling β[β.length - 1] w := by
      intro w hw
      rw [hlast, LabeledOrderedTree.isSibling_iff] at hw
      rcases hw with ⟨_, hwn, q, k, l, hkl, hqk, rfl⟩
      have hlen : (o ++ 1 :: v').length = q.length := by
        have := congrArg List.length hqk
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      rcases List.append_inj hqk hlen with ⟨rfl, hk0⟩
      have hk_eq : 0 = k := List.cons.inj hk0 |>.1
      have hl_lt := lt_outDegree_of_isNode_child hwn
      omega
    exact ⟨fun _ w hw => (hno_sib w hw).elim,
      fun _ w hw => (hno_sib w (by
        rcases (LabeledOrderedTree.isLeftSibling_iff _ _ _).mp hw with
          ⟨h1, h2, q, k, l, hkl, h3, h4⟩
        exact (LabeledOrderedTree.isSibling_iff _ _ _).mpr
          ⟨h2, h1, q, l, k, Nat.ne_of_gt hkl, h4, h3⟩)).elim⟩

/-- **Propagating Context-Locality Lemma** (`arXiv:2409.06972v1`, line 896): in a propagating
linear core general grammar, every context-dependent pair of nodes automatically lies on a pair
of nonterminal neighboring paths. -/
theorem propagating_ctxOnlyOnNeighboring {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) (hprop : G.IsPropagating) : d.CtxOnlyOnNeighboring := by
  rw [DerivationTree.ctxOnlyOnNeighboring_iff]
  intro p hp
  rcases inv.ctx_props p hp with
    ⟨hn1, _, hn2, _, _, _, _, A, B, _, _, hA, hB, hd1, _, hd2, _, _⟩
  rcases addrLcp_ctx_branching inv hp with ⟨_, hp1_pre, hp2_pre⟩
  set o := addrLcp p.1 p.2
  rcases hp1_pre with ⟨u', hu'⟩
  rcases hp2_pre with ⟨v', hv'⟩
  have hp1_eq : p.1 = o ++ 0 :: u' := by simpa [List.append_assoc] using hu'.symm
  have hp2_eq : p.2 = o ++ 1 :: v' := by simpa [List.append_assoc] using hv'.symm
  have hu_spine : OnRightSpine d.tree (o ++ [0]) (o ++ 0 :: u') := by
    refine ⟨hp1_eq ▸ hn1, ⟨u', by simp [List.append_assoc]⟩, ?_⟩
    intro q k hqk ho0 j hkj hjn
    exfalso
    have hq_pre : q <+: p.1 := by rw [hp1_eq]; exact (List.prefix_append _ _).trans hqk
    have hq_ne : q ≠ p.1 := by
      intro heq; subst heq
      have := hqk.length_le; rw [← hp1_eq] at this; simp at this; omega
    have hnp1 : ¬ q ++ [j] <+: p.1 := by
      intro hpre
      rcases hqk with ⟨a, ha⟩
      rcases hpre with ⟨b, hb⟩
      rw [← hp1_eq] at ha
      have h1 : q ++ k :: a = q ++ j :: b := by simpa [List.append_assoc] using ha.trans hb.symm
      have := List.cons.inj (List.append_cancel_left h1)
      omega
    have hnp2 : ¬ q ++ [j] <+: p.2 := by
      intro hpre
      have h0 : o ++ [0] <+: p.2 := (ho0.trans (List.prefix_append _ _)).trans hpre
      rcases h0 with ⟨a, ha⟩
      have h1 : o ++ 0 :: a = o ++ 1 :: v' := by
        simpa [List.append_assoc] using ha.trans hp2_eq
      have := List.cons.inj (List.append_cancel_left h1)
      omega
    have hlt1 : addrLt p.1 (q ++ [j]) := by
      rcases hqk with ⟨a, ha⟩
      rw [hp1_eq, ← ha, List.append_assoc, List.cons_append]
      exact addrLt_of_append_cons_lt hkj
    have hlt2 : addrLt (q ++ [j]) p.2 := by
      rcases ho0 with ⟨a, ha⟩
      rw [← ha, hp2_eq, List.append_assoc, List.append_assoc, List.cons_append]
      exact addrLt_of_append_cons_lt (by omega : 0 < 1)
    exact inv.ctx_prop_barrier hprop p hp q (q ++ [j])
      ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hjn, j, rfl⟩)
      (Or.inl ⟨hq_pre, hq_ne⟩) hnp1 hnp2 ⟨hlt1, hlt2⟩
  have hv_spine : OnLeftSpine d.tree (o ++ [1]) (o ++ 1 :: v') := by
    refine ⟨hp2_eq ▸ hn2, ⟨v', by simp [List.append_assoc]⟩, ?_⟩
    intro q k hqk ho1 j hjk hjn
    exfalso
    have hq_pre : q <+: p.2 := by rw [hp2_eq]; exact (List.prefix_append _ _).trans hqk
    have hq_ne : q ≠ p.2 := by
      intro heq; subst heq
      have := hqk.length_le; rw [← hp2_eq] at this; simp at this; omega
    have hnp1 : ¬ q ++ [j] <+: p.1 := by
      intro hpre
      have h1 : o ++ [1] <+: p.1 := (ho1.trans (List.prefix_append _ _)).trans hpre
      rcases h1 with ⟨a, ha⟩
      have h2 : o ++ 1 :: a = o ++ 0 :: u' := by
        simpa [List.append_assoc] using ha.trans hp1_eq
      have := List.cons.inj (List.append_cancel_left h2)
      omega
    have hnp2 : ¬ q ++ [j] <+: p.2 := by
      intro hpre
      rcases hqk with ⟨a, ha⟩
      rcases hpre with ⟨b, hb⟩
      rw [← hp2_eq] at ha
      have h1 : q ++ k :: a = q ++ j :: b := by simpa [List.append_assoc] using ha.trans hb.symm
      have := List.cons.inj (List.append_cancel_left h1)
      omega
    have hlt1 : addrLt p.1 (q ++ [j]) := by
      rcases ho1 with ⟨a, ha⟩
      rw [← ha, hp1_eq, List.append_assoc, List.append_assoc, List.cons_append]
      exact addrLt_of_append_cons_lt (by omega : 0 < 1)
    have hlt2 : addrLt (q ++ [j]) p.2 := by
      rcases hqk with ⟨a, ha⟩
      rw [hp2_eq, ← ha, List.append_assoc, List.cons_append]
      exact addrLt_of_append_cons_lt hjk
    exact inv.ctx_prop_barrier hprop p hp q (q ++ [j])
      ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hjn, j, rfl⟩)
      (Or.inr ⟨hq_pre, hq_ne⟩) hnp1 hnp2 ⟨hlt1, hlt2⟩
  refine ⟨pathFrom o ((0 :: u') ++ [0]), pathFrom o ((1 :: v') ++ [0]),
    isNonterminalNeighboringPaths_of_spines inv hu_spine hv_spine
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hp1_eq ▸ hA⟩)
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B, hp2_eq ▸ hB⟩)
      (hp1_eq ▸ hd1) (hp2_eq ▸ hd2), ?_, ?_⟩
  · rw [mem_pathFrom_iff, hp1_eq]
    exact ⟨⟨0 :: u', rfl⟩, ⟨[0], by simp [List.append_assoc]⟩⟩
  · rw [mem_pathFrom_iff, hp2_eq]
    exact ⟨⟨1 :: v', rfl⟩, ⟨[0], by simp [List.append_assoc]⟩⟩

/-! ### Characterization of `CtxOnlyOnNeighboring` via spines -/

private theorem path_getElem_prefix_of_le {L : Type u} {t : LabeledOrderedTree L}
    {α : List TreeAddr} (hpath : t.IsPath α) {i j : ℕ} (hij : i ≤ j) (hj : j < α.length) :
    α[i] <+: α[j] := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact List.prefix_refl _
  | succ j' ih =>
    by_cases heq : i = j' + 1
    · subst heq; exact List.prefix_refl _
    · have h1 := ih (by omega) (by omega)
      rcases (LabeledOrderedTree.isPath_iff t α).mp hpath with ⟨_, _, hstep⟩
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp (hstep j' hj) with ⟨_, k, hk⟩
      exact h1.trans ⟨[k], hk.symm⟩

private theorem prefix_mem_path {L : Type u} {t : LabeledOrderedTree L}
    {α : List TreeAddr} (hpath : t.IsPath α) {m : ℕ} (hm : m < α.length) {x : TreeAddr}
    (h0 : α[0]'(by omega) <+: x) (hx : x <+: α[m]) :
    ∃ (idx : ℕ) (hle : idx ≤ m), α[idx]'(by omega) = x := by
  induction m with
  | zero =>
    have hlen : α[0].length = x.length := Nat.le_antisymm h0.length_le hx.length_le
    rcases h0 with ⟨w, hw⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hw; simp at this; omega)
    rw [hw0, List.append_nil] at hw
    exact ⟨0, le_rfl, hw⟩
  | succ m' ih =>
    by_cases heq : x = α[m' + 1]
    · exact ⟨m' + 1, le_rfl, heq.symm⟩
    · rcases (LabeledOrderedTree.isPath_iff t α).mp hpath with ⟨_, _, hstep⟩
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp (hstep m' hm) with ⟨_, k, hk⟩
      have hx' : x <+: α[m'] :=
        prefix_of_prefix_append_singleton (hk ▸ hx) (fun h => heq (h.trans hk.symm))
      rcases ih (by omega) h0 hx' with ⟨idx, hle, hidx⟩
      exact ⟨idx, by omega, hidx⟩

/-- If `p ∈ d.ctxPairs` lies on a pair of nonterminal neighboring paths `(α, β)`, then
`p.1` lies on the right spine of `addrLcp p.1 p.2 ++ [0]` and `p.2` lies on the left spine of
`addrLcp p.1 p.2 ++ [1]`. -/
theorem onSpines_of_mem_neighboringPaths {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {p : TreeAddr × TreeAddr} (hp : p ∈ d.ctxPairs)
    {α β : List TreeAddr} (hnb : d.tree.IsNonterminalNeighboringPaths α β)
    (h1 : p.1 ∈ α) (h2 : p.2 ∈ β) :
    OnRightSpine d.tree (addrLcp p.1 p.2 ++ [0]) p.1 ∧
      OnLeftSpine d.tree (addrLcp p.1 p.2 ++ [1]) p.2 := by
  rcases inv.ctx_props p hp with ⟨hn1, _, hn2, _, hnp1, hnp2, _, A, B, _, _, hA, hB, _⟩
  rcases addrLcp_ctx_branching inv hp with ⟨_, hp1_pre, hp2_pre⟩
  rcases (LabeledOrderedTree.isNonterminalNeighboringPaths_iff _ _ _).mp hnb with
    ⟨hpathα, hpathβ, hα2, hβ2, ⟨hα1, hβ1, hroot, hsib⟩, hα_mid, hβ_mid, hα_end, hβ_end⟩
  rcases (LabeledOrderedTree.isDirectLeftSibling_iff _ _ _).mp hsib with
    ⟨_, _, o', k, hα1_eq, hβ1_eq⟩
  have hα0_eq : α[0] = o' := by
    rcases (LabeledOrderedTree.isPath_iff _ _).mp hpathα with ⟨_, _, hstep⟩
    rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp (hstep 0 hα1) with ⟨_, m, hm⟩
    rw [hα1_eq] at hm
    have := congrArg List.dropLast hm
    simpa using this.symm
  rcases List.mem_iff_getElem.mp h1 with ⟨i₁, hi₁, hαi₁⟩
  rcases List.mem_iff_getElem.mp h2 with ⟨i₂, hi₂, hβi₂⟩
  have hi₁_pos : 1 ≤ i₁ := by
    by_contra hlt
    have hi0 : i₁ = 0 := by omega
    subst hi0
    have hpre := path_getElem_prefix_of_le hpathβ (Nat.zero_le i₂) hi₂
    rw [← hroot, hαi₁, hβi₂] at hpre
    exact hnp1 hpre
  have hi₂_pos : 1 ≤ i₂ := by
    by_contra hlt
    have hi0 : i₂ = 0 := by omega
    subst hi0
    have hpre := path_getElem_prefix_of_le hpathα (Nat.zero_le i₁) hi₁
    rw [hroot, hαi₁, hβi₂] at hpre
    exact hnp2 hpre
  have hpre1 : o' ++ [k] <+: p.1 := by
    rw [← hα1_eq, ← hαi₁]; exact path_getElem_prefix_of_le hpathα hi₁_pos hi₁
  have hpre2 : o' ++ [k + 1] <+: p.2 := by
    rw [← hβ1_eq, ← hβi₂]; exact path_getElem_prefix_of_le hpathβ hi₂_pos hi₂
  have ho_eq : addrLcp p.1 p.2 = o' := by
    rcases hpre1 with ⟨u', hu'⟩
    rcases hpre2 with ⟨v', hv'⟩
    rw [← hu', ← hv', List.append_assoc, List.append_assoc]
    exact addrLcp_eq_of_prefix_split (by omega)
  have hk0 : k = 0 := by
    rw [ho_eq] at hp1_pre
    rcases hpre1 with ⟨a, ha⟩
    rcases hp1_pre with ⟨b, hb⟩
    have h1 := (by simpa [List.append_assoc] using ha.trans hb.symm : o' ++ k :: a = o' ++ 0 :: b)
    exact (List.cons.inj (List.append_cancel_left h1)).1
  subst hk0
  rw [ho_eq]
  constructor
  · refine ⟨hn1, hpre1, ?_⟩
    intro q m hqm ho0 j hmj hjn
    have hα0_pre : α[0]'(by omega) <+: q ++ [m] := by
      rw [hα0_eq]; exact (List.prefix_append _ _).trans (ho0.trans (List.prefix_append _ _))
    rcases prefix_mem_path hpathα hi₁ hα0_pre (by rw [hαi₁]; exact hqm) with ⟨idx, hle, hidx⟩
    have hidx2 : 2 ≤ idx := by
      by_contra hlt
      have hlen : (q ++ [m]).length ≥ o'.length + 2 := by
        have := ho0.length_le; simp at this ⊢; omega
      have hlen_idx : α[idx].length ≤ o'.length + 1 := by
        cases idx with
        | zero => rw [hα0_eq]; omega
        | succ idx' =>
          have : idx' = 0 := by omega
          subst this; rw [hα1_eq]; simp
      rw [hidx] at hlen_idx; omega
    have hsib_w : d.tree.IsLeftSibling α[idx] (q ++ [j]) :=
      (LabeledOrderedTree.isLeftSibling_iff _ _ _).mpr
        ⟨by rw [hidx]; exact isNode_of_prefix hqm hn1, hjn, q, m, j, hmj, hidx, rfl⟩
    by_cases hend : idx + 1 < α.length
    · exact (hα_mid idx hidx2 hend).2 (q ++ [j]) hsib_w
    · have hα_last : α[α.length - 1]'(by omega) = α[idx]'(by omega) := by congr 1; omega
      have hα_i1 : α[idx]'(by omega) = α[i₁] := by congr 1; omega
      have hnt_end : ¬ d.tree.IsTerminalNode (α[α.length - 1]'(by omega)) := by
        rw [hα_last, hα_i1, hαi₁]
        exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hA⟩)
      exact (hα_end (by omega)).2 hnt_end (q ++ [j]) (by rw [hα_last]; exact hsib_w)
  · refine ⟨hn2, hpre2, ?_⟩
    intro q m hqm ho1 j hjm hjn
    have hβ0_pre : β[0]'(by omega) <+: q ++ [m] := by
      rw [← hroot, hα0_eq]
      exact (List.prefix_append _ _).trans (ho1.trans (List.prefix_append _ _))
    rcases prefix_mem_path hpathβ hi₂ hβ0_pre (by rw [hβi₂]; exact hqm) with ⟨idx, hle, hidx⟩
    have hidx2 : 2 ≤ idx := by
      by_contra hlt
      have hlen : (q ++ [m]).length ≥ o'.length + 2 := by
        have := ho1.length_le; simp at this ⊢; omega
      have hlen_idx : β[idx].length ≤ o'.length + 1 := by
        cases idx with
        | zero => rw [← hroot, hα0_eq]; omega
        | succ idx' =>
          have : idx' = 0 := by omega
          subst this; rw [hβ1_eq]; simp
      rw [hidx] at hlen_idx; omega
    have hsib_w : d.tree.IsLeftSibling (q ++ [j]) β[idx] :=
      (LabeledOrderedTree.isLeftSibling_iff _ _ _).mpr
        ⟨hjn, by rw [hidx]; exact isNode_of_prefix hqm hn2, q, j, m, hjm, rfl, hidx⟩
    by_cases hend : idx + 1 < β.length
    · exact (hβ_mid idx hidx2 hend).2 (q ++ [j]) hsib_w
    · have hβ_last : β[β.length - 1]'(by omega) = β[idx]'(by omega) := by congr 1; omega
      have hβ_i2 : β[idx]'(by omega) = β[i₂] := by congr 1; omega
      have hnt_end : ¬ d.tree.IsTerminalNode (β[β.length - 1]'(by omega)) := by
        rw [hβ_last, hβ_i2, hβi₂]
        exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B, hB⟩)
      exact (hβ_end (by omega)).2 hnt_end (q ++ [j]) (by rw [hβ_last]; exact hsib_w)

/-- Under `CtxOnlyOnNeighboring`, every `p ∈ d.ctxPairs` lies on the right spine of
`addrLcp p.1 p.2 ++ [0]` and the left spine of `addrLcp p.1 p.2 ++ [1]`. -/
theorem onSpines_of_ctxOnlyOnNeighboring {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring)
    {p : TreeAddr × TreeAddr} (hp : p ∈ d.ctxPairs) :
    OnRightSpine d.tree (addrLcp p.1 p.2 ++ [0]) p.1 ∧
      OnLeftSpine d.tree (addrLcp p.1 p.2 ++ [1]) p.2 := by
  rcases (DerivationTree.ctxOnlyOnNeighboring_iff d).mp honly p hp with ⟨α, β, hnb, h1, h2⟩
  exact onSpines_of_mem_neighboringPaths inv hp hnb h1 h2

end Papers.arxiv_2409_06972
