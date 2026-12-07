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

public import Papers.arxiv_2409_06972.TreeSpines

/-!
# Pending Context Lists, Subtree Branching Counts, and Frontier Decomposition

This module provides the exact local transition laws used by the simulation completeness proof:

* `branchCtxPairs`, `rightPending`, `leftPending`, `ctxRuleOfPair`, `ctxRulesOf`: exact pending
  left/right context lists at any node `v`, their length bounds `≤ u`, their exact transitions
  across branching, linear-NT, terminating, and context-dependent nodes, and the Terminal-Barrier
  linear guards (`leftPending_linear_guard`, `rightPending_linear_guard`).
* `subtreeBranchingCount`: additive branching budget across subtrees and the slow-branching
  zero-terminal-child lemma (`slowBranching_linear_nt_empty_terminals`).
* `subtreeFrontier`: frontier decomposition at branching, unary, linear-NT, and terminating nodes,
  plus strict `sizeOf` descent (`subtreeAt_child_sizeOf_lt`).
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

variable {T : Type u} {N : Type v}

/-! ### Pending context lists and rule extraction -/

/-- Context-dependent pairs whose longest common prefix is the branching node `o`. -/
def branchCtxPairs (d : DerivationTree T N) (o : TreeAddr) : List (TreeAddr × TreeAddr) :=
  d.ctxPairs.filter fun p => decide (addrLcp p.1 p.2 = o)

/-- Pending context-dependent pairs on the right boundary of the subtree rooted at `v`:
pairs `p ∈ d.ctxPairs` with `p.1` inside the subtree of `v` and `addrLcp p.1 p.2` a strict
ancestor of `v`. -/
def rightPending (d : DerivationTree T N) (v : TreeAddr) : List (TreeAddr × TreeAddr) :=
  d.ctxPairs.filter fun p => decide (v <+: p.1 ∧ addrLcp p.1 p.2 <+: v ∧ addrLcp p.1 p.2 ≠ v)

/-- Pending context-dependent pairs on the left boundary of the subtree rooted at `v`:
pairs `p ∈ d.ctxPairs` with `p.2` inside the subtree of `v` and `addrLcp p.1 p.2` a strict
ancestor of `v`. -/
def leftPending (d : DerivationTree T N) (v : TreeAddr) : List (TreeAddr × TreeAddr) :=
  d.ctxPairs.filter fun p => decide (v <+: p.2 ∧ addrLcp p.1 p.2 <+: v ∧ addrLcp p.1 p.2 ≠ v)

/-- Recover the binary context rule `AB → CD` corresponding to a context-dependent pair `p`
directly from the labels of `p.1`, `p.2`, `p.1 ++ [0]`, and `p.2 ++ [0]`. -/
def ctxRuleOfPair (t : LabeledOrderedTree (Option (Symbol T N)))
    (p : TreeAddr × TreeAddr) : Option (GeneralRule T N) :=
  match t.labelAt p.1, t.labelAt p.2, t.labelAt (p.1 ++ [0]), t.labelAt (p.2 ++ [0]) with
  | some (some (.nonterminal A)), some (some (.nonterminal B)),
    some (some (.nonterminal C)), some (some (.nonterminal D)) =>
      some ⟨[.nonterminal A, .nonterminal B], [.nonterminal C, .nonterminal D],
        ⟨A, List.mem_cons_self⟩⟩
  | _, _, _, _ => none

/-- Extract the list of binary context rules corresponding to a list of context pairs. -/
def ctxRulesOf (d : DerivationTree T N) (ps : List (TreeAddr × TreeAddr)) :
    List (GeneralRule T N) :=
  ps.filterMap (ctxRuleOfPair d.tree)

theorem ctxRuleOfPair_eq_some {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {p : TreeAddr × TreeAddr} (hp : p ∈ d.ctxPairs) :
    ∃ (A B C D : N),
      d.tree.labelAt p.1 = some (some (.nonterminal A)) ∧
      d.tree.labelAt p.2 = some (some (.nonterminal B)) ∧
      d.tree.labelAt (p.1 ++ [0]) = some (some (.nonterminal C)) ∧
      d.tree.labelAt (p.2 ++ [0]) = some (some (.nonterminal D)) ∧
      let r : GeneralRule T N :=
        ⟨[.nonterminal A, .nonterminal B], [.nonterminal C, .nonterminal D],
          ⟨A, List.mem_cons_self⟩⟩
      ctxRuleOfPair d.tree p = some r ∧ r ∈ G.rules := by
  rcases inv.ctx_props p hp with
    ⟨_, _, _, _, _, _, _, A, B, C, D, hA, hB, _, hC, _, hD, r, hr, hl, hrhs⟩
  have hr_eq : r = ⟨[.nonterminal A, .nonterminal B], [.nonterminal C, .nonterminal D],
      ⟨A, List.mem_cons_self⟩⟩ := by
    cases r; simp only at hl hrhs; subst hl; subst hrhs; rfl
  refine ⟨A, B, C, D, hA, hB, hC, hD, ?_, hr_eq ▸ hr⟩
  simp [ctxRuleOfPair, hA, hB, hC, hD]

theorem ctxRulesOf_nil (d : DerivationTree T N) : ctxRulesOf d [] = [] := by rfl

theorem ctxRulesOf_cons_of_mem {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {p : TreeAddr × TreeAddr} {ps : List (TreeAddr × TreeAddr)}
    (hp : p ∈ d.ctxPairs) :
    ∃ r ∈ G.rules, ctxRuleOfPair d.tree p = some r ∧
      ctxRulesOf d (p :: ps) = r :: ctxRulesOf d ps := by
  rcases ctxRuleOfPair_eq_some inv hp with ⟨A, B, C, D, _, _, _, _, hrule, hr⟩
  exact ⟨_, hr, hrule, by simp [ctxRulesOf, hrule]⟩

theorem ctxRulesOf_length {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {ps : List (TreeAddr × TreeAddr)}
    (hps : ∀ p ∈ ps, p ∈ d.ctxPairs) :
    (ctxRulesOf d ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rcases ctxRulesOf_cons_of_mem inv (hps p List.mem_cons_self) with ⟨r, _, _, heq⟩
    rw [heq, List.length_cons, ih (fun x hx => hps x (List.mem_cons_of_mem p hx)),
      List.length_cons]

theorem mem_ctxRulesOf_mem_rules {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {ps : List (TreeAddr × TreeAddr)}
    (hps : ∀ p ∈ ps, p ∈ d.ctxPairs) {r : GeneralRule T N}
    (hr : r ∈ ctxRulesOf d ps) : r ∈ G.rules := by
  rcases List.mem_filterMap.mp hr with ⟨p, hp, hmap⟩
  rcases ctxRuleOfPair_eq_some inv (hps p hp) with ⟨_, _, _, _, _, _, _, _, hsome, hmem⟩
  rw [hsome] at hmap
  exact Option.some.inj hmap ▸ hmem

theorem mem_ctxRulesOf_isBinaryNonCF {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {ps : List (TreeAddr × TreeAddr)}
    (hps : ∀ p ∈ ps, p ∈ d.ctxPairs) {r : GeneralRule T N}
    (hr : r ∈ ctxRulesOf d ps) : r.IsBinaryNonCF := by
  rcases List.mem_filterMap.mp hr with ⟨p, hp, hmap⟩
  rcases ctxRuleOfPair_eq_some inv (hps p hp) with ⟨A, B, C, D, _, _, _, _, hsome, _⟩
  rw [hsome] at hmap
  have heq := Option.some.inj hmap
  exact GeneralRule.isBinaryNonCF_iff.mpr ⟨A, B, C, D, by simp [← heq], by simp [← heq]⟩

theorem ctxRulesOf_cons_eq {d : DerivationTree T N} {p : TreeAddr × TreeAddr}
    {ps : List (TreeAddr × TreeAddr)} {r : GeneralRule T N}
    (h : ctxRuleOfPair d.tree p = some r) :
    ctxRulesOf d (p :: ps) = r :: ctxRulesOf d ps := by
  simp [ctxRulesOf, h]

theorem rightPending_nil (d : DerivationTree T N) : rightPending d [] = [] := by
  refine List.filter_eq_nil_iff.mpr ?_
  have hnil : ∀ p ∈ d.ctxPairs,
      ¬ decide ([] <+: p.1 ∧ addrLcp p.1 p.2 <+: [] ∧ addrLcp p.1 p.2 ≠ []) = true := by
    intro p _ h
    simp only [decide_eq_true_eq] at h
    exact h.2.2 (List.prefix_nil.mp h.2.1)
  exact hnil

theorem leftPending_nil (d : DerivationTree T N) : leftPending d [] = [] := by
  refine List.filter_eq_nil_iff.mpr ?_
  have hnil : ∀ p ∈ d.ctxPairs,
      ¬ decide ([] <+: p.2 ∧ addrLcp p.1 p.2 <+: [] ∧ addrLcp p.1 p.2 ≠ []) = true := by
    intro p _ h
    simp only [decide_eq_true_eq] at h
    exact h.2.2 (List.prefix_nil.mp h.2.1)
  exact hnil

theorem mem_branchCtxPairs_mem (d : DerivationTree T N) (o : TreeAddr)
    {p : TreeAddr × TreeAddr} (hp : p ∈ branchCtxPairs d o) : p ∈ d.ctxPairs := by
  have hmem : p ∈ d.ctxPairs := (List.mem_filter.mp hp).1
  exact hmem

theorem mem_rightPending_mem (d : DerivationTree T N) (v : TreeAddr)
    {p : TreeAddr × TreeAddr} (hp : p ∈ rightPending d v) : p ∈ d.ctxPairs := by
  have hmem : p ∈ d.ctxPairs := (List.mem_filter.mp hp).1
  exact hmem

theorem mem_leftPending_mem (d : DerivationTree T N) (v : TreeAddr)
    {p : TreeAddr × TreeAddr} (hp : p ∈ leftPending d v) : p ∈ d.ctxPairs := by
  have hmem : p ∈ d.ctxPairs := (List.mem_filter.mp hp).1
  exact hmem

/-! ### Length bounds on pending context lists -/

private theorem exists_max_key {α : Type*} (l : List α) (f : α → ℕ) (hne : l ≠ []) :
    ∃ m ∈ l, ∀ x ∈ l, f x ≤ f m := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx => by
        rcases List.mem_singleton.mp hx with rfl; exact le_rfl⟩
    | cons b bs =>
      rcases ih (by simp) with ⟨m, hm, hmax⟩
      by_cases h : f a ≤ f m
      · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact hmax x hx'
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact le_trans (hmax x hx') (by omega)

/-- Under `CtxOnlyOnNeighboring` and `CtxBoundOnNeighboring d u`, every branching node `o`
has at most `u` context-dependent pairs with LCA `o`. -/
theorem branchCtxPairs_length_le {G : GeneralGrammar T N} {d : DerivationTree T N} {u : ℕ}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring) (hbound : d.CtxBoundOnNeighboring u)
    (o : TreeAddr) : (branchCtxPairs d o).length ≤ u := by
  by_cases hne : branchCtxPairs d o = []
  · rw [hne]; exact Nat.zero_le u
  · rcases exists_max_key (branchCtxPairs d o) (fun p => p.1.length) hne with ⟨p₁, hp₁, hmax₁⟩
    rcases exists_max_key (branchCtxPairs d o) (fun p => p.2.length) hne with ⟨p₂, hp₂, hmax₂⟩
    have hp₁_mem : p₁ ∈ d.ctxPairs := (List.mem_filter.mp hp₁).1
    have hp₁_lcp : addrLcp p₁.1 p₁.2 = o := of_decide_eq_true (List.mem_filter.mp hp₁).2
    have hp₂_mem : p₂ ∈ d.ctxPairs := (List.mem_filter.mp hp₂).1
    have hp₂_lcp : addrLcp p₂.1 p₂.2 = o := of_decide_eq_true (List.mem_filter.mp hp₂).2
    rcases onSpines_of_ctxOnlyOnNeighboring inv honly hp₁_mem with ⟨hsp1, _⟩
    rcases onSpines_of_ctxOnlyOnNeighboring inv honly hp₂_mem with ⟨_, hsp2⟩
    rw [hp₁_lcp] at hsp1
    rw [hp₂_lcp] at hsp2
    rcases inv.ctx_props p₁ hp₁_mem with ⟨_, _, _, _, _, _, _, A₁, _, _, _, hA₁, _, hd₁, _⟩
    rcases inv.ctx_props p₂ hp₂_mem with ⟨_, _, _, _, _, _, _, _, B₂, _, _, _, hB₂, _, _, hd₂, _⟩
    rcases ((onRightSpine_iff _ _ _).mp hsp1).2.1 with ⟨u', hu'⟩
    rcases ((onLeftSpine_iff _ _ _).mp hsp2).2.1 with ⟨v', hv'⟩
    have hp₁_eq : p₁.1 = o ++ 0 :: u' := by simpa [List.append_assoc] using hu'.symm
    have hp₂_eq : p₂.2 = o ++ 1 :: v' := by simpa [List.append_assoc] using hv'.symm
    have hnb := isNonterminalNeighboringPaths_of_spines inv
      (hp₁_eq ▸ hsp1) (hp₂_eq ▸ hsp2)
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A₁, hp₁_eq ▸ hA₁⟩)
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B₂, hp₂_eq ▸ hB₂⟩)
      (hp₁_eq ▸ hd₁) (hp₂_eq ▸ hd₂)
    set α := pathFrom o ((0 :: u') ++ [0])
    set β := pathFrom o ((1 :: v') ++ [0])
    have hle := (DerivationTree.ctxBoundOnNeighboring_iff d u).mp hbound α β hnb
    refine le_trans ?_ hle
    apply filter_length_le_of_imp
    intro p hp hdec
    have hlcp : addrLcp p.1 p.2 = o := of_decide_eq_true hdec
    have hp_br : p ∈ branchCtxPairs d o := List.mem_filter.mpr ⟨hp, hdec⟩
    rcases onSpines_of_ctxOnlyOnNeighboring inv honly hp with ⟨hsp_p1, hsp_p2⟩
    rw [hlcp] at hsp_p1 hsp_p2
    rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, Ap, Bp, _, _, hAp, hBp, _⟩
    have h1_pre : p.1 <+: p₁.1 := by
      rcases prefix_or_prefix_of_onRightSpine inv hsp_p1 hsp1
        ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Ap, hAp⟩)
        ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A₁, hA₁⟩) with h | h
      · exact h
      · have hlen := hmax₁ p hp_br
        rcases h with ⟨w, hw⟩
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hw; simp at this; omega)
        rw [hw0, List.append_nil] at hw; exact hw ▸ List.prefix_refl _
    have h2_pre : p.2 <+: p₂.2 := by
      rcases prefix_or_prefix_of_onLeftSpine inv hsp_p2 hsp2
        ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Bp, hBp⟩)
        ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B₂, hB₂⟩) with h | h
      · exact h
      · have hlen := hmax₂ p hp_br
        rcases h with ⟨w, hw⟩
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hw; simp at this; omega)
        rw [hw0, List.append_nil] at hw; exact hw ▸ List.prefix_refl _
    simp only [decide_eq_true_eq]
    constructor
    · rw [mem_pathFrom_iff]
      exact ⟨(List.prefix_append o [0]).trans ((onRightSpine_iff _ _ _).mp hsp_p1).2.1,
        h1_pre.trans (by rw [hp₁_eq]; exact ⟨[0], by simp [List.append_assoc]⟩)⟩
    · rw [mem_pathFrom_iff]
      exact ⟨(List.prefix_append o [1]).trans ((onLeftSpine_iff _ _ _).mp hsp_p2).2.1,
        h2_pre.trans (by rw [hp₂_eq]; exact ⟨[0], by simp [List.append_assoc]⟩)⟩

private theorem not_onRightSpine_through_branch_left {d : DerivationTree T N} {o v u : TreeAddr}
    (hv_br : d.tree.IsBranchingNonterminal v)
    (hsp : OnRightSpine d.tree (o ++ [0]) u)
    (ho0_v : o ++ [0] <+: v) (hv0_u : v ++ [0] <+: u) : False := by
  rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hv_br with
    ⟨_, _, _, h1_nt⟩
  exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h1_nt
    (((onRightSpine_iff _ _ _).mp hsp).2.2 v 0 hv0_u ho0_v 1 (by omega)
      (LabeledOrderedTree.isNode_of_isNonterminalNode h1_nt))

private theorem not_onLeftSpine_through_branch_right {d : DerivationTree T N} {o v u : TreeAddr}
    (hv_br : d.tree.IsBranchingNonterminal v)
    (hsp : OnLeftSpine d.tree (o ++ [1]) u)
    (ho1_v : o ++ [1] <+: v) (hv1_u : v ++ [1] <+: u) : False := by
  rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hv_br with
    ⟨_, _, h0_nt, _⟩
  exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h0_nt
    (((onLeftSpine_iff _ _ _).mp hsp).2.2 v 1 hv1_u ho1_v 0 (by omega)
      (LabeledOrderedTree.isNode_of_isNonterminalNode h0_nt))

/-- All pairs in `rightPending d v` share the same branching LCA, hence
`(rightPending d v).length ≤ u`. -/
theorem rightPending_length_le {G : GeneralGrammar T N} {d : DerivationTree T N} {u : ℕ}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring) (hbound : d.CtxBoundOnNeighboring u)
    (v : TreeAddr) : (rightPending d v).length ≤ u := by
  cases h : rightPending d v with
  | nil => exact Nat.zero_le u
  | cons p₀ rest =>
    have hp₀_rp : p₀ ∈ rightPending d v := by rw [h]; exact List.mem_cons_self
    have hp₀_mem : p₀ ∈ d.ctxPairs := (List.mem_filter.mp hp₀_rp).1
    have hp₀_cond := of_decide_eq_true (List.mem_filter.mp hp₀_rp).2
    set o₀ := addrLcp p₀.1 p₀.2
    rw [← h]
    refine le_trans ?_ (branchCtxPairs_length_le inv honly hbound o₀)
    apply filter_length_le_of_imp
    intro p hp hdec
    have hp_cond := of_decide_eq_true hdec
    simp only [decide_eq_true_eq]
    by_contra hne
    rcases addrLcp_ctx_branching inv hp₀_mem with ⟨hbr₀, hp0_0, _⟩
    rcases addrLcp_ctx_branching inv hp with ⟨hbr, hp_0, _⟩
    rcases prefix_or_prefix_of_prefix_same hp₀_cond.2.1 hp_cond.2.1 with h01 | h10
    · have ho0_pre : o₀ ++ [0] <+: addrLcp p.1 p.2 :=
        prefix_step_of_strict_prefix h01 (Ne.symm hne) (hp_cond.2.1.trans hp₀_cond.1) hp0_0
      have hv_0 : addrLcp p.1 p.2 ++ [0] <+: v :=
        prefix_step_of_strict_prefix hp_cond.2.1 hp_cond.2.2 hp_cond.1 hp_0
      exact not_onRightSpine_through_branch_left hbr
        (onSpines_of_ctxOnlyOnNeighboring inv honly hp₀_mem).1 ho0_pre (hv_0.trans hp₀_cond.1)
    · have ho1_pre : addrLcp p.1 p.2 ++ [0] <+: o₀ :=
        prefix_step_of_strict_prefix h10 hne (hp₀_cond.2.1.trans hp_cond.1) hp_0
      have hv_0 : o₀ ++ [0] <+: v :=
        prefix_step_of_strict_prefix hp₀_cond.2.1 hp₀_cond.2.2 hp₀_cond.1 hp0_0
      exact not_onRightSpine_through_branch_left hbr₀
        (onSpines_of_ctxOnlyOnNeighboring inv honly hp).1 ho1_pre (hv_0.trans hp_cond.1)

/-- All pairs in `leftPending d v` share the same branching LCA, hence
`(leftPending d v).length ≤ u`. -/
theorem leftPending_length_le {G : GeneralGrammar T N} {d : DerivationTree T N} {u : ℕ}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring) (hbound : d.CtxBoundOnNeighboring u)
    (v : TreeAddr) : (leftPending d v).length ≤ u := by
  cases h : leftPending d v with
  | nil => exact Nat.zero_le u
  | cons p₀ rest =>
    have hp₀_lp : p₀ ∈ leftPending d v := by rw [h]; exact List.mem_cons_self
    have hp₀_mem : p₀ ∈ d.ctxPairs := (List.mem_filter.mp hp₀_lp).1
    have hp₀_cond := of_decide_eq_true (List.mem_filter.mp hp₀_lp).2
    set o₀ := addrLcp p₀.1 p₀.2
    rw [← h]
    refine le_trans ?_ (branchCtxPairs_length_le inv honly hbound o₀)
    apply filter_length_le_of_imp
    intro p hp hdec
    have hp_cond := of_decide_eq_true hdec
    simp only [decide_eq_true_eq]
    by_contra hne
    rcases addrLcp_ctx_branching inv hp₀_mem with ⟨hbr₀, _, hp0_1⟩
    rcases addrLcp_ctx_branching inv hp with ⟨hbr, _, hp_1⟩
    rcases prefix_or_prefix_of_prefix_same hp₀_cond.2.1 hp_cond.2.1 with h01 | h10
    · have ho0_pre : o₀ ++ [1] <+: addrLcp p.1 p.2 :=
        prefix_step_of_strict_prefix h01 (Ne.symm hne) (hp_cond.2.1.trans hp₀_cond.1) hp0_1
      have hv_1 : addrLcp p.1 p.2 ++ [1] <+: v :=
        prefix_step_of_strict_prefix hp_cond.2.1 hp_cond.2.2 hp_cond.1 hp_1
      exact not_onLeftSpine_through_branch_right hbr
        (onSpines_of_ctxOnlyOnNeighboring inv honly hp₀_mem).2 ho0_pre (hv_1.trans hp₀_cond.1)
    · have ho1_pre : addrLcp p.1 p.2 ++ [1] <+: o₀ :=
        prefix_step_of_strict_prefix h10 hne (hp₀_cond.2.1.trans hp_cond.1) hp_1
      have hv_1 : o₀ ++ [1] <+: v :=
        prefix_step_of_strict_prefix hp₀_cond.2.1 hp₀_cond.2.2 hp₀_cond.1 hp0_1
      exact not_onLeftSpine_through_branch_right hbr₀
        (onSpines_of_ctxOnlyOnNeighboring inv honly hp).2 ho1_pre (hv_1.trans hp_cond.1)

/-! ### Exact transition laws across all four node types -/

/-- Branching transition 1: `rightPending d (v ++ [0]) = branchCtxPairs d v`. -/
theorem rightPending_branch_left {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring) {v : TreeAddr}
    (hv_br : d.tree.IsBranchingNonterminal v) :
    rightPending d (v ++ [0]) = branchCtxPairs d v := by
  apply filter_eq_filter_of_iff
  intro p hp
  simp only [decide_eq_true_eq]
  rcases addrLcp_ctx_branching inv hp with ⟨_, hp0, _⟩
  constructor
  · rintro ⟨hv0_p1, ho_v0, ho_ne⟩
    have ho_v : addrLcp p.1 p.2 <+: v := prefix_of_prefix_append_singleton ho_v0 ho_ne
    by_contra hne
    have ho0_v : addrLcp p.1 p.2 ++ [0] <+: v :=
      prefix_step_of_strict_prefix ho_v hne ((List.prefix_append v [0]).trans hv0_p1) hp0
    exact not_onRightSpine_through_branch_left hv_br
      (onSpines_of_ctxOnlyOnNeighboring inv honly hp).1 ho0_v hv0_p1
  · intro ho_eq
    rw [ho_eq] at hp0 ⊢
    exact ⟨hp0, List.prefix_append v [0], fun h => by
      have := congrArg List.length h; simp at this⟩

/-- Branching transition 2: `leftPending d (v ++ [1]) = branchCtxPairs d v`. -/
theorem leftPending_branch_right {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring) {v : TreeAddr}
    (hv_br : d.tree.IsBranchingNonterminal v) :
    leftPending d (v ++ [1]) = branchCtxPairs d v := by
  apply filter_eq_filter_of_iff
  intro p hp
  simp only [decide_eq_true_eq]
  rcases addrLcp_ctx_branching inv hp with ⟨_, _, hp1⟩
  constructor
  · rintro ⟨hv1_p2, ho_v1, ho_ne⟩
    have ho_v : addrLcp p.1 p.2 <+: v := prefix_of_prefix_append_singleton ho_v1 ho_ne
    by_contra hne
    have ho1_v : addrLcp p.1 p.2 ++ [1] <+: v :=
      prefix_step_of_strict_prefix ho_v hne ((List.prefix_append v [1]).trans hv1_p2) hp1
    exact not_onLeftSpine_through_branch_right hv_br
      (onSpines_of_ctxOnlyOnNeighboring inv honly hp).2 ho1_v hv1_p2
  · intro ho_eq
    rw [ho_eq] at hp1 ⊢
    exact ⟨hp1, List.prefix_append v [1], fun h => by
      have := congrArg List.length h; simp at this⟩

/-- Branching transition 3: `leftPending d (v ++ [0]) = leftPending d v`. -/
theorem leftPending_branch_left {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring) {v : TreeAddr}
    (hv_br : d.tree.IsBranchingNonterminal v) (hv_not_ctx : ∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) :
    leftPending d (v ++ [0]) = leftPending d v := by
  rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hv_br with
    ⟨_, hdeg, _, _⟩
  apply filter_eq_filter_of_iff
  intro p hp
  simp only [decide_eq_true_eq]
  rcases addrLcp_ctx_branching inv hp with ⟨_, _, hp1⟩
  constructor
  · rintro ⟨hv0_p2, ho_v0, ho_ne⟩
    have ho_v : addrLcp p.1 p.2 <+: v := prefix_of_prefix_append_singleton ho_v0 ho_ne
    have ho_ne_v : addrLcp p.1 p.2 ≠ v := by
      intro heq
      rw [heq] at hp1
      rcases hv0_p2 with ⟨a, ha⟩
      rcases hp1 with ⟨b, hb⟩
      have h1 : v ++ 0 :: a = v ++ 1 :: b := by
        simpa [List.append_assoc] using ha.trans hb.symm
      have := (List.cons.inj (List.append_cancel_left h1)).1
      omega
    exact ⟨(List.prefix_append v [0]).trans hv0_p2, ho_v, ho_ne_v⟩
  · rintro ⟨hv_p2, ho_v, ho_ne_v⟩
    rcases inv.ctx_props p hp with ⟨_, _, hn2, _⟩
    have hvp2_ne : v ≠ p.2 := Ne.symm (hv_not_ctx p hp).2
    rcases hv_p2 with ⟨w, hw⟩
    cases w with
    | nil => exact (hvp2_ne (by simpa using hw)).elim
    | cons k ks =>
      have hk_lt : k < 2 := by
        rw [← hdeg]
        exact lt_outDegree_of_isNode_child
          (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩ hn2)
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : k = 1 := by omega
        subst hk1
        have ho1_v : addrLcp p.1 p.2 ++ [1] <+: v :=
          prefix_step_of_strict_prefix ho_v ho_ne_v ⟨1 :: ks, hw⟩ hp1
        exact not_onLeftSpine_through_branch_right hv_br
          (onSpines_of_ctxOnlyOnNeighboring inv honly hp).2 ho1_v
          ⟨ks, by simpa [List.append_assoc] using hw⟩
      subst hk0
      exact ⟨⟨ks, by simpa [List.append_assoc] using hw⟩, ho_v.trans (List.prefix_append v [0]),
        fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩

/-- Branching transition 4: `rightPending d (v ++ [1]) = rightPending d v`. -/
theorem rightPending_branch_right {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) (honly : d.CtxOnlyOnNeighboring) {v : TreeAddr}
    (hv_br : d.tree.IsBranchingNonterminal v) (hv_not_ctx : ∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) :
    rightPending d (v ++ [1]) = rightPending d v := by
  rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hv_br with
    ⟨_, hdeg, _, _⟩
  apply filter_eq_filter_of_iff
  intro p hp
  simp only [decide_eq_true_eq]
  rcases addrLcp_ctx_branching inv hp with ⟨_, hp0, _⟩
  constructor
  · rintro ⟨hv1_p1, ho_v1, ho_ne⟩
    have ho_v : addrLcp p.1 p.2 <+: v := prefix_of_prefix_append_singleton ho_v1 ho_ne
    have ho_ne_v : addrLcp p.1 p.2 ≠ v := by
      intro heq
      rw [heq] at hp0
      rcases hv1_p1 with ⟨a, ha⟩
      rcases hp0 with ⟨b, hb⟩
      have h1 : v ++ 1 :: a = v ++ 0 :: b := by
        simpa [List.append_assoc] using ha.trans hb.symm
      have := (List.cons.inj (List.append_cancel_left h1)).1
      omega
    exact ⟨(List.prefix_append v [1]).trans hv1_p1, ho_v, ho_ne_v⟩
  · rintro ⟨hv_p1, ho_v, ho_ne_v⟩
    rcases inv.ctx_props p hp with ⟨hn1, _⟩
    have hvp1_ne : v ≠ p.1 := Ne.symm (hv_not_ctx p hp).1
    rcases hv_p1 with ⟨w, hw⟩
    cases w with
    | nil => exact (hvp1_ne (by simpa using hw)).elim
    | cons k ks =>
      have hk_lt : k < 2 := by
        rw [← hdeg]
        exact lt_outDegree_of_isNode_child
          (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩ hn1)
      have hk1 : k = 1 := by
        by_contra hne
        have hk0 : k = 0 := by omega
        subst hk0
        have ho0_v : addrLcp p.1 p.2 ++ [0] <+: v :=
          prefix_step_of_strict_prefix ho_v ho_ne_v ⟨0 :: ks, hw⟩ hp0
        exact not_onRightSpine_through_branch_left hv_br
          (onSpines_of_ctxOnlyOnNeighboring inv honly hp).1 ho0_v
          ⟨ks, by simpa [List.append_assoc] using hw⟩
      subst hk1
      exact ⟨⟨ks, by simpa [List.append_assoc] using hw⟩, ho_v.trans (List.prefix_append v [1]),
        fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩

/-- At a linear-NT node `v` (`A → x E y`), `leftPending` and `rightPending` pass unchanged to its
unique nonterminal child `v ++ [x.length]`. -/
theorem pending_linear_nt {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x y : List T}
    (hv_not_ctx : ∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v)
    (hdeg : d.tree.outDegree v = x.length + 1 + y.length)
    (hx : ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k])))
    (hy : ∀ (k : ℕ) (hk : k < y.length),
      d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k]))) :
    leftPending d (v ++ [x.length]) = leftPending d v ∧
      rightPending d (v ++ [x.length]) = rightPending d v := by
  have hnot_br : ¬ d.tree.IsBranchingNonterminal v := by
    intro hbr
    rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hbr with
      ⟨_, hd2, h0, h1⟩
    by_cases hx0 : x.length = 0
    · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h1
        ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨y[0]'(by omega), by simpa [hx0] using hy 0 (by omega)⟩))
    · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h0
        ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨x[0]'(by omega), hx 0 (by omega)⟩))
  have hchild_nt : ∀ z, d.tree.IsNonterminalNode z → v <+: z → v ≠ z →
      v ++ [x.length] <+: z := by
    intro z hz hpre hne
    rcases hpre with ⟨w, hw⟩
    cases w with
    | nil => exact (hne (by simpa using hw)).elim
    | cons k ks =>
      have hk_node : d.tree.IsNode (v ++ [k]) :=
        isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩
          (LabeledOrderedTree.isNode_of_isNonterminalNode hz)
      have hk_lt : k < x.length + 1 + y.length := hdeg ▸ lt_outDegree_of_isNode_child hk_node
      have hk_eq : k = x.length := by
        by_contra hkn
        have hterm : d.tree.IsTerminalNode (v ++ [k]) := by
          rcases lt_or_gt_of_ne hkn with hlt | hgt
          · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨x[k], hx k hlt⟩)
          · have hky : k - (x.length + 1) < y.length := by omega
            have heq : x.length + 1 + (k - (x.length + 1)) = k := by omega
            exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
              (Or.inl ⟨y[k - (x.length + 1)], heq ▸ hy (k - (x.length + 1)) hky⟩)
        have hleaf := inv.term_isLeaf (v ++ [k]) hterm
        have hzk : v ++ [k] = z := by
          by_contra hne'
          exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf
            (LabeledOrderedTree.isNode_of_isNonterminalNode hz) hne'
            ⟨ks, by simpa [List.append_assoc] using hw⟩
        exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hz (hzk ▸ hterm)
      subst hk_eq
      exact ⟨ks, by simpa [List.append_assoc] using hw⟩
  constructor
  · apply filter_eq_filter_of_iff
    intro p hp
    simp only [decide_eq_true_eq]
    rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, _, B, _, _, _, hB, _⟩
    rcases addrLcp_ctx_branching inv hp with ⟨hbr_o, _⟩
    constructor
    · rintro ⟨hvE_p2, ho_vE, ho_ne⟩
      exact ⟨(List.prefix_append v [x.length]).trans hvE_p2,
        prefix_of_prefix_append_singleton ho_vE ho_ne, fun h => hnot_br (h ▸ hbr_o)⟩
    · rintro ⟨hv_p2, ho_v, _⟩
      exact ⟨hchild_nt p.2 ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B, hB⟩) hv_p2
          (Ne.symm (hv_not_ctx p hp).2),
        ho_v.trans (List.prefix_append v [x.length]),
        fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩
  · apply filter_eq_filter_of_iff
    intro p hp
    simp only [decide_eq_true_eq]
    rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, A, _, _, _, hA, _⟩
    rcases addrLcp_ctx_branching inv hp with ⟨hbr_o, _⟩
    constructor
    · rintro ⟨hvE_p1, ho_vE, ho_ne⟩
      exact ⟨(List.prefix_append v [x.length]).trans hvE_p1,
        prefix_of_prefix_append_singleton ho_vE ho_ne, fun h => hnot_br (h ▸ hbr_o)⟩
    · rintro ⟨hv_p1, ho_v, _⟩
      exact ⟨hchild_nt p.1 ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hA⟩) hv_p1
          (Ne.symm (hv_not_ctx p hp).1),
        ho_v.trans (List.prefix_append v [x.length]),
        fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩

/-- Linear left guard (Terminal-Barrier consequence): if `leftPending d v ≠ []` at a linear-NT
node `v` (`A → x E y`), then `x = []`. -/
theorem leftPending_linear_guard {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x y : List T}
    (hv_not_ctx : ∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v)
    (hdeg : d.tree.outDegree v = x.length + 1 + y.length)
    (hx : ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k])))
    (hy : ∀ (k : ℕ) (hk : k < y.length),
      d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k])))
    (hne : leftPending d v ≠ []) : x = [] := by
  by_contra hxne
  have hxpos : 0 < x.length := List.length_pos_of_ne_nil hxne
  rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp_lp⟩
  have hp_mem : p ∈ d.ctxPairs := (List.mem_filter.mp hp_lp).1
  have hp_cond := of_decide_eq_true (List.mem_filter.mp hp_lp).2
  have hp_lpE : p ∈ leftPending d (v ++ [x.length]) := by
    rw [(pending_linear_nt inv hv_not_ctx hdeg hx hy).1]; exact hp_lp
  have hvE_p2 : v ++ [x.length] <+: p.2 := (of_decide_eq_true (List.mem_filter.mp hp_lpE).2).1
  rcases addrLcp_ctx_branching inv hp_mem with ⟨_, hp0, hp1⟩
  have ho1_v : addrLcp p.1 p.2 ++ [1] <+: v :=
    prefix_step_of_strict_prefix hp_cond.2.1 hp_cond.2.2 hp_cond.1 hp1
  have hz_node : d.tree.IsNode (v ++ [0]) := isNode_child_of_lt_outDegree (by omega)
  have hlt1 : addrLt p.1 (v ++ [0]) := by
    set o := addrLcp p.1 p.2
    rcases hp0 with ⟨a, ha⟩
    rcases ho1_v with ⟨b, hb⟩
    rw [← ha, ← hb]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact addrLt_of_append_cons_lt (by omega : 0 < 1)
  have hlt2 : addrLt (v ++ [0]) p.2 := by
    rcases hvE_p2 with ⟨a, ha⟩
    rw [← ha]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact addrLt_of_append_cons_lt hxpos
  exact inv.ctx_term_barrier p hp_mem v (v ++ [0])
    ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hz_node, 0, rfl⟩)
    (Or.inr ⟨hp_cond.1, Ne.symm (hv_not_ctx p hp_mem).2⟩)
    ⟨x[0], hx 0 hxpos⟩ ⟨hlt1, hlt2⟩

/-- Linear right guard (Terminal-Barrier consequence): if `rightPending d v ≠ []` at a linear-NT
node `v` (`A → x E y`), then `y = []`. -/
theorem rightPending_linear_guard {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x y : List T}
    (hv_not_ctx : ∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v)
    (hdeg : d.tree.outDegree v = x.length + 1 + y.length)
    (hx : ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k])))
    (hy : ∀ (k : ℕ) (hk : k < y.length),
      d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k])))
    (hne : rightPending d v ≠ []) : y = [] := by
  by_contra hyne
  have hypos : 0 < y.length := List.length_pos_of_ne_nil hyne
  rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp_rp⟩
  have hp_mem : p ∈ d.ctxPairs := (List.mem_filter.mp hp_rp).1
  have hp_cond := of_decide_eq_true (List.mem_filter.mp hp_rp).2
  have hp_rpE : p ∈ rightPending d (v ++ [x.length]) := by
    rw [(pending_linear_nt inv hv_not_ctx hdeg hx hy).2]; exact hp_rp
  have hvE_p1 : v ++ [x.length] <+: p.1 := (of_decide_eq_true (List.mem_filter.mp hp_rpE).2).1
  rcases addrLcp_ctx_branching inv hp_mem with ⟨_, hp0, hp1⟩
  have ho0_v : addrLcp p.1 p.2 ++ [0] <+: v :=
    prefix_step_of_strict_prefix hp_cond.2.1 hp_cond.2.2 hp_cond.1 hp0
  have hz_node : d.tree.IsNode (v ++ [x.length + 1]) := isNode_child_of_lt_outDegree (by omega)
  have hlt1 : addrLt p.1 (v ++ [x.length + 1]) := by
    rcases hvE_p1 with ⟨a, ha⟩
    rw [← ha]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact addrLt_of_append_cons_lt (by omega : x.length < x.length + 1)
  have hlt2 : addrLt (v ++ [x.length + 1]) p.2 := by
    set o := addrLcp p.1 p.2
    rcases ho0_v with ⟨a, ha⟩
    rcases hp1 with ⟨b, hb⟩
    rw [← ha, ← hb]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact addrLt_of_append_cons_lt (by omega : 0 < 1)
  exact inv.ctx_term_barrier p hp_mem v (v ++ [x.length + 1])
    ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr ⟨hz_node, x.length + 1, rfl⟩)
    (Or.inl ⟨hp_cond.1, Ne.symm (hv_not_ctx p hp_mem).1⟩)
    ⟨y[0], by simpa using hy 0 hypos⟩ ⟨hlt1, hlt2⟩

/-- At a terminating linear node (`A → x`), both `leftPending` and `rightPending` are empty. -/
theorem pending_term {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x : List T}
    (hv_not_ctx : ∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v)
    (hnil : x = [] → d.tree.outDegree v = 1 ∧ d.tree.labelAt (v ++ [0]) = some none)
    (hcons : x ≠ [] → d.tree.outDegree v = x.length ∧
      ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k]))) :
    leftPending d v = [] ∧ rightPending d v = [] := by
  have hno_nt_desc : ∀ z, d.tree.IsNonterminalNode z → v <+: z → v ≠ z → False := by
    intro z hz hpre hne
    rcases hpre with ⟨w, hw⟩
    cases w with
    | nil => exact hne (by simpa using hw)
    | cons k ks =>
      have hk_node : d.tree.IsNode (v ++ [k]) :=
        isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩
          (LabeledOrderedTree.isNode_of_isNonterminalNode hz)
      have hterm : d.tree.IsTerminalNode (v ++ [k]) := by
        by_cases hx0 : x = []
        · rcases hnil hx0 with ⟨hdeg, h0⟩
          have hk0 : k = 0 := by have := lt_outDegree_of_isNode_child hk_node; omega
          subst hk0
          exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inr h0)
        · rcases hcons hx0 with ⟨hdeg, hlab⟩
          have hk_lt : k < x.length := hdeg ▸ lt_outDegree_of_isNode_child hk_node
          exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨x[k], hlab k hk_lt⟩)
      have hleaf := inv.term_isLeaf (v ++ [k]) hterm
      have hzk : v ++ [k] = z := by
        by_contra hne'
        exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf
          (LabeledOrderedTree.isNode_of_isNonterminalNode hz) hne'
          ⟨ks, by simpa [List.append_assoc] using hw⟩
      exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hz (hzk ▸ hterm)
  constructor
  · unfold leftPending
    rw [List.filter_eq_nil_iff]
    intro p hp hdec
    have hcond := of_decide_eq_true hdec
    rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, _, B, _, _, _, hB, _⟩
    exact hno_nt_desc p.2 ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B, hB⟩)
      hcond.1 (Ne.symm (hv_not_ctx p hp).2)
  · unfold rightPending
    rw [List.filter_eq_nil_iff]
    intro p hp hdec
    have hcond := of_decide_eq_true hdec
    rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, A, _, _, _, hA, _⟩
    exact hno_nt_desc p.1 ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hA⟩)
      hcond.1 (Ne.symm (hv_not_ctx p hp).1)

/-- Context-dependent left-half transition: when `(v, w) ∈ d.ctxPairs`,
`leftPending d (v ++ [0]) = leftPending d v` and
`rightPending d v = (v, w) :: rightPending d (v ++ [0])`. -/
theorem pending_ctx_left {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v w : TreeAddr} (hp₀ : (v, w) ∈ d.ctxPairs) :
    leftPending d (v ++ [0]) = leftPending d v ∧
      rightPending d v = (v, w) :: rightPending d (v ++ [0]) := by
  rcases inv.ctx_props (v, w) hp₀ with ⟨_, _, _, _, hnp_vw, _, _, _, _, _, _, _, _, hdeg_v, _⟩
  dsimp only at hnp_vw hdeg_v
  have hnot_br : ¬ d.tree.IsBranchingNonterminal v := by
    intro hbr
    rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hbr with ⟨_, h2, _⟩
    omega
  constructor
  · apply filter_eq_filter_of_iff
    intro p hp
    simp only [decide_eq_true_eq]
    rcases inv.ctx_props p hp with ⟨_, _, hn2, _⟩
    rcases addrLcp_ctx_branching inv hp with ⟨hbr_o, _⟩
    have hne_v : p.2 ≠ v := Ne.symm (inv.ctx_slots (v, w) hp₀ p hp).2.2
    constructor
    · rintro ⟨hv0_p2, ho_v0, ho_ne⟩
      exact ⟨(List.prefix_append v [0]).trans hv0_p2,
        prefix_of_prefix_append_singleton ho_v0 ho_ne, fun h => hnot_br (h ▸ hbr_o)⟩
    · rintro ⟨hv_p2, ho_v, _⟩
      rcases hv_p2 with ⟨s, hs⟩
      cases s with
      | nil => exact (hne_v (by simpa using hs.symm)).elim
      | cons k ks =>
        have hk0 : k = 0 := by
          have := lt_outDegree_of_isNode_child
            (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hs⟩ hn2)
          omega
        subst hk0
        exact ⟨⟨ks, by simpa [List.append_assoc] using hs⟩, ho_v.trans (List.prefix_append v [0]),
          fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩
  · apply filter_eq_cons_of_earliest d.ctxPairs (v, w) _ _ inv.ctx_nodup hp₀
    · simp only [decide_eq_true_eq]
      exact ⟨List.prefix_refl v, addrLcp_prefix_left v w,
        fun h => hnp_vw (h ▸ addrLcp_prefix_right v w)⟩
    · simp only [decide_eq_false_iff_not, not_and]
      intro h; have := h.length_le; simp at this; omega
    · intro p hp hne
      simp only [decide_eq_true_eq]
      rcases inv.ctx_props p hp with ⟨hn1, _⟩
      rcases addrLcp_ctx_branching inv hp with ⟨hbr_o, _⟩
      have hne_v : p.1 ≠ v := fun h => hne ((inv.ctx_slots (v, w) hp₀ p hp).1 h.symm).symm
      constructor
      · rintro ⟨hv_p1, ho_v, _⟩
        rcases hv_p1 with ⟨s, hs⟩
        cases s with
        | nil => exact (hne_v (by simpa using hs.symm)).elim
        | cons k ks =>
          have hk0 : k = 0 := by
            have := lt_outDegree_of_isNode_child
              (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hs⟩ hn1)
            omega
          subst hk0
          exact ⟨⟨ks, by simpa [List.append_assoc] using hs⟩, ho_v.trans (List.prefix_append v [0]),
            fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩
      · rintro ⟨hv0_p1, ho_v0, ho_ne⟩
        exact ⟨(List.prefix_append v [0]).trans hv0_p1,
          prefix_of_prefix_append_singleton ho_v0 ho_ne, fun h => hnot_br (h ▸ hbr_o)⟩
    · intro i j hi hj hvi hPj
      by_contra hlt
      push Not at hlt
      have hcond := of_decide_eq_true hPj
      have hchrono := (inv.ctx_chrono j i hlt hi).1
      rw [hvi] at hchrono
      exact hchrono hcond.1

/-- Context-dependent right-half transition: when `(u, v) ∈ d.ctxPairs`,
`rightPending d (v ++ [0]) = rightPending d v` and
`leftPending d v = (u, v) :: leftPending d (v ++ [0])`. -/
theorem pending_ctx_right {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {u v : TreeAddr} (hp₀ : (u, v) ∈ d.ctxPairs) :
    rightPending d (v ++ [0]) = rightPending d v ∧
      leftPending d v = (u, v) :: leftPending d (v ++ [0]) := by
  rcases inv.ctx_props (u, v) hp₀ with ⟨_, _, _, _, _, hnp_vu, _, _, _, _, _, _, _, _, _, hdeg_v, _⟩
  dsimp only at hnp_vu hdeg_v
  have hnot_br : ¬ d.tree.IsBranchingNonterminal v := by
    intro hbr
    rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hbr with ⟨_, h2, _⟩
    omega
  constructor
  · apply filter_eq_filter_of_iff
    intro p hp
    simp only [decide_eq_true_eq]
    rcases inv.ctx_props p hp with ⟨hn1, _⟩
    rcases addrLcp_ctx_branching inv hp with ⟨hbr_o, _⟩
    have hne_v : p.1 ≠ v := (inv.ctx_slots p hp (u, v) hp₀).2.2
    constructor
    · rintro ⟨hv0_p1, ho_v0, ho_ne⟩
      exact ⟨(List.prefix_append v [0]).trans hv0_p1,
        prefix_of_prefix_append_singleton ho_v0 ho_ne, fun h => hnot_br (h ▸ hbr_o)⟩
    · rintro ⟨hv_p1, ho_v, _⟩
      rcases hv_p1 with ⟨s, hs⟩
      cases s with
      | nil => exact (hne_v (by simpa using hs.symm)).elim
      | cons k ks =>
        have hk0 : k = 0 := by
          have := lt_outDegree_of_isNode_child
            (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hs⟩ hn1)
          omega
        subst hk0
        exact ⟨⟨ks, by simpa [List.append_assoc] using hs⟩, ho_v.trans (List.prefix_append v [0]),
          fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩
  · apply filter_eq_cons_of_earliest d.ctxPairs (u, v) _ _ inv.ctx_nodup hp₀
    · simp only [decide_eq_true_eq]
      exact ⟨List.prefix_refl v, addrLcp_prefix_right u v,
        fun h => hnp_vu (h ▸ addrLcp_prefix_left u v)⟩
    · simp only [decide_eq_false_iff_not, not_and]
      intro h; have := h.length_le; simp at this; omega
    · intro p hp hne
      simp only [decide_eq_true_eq]
      rcases inv.ctx_props p hp with ⟨_, _, hn2, _⟩
      rcases addrLcp_ctx_branching inv hp with ⟨hbr_o, _⟩
      have hne_v : p.2 ≠ v := fun h => hne ((inv.ctx_slots (u, v) hp₀ p hp).2.1 h.symm).symm
      constructor
      · rintro ⟨hv_p2, ho_v, _⟩
        rcases hv_p2 with ⟨s, hs⟩
        cases s with
        | nil => exact (hne_v (by simpa using hs.symm)).elim
        | cons k ks =>
          have hk0 : k = 0 := by
            have := lt_outDegree_of_isNode_child
              (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hs⟩ hn2)
            omega
          subst hk0
          exact ⟨⟨ks, by simpa [List.append_assoc] using hs⟩, ho_v.trans (List.prefix_append v [0]),
            fun h => by have := ho_v.length_le; rw [h] at this; simp at this; omega⟩
      · rintro ⟨hv0_p2, ho_v0, ho_ne⟩
        exact ⟨(List.prefix_append v [0]).trans hv0_p2,
          prefix_of_prefix_append_singleton ho_v0 ho_ne, fun h => hnot_br (h ▸ hbr_o)⟩
    · intro i j hi hj hvi hPj
      by_contra hlt
      push Not at hlt
      have hcond := of_decide_eq_true hPj
      have hchrono := (inv.ctx_chrono j i hlt hi).2.2.2
      rw [hvi] at hchrono
      exact hchrono hcond.1

/-! ### Subtree branching counts and frontier decomposition -/

/-- Number of branching nonterminal nodes in the subtree rooted at `v`. -/
def subtreeBranchingCount (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) : ℕ :=
  (t.branchingNodes.filter fun b => decide (v <+: b)).length

theorem subtreeBranchingCount_nil (t : LabeledOrderedTree (Option (Symbol T N))) :
    subtreeBranchingCount t [] = t.branchingDegree := by
  simp [subtreeBranchingCount, LabeledOrderedTree.branchingDegree_eq]

theorem exists_branching_of_pos_subtreeBranchingCount
    {t : LabeledOrderedTree (Option (Symbol T N))} {v : TreeAddr}
    (hpos : 0 < subtreeBranchingCount t v) :
    ∃ b, t.IsBranchingNonterminal b ∧ v <+: b := by
  have hne : t.branchingNodes.filter (fun b => decide (v <+: b)) ≠ [] :=
    List.ne_nil_of_length_pos hpos
  rcases List.exists_mem_of_ne_nil _ hne with ⟨b, hb⟩
  rcases List.mem_filter.mp hb with ⟨hb_br, hpre⟩
  exact ⟨b, (LabeledOrderedTree.mem_branchingNodes_iff t b).mp hb_br, of_decide_eq_true hpre⟩

/-- At a branching node `v`, the subtree branching count splits additively into its two children
plus `1`. -/
theorem subtreeBranchingCount_branch {t : LabeledOrderedTree (Option (Symbol T N))} {v : TreeAddr}
    (hv_br : t.IsBranchingNonterminal v) :
    subtreeBranchingCount t v =
      subtreeBranchingCount t (v ++ [0]) + subtreeBranchingCount t (v ++ [1]) + 1 := by
  rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hv_br with
    ⟨_, hdeg, _, _⟩
  have hpart1 :
      (t.branchingNodes.filter fun b => decide (v <+: b)).length =
        (t.branchingNodes.filter fun b => decide (v <+: b ∧ b ≠ v)).length +
        (t.branchingNodes.filter fun b => decide (b = v)).length := by
    apply filter_length_eq_add_of_partition
    · intro b _
      simp only [decide_eq_true_eq]
      by_cases h : b = v
      · subst h; simp
      · simp [h]
    · intro b _
      simp only [decide_eq_true_eq]; rintro ⟨⟨_, hne⟩, heq⟩; exact hne heq
  have hv_one : (t.branchingNodes.filter fun b => decide (b = v)).length = 1 := by
    have hv_mem : v ∈ t.branchingNodes :=
      (LabeledOrderedTree.mem_branchingNodes_iff t v).mpr hv_br
    have hnodup := t.branchingNodes_nodup
    have hfilt : t.branchingNodes.filter (fun b => decide (b = v)) = [v] := by
      have : ∀ (l : List TreeAddr), l.Nodup → v ∈ l →
          l.filter (fun b => decide (b = v)) = [v] := by
        intro l hl hmem
        induction l with
        | nil => cases hmem
        | cons a as ih =>
          rcases List.nodup_cons.mp hl with ⟨ha, has⟩
          rcases List.mem_cons.mp hmem with rfl | hm
          · simp only [List.filter_cons, decide_true, ↓reduceIte]
            congr 1
            rw [List.filter_eq_nil_iff]
            intro x hx; simp only [decide_eq_true_eq]; exact fun h => ha (h ▸ hx)
          · have hne : a ≠ v := fun h => ha (h ▸ hm)
            simp [hne, ih has hm]
      exact this t.branchingNodes hnodup hv_mem
    rw [hfilt]; rfl
  have hpart2 :
      (t.branchingNodes.filter fun b => decide (v <+: b ∧ b ≠ v)).length =
        (t.branchingNodes.filter fun b => decide (v ++ [0] <+: b)).length +
        (t.branchingNodes.filter fun b => decide (v ++ [1] <+: b)).length := by
    apply filter_length_eq_add_of_partition
    · intro b hb
      have hb_node := LabeledOrderedTree.isNode_of_isNonterminalNode
        ((LabeledOrderedTree.isBranchingNonterminal_iff t b).mp
          ((LabeledOrderedTree.mem_branchingNodes_iff t b).mp hb)).1
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨⟨w, hw⟩, hne⟩
        cases w with
        | nil => exact (hne (by simpa using hw.symm)).elim
        | cons k ks =>
          have hk_lt : k < 2 := hdeg ▸ lt_outDegree_of_isNode_child
            (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩ hb_node)
          by_cases hk0 : k = 0
          · subst hk0; exact Or.inl ⟨ks, by simpa [List.append_assoc] using hw⟩
          · have hk1 : k = 1 := by omega
            subst hk1; exact Or.inr ⟨ks, by simpa [List.append_assoc] using hw⟩
      · rintro (h0 | h1)
        · exact ⟨(List.prefix_append v [0]).trans h0,
            fun h => by have := h0.length_le; rw [h] at this; simp at this; omega⟩
        · exact ⟨(List.prefix_append v [1]).trans h1,
            fun h => by have := h1.length_le; rw [h] at this; simp at this; omega⟩
    · intro b _
      simp only [decide_eq_true_eq]
      rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
      have h1 : v ++ 0 :: a = v ++ 1 :: c := by
        simpa [List.append_assoc] using ha.trans hc.symm
      have := (List.cons.inj (List.append_cancel_left h1)).1
      omega
  unfold subtreeBranchingCount
  omega

/-- At a linear-NT node `v` (`A → x E y`), the subtree branching count equals that of its unique
nonterminal child `v ++ [x.length]`. -/
theorem subtreeBranchingCount_linear_nt {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x y : List T}
    (hdeg : d.tree.outDegree v = x.length + 1 + y.length)
    (hx : ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k])))
    (hy : ∀ (k : ℕ) (hk : k < y.length),
      d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k]))) :
    subtreeBranchingCount d.tree v = subtreeBranchingCount d.tree (v ++ [x.length]) := by
  have hnot_br : ¬ d.tree.IsBranchingNonterminal v := by
    intro hbr
    rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hbr with
      ⟨_, hd2, h0, h1⟩
    by_cases hx0 : x.length = 0
    · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h1
        ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨y[0]'(by omega), by simpa [hx0] using hy 0 (by omega)⟩))
    · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h0
        ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨x[0]'(by omega), hx 0 (by omega)⟩))
  unfold subtreeBranchingCount
  congr 1
  apply filter_eq_filter_of_iff
  intro b hb
  have hb_br := (LabeledOrderedTree.mem_branchingNodes_iff d.tree b).mp hb
  have hb_nt := ((LabeledOrderedTree.isBranchingNonterminal_iff d.tree b).mp hb_br).1
  have hb_node := LabeledOrderedTree.isNode_of_isNonterminalNode hb_nt
  simp only [decide_eq_true_eq]
  constructor
  · intro hpre
    have hne : v ≠ b := fun h => hnot_br (h ▸ hb_br)
    rcases hpre with ⟨w, hw⟩
    cases w with
    | nil => exact (hne (by simpa using hw)).elim
    | cons k ks =>
      have hk_node : d.tree.IsNode (v ++ [k]) :=
        isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩ hb_node
      have hk_lt : k < x.length + 1 + y.length := hdeg ▸ lt_outDegree_of_isNode_child hk_node
      have hk_eq : k = x.length := by
        by_contra hkn
        have hterm : d.tree.IsTerminalNode (v ++ [k]) := by
          rcases lt_or_gt_of_ne hkn with hlt | hgt
          · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨x[k], hx k hlt⟩)
          · have hky : k - (x.length + 1) < y.length := by omega
            have heq : x.length + 1 + (k - (x.length + 1)) = k := by omega
            exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
              (Or.inl ⟨y[k - (x.length + 1)], heq ▸ hy (k - (x.length + 1)) hky⟩)
        have hleaf := inv.term_isLeaf (v ++ [k]) hterm
        have hbk : v ++ [k] = b := by
          by_contra hne'
          exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hb_node hne'
            ⟨ks, by simpa [List.append_assoc] using hw⟩
        exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hb_nt (hbk ▸ hterm)
      subst hk_eq
      exact ⟨ks, by simpa [List.append_assoc] using hw⟩
  · intro hpre
    exact (List.prefix_append v [x.length]).trans hpre

/-- In a slow-branching tree, a linear-NT node with positive subtree branching count emits no
terminals (`x = []` and `y = []`). -/
theorem slowBranching_linear_nt_empty_terminals {d : DerivationTree T N}
    (hslow : d.tree.IsSlowBranching) {v : TreeAddr} {x y : List T}
    (hdeg : d.tree.outDegree v = x.length + 1 + y.length)
    (hx : ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k])))
    (hy : ∀ (k : ℕ) (hk : k < y.length),
      d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k])))
    (hpos : 0 < subtreeBranchingCount d.tree v) : x = [] ∧ y = [] := by
  rcases exists_branching_of_pos_subtreeBranchingCount hpos with ⟨b, hb_br, hv_b⟩
  have hno_t := ((LabeledOrderedTree.isSlowBranching_iff d.tree).mp hslow).2 b hb_br v hv_b
  constructor
  · by_contra hxne
    have hxpos : 0 < x.length := List.length_pos_of_ne_nil hxne
    exact hno_t (v ++ [0])
      ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr
        ⟨isNode_child_of_lt_outDegree (by omega), 0, rfl⟩)
      ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨x[0], hx 0 hxpos⟩))
  · by_contra hyne
    have hypos : 0 < y.length := List.length_pos_of_ne_nil hyne
    exact hno_t (v ++ [x.length + 1])
      ((LabeledOrderedTree.isParentOf_iff _ _ _).mpr
        ⟨isNode_child_of_lt_outDegree (by omega), x.length + 1, rfl⟩)
      ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
        (Or.inl ⟨y[0], by simpa using hy 0 hypos⟩))

/-- At a terminating linear node (`A → x`), the subtree branching count is `0`. -/
theorem subtreeBranchingCount_term {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x : List T}
    (hnil : x = [] → d.tree.outDegree v = 1 ∧ d.tree.labelAt (v ++ [0]) = some none)
    (hcons : x ≠ [] → d.tree.outDegree v = x.length ∧
      ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k]))) :
    subtreeBranchingCount d.tree v = 0 := by
  unfold subtreeBranchingCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro b hb hpre_dec
  have hpre : v <+: b := of_decide_eq_true hpre_dec
  have hb_br := (LabeledOrderedTree.mem_branchingNodes_iff d.tree b).mp hb
  have hb_nt := ((LabeledOrderedTree.isBranchingNonterminal_iff d.tree b).mp hb_br).1
  have hb_node := LabeledOrderedTree.isNode_of_isNonterminalNode hb_nt
  rcases hpre with ⟨w, hw⟩
  cases w with
  | nil =>
    have hbv : b = v := by simpa using hw.symm
    subst hbv
    rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb_br with
      ⟨_, hd2, h0, _⟩
    by_cases hx0 : x = []
    · rcases hnil hx0 with ⟨h1, _⟩; omega
    · rcases hcons hx0 with ⟨hlen, hlab⟩
      exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h0
        ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨x[0]'(by omega), hlab 0 (by omega)⟩))
  | cons k ks =>
    have hk_node : d.tree.IsNode (v ++ [k]) :=
      isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩ hb_node
    have hterm : d.tree.IsTerminalNode (v ++ [k]) := by
      by_cases hx0 : x = []
      · rcases hnil hx0 with ⟨hdeg, h0⟩
        have hk0 : k = 0 := by have := lt_outDegree_of_isNode_child hk_node; omega
        subst hk0
        exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inr h0)
      · rcases hcons hx0 with ⟨hdeg, hlab⟩
        have hk_lt : k < x.length := hdeg ▸ lt_outDegree_of_isNode_child hk_node
        exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨x[k], hlab k hk_lt⟩)
    have hleaf := inv.term_isLeaf (v ++ [k]) hterm
    have hbk : v ++ [k] = b := by
      by_contra hne
      exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hb_node hne
        ⟨ks, by simpa [List.append_assoc] using hw⟩
    exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hb_nt (hbk ▸ hterm)

/-- At any unary node (`outDegree v = 1`), the subtree branching count equals that of its unique
child `v ++ [0]`. -/
theorem subtreeBranchingCount_unary {t : LabeledOrderedTree (Option (Symbol T N))} {v : TreeAddr}
    (hdeg : t.outDegree v = 1) :
    subtreeBranchingCount t v = subtreeBranchingCount t (v ++ [0]) := by
  have hnot_br : ¬ t.IsBranchingNonterminal v := by
    intro hbr
    rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hbr with ⟨_, h2, _⟩
    omega
  unfold subtreeBranchingCount
  congr 1
  apply filter_eq_filter_of_iff
  intro b hb
  have hb_br := (LabeledOrderedTree.mem_branchingNodes_iff t b).mp hb
  have hb_node := LabeledOrderedTree.isNode_of_isNonterminalNode
    ((LabeledOrderedTree.isBranchingNonterminal_iff t b).mp hb_br).1
  simp only [decide_eq_true_eq]
  constructor
  · intro hpre
    have hne : v ≠ b := fun h => hnot_br (h ▸ hb_br)
    rcases hpre with ⟨w, hw⟩
    cases w with
    | nil => exact (hne (by simpa using hw)).elim
    | cons k ks =>
      have hk0 : k = 0 := by
        have := lt_outDegree_of_isNode_child
          (isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hw⟩ hb_node)
        omega
      subst hk0
      exact ⟨ks, by simpa [List.append_assoc] using hw⟩
  · intro hpre
    exact (List.prefix_append v [0]).trans hpre

/-! ### Subtree frontier decomposition -/

/-- Frontier of the subtree at `v`, or `[]` if `v` is not a node. -/
def subtreeFrontier (t : LabeledOrderedTree (Option (Symbol T N))) (v : TreeAddr) :
    List (Symbol T N) :=
  (t.subtreeAt v).map LabeledOrderedTree.frontier |>.getD []

theorem subtreeFrontier_nil (t : LabeledOrderedTree (Option (Symbol T N))) :
    subtreeFrontier t [] = t.frontier := by
  simp [subtreeFrontier, LabeledOrderedTree.subtreeAt_nil]

theorem subtreeFrontier_eq_flatMap_children {t : LabeledOrderedTree (Option (Symbol T N))}
    {v : TreeAddr} (hv_pos : 0 < t.outDegree v) :
    subtreeFrontier t v =
      (List.range (t.outDegree v)).flatMap fun k => subtreeFrontier t (v ++ [k]) := by
  rw [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff] at hv_pos
  unfold subtreeFrontier
  cases hs : t.subtreeAt v with
  | none => simp [hs] at hv_pos
  | some s =>
    cases s with
    | node a cs =>
      simp only [hs, Option.map_some, LabeledOrderedTree.children_node,
        Option.getD_some] at hv_pos ⊢
      cases cs with
      | nil => simp at hv_pos
      | cons c rest =>
        rw [LabeledOrderedTree.frontier_node_cons]
        have hdeg : t.outDegree v = (c :: rest).length := by
          simp [LabeledOrderedTree.outDegree_iff, LabeledOrderedTree.childrenAt_iff, hs,
            LabeledOrderedTree.children_node]
        rw [hdeg]
        have hch : ∀ (k : ℕ) (hk : k < (c :: rest).length),
            ((t.subtreeAt (v ++ [k])).map LabeledOrderedTree.frontier).getD [] =
              (c :: rest)[k].frontier := by
          intro k hk
          rw [LabeledOrderedTree.subtreeAt_append, hs, Option.bind_some,
            LabeledOrderedTree.subtreeAt_cons, List.getElem?_eq_getElem hk, Option.bind_some,
            LabeledOrderedTree.subtreeAt_nil, Option.map_some, Option.getD_some]
        have hflat : ∀ (l : List (LabeledOrderedTree (Option (Symbol T N))))
            (f : ℕ → List (Symbol T N)),
            (∀ k (hk : k < l.length), f k = l[k].frontier) →
            l.flatMap LabeledOrderedTree.frontier = (List.range l.length).flatMap f := by
          intro l f hf
          induction l generalizing f with
          | nil => simp
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_cons, List.range_succ_eq_map,
              List.flatMap_map]
            rw [hf 0 (Nat.zero_lt_succ _)]
            congr 1
            exact ih (fun k => f (k + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
        exact hflat (c :: rest) _ hch

theorem subtreeFrontier_of_terminal_leaf {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {a : T}
    (hlab : d.tree.labelAt v = some (some (.terminal a))) :
    subtreeFrontier d.tree v = [.terminal a] := by
  have hleaf :=
    inv.term_isLeaf v ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨a, hlab⟩))
  rcases (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hleaf with ⟨l, hl⟩
  rw [LabeledOrderedTree.labelAt_iff, hl, Option.map_some, LabeledOrderedTree.label_node] at hlab
  have hl_eq : l = some (.terminal a) := Option.some.inj hlab
  subst hl_eq
  simp [subtreeFrontier, hl, LabeledOrderedTree.frontier_node_nil_some]

theorem subtreeFrontier_of_eps_leaf {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr}
    (hlab : d.tree.labelAt v = some none) :
    subtreeFrontier d.tree v = [] := by
  have hleaf := inv.term_isLeaf v ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inr hlab))
  rcases (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hleaf with ⟨l, hl⟩
  rw [LabeledOrderedTree.labelAt_iff, hl, Option.map_some, LabeledOrderedTree.label_node] at hlab
  have hl_eq : l = none := Option.some.inj hlab
  subst hl_eq
  simp [subtreeFrontier, hl, LabeledOrderedTree.frontier_node_nil_none]

theorem subtreeFrontier_branch {t : LabeledOrderedTree (Option (Symbol T N))} {v : TreeAddr}
    (hdeg : t.outDegree v = 2) :
    subtreeFrontier t v = subtreeFrontier t (v ++ [0]) ++ subtreeFrontier t (v ++ [1]) := by
  rw [subtreeFrontier_eq_flatMap_children (by omega), hdeg]
  simp [List.range_succ]

theorem subtreeFrontier_unary {t : LabeledOrderedTree (Option (Symbol T N))} {v : TreeAddr}
    (hdeg : t.outDegree v = 1) :
    subtreeFrontier t v = subtreeFrontier t (v ++ [0]) := by
  rw [subtreeFrontier_eq_flatMap_children (by omega), hdeg]
  simp [List.range_succ]

theorem subtreeFrontier_linear_nt {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x y : List T}
    (hdeg : d.tree.outDegree v = x.length + 1 + y.length)
    (hx : ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k])))
    (hy : ∀ (k : ℕ) (hk : k < y.length),
      d.tree.labelAt (v ++ [x.length + 1 + k]) = some (some (.terminal y[k]))) :
    subtreeFrontier d.tree v =
      x.map Symbol.terminal ++ subtreeFrontier d.tree (v ++ [x.length]) ++
        y.map Symbol.terminal := by
  rw [subtreeFrontier_eq_flatMap_children (by omega), hdeg, List.range_add, List.flatMap_append,
    List.range_add, List.flatMap_append]
  have h1 : (List.range x.length).flatMap (fun k => subtreeFrontier d.tree (v ++ [k])) =
      x.map Symbol.terminal := by
    have hgo : ∀ (n : ℕ) (hn : n ≤ x.length),
        (List.range n).flatMap (fun k => subtreeFrontier d.tree (v ++ [k])) =
          (x.take n).map Symbol.terminal := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton,
          subtreeFrontier_of_terminal_leaf inv (hx m (by omega)),
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton]
    simpa using hgo x.length le_rfl
  have h2 : (List.range 1).flatMap (fun k => subtreeFrontier d.tree (v ++ [x.length + k])) =
      subtreeFrontier d.tree (v ++ [x.length]) := by
    simp [List.range_succ]
  have h3 : (List.range y.length).flatMap
      (fun k => subtreeFrontier d.tree (v ++ [x.length + 1 + k])) = y.map Symbol.terminal := by
    have hgo : ∀ (n : ℕ) (hn : n ≤ y.length),
        (List.range n).flatMap (fun k => subtreeFrontier d.tree (v ++ [x.length + 1 + k])) =
          (y.take n).map Symbol.terminal := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton,
          subtreeFrontier_of_terminal_leaf inv (hy m (by omega)),
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton]
    simpa using hgo y.length le_rfl
  simp only [List.flatMap_map]
  rw [h1, h2, h3]

theorem subtreeFrontier_term {G : GeneralGrammar T N} {d : DerivationTree T N}
    (inv : TreeInv G d) {v : TreeAddr} {x : List T}
    (hnil : x = [] → d.tree.outDegree v = 1 ∧ d.tree.labelAt (v ++ [0]) = some none)
    (hcons : x ≠ [] → d.tree.outDegree v = x.length ∧
      ∀ (k : ℕ) (hk : k < x.length), d.tree.labelAt (v ++ [k]) = some (some (.terminal x[k]))) :
    subtreeFrontier d.tree v = x.map Symbol.terminal := by
  by_cases hx0 : x = []
  · subst hx0
    rcases hnil rfl with ⟨hdeg, h0⟩
    rw [subtreeFrontier_unary hdeg, subtreeFrontier_of_eps_leaf inv h0]; rfl
  · rcases hcons hx0 with ⟨hdeg, hlab⟩
    rw [subtreeFrontier_eq_flatMap_children (by
      rw [hdeg]; exact List.length_pos_of_ne_nil hx0), hdeg]
    have hgo : ∀ (n : ℕ) (hn : n ≤ x.length),
        (List.range n).flatMap (fun k => subtreeFrontier d.tree (v ++ [k])) =
          (x.take n).map Symbol.terminal := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton,
          subtreeFrontier_of_terminal_leaf inv (hlab m (by omega)),
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton]
    simpa using hgo x.length le_rfl

/-- Strict size decrease from a node to any of its children (for well-founded induction on
subtrees). -/
theorem subtreeAt_child_sizeOf_lt {L : Type u} [SizeOf L] {t s c : LabeledOrderedTree L}
    {v : TreeAddr} {k : ℕ}
    (hs : t.subtreeAt v = some s) (hc : t.subtreeAt (v ++ [k]) = some c) :
    sizeOf c < sizeOf s := by
  rw [LabeledOrderedTree.subtreeAt_append, hs, Option.bind_some] at hc
  cases s with
  | node a cs =>
    simp only [LabeledOrderedTree.subtreeAt_cons] at hc
    cases hget : cs[k]? with
    | none => simp [hget] at hc
    | some ch =>
      simp only [hget, Option.bind_some, LabeledOrderedTree.subtreeAt_nil,
        Option.some.injEq] at hc
      have hmem : ch ∈ cs := List.mem_of_getElem? hget
      have h1 := List.sizeOf_lt_of_mem hmem
      have h2 := LabeledOrderedTree.node.sizeOf_spec a cs
      subst hc
      omega

end Papers.arxiv_2409_06972
