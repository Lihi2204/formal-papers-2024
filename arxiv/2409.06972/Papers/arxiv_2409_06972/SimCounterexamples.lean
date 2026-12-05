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

public import Papers.arxiv_2409_06972.Pumping

/-!
# Counterexamples for `paperSimGrammar`, Claim 2, Claim 4, Fixed-`k`, and Empty-Word Discrepancies

This module provides public, `sorry`-free counterexample theorems under standard Lean axioms
covering:

1. **Construction `G'` (`main.tex:684-703`), Claim 2 (`\label{pre:GG:sup:kL}`, L787–806), and
   Claim 4 (`\label{GG:kLin}`, L874–877):**
   `claim2_and_paperSim_counterexample` and `claim4_counterexample` exhibit a propagating left
   linear core general grammar `paperSimBugG` with `L(G) = {[c, d]}`, branching degree `1`, and
   `u = 1`, whose literal unguarded simulation `paperSimGrammar paperSimBugG 1` generates
   `[c, b, d] ∉ L(G)` (refuting `L(G') ⊆ L(G)` and Claim 2) and fails `IsKLinear k` for every `k`
   (refuting Claim 4).
2. **Fixed-`k` off-by-one in Theorems 1 and 2 (`\label{th:L:kL}`, L670–681; `\label{th:L:kL:P}`,
   L898–904):**
   `theorem1_and_2_fixedK_counterexample` shows that `langL2 = {a^m b^m c^n d^n | m, n ≥ 1}` has
   a propagating linear core CFG whose every word admits a slow-branching derivation tree of exact
   degree `1` with `u = 0`, yet `¬ IsKLinearLanguage 1 langL2`.
3. **Empty-word exclusion in Theorems 2 and 4 (`\label{th:L:kL:P}`, L898–904; `\label{th:L:R:P}`,
   L928–934):**
   `theorem2_emptyWord_counterexample` and `theorem4_emptyWord_counterexample` show that `{[]}` is
   both `1`-linear and regular, yet no propagating linear core general grammar generates `{[]}`.
-/

public section

namespace Papers.arxiv_2409_06972

/-! ### 1. Counterexample to literal `G'` (`paperSimGrammar`), Claim 2, and Claim 4 -/

/-- Terminal alphabet `{b, c, d}` for the `paperSimGrammar` / Claim 2 / Claim 4 counterexample. -/
inductive PaperSimT : Type
  | tb | tc | td
  deriving DecidableEq

/-- `PaperSimT` is finite (`3` symbols). -/
instance instFintypePaperSimT : Fintype PaperSimT where
  elems := {.tb, .tc, .td}
  complete := fun x => by cases x <;> simp

/-- Nonterminal alphabet `{S, A, B, C, D}` for `paperSimBugG`. -/
inductive PaperSimN : Type
  | psS | psA | psB | psC | psD
  deriving DecidableEq

/-- `PaperSimN` is finite (`5` symbols). -/
instance instFintypePaperSimN : Fintype PaperSimN where
  elems := {.psS, .psA, .psB, .psC, .psD}
  complete := fun x => by cases x <;> simp

private def psRuleBr : GeneralRule PaperSimT PaperSimN :=
  ⟨[.nonterminal .psS], [.nonterminal .psA, .nonterminal .psB], ⟨.psS, by simp⟩⟩

private def psRuleLoop : GeneralRule PaperSimT PaperSimN :=
  ⟨[.nonterminal .psB], [.terminal .tb, .nonterminal .psB], ⟨.psB, by simp⟩⟩

private def psRuleCtx : GeneralRule PaperSimT PaperSimN :=
  ⟨[.nonterminal .psA, .nonterminal .psB], [.nonterminal .psC, .nonterminal .psD],
    ⟨.psA, by simp⟩⟩

private def psRuleC : GeneralRule PaperSimT PaperSimN :=
  ⟨[.nonterminal .psC], [.terminal .tc], ⟨.psC, by simp⟩⟩

private def psRuleD : GeneralRule PaperSimT PaperSimN :=
  ⟨[.nonterminal .psD], [.terminal .td], ⟨.psD, by simp⟩⟩

/-- Propagating left linear core general grammar with rules `S → A B`, `B → b B`, `A B → C D`,
`C → c`, `D → d`. Its language is `{[c, d]}`, yet its unguarded simulation `paperSimGrammar G 1`
generates `[c, b, d]`. -/
noncomputable def paperSimBugG : GeneralGrammar PaperSimT PaperSimN where
  initial := .psS
  rules := by classical exact {psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD}

/-- `paperSimBugG` is a propagating left linear core general grammar. -/
theorem paperSimBugG_isLeftLinearCore_and_propagating :
    paperSimBugG.IsLeftLinearCore ∧ paperSimBugG.IsPropagating := by
  classical
  constructor
  · rw [GeneralGrammar.isLeftLinearCore_iff]
    intro r hr
    simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact GeneralRule.isLeftLinearCore_iff.mpr
        (Or.inr (Or.inl (GeneralRule.isBranching_iff.mpr ⟨.psS, .psA, .psB, rfl, rfl⟩)))
    · exact GeneralRule.isLeftLinearCore_iff.mpr
        (Or.inr (Or.inr (GeneralRule.isRightLinearRule_iff.mpr
          ⟨.psB, [.tb], some .psB, rfl, rfl⟩)))
    · exact GeneralRule.isLeftLinearCore_iff.mpr
        (Or.inl (GeneralRule.isBinaryNonCF_iff.mpr ⟨.psA, .psB, .psC, .psD, rfl, rfl⟩))
    · exact GeneralRule.isLeftLinearCore_iff.mpr
        (Or.inr (Or.inr (GeneralRule.isRightLinearRule_iff.mpr ⟨.psC, [.tc], none, rfl, rfl⟩)))
    · exact GeneralRule.isLeftLinearCore_iff.mpr
        (Or.inr (Or.inr (GeneralRule.isRightLinearRule_iff.mpr ⟨.psD, [.td], none, rfl, rfl⟩)))
  · rw [GeneralGrammar.isPropagating_iff]
    intro r hr
    simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [GeneralRule.isPropagating_iff, psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD]

private def psInv (u : List (Symbol PaperSimT PaperSimN)) : Prop :=
  u = [.nonterminal .psS] ∨
  (∃ n : ℕ, u = [.nonterminal .psA] ++ List.replicate n (.terminal .tb) ++ [.nonterminal .psB]) ∨
  u = [.nonterminal .psC, .nonterminal .psD] ∨
  u = [.terminal .tc, .nonterminal .psD] ∨
  u = [.nonterminal .psC, .terminal .td] ∨
  u = [.terminal .tc, .terminal .td]

private theorem ps_derives_inv {u : List (Symbol PaperSimT PaperSimN)}
    (hd : paperSimBugG.Derives [.nonterminal .psS] u) : psInv u := by
  classical
  rcases (GeneralGrammar.derives_iff_exists_derivesN _ _ _).mp hd with ⟨steps, hdn⟩
  clear hd
  induction steps generalizing u with
  | zero =>
    cases hdn
    exact Or.inl rfl
  | succ m ih =>
    cases hdn
    rename_i v hdm hstep
    specialize ih hdm
    rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, heq, rfl⟩
    simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
    have hnot_mem : ∀ (X : PaperSimN), Symbol.nonterminal X ∈ r.lhs →
        Symbol.nonterminal X ∈ p ++ r.lhs ++ q := fun X hX =>
      List.mem_append_left q (List.mem_append_right p hX)
    rcases ih with h | ⟨n, h⟩ | h | h | h | h
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      · have hlen := congrArg List.length (h.symm.trans heq)
        simp only [psRuleBr, List.length_append, List.length_singleton] at hlen
        have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp; subst hq
        exact Or.inr (Or.inl ⟨0, by simp [psRuleBr]⟩)
      · have hm := hnot_mem .psB (by simp [psRuleLoop]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psA (by simp [psRuleCtx]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psC (by simp [psRuleC]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psD (by simp [psRuleD]); rw [← heq, h] at hm; simp at hm
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      · have hm := hnot_mem .psS (by simp [psRuleBr]); rw [← heq, h] at hm
        simp [List.mem_replicate] at hm
      · have hq0 : q = [] := by
          cases q with
          | nil => rfl
          | cons s qs =>
            exfalso
            have h1 := h.symm.trans heq
            have hlen := congrArg List.length h1
            simp only [psRuleLoop, List.length_append, List.length_replicate,
              List.length_cons, List.length_nil] at hlen
            have hget := congrArg (·[p.length]?) h1
            simp only [psRuleLoop] at hget
            rw [List.append_assoc p [Symbol.nonterminal .psB],
              List.getElem?_append_right le_rfl, Nat.sub_self] at hget
            simp only [List.singleton_append, List.getElem?_cons_zero] at hget
            have hlt : p.length < 1 + n := by omega
            rw [List.getElem?_append_left (by simp; omega)] at hget
            cases hp0 : p.length with
            | zero => simp [hp0] at hget
            | succ k =>
              simp only [hp0, List.getElem?_cons_succ, List.getElem?_replicate] at hget
              split_ifs at hget; simp at hget
        subst hq0
        have hp_eq : p = [.nonterminal .psA] ++ List.replicate n (.terminal .tb) := by
          have h1 := h.symm.trans heq
          simp only [psRuleLoop, List.append_nil] at h1
          exact (List.append_inj_left' h1 rfl).symm
        rw [hp_eq]
        refine Or.inr (Or.inl ⟨n + 1, ?_⟩)
        simp only [psRuleLoop, List.append_nil, List.replicate_succ', List.append_assoc]
        rfl
      · have h1 := h.symm.trans heq
        have hp0 : p = [] := by
          cases p with
          | nil => rfl
          | cons s ps =>
            exfalso
            have hget := congrArg (·[(s :: ps).length]?) h1
            rw [List.append_assoc (s :: ps) psRuleCtx.lhs q,
              List.getElem?_append_right le_rfl, Nat.sub_self] at hget
            simp only [psRuleCtx, List.cons_append, List.getElem?_cons_zero] at hget
            have hlen := congrArg List.length h1
            simp only [psRuleCtx, List.length_append, List.length_replicate,
              List.length_cons, List.length_nil] at hlen
            have hk_lt : ps.length < n := by omega
            simp only [List.length_cons, List.getElem?_cons_succ, List.nil_append] at hget
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
            simp [hk_lt] at hget
        subst hp0
        simp only [psRuleCtx, List.nil_append, List.cons_append] at h1
        have htail := (List.cons.inj h1).2
        cases n with
        | zero =>
          simp only [List.replicate_zero, List.nil_append] at htail
          have hq0 : q = [] := (List.cons.inj htail).2.symm
          subst hq0
          exact Or.inr (Or.inr (Or.inl (by simp [psRuleCtx])))
        | succ n' =>
          simp only [List.replicate_succ, List.cons_append] at htail
          cases (List.cons.inj htail).1
      · have hm := hnot_mem .psC (by simp [psRuleC]); rw [← heq, h] at hm
        simp [List.mem_replicate] at hm
      · have hm := hnot_mem .psD (by simp [psRuleD]); rw [← heq, h] at hm
        simp [List.mem_replicate] at hm
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      · have hm := hnot_mem .psS (by simp [psRuleBr]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psB (by simp [psRuleLoop]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psA (by simp [psRuleCtx]); rw [← heq, h] at hm; simp at hm
      · have h1 := h.symm.trans heq
        cases p with
        | nil =>
          simp only [psRuleC, List.nil_append, List.singleton_append] at h1
          have hq : q = [.nonterminal .psD] := (List.cons.inj h1).2.symm
          subst hq; exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [psRuleC]))))
        | cons s ps =>
          cases ps with
          | nil =>
            simp only [psRuleC, List.cons_append] at h1
            cases (List.cons.inj (List.cons.inj h1).2).1
          | cons s2 ps2 =>
            have hlen := congrArg List.length h1
            simp only [psRuleC, List.length_append, List.length_cons] at hlen; omega
      · have h1 := h.symm.trans heq
        cases p with
        | nil =>
          simp only [psRuleD, List.nil_append, List.singleton_append] at h1
          cases (List.cons.inj h1).1
        | cons s ps =>
          cases ps with
          | nil =>
            simp only [psRuleD, List.cons_append] at h1
            have hs : s = .nonterminal .psC := (List.cons.inj h1).1.symm
            have hq : q = [] := (List.cons.inj (List.cons.inj h1).2).2.symm
            subst hs; subst hq
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [psRuleD])))))
          | cons s2 ps2 =>
            have hlen := congrArg List.length h1
            simp only [psRuleD, List.length_append, List.length_cons] at hlen; omega
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      · have hm := hnot_mem .psS (by simp [psRuleBr]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psB (by simp [psRuleLoop]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psA (by simp [psRuleCtx]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psC (by simp [psRuleC]); rw [← heq, h] at hm; simp at hm
      · have h1 := h.symm.trans heq
        cases p with
        | nil =>
          simp only [psRuleD, List.nil_append, List.singleton_append] at h1
          cases (List.cons.inj h1).1
        | cons s ps =>
          cases ps with
          | nil =>
            simp only [psRuleD, List.cons_append] at h1
            have hs : s = .terminal .tc := (List.cons.inj h1).1.symm
            have hq : q = [] := (List.cons.inj (List.cons.inj h1).2).2.symm
            subst hs; subst hq
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [psRuleD])))))
          | cons s2 ps2 =>
            have hlen := congrArg List.length h1
            simp only [psRuleD, List.length_append, List.length_cons] at hlen; omega
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      · have hm := hnot_mem .psS (by simp [psRuleBr]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psB (by simp [psRuleLoop]); rw [← heq, h] at hm; simp at hm
      · have hm := hnot_mem .psA (by simp [psRuleCtx]); rw [← heq, h] at hm; simp at hm
      · have h1 := h.symm.trans heq
        cases p with
        | nil =>
          simp only [psRuleC, List.nil_append, List.singleton_append] at h1
          have hq : q = [.terminal .td] := (List.cons.inj h1).2.symm
          subst hq
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [psRuleC])))))
        | cons s ps =>
          cases ps with
          | nil =>
            simp only [psRuleC, List.cons_append] at h1
            cases (List.cons.inj (List.cons.inj h1).2).1
          | cons s2 ps2 =>
            have hlen := congrArg List.length h1
            simp only [psRuleC, List.length_append, List.length_cons] at hlen; omega
      · have hm := hnot_mem .psD (by simp [psRuleD]); rw [← heq, h] at hm; simp at hm
    · rcases r.lhs_has_nonterminal with ⟨M, hM⟩
      have hm := hnot_mem M hM; rw [← heq, h] at hm; simp at hm

/-- The language of `paperSimBugG` is the singleton `{[c, d]}`. -/
theorem paperSimBugG_language :
    paperSimBugG.language = ({[.tc, .td]} : Language PaperSimT) := by
  classical
  ext w
  change w ∈ paperSimBugG.language ↔ w = [.tc, .td]
  constructor
  · intro hw
    have hinv := ps_derives_inv ((GeneralGrammar.mem_language_iff _ _).mp hw)
    rcases hinv with h | ⟨n, h⟩ | h | h | h | h
    · exfalso
      have hm : Symbol.nonterminal PaperSimN.psS ∈ w.map Symbol.terminal := by rw [h]; simp
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
    · exfalso
      have hm : Symbol.nonterminal PaperSimN.psA ∈ w.map Symbol.terminal := by rw [h]; simp
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
    · exfalso
      have hm : Symbol.nonterminal PaperSimN.psC ∈ w.map Symbol.terminal := by rw [h]; simp
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
    · exfalso
      have hm : Symbol.nonterminal PaperSimN.psD ∈ w.map Symbol.terminal := by rw [h]; simp
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
    · exfalso
      have hm : Symbol.nonterminal PaperSimN.psC ∈ w.map Symbol.terminal := by rw [h]; simp
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
    · have hmap : w.map (Symbol.terminal (N := PaperSimN)) =
          ([PaperSimT.tc, .td]).map Symbol.terminal := h
      exact List.map_injective_iff.mpr (fun _ _ h' => Symbol.terminal.inj h') hmap
  · rintro rfl
    rw [GeneralGrammar.mem_language_iff]
    have h1 : paperSimBugG.Produces [.nonterminal .psS] [.nonterminal .psA, .nonterminal .psB] :=
      GeneralGrammar.produces_iff.mpr
        ⟨psRuleBr, by simp [paperSimBugG],
          GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [psRuleBr], by simp [psRuleBr]⟩⟩
    have h2 : paperSimBugG.Produces [.nonterminal .psA, .nonterminal .psB]
        [.nonterminal .psC, .nonterminal .psD] :=
      GeneralGrammar.produces_iff.mpr
        ⟨psRuleCtx, by simp [paperSimBugG],
          GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [psRuleCtx], by simp [psRuleCtx]⟩⟩
    have h3 : paperSimBugG.Produces [.nonterminal .psC, .nonterminal .psD]
        [.terminal .tc, .nonterminal .psD] :=
      GeneralGrammar.produces_iff.mpr
        ⟨psRuleC, by simp [paperSimBugG],
          GeneralRule.rewrites_iff.mpr
            ⟨[], [.nonterminal .psD], by simp [psRuleC], by simp [psRuleC]⟩⟩
    have h4 : paperSimBugG.Produces [.terminal .tc, .nonterminal .psD]
        [.terminal .tc, .terminal .td] :=
      GeneralGrammar.produces_iff.mpr
        ⟨psRuleD, by simp [paperSimBugG],
          GeneralRule.rewrites_iff.mpr
            ⟨[.terminal .tc], [], by simp [psRuleD], by simp [psRuleD]⟩⟩
    exact (((h1.derives.trans h2.derives).trans h3.derives).trans h4.derives)

private theorem ps_binary_rule_eq {r : GeneralRule PaperSimT PaperSimN}
    (hr : r ∈ paperSimBugG.rules) {A' B' C' D' : PaperSimN}
    (hl : r.lhs = [.nonterminal A', .nonterminal B'])
    (hrhs : r.rhs = [.nonterminal C', .nonterminal D']) :
    A' = .psA ∧ B' = .psB ∧ C' = .psC ∧ D' = .psD := by
  classical
  simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp [psRuleBr] at hl
  · simp [psRuleLoop] at hl
  · exact ⟨Symbol.nonterminal.inj (List.cons.inj hl.symm).1,
      Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hl.symm).2).1,
      Symbol.nonterminal.inj (List.cons.inj hrhs.symm).1,
      Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hrhs.symm).2).1⟩
  · simp [psRuleC] at hl
  · simp [psRuleD] at hl

/-- Every word `w ∈ paperSimBugG.language` admits a slow-branching derivation tree of exact degree
`1` satisfying Conditions (1) and (2) with bound `u = 1`. -/
theorem paperSimBugG_tree_properties :
    ∀ w ∈ paperSimBugG.language, ∃ d : DerivationTree PaperSimT PaperSimN,
      IsDerivationTree paperSimBugG (.nonterminal paperSimBugG.initial) d ∧
      d.frontier = w.map Symbol.terminal ∧
      d.tree.IsSlowBranchingOfDegree 1 ∧
      d.CtxBoundOnNeighboring 1 ∧
      d.CtxOnlyOnNeighboring := by
  classical
  have ⟨hllc, hprop⟩ := paperSimBugG_isLeftLinearCore_and_propagating
  have hlc := hllc.isLinearCore
  intro w hw
  have hw_eq : w = [.tc, .td] := by rw [paperSimBugG_language] at hw; exact hw
  subst hw_eq
  rcases (mem_language_iff_exists_derivationTree hlc [.tc, .td]).mp hw with ⟨d, hd, hfront⟩
  have hfront' : d.tree.frontier = ([PaperSimT.tc, .td]).map Symbol.terminal :=
    (DerivationTree.frontier_eq d).symm.trans hfront
  have inv : TreeInv paperSimBugG d := treeInv_of_isDerivationTree hlc hd
  have honly : d.CtxOnlyOnNeighboring := propagating_ctxOnlyOnNeighboring inv hprop
  have hroot_lab : d.tree.labelAt [] = some (some (.nonterminal .psS)) :=
    isDerivationTree_root_label hd
  have hroot_node : d.tree.IsNode [] :=
    LabeledOrderedTree.isNode_of_isNonterminalNode
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.psS, hroot_lab⟩)
  have hroot_nl : ¬ d.tree.IsLeaf [] :=
    not_isLeaf_of_isNonterminalNode_of_terminal_frontier hfront'
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.psS, hroot_lab⟩)
  have hroot_br : d.tree.outDegree [] = 2 ∧
      d.tree.labelAt [0] = some (some (.nonterminal .psA)) ∧
      d.tree.labelAt [1] = some (some (.nonterminal .psB)) := by
    rcases (nodeRuleAt_iff paperSimBugG d [] .psS).mp
        (inv.node_rule [] .psS hroot_node hroot_nl hroot_lab) with
      ⟨_, B₁, C₁, hdeg, h0, h1, r, hr, hrl, hrr⟩ |
      ⟨_, _, _, _, _, _, _, _, r, hr, hrl, _⟩ |
      ⟨_, _, _, _, r, hr, hrl, _⟩ |
      ⟨hctx, _, _, _⟩
    · simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · have hB : B₁ = .psA := Symbol.nonterminal.inj (List.cons.inj hrr.symm).1
        have hC : C₁ = .psB := Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hrr.symm).2).1
        exact ⟨hdeg, by simpa [hB] using h0, by simpa [hC] using h1⟩
      · simp [psRuleLoop] at hrl
      · simp [psRuleCtx] at hrl
      · simp [psRuleC] at hrl
      · simp [psRuleD] at hrl
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rename_i x y E _ _ _ _ hrr
        let isNT : Symbol PaperSimT PaperSimN → Bool
          | .terminal _ => false
          | .nonterminal _ => true
        have hfilt : (psRuleBr.rhs.filter isNT).length ≤ 1 := by
          rw [hrr, List.filter_append, List.filter_append, List.length_append, List.length_append]
          have hx' : (x.map (Symbol.terminal (N := PaperSimN)) |>.filter isNT) = [] := by
            rw [List.filter_eq_nil_iff]; intro s hs'
            rcases List.mem_map.mp hs' with ⟨_, _, rfl⟩; simp [isNT]
          have hy' : (y.map (Symbol.terminal (N := PaperSimN)) |>.filter isNT) = [] := by
            rw [List.filter_eq_nil_iff]; intro s hs'
            rcases List.mem_map.mp hs' with ⟨_, _, rfl⟩; simp [isNT]
          rw [hx', hy']; simp [isNT]
        simp [psRuleBr, isNT] at hfilt
      all_goals simp [psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rename_i x _ _ hrr
        have hm : Symbol.nonterminal PaperSimN.psA ∈ x.map Symbol.terminal := by
          rw [← hrr]; simp [psRuleBr]
        rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
      all_goals simp [psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
    · exfalso
      rcases hctx with ⟨v, hp⟩ | ⟨u, hp⟩
      · rcases (inv.ctx_props ([], v) hp).2.2.2.2.2.2.2 with
          ⟨A', _, _, _, hA', _, _, _, _, _, r, hr, hrl, hrr⟩
        have hA := (ps_binary_rule_eq hr hrl hrr).1
        rw [hroot_lab, hA] at hA'; cases hA'
      · rcases (inv.ctx_props (u, []) hp).2.2.2.2.2.2.2 with
          ⟨_, B', _, _, _, hB', _, _, _, _, r, hr, hrl, hrr⟩
        have hB := (ps_binary_rule_eq hr hrl hrr).2.1
        rw [hroot_lab, hB] at hB'; cases hB'
  rcases hroot_br with ⟨hdeg_r, hlab0, hlab1⟩
  have hbr_root : d.tree.IsBranchingNonterminal [] :=
    (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
      ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.psS, hroot_lab⟩, hdeg_r,
       (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.psA, by simpa using hlab0⟩,
       (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.psB, by simpa using hlab1⟩⟩
  have h0_node := LabeledOrderedTree.isNode_of_isNonterminalNode
    ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psA, hlab0⟩)
  have h0_nl : ¬ d.tree.IsLeaf [0] :=
    not_isLeaf_of_isNonterminalNode_of_terminal_frontier hfront'
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psA, hlab0⟩)
  have h0_ctx : d.tree.outDegree [0] = 1 ∧
      d.tree.labelAt [0, 0] = some (some (.nonterminal .psC)) := by
    rcases (nodeRuleAt_iff paperSimBugG d [0] .psA).mp
        (inv.node_rule [0] .psA h0_node h0_nl hlab0) with
      ⟨_, _, _, _, _, _, r, hr, hrl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, r, hr, hrl, _⟩ |
      ⟨_, _, _, _, r, hr, hrl, _⟩ |
      ⟨hctx, hdeg0, _, _⟩
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
    · rcases hctx with ⟨v, hp⟩ | ⟨u, hp⟩
      · rcases (inv.ctx_props ([0], v) hp).2.2.2.2.2.2.2 with
          ⟨_, _, C', _, _, _, _, hC', _, _, r, hr, hrl, hrr⟩
        have hC := (ps_binary_rule_eq hr hrl hrr).2.2.1
        exact ⟨hdeg0, by simpa [hC] using hC'⟩
      · exfalso
        rcases (inv.ctx_props (u, [0]) hp).2.2.2.2.2.2.2 with
          ⟨_, B', _, _, _, hB', _, _, _, _, r, hr, hrl, hrr⟩
        have hB := (ps_binary_rule_eq hr hrl hrr).2.1
        rw [hlab0, hB] at hB'; cases hB'
  have h00_node := LabeledOrderedTree.isNode_of_isNonterminalNode
    ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psC, h0_ctx.2⟩)
  have h00_nl : ¬ d.tree.IsLeaf [0, 0] :=
    not_isLeaf_of_isNonterminalNode_of_terminal_frontier hfront'
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psC, h0_ctx.2⟩)
  have h00_term : d.tree.outDegree [0, 0] = 1 ∧
      d.tree.labelAt [0, 0, 0] = some (some (.terminal .tc)) ∧
      subtreeBranchingCount d.tree [0, 0] = 0 := by
    rcases (nodeRuleAt_iff paperSimBugG d [0, 0] .psC).mp
        (inv.node_rule [0, 0] .psC h00_node h00_nl h0_ctx.2) with
      ⟨_, _, _, _, _, _, r, hr, hrl, hrr⟩ |
      ⟨_, _, _, E', _, _, _, _, r, hr, hrl, hrr⟩ |
      ⟨_, x, hnil, hcons, r, hr, hrl, hrr⟩ |
      ⟨hctx, _, _, _⟩
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl hrr
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
      have hm : Symbol.nonterminal E' ∈ psRuleC.rhs := by rw [hrr]; simp
      simp [psRuleC] at hm
    · simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp [psRuleBr] at hrl
      · simp [psRuleLoop] at hrl
      · simp [psRuleCtx] at hrl
      · have hx : x = [.tc] := by simpa [psRuleC] using hrr.symm
        subst hx
        rcases hcons (by decide) with ⟨hd1, hl0⟩
        exact ⟨hd1, by simpa using hl0 0 (by simp),
          subtreeBranchingCount_term inv hnil hcons⟩
      · simp [psRuleD] at hrl
    · exfalso
      rcases hctx with ⟨v, hp⟩ | ⟨u, hp⟩
      · rcases (inv.ctx_props ([0, 0], v) hp).2.2.2.2.2.2.2 with
          ⟨A', _, _, _, hA', _, _, _, _, _, r, hr, hrl, hrr⟩
        have hA := (ps_binary_rule_eq hr hrl hrr).1
        rw [h0_ctx.2, hA] at hA'; cases hA'
      · rcases (inv.ctx_props (u, [0, 0]) hp).2.2.2.2.2.2.2 with
          ⟨_, B', _, _, _, hB', _, _, _, _, r, hr, hrl, hrr⟩
        have hB := (ps_binary_rule_eq hr hrl hrr).2.1
        rw [h0_ctx.2, hB] at hB'; cases hB'
  have h1_node := LabeledOrderedTree.isNode_of_isNonterminalNode
    ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psB, hlab1⟩)
  have h1_nl : ¬ d.tree.IsLeaf [1] :=
    not_isLeaf_of_isNonterminalNode_of_terminal_frontier hfront'
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psB, hlab1⟩)
  have h1_ctx : d.tree.outDegree [1] = 1 ∧
      d.tree.labelAt [1, 0] = some (some (.nonterminal .psD)) := by
    rcases (nodeRuleAt_iff paperSimBugG d [1] .psB).mp
        (inv.node_rule [1] .psB h1_node h1_nl hlab1) with
      ⟨_, _, _, _, _, _, r, hr, hrl, hrr⟩ |
      ⟨_, x, y, _, hdeg1, hx1, _, hy1, r, hr, hrl, hrr⟩ |
      ⟨_, x, _, _, r, hr, hrl, hrr⟩ |
      ⟨hctx, hdeg1, _, _⟩
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl hrr
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp [psRuleBr] at hrl
      · have hfr : subtreeFrontier d.tree [1] =
            x.map Symbol.terminal ++ subtreeFrontier d.tree ([1] ++ [x.length]) ++
              y.map Symbol.terminal := subtreeFrontier_linear_nt inv hdeg1 hx1 hy1
        have hroot_fr : d.tree.frontier =
            subtreeFrontier d.tree [0] ++ subtreeFrontier d.tree [1] := by
          rw [← subtreeFrontier_nil, subtreeFrontier_branch hdeg_r]; rfl
        have hb_in : Symbol.terminal PaperSimT.tb ∈ psRuleLoop.rhs := by simp [psRuleLoop]
        rw [hrr] at hb_in
        have hb_xy : PaperSimT.tb ∈ x ∨ PaperSimT.tb ∈ y := by
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hb_in
          rcases hb_in with (⟨t, ht, hteq⟩ | hc) | ⟨t, ht, hteq⟩
          · exact Or.inl ((Symbol.terminal.inj hteq) ▸ ht)
          · cases hc
          · exact Or.inr ((Symbol.terminal.inj hteq) ▸ ht)
        have hb_front : Symbol.terminal PaperSimT.tb ∈ d.tree.frontier := by
          rw [hroot_fr, hfr]
          rcases hb_xy with hbx | hby
          · exact List.mem_append_right _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_map.mpr ⟨.tb, hbx, rfl⟩)))
          · exact List.mem_append_right _ (List.mem_append_right _
              (List.mem_map.mpr ⟨.tb, hby, rfl⟩))
        rw [hfront'] at hb_front
        simp at hb_front
      · simp [psRuleCtx] at hrl
      · simp [psRuleC] at hrl
      · simp [psRuleD] at hrl
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
      have hm : Symbol.nonterminal PaperSimN.psB ∈ x.map Symbol.terminal := by
        rw [← hrr]; simp [psRuleLoop]
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
    · rcases hctx with ⟨v, hp⟩ | ⟨u, hp⟩
      · exfalso
        rcases (inv.ctx_props ([1], v) hp).2.2.2.2.2.2.2 with
          ⟨A', _, _, _, hA', _, _, _, _, _, r, hr, hrl, hrr⟩
        have hA := (ps_binary_rule_eq hr hrl hrr).1
        rw [hlab1, hA] at hA'; cases hA'
      · rcases (inv.ctx_props (u, [1]) hp).2.2.2.2.2.2.2 with
          ⟨_, _, _, D', _, _, _, _, _, hD', r, hr, hrl, hrr⟩
        have hD := (ps_binary_rule_eq hr hrl hrr).2.2.2
        exact ⟨hdeg1, by simpa [hD] using hD'⟩
  have h10_node := LabeledOrderedTree.isNode_of_isNonterminalNode
    ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psD, h1_ctx.2⟩)
  have h10_nl : ¬ d.tree.IsLeaf [1, 0] :=
    not_isLeaf_of_isNonterminalNode_of_terminal_frontier hfront'
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psD, h1_ctx.2⟩)
  have h10_term : d.tree.outDegree [1, 0] = 1 ∧
      d.tree.labelAt [1, 0, 0] = some (some (.terminal .td)) ∧
      subtreeBranchingCount d.tree [1, 0] = 0 := by
    rcases (nodeRuleAt_iff paperSimBugG d [1, 0] .psD).mp
        (inv.node_rule [1, 0] .psD h10_node h10_nl h1_ctx.2) with
      ⟨_, _, _, _, _, _, r, hr, hrl, hrr⟩ |
      ⟨_, _, _, E', _, _, _, _, r, hr, hrl, hrr⟩ |
      ⟨_, x, hnil, hcons, r, hr, hrl, hrr⟩ |
      ⟨hctx, _, _, _⟩
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl hrr
    · exfalso; simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [psRuleBr, psRuleLoop, psRuleCtx, psRuleC, psRuleD] at hrl
      have hm : Symbol.nonterminal E' ∈ psRuleD.rhs := by rw [hrr]; simp
      simp [psRuleD] at hm
    · simp only [paperSimBugG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp [psRuleBr] at hrl
      · simp [psRuleLoop] at hrl
      · simp [psRuleCtx] at hrl
      · simp [psRuleC] at hrl
      · have hx : x = [.td] := by simpa [psRuleD] using hrr.symm
        subst hx
        rcases hcons (by decide) with ⟨hd1, hl0⟩
        exact ⟨hd1, by simpa using hl0 0 (by simp),
          subtreeBranchingCount_term inv hnil hcons⟩
    · exfalso
      rcases hctx with ⟨v, hp⟩ | ⟨u, hp⟩
      · rcases (inv.ctx_props ([1, 0], v) hp).2.2.2.2.2.2.2 with
          ⟨A', _, _, _, hA', _, _, _, _, _, r, hr, hrl, hrr⟩
        have hA := (ps_binary_rule_eq hr hrl hrr).1
        rw [h1_ctx.2, hA] at hA'; cases hA'
      · rcases (inv.ctx_props (u, [1, 0]) hp).2.2.2.2.2.2.2 with
          ⟨_, B', _, _, _, hB', _, _, _, _, r, hr, hrl, hrr⟩
        have hB := (ps_binary_rule_eq hr hrl hrr).2.1
        rw [h1_ctx.2, hB] at hB'; cases hB'
  have hdeg_one : d.tree.branchingDegree = 1 := by
    rw [← subtreeBranchingCount_nil, subtreeBranchingCount_branch hbr_root]
    have h0_cnt : subtreeBranchingCount d.tree [0] = 0 := by
      rw [subtreeBranchingCount_unary h0_ctx.1]; exact h00_term.2.2
    have h1_cnt : subtreeBranchingCount d.tree [1] = 0 := by
      rw [subtreeBranchingCount_unary h1_ctx.1]; exact h10_term.2.2
    simp [h0_cnt, h1_cnt]
  have hslow : d.tree.IsSlowBranchingOfDegree 1 := by
    rw [LabeledOrderedTree.isSlowBranchingOfDegree_iff, LabeledOrderedTree.isSlowBranching_iff,
      LabeledOrderedTree.isAltSlowBranching_iff]
    refine ⟨⟨fun α β _ => ?_, fun b hb u hu c hpc hct => ?_⟩, hdeg_one⟩
    · have hle := List.length_filter_le (fun v => decide (v ∈ α ∨ v ∈ β)) d.tree.branchingNodes
      rw [← LabeledOrderedTree.branchingDegree_eq, hdeg_one] at hle
      omega
    · have hb_eq : b = [] := by
        have hmem_b := (LabeledOrderedTree.mem_branchingNodes_iff _ _).mpr hb
        have hmem_r := (LabeledOrderedTree.mem_branchingNodes_iff _ _).mpr hbr_root
        have hlen1 : d.tree.branchingNodes.length = 1 := by
          rw [← LabeledOrderedTree.branchingDegree_eq]; exact hdeg_one
        rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
        rw [hx, List.mem_singleton] at hmem_b hmem_r
        exact hmem_b.trans hmem_r.symm
      subst hb_eq
      have hu_eq : u = [] := List.prefix_nil.mp hu
      subst hu_eq
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpc with ⟨hc_node, k, rfl⟩
      have hk_lt : k < 2 := hdeg_r ▸ lt_outDegree_of_isNode_child hc_node
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psA, by simpa using hlab0⟩)
          hct
      · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨PaperSimN.psB, by simpa using hlab1⟩)
          hct
  have hunique_A : ∀ v, d.tree.IsNode v → d.tree.labelAt v = some (some (.nonterminal .psA)) →
      v = [0] := by
    intro v hv hlv
    cases v with
    | nil => rw [hroot_lab] at hlv; cases hlv
    | cons k rest =>
      have hk_lt : k < 2 := hdeg_r ▸ lt_outDegree_of_isNode_child
        (isNode_of_prefix ⟨rest, rfl⟩ hv)
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · cases rest with
        | nil => rfl
        | cons k2 rest2 =>
          have hk2_0 : k2 = 0 := by
            have := lt_outDegree_of_isNode_child (v := [0]) (k := k2)
              (isNode_of_prefix ⟨rest2, rfl⟩ hv)
            omega
          subst hk2_0
          cases rest2 with
          | nil => rw [h0_ctx.2] at hlv; cases hlv
          | cons k3 rest3 =>
            have hk3_0 : k3 = 0 := by
              have := lt_outDegree_of_isNode_child (v := [0, 0]) (k := k3)
                (isNode_of_prefix ⟨rest3, rfl⟩ hv)
              omega
            subst hk3_0
            have hleaf := inv.term_isLeaf [0, 0, 0]
              ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
                (Or.inl ⟨PaperSimT.tc, h00_term.2.1⟩))
            cases rest3 with
            | nil => rw [h00_term.2.1] at hlv; cases hlv
            | cons k4 rest4 =>
              exact (LabeledOrderedTree.not_prefix_of_isLeaf hleaf hv
                (by simp) ⟨k4 :: rest4, rfl⟩).elim
      · cases rest with
        | nil => rw [hlab1] at hlv; cases hlv
        | cons k2 rest2 =>
          have hk2_0 : k2 = 0 := by
            have := lt_outDegree_of_isNode_child (v := [1]) (k := k2)
              (isNode_of_prefix ⟨rest2, rfl⟩ hv)
            omega
          subst hk2_0
          cases rest2 with
          | nil => rw [h1_ctx.2] at hlv; cases hlv
          | cons k3 rest3 =>
            have hk3_0 : k3 = 0 := by
              have := lt_outDegree_of_isNode_child (v := [1, 0]) (k := k3)
                (isNode_of_prefix ⟨rest3, rfl⟩ hv)
              omega
            subst hk3_0
            have hleaf := inv.term_isLeaf [1, 0, 0]
              ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
                (Or.inl ⟨PaperSimT.td, h10_term.2.1⟩))
            cases rest3 with
            | nil => rw [h10_term.2.1] at hlv; cases hlv
            | cons k4 rest4 =>
              exact (LabeledOrderedTree.not_prefix_of_isLeaf hleaf hv
                (by simp) ⟨k4 :: rest4, rfl⟩).elim
  have hctx_le1 : d.ctxPairs.length ≤ 1 := by
    cases hc : d.ctxPairs with
    | nil => simp
    | cons p₁ rest =>
      cases rest with
      | nil => simp
      | cons p₂ rest2 =>
        exfalso
        have hp1_mem : p₁ ∈ d.ctxPairs := by rw [hc]; simp
        have hp2_mem : p₂ ∈ d.ctxPairs := by rw [hc]; simp
        have h_isA : ∀ p ∈ d.ctxPairs, p.1 = [0] := by
          intro p hp_mem
          have hp := inv.ctx_props p hp_mem
          rcases hp.2.2.2.2.2.2.2 with ⟨A', _, _, _, hA', _, _, _, _, _, r, hr, hrl, hrr⟩
          have hA := (ps_binary_rule_eq hr hrl hrr).1
          exact hunique_A p.1 hp.1 (hA ▸ hA')
        have heq_p : p₁ = p₂ :=
          (inv.ctx_slots p₁ hp1_mem p₂ hp2_mem).1
            ((h_isA p₁ hp1_mem).trans (h_isA p₂ hp2_mem).symm)
        have hnd := inv.ctx_nodup
        rw [hc] at hnd
        exact (List.nodup_cons.mp hnd).1 (heq_p ▸ List.mem_cons_self)
  have hbound : d.CtxBoundOnNeighboring 1 := by
    rw [DerivationTree.ctxBoundOnNeighboring_iff]
    intro α β _
    exact (List.length_filter_le _ _).trans hctx_le1
  exact ⟨d, hd, hfront, hslow, hbound, honly⟩

/-- **Counterexample to literal `G'` (`main.tex:684-703`) and Claim 2 (`\label{pre:GG:sup:kL}`,
`main.tex:787-806`):** `paperSimBugG` is a propagating left linear core general grammar whose
language is `{[c, d]}` and whose every word has a degree-`1` slow-branching derivation tree with
context bound `u = 1`, yet `[c, b, d]` is generated by `paperSimGrammar paperSimBugG 1`, is NOT in
`paperSimBugG.language`, and admits NO synchronized `PaperSyncStep` derivation (refuting Claim 2
and `L(G') ⊆ L(G)`). -/
theorem claim2_and_paperSim_counterexample :
    paperSimBugG.IsLeftLinearCore ∧ paperSimBugG.IsPropagating ∧
    ([PaperSimT.tc, .tb, .td] ∈ (paperSimGrammar paperSimBugG 1).language) ∧
    ([PaperSimT.tc, .tb, .td] ∉ paperSimBugG.language) ∧
    ¬ Relation.ReflTransGen (PaperSyncStep paperSimBugG 1)
        [.nonterminal (paperSimBugG.initial, [], [])]
        (([PaperSimT.tc, .tb, .td]).map Symbol.terminal) := by
  classical
  have ⟨hllc, hprop⟩ := paperSimBugG_isLeftLinearCore_and_propagating
  have hnot_in : [PaperSimT.tc, .tb, .td] ∉ paperSimBugG.language := by
    rw [paperSimBugG_language]
    intro h
    change [PaperSimT.tc, .tb, .td] = [.tc, .td] at h
    cases h
  have hnil_ctx : ([] : List (GeneralRule PaperSimT PaperSimN)) ∈ ctxLists paperSimBugG 1 := by
    rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le 1, by simp⟩
  have hctx_mem : [psRuleCtx] ∈ ctxLists paperSimBugG 1 := by
    rw [mem_ctxLists_iff]
    refine ⟨le_rfl, fun q hq => ?_⟩
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨by simp [paperSimBugG],
      GeneralRule.isBinaryNonCF_iff.mpr
        ⟨PaperSimN.psA, PaperSimN.psB, PaperSimN.psC, PaperSimN.psD, rfl, rfl⟩⟩
  have hstep1 : (paperSimGrammar paperSimBugG 1).Produces
      [.nonterminal (.psS, [], [])]
      [.nonterminal (.psA, [], [psRuleCtx]), .nonterminal (.psB, [psRuleCtx], [])] := by
    have hr := paperSimGrammar_rule_branch (G := paperSimBugG) (u := 1)
      (r₀ := psRuleBr) (by simp [paperSimBugG]) (A := .psS) (B := .psA) (C := .psB)
      rfl rfl hnil_ctx hnil_ctx hctx_mem
    exact GeneralGrammar.produces_iff.mpr
      ⟨_, hr, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
  have hstep2 : (paperSimGrammar paperSimBugG 1).Produces
      [.nonterminal (.psA, [], [psRuleCtx]), .nonterminal (.psB, [psRuleCtx], [])]
      [.nonterminal (.psA, [], [psRuleCtx]), .terminal .tb,
       .nonterminal (.psB, [psRuleCtx], [])] := by
    have hr := paperSimGrammar_rule_linear (G := paperSimBugG) (u := 1)
      (r₀ := psRuleLoop) (by simp [paperSimBugG]) (A := .psB) (E := .psB) (x := [.tb]) (y := [])
      rfl (by simp [psRuleLoop]) hctx_mem hnil_ctx
    exact GeneralGrammar.produces_iff.mpr
      ⟨_, hr, GeneralRule.rewrites_iff.mpr
        ⟨[.nonterminal (.psA, [], [psRuleCtx])], [], by simp, by simp⟩⟩
  have hstep3 : (paperSimGrammar paperSimBugG 1).Produces
      [.nonterminal (.psA, [], [psRuleCtx]), .terminal .tb,
       .nonterminal (.psB, [psRuleCtx], [])]
      [.nonterminal (.psC, [], []), .terminal .tb,
       .nonterminal (.psB, [psRuleCtx], [])] := by
    have hr := paperSimGrammar_rule_ctx_left (G := paperSimBugG) (u := 1)
      (p := psRuleCtx) (A := .psA) (B := .psB) (C := .psC) (D := .psD)
      (by simp [paperSimBugG]) rfl rfl hnil_ctx hctx_mem
    exact GeneralGrammar.produces_iff.mpr
      ⟨_, hr, GeneralRule.rewrites_iff.mpr
        ⟨[], [.terminal .tb, .nonterminal (.psB, [psRuleCtx], [])], by simp, by simp⟩⟩
  have hstep4 : (paperSimGrammar paperSimBugG 1).Produces
      [.nonterminal (.psC, [], []), .terminal .tb, .nonterminal (.psB, [psRuleCtx], [])]
      [.nonterminal (.psC, [], []), .terminal .tb, .nonterminal (.psD, [], [])] := by
    have hr := paperSimGrammar_rule_ctx_right (G := paperSimBugG) (u := 1)
      (p := psRuleCtx) (A := .psA) (B := .psB) (C := .psC) (D := .psD)
      (by simp [paperSimBugG]) rfl rfl hnil_ctx hctx_mem
    exact GeneralGrammar.produces_iff.mpr
      ⟨_, hr, GeneralRule.rewrites_iff.mpr
        ⟨[.nonterminal (.psC, [], []), .terminal .tb], [], by simp, by simp⟩⟩
  have hstep5 : (paperSimGrammar paperSimBugG 1).Produces
      [.nonterminal (.psC, [], []), .terminal .tb, .nonterminal (.psD, [], [])]
      [.terminal .tc, .terminal .tb, .nonterminal (.psD, [], [])] := by
    have hr := paperSimGrammar_rule_term (G := paperSimBugG) (u := 1)
      (r₀ := psRuleC) (by simp [paperSimBugG]) (A := .psC) (x := [.tc]) rfl rfl
    exact GeneralGrammar.produces_iff.mpr
      ⟨_, hr, GeneralRule.rewrites_iff.mpr
        ⟨[], [.terminal .tb, .nonterminal (.psD, [], [])], by simp, by simp⟩⟩
  have hstep6 : (paperSimGrammar paperSimBugG 1).Produces
      [.terminal .tc, .terminal .tb, .nonterminal (.psD, [], [])]
      [.terminal .tc, .terminal .tb, .terminal .td] := by
    have hr := paperSimGrammar_rule_term (G := paperSimBugG) (u := 1)
      (r₀ := psRuleD) (by simp [paperSimBugG]) (A := .psD) (x := [.td]) rfl rfl
    exact GeneralGrammar.produces_iff.mpr
      ⟨_, hr, GeneralRule.rewrites_iff.mpr
        ⟨[.terminal .tc, .terminal .tb], [], by simp, by simp⟩⟩
  have hmem_sim : [PaperSimT.tc, .tb, .td] ∈ (paperSimGrammar paperSimBugG 1).language := by
    rw [GeneralGrammar.mem_language_iff, paperSimGrammar_initial]
    exact (((((hstep1.derives.trans hstep2.derives).trans hstep3.derives).trans
      hstep4.derives).trans hstep5.derives).trans hstep6.derives)
  have hno_sync : ¬ Relation.ReflTransGen (PaperSyncStep paperSimBugG 1)
      [.nonterminal (paperSimBugG.initial, [], [])]
      (([PaperSimT.tc, .tb, .td]).map Symbol.terminal) := by
    intro hsync
    have hproj := claim3_paperSim_sound hsync
    have hmap : (([PaperSimT.tc, .tb, .td]).map Symbol.terminal).map
        (paperHom (N := PaperSimN)) = ([PaperSimT.tc, .tb, .td]).map Symbol.terminal := by
      simp [paperHom_terminal]
    rw [hmap] at hproj
    exact hnot_in ((GeneralGrammar.mem_language_iff _ _).mpr hproj)
  exact ⟨hllc, hprop, hmem_sim, hnot_in, hno_sync⟩

/-- **Counterexample to Claim 4 (`\label{GG:kLin}`, `main.tex:874-877`):** The literal simulation
grammar `paperSimGrammar paperSimBugG 1` contains branching productions from non-initial
nonterminals (e.g. `(S, [psRuleCtx], []) → (A, [psRuleCtx], []) (B, [], [])`), and therefore is
not `k`-linear for any `k : ℕ`. -/
theorem claim4_counterexample (k : ℕ) :
    ¬ (paperSimGrammar paperSimBugG 1).IsKLinear k := by
  classical
  intro hk
  have hnil_ctx : ([] : List (GeneralRule PaperSimT PaperSimN)) ∈ ctxLists paperSimBugG 1 := by
    rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le 1, by simp⟩
  have hctx_mem : [psRuleCtx] ∈ ctxLists paperSimBugG 1 := by
    rw [mem_ctxLists_iff]
    refine ⟨le_rfl, fun q hq => ?_⟩
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨by simp [paperSimBugG],
      GeneralRule.isBinaryNonCF_iff.mpr
        ⟨PaperSimN.psA, PaperSimN.psB, PaperSimN.psC, PaperSimN.psD, rfl, rfl⟩⟩
  have hr := paperSimGrammar_rule_branch (G := paperSimBugG) (u := 1)
    (r₀ := psRuleBr) (by simp [paperSimBugG]) (A := .psS) (B := .psA) (C := .psB)
    rfl rfl hctx_mem hnil_ctx hnil_ctx
  rcases (GeneralGrammar.isKLinear_iff.mp hk) _ hr with
    ⟨_, x, _, _, hrhs⟩ | ⟨_, _, x, y, _, _, _, hrhs⟩ | ⟨_, _, _, hl, _⟩
  · dsimp only at hrhs
    have hm : Symbol.nonterminal ((PaperSimN.psA, [psRuleCtx], []) : SimNT PaperSimT PaperSimN) ∈
        x.map Symbol.terminal := by rw [← hrhs]; simp
    rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
  · dsimp only at hrhs
    let isNT : Symbol PaperSimT (SimNT PaperSimT PaperSimN) → Bool
      | .terminal _ => false
      | .nonterminal _ => true
    have hfilt : (([Symbol.nonterminal (PaperSimN.psA, [psRuleCtx], []),
        .nonterminal (.psB, [], [])]).filter isNT).length ≤ 1 := by
      rw [hrhs, List.filter_append, List.filter_append, List.length_append, List.length_append]
      have hx : (x.map (Symbol.terminal (N := SimNT PaperSimT PaperSimN)) |>.filter isNT) = [] := by
        rw [List.filter_eq_nil_iff]; intro s hs
        rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; simp [isNT]
      have hy : (y.map (Symbol.terminal (N := SimNT PaperSimT PaperSimN)) |>.filter isNT) = [] := by
        rw [List.filter_eq_nil_iff]; intro s hs
        rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; simp [isNT]
      rw [hx, hy]; simp [isNT]
    simp [isNT] at hfilt
  · rw [paperSimGrammar_initial] at hl
    have := Symbol.nonterminal.inj (List.cons.inj hl).1
    simp at this

/-! ### 2. Fixed-`k` off-by-one counterexample for Theorems 1 and 2 -/

/-- Nonterminals `{A, B}` for the linear core component grammar of `langL2`. -/
inductive L2LinN : Type
  | l2A | l2B
  deriving DecidableEq

/-- `L2LinN` is finite (`2` symbols). -/
instance instFintypeL2LinN : Fintype L2LinN where
  elems := {.l2A, .l2B}
  complete := fun x => by cases x <;> simp

private def l2LinR1 : GeneralRule FourT L2LinN :=
  ⟨[.nonterminal .l2A], [.terminal .a, .nonterminal .l2A, .terminal .b], ⟨.l2A, by simp⟩⟩

private def l2LinR2 : GeneralRule FourT L2LinN :=
  ⟨[.nonterminal .l2A], [.terminal .a, .terminal .b], ⟨.l2A, by simp⟩⟩

private def l2LinR3 : GeneralRule FourT L2LinN :=
  ⟨[.nonterminal .l2B], [.terminal .c, .nonterminal .l2B, .terminal .d], ⟨.l2B, by simp⟩⟩

private def l2LinR4 : GeneralRule FourT L2LinN :=
  ⟨[.nonterminal .l2B], [.terminal .c, .terminal .d], ⟨.l2B, by simp⟩⟩

private noncomputable def l2LinG : GeneralGrammar FourT L2LinN where
  initial := .l2A
  rules := by classical exact {l2LinR1, l2LinR2, l2LinR3, l2LinR4}

private theorem l2LinG_isLinear_and_propagating :
    l2LinG.IsLinear ∧ l2LinG.IsPropagating := by
  classical
  constructor
  · rw [GeneralGrammar.isLinear_iff]
    intro r hr
    simp only [l2LinG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact GeneralRule.isLinearRule_iff.mpr ⟨.l2A, [.a], [.b], some .l2A, rfl, rfl⟩
    · exact GeneralRule.isLinearRule_iff.mpr ⟨.l2A, [.a, .b], [], none, rfl, rfl⟩
    · exact GeneralRule.isLinearRule_iff.mpr ⟨.l2B, [.c], [.d], some .l2B, rfl, rfl⟩
    · exact GeneralRule.isLinearRule_iff.mpr ⟨.l2B, [.c, .d], [], none, rfl, rfl⟩
  · rw [GeneralGrammar.isPropagating_iff]
    intro r hr
    simp only [l2LinG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [GeneralRule.isPropagating_iff, l2LinR1, l2LinR2, l2LinR3, l2LinR4]

private theorem l2LinG_derives_iff :
    (∀ w : List FourT, l2LinG.Derives [.nonterminal .l2A] (w.map Symbol.terminal) ↔
      ∃ m : ℕ, 1 ≤ m ∧ w = List.replicate m FourT.a ++ List.replicate m FourT.b) ∧
    (∀ w : List FourT, l2LinG.Derives [.nonterminal .l2B] (w.map Symbol.terminal) ↔
      ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n FourT.c ++ List.replicate n FourT.d) := by
  classical
  have hcf : l2LinG.IsContextFree := by
    rw [GeneralGrammar.isContextFree_iff]
    intro r hr
    rcases GeneralRule.isLinearRule_iff.mp
        ((GeneralGrammar.isLinear_iff).mp l2LinG_isLinear_and_propagating.1 r hr) with
      ⟨A, _, _, _, hl, _⟩
    exact GeneralRule.isContextFree_iff.mpr ⟨A, hl⟩
  have hsound : ∀ X w, l2LinG.Derives [.nonterminal X] (w.map Symbol.terminal) →
      match X with
      | .l2A => ∃ m : ℕ, 1 ≤ m ∧ w = List.replicate m FourT.a ++ List.replicate m FourT.b
      | .l2B => ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n FourT.c ++ List.replicate n FourT.d := by
    apply cf_derives_terminal_ind l2LinG hcf
    intro r hr X hl subs hlen hmatch
    simp only [l2LinG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have hX : X = .l2A := Symbol.nonterminal.inj (List.cons.inj hl.symm).1
      subst hX
      rcases List.length_eq_three.mp hlen with ⟨s0, s1, s2, rfl⟩
      have h0 : s0 = [.a] := hmatch 0 (by simp [l2LinR1])
      have h1 : ∃ m : ℕ, 1 ≤ m ∧ s1 = List.replicate m .a ++ List.replicate m .b :=
        hmatch 1 (by simp [l2LinR1])
      have h2 : s2 = [.b] := hmatch 2 (by simp [l2LinR1])
      rcases h1 with ⟨m, hm, rfl⟩
      refine ⟨m + 1, by omega, ?_⟩
      rw [List.replicate_succ (n := m) (a := FourT.a),
        List.replicate_succ' (n := m) (a := FourT.b)]
      simp [h0, h2, List.append_assoc]
    · have hX : X = .l2A := Symbol.nonterminal.inj (List.cons.inj hl.symm).1
      subst hX
      rcases List.length_eq_two.mp hlen with ⟨s0, s1, rfl⟩
      have h0 : s0 = [.a] := hmatch 0 (by simp [l2LinR2])
      have h1 : s1 = [.b] := hmatch 1 (by simp [l2LinR2])
      exact ⟨1, le_rfl, by simp [h0, h1]⟩
    · have hX : X = .l2B := Symbol.nonterminal.inj (List.cons.inj hl.symm).1
      subst hX
      rcases List.length_eq_three.mp hlen with ⟨s0, s1, s2, rfl⟩
      have h0 : s0 = [.c] := hmatch 0 (by simp [l2LinR3])
      have h1 : ∃ n : ℕ, 1 ≤ n ∧ s1 = List.replicate n .c ++ List.replicate n .d :=
        hmatch 1 (by simp [l2LinR3])
      have h2 : s2 = [.d] := hmatch 2 (by simp [l2LinR3])
      rcases h1 with ⟨n, hn, rfl⟩
      refine ⟨n + 1, by omega, ?_⟩
      rw [List.replicate_succ (n := n) (a := FourT.c),
        List.replicate_succ' (n := n) (a := FourT.d)]
      simp [h0, h2, List.append_assoc]
    · have hX : X = .l2B := Symbol.nonterminal.inj (List.cons.inj hl.symm).1
      subst hX
      rcases List.length_eq_two.mp hlen with ⟨s0, s1, rfl⟩
      have h0 : s0 = [.c] := hmatch 0 (by simp [l2LinR4])
      have h1 : s1 = [.d] := hmatch 1 (by simp [l2LinR4])
      exact ⟨1, le_rfl, by simp [h0, h1]⟩
  have hcompA : ∀ m : ℕ, 1 ≤ m →
      l2LinG.Derives [.nonterminal .l2A]
        ((List.replicate m FourT.a ++ List.replicate m FourT.b).map Symbol.terminal) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      cases m' with
      | zero =>
        exact (GeneralGrammar.produces_iff.mpr
          ⟨l2LinR2, by simp [l2LinG],
            GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [l2LinR2], by simp [l2LinR2]⟩⟩).derives
      | succ k =>
        have hstep : l2LinG.Derives [.nonterminal .l2A]
            [.terminal .a, .nonterminal .l2A, .terminal .b] :=
          (GeneralGrammar.produces_iff.mpr
            ⟨l2LinR1, by simp [l2LinG],
              GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [l2LinR1], by simp [l2LinR1]⟩⟩).derives
        have hmid := ((ih (by omega)).append_right [.terminal .b]).append_left [.terminal .a]
        rw [List.replicate_succ (n := k + 1) (a := FourT.a),
          List.replicate_succ' (n := k + 1) (a := FourT.b)]
        simpa [List.map_append, List.append_assoc] using hstep.trans hmid
  have hcompB : ∀ n : ℕ, 1 ≤ n →
      l2LinG.Derives [.nonterminal .l2B]
        ((List.replicate n FourT.c ++ List.replicate n FourT.d).map Symbol.terminal) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n' ih =>
      cases n' with
      | zero =>
        exact (GeneralGrammar.produces_iff.mpr
          ⟨l2LinR4, by simp [l2LinG],
            GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [l2LinR4], by simp [l2LinR4]⟩⟩).derives
      | succ k =>
        have hstep : l2LinG.Derives [.nonterminal .l2B]
            [.terminal .c, .nonterminal .l2B, .terminal .d] :=
          (GeneralGrammar.produces_iff.mpr
            ⟨l2LinR3, by simp [l2LinG],
              GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [l2LinR3], by simp [l2LinR3]⟩⟩).derives
        have hmid := ((ih (by omega)).append_right [.terminal .d]).append_left [.terminal .c]
        rw [List.replicate_succ (n := k + 1) (a := FourT.c),
          List.replicate_succ' (n := k + 1) (a := FourT.d)]
        simpa [List.map_append, List.append_assoc] using hstep.trans hmid
  exact ⟨fun w => ⟨hsound .l2A w, fun ⟨m, hm, hw⟩ => hw ▸ hcompA m hm⟩,
         fun w => ⟨hsound .l2B w, fun ⟨n, hn, hw⟩ => hw ▸ hcompB n hn⟩⟩

/-- **Fixed-`k` off-by-one counterexample for Theorems 1 and 2 (`\label{th:L:kL}`, L670–681;
`\label{th:L:kL:P}`, L898–904):** `langL2 = {a^m b^m c^n d^n | m, n ≥ 1}` is generated by a
propagating linear core general grammar whose every word admits a slow-branching derivation tree of
exact degree `k = 1` satisfying Conditions (1) and (2) with `u = 0`, yet `langL2` is not
`1`-linear (it is `2`-linear, witnessing the `k + 1` shift). -/
theorem theorem1_and_2_fixedK_counterexample :
    (∃ (N : Type) (G : GeneralGrammar FourT N),
      G.IsLinearCore ∧ G.IsPropagating ∧ G.language = langL2 ∧
      ∀ w ∈ langL2, ∃ d : DerivationTree FourT N,
        IsDerivationTree G (.nonterminal G.initial) d ∧
        d.frontier = w.map Symbol.terminal ∧
        d.tree.IsSlowBranchingOfDegree 1 ∧
        d.CtxBoundOnNeighboring 0 ∧
        d.CtxOnlyOnNeighboring) ∧
    ¬ IsKLinearLanguage 1 langL2 := by
  classical
  let starts : Finset (List L2LinN) := {[.l2A, .l2B]}
  let H := rightCombGrammar l2LinG starts
  have ⟨hlin, hprop⟩ := l2LinG_isLinear_and_propagating
  have ⟨_, hlc_H⟩ := rightCombGrammar_isContextFree_and_linearCore hlin starts
  have hprop_H : H.IsPropagating := rightCombGrammar_isPropagating hprop starts
  have hcf_lin : l2LinG.IsContextFree := by
    rw [GeneralGrammar.isContextFree_iff]
    intro r hr
    rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff).mp hlin r hr) with
      ⟨A, _, _, _, hl, _⟩
    exact GeneralRule.isContextFree_iff.mpr ⟨A, hl⟩
  have hlang : H.language = langL2 := by
    ext w
    rw [mem_rightCombGrammar_language_iff hlin starts (by simp [starts]), mem_langL2_iff]
    simp only [starts, Finset.mem_singleton, exists_eq_left]
    rw [cf_derives_list_nt_iff hcf_lin [.l2A, .l2B] w]
    constructor
    · rintro ⟨ws_w, hlen, hflat, hder⟩
      rcases List.length_eq_two.mp hlen with ⟨w₁, w₂, rfl⟩
      rcases (l2LinG_derives_iff.1 w₁).mp (hder 0 (by simp)) with ⟨m, hm, rfl⟩
      rcases (l2LinG_derives_iff.2 w₂).mp (hder 1 (by simp)) with ⟨n, hn, rfl⟩
      exact ⟨m, n, hm, hn, by simpa [List.append_assoc] using hflat.symm⟩
    · rintro ⟨m, n, hm, hn, rfl⟩
      refine ⟨[List.replicate m .a ++ List.replicate m .b,
          List.replicate n .c ++ List.replicate n .d], rfl, by simp [List.append_assoc], ?_⟩
      intro j hj
      match j with
      | 0 => exact (l2LinG_derives_iff.1 _).mpr ⟨m, hm, rfl⟩
      | 1 => exact (l2LinG_derives_iff.2 _).mpr ⟨n, hn, rfl⟩
  refine ⟨⟨CombNT L2LinN, H, hlc_H, hprop_H, hlang, fun w hw => ?_⟩, not_isLinearLanguage_L2⟩
  have hwH : w ∈ H.language := hlang.symm ▸ hw
  rcases (mem_language_iff_exists_derivationTree hlc_H w).mp hwH with ⟨d, hd, hfront⟩
  rcases rightCombGrammar_tree_properties hlin starts hd hfront with
    ⟨hslow, ⟨ws, hws, _, hdeg⟩, hctx_nil⟩
  have hws_eq : ws = [.l2A, .l2B] := Finset.mem_singleton.mp hws
  subst hws_eq
  rcases ctxConditions_of_ctxPairs_nil hctx_nil 0 with ⟨hbound, honly⟩
  exact ⟨d, hd, hfront,
    (LabeledOrderedTree.isSlowBranchingOfDegree_iff _ _).mpr ⟨hslow, by simpa using hdeg⟩,
    hbound, honly⟩

/-! ### 3. Empty-word counterexamples for Theorems 2 and 4 -/

private theorem isKLinearLanguage_one_singleton_nil :
    IsKLinearLanguage 1 ({[]} : Language BinT) := by
  classical
  let r1 : GeneralRule BinT Bool := ⟨[.nonterminal false], [.nonterminal true], ⟨false, by simp⟩⟩
  let r2 : GeneralRule BinT Bool := ⟨[.nonterminal true], [], ⟨true, by simp⟩⟩
  let G : GeneralGrammar BinT Bool := ⟨false, {r1, r2}⟩
  refine isKLinearLanguage_iff.mpr ⟨Bool, G, ?_, ?_⟩
  · rw [GeneralGrammar.isKLinear_iff]
    intro r hr
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inr (Or.inr ⟨[true], rfl, by simp [G], rfl, rfl⟩)
    · exact Or.inl ⟨true, [], by decide, rfl, rfl⟩
  · ext w
    change w ∈ G.language ↔ w = []
    have hcf : G.IsContextFree := by
      rw [GeneralGrammar.isContextFree_iff]
      intro r hr
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact GeneralRule.isContextFree_iff.mpr ⟨false, rfl⟩
      · exact GeneralRule.isContextFree_iff.mpr ⟨true, rfl⟩
    constructor
    · intro hw
      have hsound : ∀ b w', G.Derives [.nonterminal b] (w'.map Symbol.terminal) → w' = [] := by
        apply cf_derives_terminal_ind G hcf (fun _ w' => w' = [])
        intro r hr b hl subs hlen hmatch
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · rcases List.length_eq_one_iff.mp hlen with ⟨s0, rfl⟩
          have hs0 : s0 = [] := hmatch 0 (by simp [r1])
          simp [hs0]
        · rcases List.eq_nil_of_length_eq_zero hlen with rfl
          rfl
      exact hsound false w ((GeneralGrammar.mem_language_iff _ _).mp hw)
    · rintro rfl
      rw [GeneralGrammar.mem_language_iff]
      have h1 : G.Produces [.nonterminal false] [.nonterminal true] :=
        GeneralGrammar.produces_iff.mpr
          ⟨r1, by simp [G], GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [r1], by simp [r1]⟩⟩
      have h2 : G.Produces [.nonterminal true] [] :=
        GeneralGrammar.produces_iff.mpr
          ⟨r2, by simp [G], GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [r2], by simp [r2]⟩⟩
      exact h1.derives.trans h2.derives

private theorem isRegular_singleton_nil : ({[]} : Language BinT).IsRegular := by
  let M : DFA BinT Bool := { step := fun _ _ => false, start := true, accept := {true} }
  refine ⟨Bool, inferInstance, M, ?_⟩
  ext w
  change w ∈ M.accepts ↔ w = []
  cases w with
  | nil => simp [M, DFA.mem_accepts, DFA.eval]
  | cons ch rest =>
    have hfalse : ∀ l : List BinT, M.evalFrom false l = false := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp [M, DFA.mem_accepts, DFA.eval, hfalse]

/-- **Empty-word counterexample for Theorem 2 (`\label{th:L:kL:P}`, `main.tex:898-904`):**
`{[]}` is `1`-linear, yet no propagating linear core general grammar generates `{[]}`. -/
theorem theorem2_emptyWord_counterexample :
    IsKLinearLanguage 1 ({[]} : Language BinT) ∧
    ∀ (N : Type) (G : GeneralGrammar BinT N),
      G.IsLinearCore → G.IsPropagating → G.language ≠ ({[]} : Language BinT) := by
  refine ⟨isKLinearLanguage_one_singleton_nil, fun N G hlc hprop hlang => ?_⟩
  have hmem : ([] : List BinT) ∈ G.language := hlang.symm ▸ Set.mem_singleton []
  exact hlc.not_nil_mem_language_of_isPropagating hprop hmem

/-- **Empty-word counterexample for Theorem 4 (`\label{th:L:R:P}`, `main.tex:928-934`):**
`{[]}` is regular, yet no propagating left linear core general grammar generates `{[]}`. -/
theorem theorem4_emptyWord_counterexample :
    ({[]} : Language BinT).IsRegular ∧
    ∀ (N : Type) (G : GeneralGrammar BinT N),
      G.IsLeftLinearCore → G.IsPropagating → G.language ≠ ({[]} : Language BinT) := by
  refine ⟨isRegular_singleton_nil, fun N G hllc hprop hlang => ?_⟩
  have hmem : ([] : List BinT) ∈ G.language := hlang.symm ▸ Set.mem_singleton []
  exact hllc.isLinearCore.not_nil_mem_language_of_isPropagating hprop hmem

end Papers.arxiv_2409_06972
