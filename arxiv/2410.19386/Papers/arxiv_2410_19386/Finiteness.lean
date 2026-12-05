module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Peter Rossmanith, Stefan
   Schwoon, "A Uniform Framework for Problems on Context-Free Grammars", arXiv:2410.19386,
   https://arxiv.org/abs/2410.19386. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19386.Defs
public import Papers.arxiv_2410_19386.ExtendedCNF
public import Papers.arxiv_2410_19386.Saturation
public import Papers.arxiv_2410_19386.Applications
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finiteness Decision Procedure & Joint Non-Vacuity Witnesses (`arXiv:2410.19386`, Section 5)

Formalization of the finiteness application (`main.tex:593-605`) from Javier Esparza, Peter
Rossmanith, and Stefan Schwoon, "A Uniform Framework for Problems on Context-Free Grammars"
(`arXiv:2410.19386`), including a complete self-contained proof of Hopcroft–Ullman Theorem 6.6
via minimum-size parse trees and pigeonhole, the 4-state automaton `finitenessNFA` accepting
`T⁺ A T* ∪ T* A T⁺` (`O(p |V|)` time, `O(p)` space), and concrete intended-domain joint
non-vacuity witnesses for the main theorems of Sections 4 and 5.

## Main definitions

* `Papers.arxiv_2410_19386.finitenessLang`: the language `T⁺ A T* ∪ T* A T⁺`.
* `Papers.arxiv_2410_19386.finitenessNFA`: 4-state automaton accepting `finitenessLang`.
* `Papers.arxiv_2410_19386.witnessUnambigGrammar`: concrete unambiguous extended-CNF
  grammar generating `{a^n b | n ≥ 1}`.

## Main results

* `Papers.arxiv_2410_19386.finitenessNFA_card_states`: `finitenessNFA` has 4 states.
* `Papers.arxiv_2410_19386.finitenessNFA_accepts`: `L(finitenessNFA g A) = finitenessLang`.
* `Papers.arxiv_2410_19386.language_infinite_iff_exists_useful_prestar_finiteness`:
  Hopcroft–Ullman Theorem 6.6 + `pre*` characterization (`main.tex:593-605`).
* `Papers.arxiv_2410_19386.language_infinite_iff_exists_prestar_finiteness_of_useful`:
  trimmed-grammar form without useless variables.
* `Papers.arxiv_2410_19386.mem_prestar_finiteness_iff_prestarStep`: transition form.
* `Papers.arxiv_2410_19386.witnessUnambigGrammar_joint_nonvacuity`: joint intended-domain
  witness for Section 4 and Section 5 hypotheses.
-/

public section

namespace Papers.arxiv_2410_19386

open Set

section Finiteness

variable {T : Type*}

/-- The language `T⁺ A T* ∪ T* A T⁺` over `V ∪ T` (`main.tex:599`). -/
def finitenessLang (g : ContextFreeGrammar T) (A : g.NT) : Language (Symbol T g.NT) :=
  { α | ∃ u v : List T,
      u ++ v ≠ [] ∧ α = u.map .terminal ++ [.nonterminal A] ++ v.map .terminal }

/-- Membership characterization for `finitenessLang`. -/
theorem mem_finitenessLang_iff (g : ContextFreeGrammar T) (A : g.NT)
    (α : List (Symbol T g.NT)) :
    α ∈ finitenessLang g A ↔
      ∃ u v : List T,
        u ++ v ≠ [] ∧ α = u.map .terminal ++ [.nonterminal A] ++ v.map .terminal := by
  rfl

/-- Four-state automaton accepting `T⁺ A T* ∪ T* A T⁺` (`main.tex:599-601`).
States `(seenA, seenT) : Bool × Bool` track whether `A` has been read and whether at least
one terminal has been read. -/
def finitenessNFA (g : ContextFreeGrammar T) (A : g.NT) :
    NFA (Symbol T g.NT) (Bool × Bool) where
  step q sym := match sym with
    | .terminal _ => {(q.1, true)}
    | .nonterminal B => { q' | !q.1 ∧ B = A ∧ q' = (true, q.2) }
  start := {(false, false)}
  accept := {(true, true)}

/-- Terminal transition set of `finitenessNFA`. -/
theorem finitenessNFA_step_terminal (g : ContextFreeGrammar T) (A : g.NT)
    (q : Bool × Bool) (a : T) :
    (finitenessNFA g A).step q (.terminal a) = {(q.1, true)} := by
  rfl

/-- Nonterminal transition characterization for `finitenessNFA`. -/
theorem mem_finitenessNFA_step_nonterminal_iff (g : ContextFreeGrammar T) (A B : g.NT)
    (q q' : Bool × Bool) :
    q' ∈ (finitenessNFA g A).step q (.nonterminal B) ↔
      !q.1 ∧ B = A ∧ q' = (true, q.2) := by
  rfl

/-- `finitenessNFA g A` has 4 states (a constant independent of `g`), yielding `O(p)` time
and space per variable (`main.tex:600-601`). -/
theorem finitenessNFA_card_states : Fintype.card (Bool × Bool) = 4 := by
  decide

/-- `finitenessNFA g A` accepts precisely `T⁺ A T* ∪ T* A T⁺`. -/
theorem finitenessNFA_accepts (g : ContextFreeGrammar T) (A : g.NT) :
    (finitenessNFA g A).accepts = finitenessLang g A := by
  have hTT : ∀ α : List (Symbol T g.NT),
      nfaReaches (finitenessNFA g A) (true, true) α (true, true) ↔
        ∃ v : List T, α = v.map .terminal := by
    intro α
    induction α with
    | nil =>
      simp only [nfaReaches_nil_iff, true_iff]
      exact ⟨[], rfl⟩
    | cons s α ih =>
      rw [nfaReaches_cons_iff]
      cases s with
      | terminal a =>
        constructor
        · rintro ⟨q', hq', h⟩
          have hq : q' = (true, true) := hq'
          subst hq
          obtain ⟨v, rfl⟩ := ih.mp h
          exact ⟨a :: v, rfl⟩
        · rintro ⟨v, hv⟩
          cases v with
          | nil => simp at hv
          | cons b vs =>
            simp only [List.map_cons, List.cons.injEq] at hv
            exact ⟨(true, true), rfl, ih.mpr ⟨vs, hv.2⟩⟩
      | nonterminal B =>
        constructor
        · rintro ⟨_, h, _⟩
          exact Bool.noConfusion h.1
        · rintro ⟨v, hv⟩
          cases v with
          | nil => simp at hv
          | cons b vs => simp at hv
  have hTF : ∀ α : List (Symbol T g.NT),
      nfaReaches (finitenessNFA g A) (true, false) α (true, true) ↔
        ∃ v : List T, v ≠ [] ∧ α = v.map .terminal := by
    intro α
    cases α with
    | nil =>
      simp only [nfaReaches_nil_iff, Prod.mk.injEq, true_and, Bool.true_eq_false, false_iff]
      rintro ⟨v, hne, hv⟩
      cases v with
      | nil => exact hne rfl
      | cons _ _ => simp at hv
    | cons s α =>
      rw [nfaReaches_cons_iff]
      cases s with
      | terminal a =>
        constructor
        · rintro ⟨q', hq', h⟩
          have hq : q' = (true, true) := hq'
          subst hq
          obtain ⟨v, rfl⟩ := (hTT α).mp h
          exact ⟨a :: v, List.cons_ne_nil _ _, rfl⟩
        · rintro ⟨v, _, hv⟩
          cases v with
          | nil => simp at hv
          | cons b vs =>
            simp only [List.map_cons, List.cons.injEq] at hv
            exact ⟨(true, true), rfl, (hTT α).mpr ⟨vs, hv.2⟩⟩
      | nonterminal B =>
        constructor
        · rintro ⟨_, h, _⟩
          exact Bool.noConfusion h.1
        · rintro ⟨v, _, hv⟩
          cases v with
          | nil => simp at hv
          | cons b vs => simp at hv
  have hFT : ∀ α : List (Symbol T g.NT),
      nfaReaches (finitenessNFA g A) (false, true) α (true, true) ↔
        ∃ u v : List T, α = u.map .terminal ++ [.nonterminal A] ++ v.map .terminal := by
    intro α
    induction α with
    | nil =>
      simp only [nfaReaches_nil_iff, Prod.mk.injEq, Bool.true_eq_false, and_true, false_iff]
      rintro ⟨u, v, h⟩
      have := congrArg List.length h
      simp at this
    | cons s α ih =>
      rw [nfaReaches_cons_iff]
      cases s with
      | terminal a =>
        constructor
        · rintro ⟨q', hq', h⟩
          have hq : q' = (false, true) := hq'
          subst hq
          obtain ⟨u, v, rfl⟩ := ih.mp h
          exact ⟨a :: u, v, by simp⟩
        · rintro ⟨u, v, h⟩
          cases u with
          | nil => simp at h
          | cons b us =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            exact ⟨(false, true), rfl, ih.mpr ⟨us, v, h.2⟩⟩
      | nonterminal B =>
        constructor
        · rintro ⟨q', ⟨_, rfl, rfl⟩, h⟩
          obtain ⟨v, rfl⟩ := (hTT α).mp h
          exact ⟨[], v, by simp⟩
        · rintro ⟨u, v, h⟩
          cases u with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
              Symbol.nonterminal.injEq] at h
            exact ⟨(true, true), ⟨rfl, h.1, rfl⟩, (hTT α).mpr ⟨v, h.2⟩⟩
          | cons b us => simp at h
  have hFF : ∀ α : List (Symbol T g.NT),
      nfaReaches (finitenessNFA g A) (false, false) α (true, true) ↔ α ∈ finitenessLang g A := by
    intro α
    cases α with
    | nil =>
      simp only [nfaReaches_nil_iff, Prod.mk.injEq, Bool.true_eq_false, and_self, false_iff]
      rintro ⟨u, v, _, h⟩
      have := congrArg List.length h
      simp at this
    | cons s α =>
      rw [nfaReaches_cons_iff]
      cases s with
      | terminal a =>
        constructor
        · rintro ⟨q', hq', h⟩
          have hq : q' = (false, true) := hq'
          subst hq
          obtain ⟨u, v, rfl⟩ := (hFT α).mp h
          exact ⟨a :: u, v, by simp, by simp⟩
        · rintro ⟨u, v, _, h⟩
          cases u with
          | nil => simp at h
          | cons b us =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            exact ⟨(false, true), rfl, (hFT α).mpr ⟨us, v, h.2⟩⟩
      | nonterminal B =>
        constructor
        · rintro ⟨q', ⟨_, rfl, rfl⟩, h⟩
          obtain ⟨v, hne, rfl⟩ := (hTF α).mp h
          exact ⟨[], v, by simpa using hne, by simp⟩
        · rintro ⟨u, v, hne, h⟩
          cases u with
          | nil =>
            simp only [List.nil_append] at hne
            simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
              Symbol.nonterminal.injEq] at h
            exact ⟨(true, false), ⟨rfl, h.1, rfl⟩, (hTF α).mpr ⟨v, hne, h.2⟩⟩
          | cons b us => simp at h
  ext α
  rw [mem_accepts_iff_nfaReaches]
  constructor
  · rintro ⟨q₀, hq₀, q₁, hq₁, h⟩
    have h0 : q₀ = (false, false) := hq₀
    have h1 : q₁ = (true, true) := hq₁
    subst h0; subst h1
    exact (hFF α).mp h
  · intro h
    exact ⟨(false, false), rfl, (true, true), rfl, (hFF α).mpr h⟩

/-- Finite set of terminal symbols occurring in the right-hand sides of `g.rules`. -/
private noncomputable def terminalsOfRules (g : ContextFreeGrammar T) : Finset T := by
  classical
  exact g.rules.biUnion fun r =>
    (r.output.filterMap fun s =>
      match s with
      | .terminal a => some a
      | .nonterminal _ => none).toFinset

mutual
  private theorem parseTree_yield_mem_terminalsOfRules {g : ContextFreeGrammar T} :
      ∀ {s : Symbol T g.NT} (t : ParseTree g s),
        (∀ a, s = .terminal a → a ∈ terminalsOfRules g) →
        ∀ a ∈ t.yield, a ∈ terminalsOfRules g
    | _, .leaf a, hs, b, hb => by
      simp only [ParseTree.yield_leaf, List.mem_singleton] at hb
      subst hb
      exact hs b rfl
    | _, .node r hr cs, _, b, hb => by
      rw [ParseTree.yield_node] at hb
      refine parseForest_yield_mem_terminalsOfRules cs ?_ b hb
      intro a ha
      classical
      simp only [terminalsOfRules, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
      exact ⟨r, hr, .terminal a, ha, rfl⟩

  private theorem parseForest_yield_mem_terminalsOfRules {g : ContextFreeGrammar T} :
      ∀ {w : List (Symbol T g.NT)} (f : ParseForest g w),
        (∀ a, Symbol.terminal a ∈ w → a ∈ terminalsOfRules g) →
        ∀ a ∈ f.yield, a ∈ terminalsOfRules g
    | _, .nil, _, _, hb => by simp at hb
    | _, .cons t fs, hw, b, hb => by
      simp only [ParseForest.yield_cons, List.mem_append] at hb
      rcases hb with hb | hb
      · exact parseTree_yield_mem_terminalsOfRules t
          (fun a ha => hw a (ha ▸ List.mem_cons_self)) b hb
      · exact parseForest_yield_mem_terminalsOfRules fs
          (fun a ha => hw a (List.mem_cons_of_mem _ ha)) b hb
end

private theorem finite_lists_length_le (S : Finset T) (N : ℕ) :
    { w : List T | w.length ≤ N ∧ ∀ a ∈ w, a ∈ S }.Finite := by
  induction N with
  | zero =>
    refine (Set.finite_singleton ([] : List T)).subset ?_
    intro w hw
    simp only [Set.mem_ofPred_eq, Nat.le_zero, List.length_eq_zero_iff] at hw
    exact hw.1
  | succ N ih =>
    have hsub : { w : List T | w.length ≤ N + 1 ∧ ∀ a ∈ w, a ∈ S } ⊆
        ({[]} : Set (List T)) ∪
          ⋃ a ∈ (S : Set T),
            (fun ws => a :: ws) '' { ws : List T | ws.length ≤ N ∧ ∀ b ∈ ws, b ∈ S } := by
      intro w ⟨hlen, hmem⟩
      cases w with
      | nil => exact Or.inl rfl
      | cons a ws =>
        refine Or.inr (Set.mem_biUnion (hmem a List.mem_cons_self) ?_)
        refine ⟨ws, ⟨?_, fun b hb => hmem b (List.mem_cons_of_mem _ hb)⟩, rfl⟩
        simp only [List.length_cons] at hlen
        omega
    refine (Set.Finite.union (Set.finite_singleton _) ?_).subset hsub
    exact S.finite_toSet.biUnion fun _ _ => ih.image _

mutual
  /-- Maximum number of nonterminal nodes along any root-to-leaf path in a parse tree. -/
  private def ParseTree.ntHeight {g : ContextFreeGrammar T} :
      {s : Symbol T g.NT} → ParseTree g s → ℕ
    | _, .leaf _ => 0
    | _, .node _ _ cs => 1 + cs.ntHeight

  /-- Maximum `ntHeight` over a parse forest. -/
  private def ParseForest.ntHeight {g : ContextFreeGrammar T} :
      {w : List (Symbol T g.NT)} → ParseForest g w → ℕ
    | _, .nil => 0
    | _, .cons t fs => max t.ntHeight fs.ntHeight
end

private def maxRhsLen (g : ContextFreeGrammar T) : ℕ :=
  max 1 (g.rules.sup fun r => r.output.length)

private theorem one_le_maxRhsLen (g : ContextFreeGrammar T) : 1 ≤ maxRhsLen g :=
  le_max_left _ _

private theorem output_length_le_maxRhsLen {g : ContextFreeGrammar T}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    r.output.length ≤ maxRhsLen g :=
  (Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr).trans
    (le_max_right _ _)

mutual
  private theorem parseTree_yield_length_le {g : ContextFreeGrammar T} :
      ∀ {s : Symbol T g.NT} (t : ParseTree g s),
        t.yield.length ≤ maxRhsLen g ^ t.ntHeight
    | _, .leaf a => by simp [ParseTree.ntHeight]
    | _, .node r hr cs => by
      simp only [ParseTree.yield_node, ParseTree.ntHeight]
      have hcs := parseForest_yield_length_le cs
      have hrle := output_length_le_maxRhsLen hr
      calc cs.yield.length
          ≤ r.output.length * maxRhsLen g ^ cs.ntHeight := hcs
        _ ≤ maxRhsLen g * maxRhsLen g ^ cs.ntHeight := Nat.mul_le_mul_right _ hrle
        _ = maxRhsLen g ^ (1 + cs.ntHeight) := by rw [Nat.add_comm, pow_succ']

  private theorem parseForest_yield_length_le {g : ContextFreeGrammar T} :
      ∀ {w : List (Symbol T g.NT)} (f : ParseForest g w),
        f.yield.length ≤ w.length * maxRhsLen g ^ f.ntHeight
    | _, .nil => by simp [ParseForest.ntHeight]
    | _ :: w, .cons t fs => by
      simp only [ParseForest.yield_cons, List.length_append, List.length_cons,
        ParseForest.ntHeight]
      have ht := parseTree_yield_length_le t
      have hf := parseForest_yield_length_le fs
      have hm : 1 ≤ maxRhsLen g := one_le_maxRhsLen g
      have h1 : maxRhsLen g ^ t.ntHeight ≤ maxRhsLen g ^ max t.ntHeight fs.ntHeight :=
        Nat.pow_le_pow_right hm (le_max_left _ _)
      have h2 : maxRhsLen g ^ fs.ntHeight ≤ maxRhsLen g ^ max t.ntHeight fs.ntHeight :=
        Nat.pow_le_pow_right hm (le_max_right _ _)
      calc t.yield.length + fs.yield.length
          ≤ maxRhsLen g ^ max t.ntHeight fs.ntHeight +
              w.length * maxRhsLen g ^ max t.ntHeight fs.ntHeight :=
            Nat.add_le_add (ht.trans h1) (hf.trans (Nat.mul_le_mul_left _ h2))
        _ = (w.length + 1) * maxRhsLen g ^ max t.ntHeight fs.ntHeight := by
            ring
end

/-- Pigeonhole outcome on a parse tree: either a nonterminal from `seen` appears as a
subtree, or a strict self-embedding `A ⇒* u A v` occurs together with a strictly smaller
replacement tree `t_small` dropping `u` and `v`. -/
private def TreeRepeat (g : ContextFreeGrammar T) (s : Symbol T g.NT)
    (t : ParseTree g s) (seen : Finset g.NT) : Prop :=
  (∃ A ∈ seen, ∃ t_sub : ParseTree g (.nonterminal A), ∃ w₁ w₂ : List T,
    t_sub.size ≤ t.size ∧
    t.yield = w₁ ++ t_sub.yield ++ w₂ ∧
    g.Derives [s] (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal)) ∨
  (∃ A : g.NT, ∃ u v w₁ w₂ w' : List T, ∃ t_small : ParseTree g s,
    t_small.size < t.size ∧
    t.yield = w₁ ++ u ++ w' ++ v ++ w₂ ∧
    t_small.yield = w₁ ++ w' ++ w₂ ∧
    g.Derives [s] (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) ∧
    g.Derives [.nonterminal A] (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) ∧
    g.Derives [.nonterminal A] (w'.map .terminal))

private def ForestRepeat (g : ContextFreeGrammar T) (w : List (Symbol T g.NT))
    (f : ParseForest g w) (seen : Finset g.NT) : Prop :=
  (∃ A ∈ seen, ∃ t_sub : ParseTree g (.nonterminal A), ∃ w₁ w₂ : List T,
    t_sub.size ≤ f.size ∧
    f.yield = w₁ ++ t_sub.yield ++ w₂ ∧
    g.Derives w (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal)) ∨
  (∃ A : g.NT, ∃ u v w₁ w₂ w' : List T, ∃ f_small : ParseForest g w,
    f_small.size < f.size ∧
    f.yield = w₁ ++ u ++ w' ++ v ++ w₂ ∧
    f_small.yield = w₁ ++ w' ++ w₂ ∧
    g.Derives w (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) ∧
    g.Derives [.nonterminal A] (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) ∧
    g.Derives [.nonterminal A] (w'.map .terminal))

mutual
  private theorem parseTree_pigeonhole {g : ContextFreeGrammar T} [DecidableEq g.NT] :
      ∀ {s : Symbol T g.NT} (t : ParseTree g s) (seen : Finset g.NT),
        ((g.rules.image ContextFreeRule.input) \ seen).card < t.ntHeight →
        TreeRepeat g s t seen
    | _, .leaf _, _, hlt => by simp [ParseTree.ntHeight] at hlt
    | _, .node r hr cs, seen, hlt => by
      set ntSet := g.rules.image ContextFreeRule.input
      by_cases hA : r.input ∈ seen
      · exact Or.inl ⟨r.input, hA, .node r hr cs, [], [], le_rfl, by simp,
          ContextFreeGrammar.Derives.refl _⟩
      · have hA_in : r.input ∈ ntSet \ seen :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, hA⟩
        have hsdiff : ntSet \ insert r.input seen = (ntSet \ seen).erase r.input := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        have hcard : (ntSet \ insert r.input seen).card + 1 = (ntSet \ seen).card := by
          rw [hsdiff]
          exact Finset.card_erase_add_one hA_in
        simp only [ParseTree.ntHeight] at hlt
        have hlt_cs : (ntSet \ insert r.input seen).card < cs.ntHeight := by omega
        have hrec := parseForest_pigeonhole cs (insert r.input seen) hlt_cs
        have hstep : g.Derives [.nonterminal r.input] r.output :=
          ContextFreeGrammar.Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
        rcases hrec with ⟨B, hB, t_sub, w₁, w₂, hsz, hy, hd⟩ |
            ⟨B, u, v, w₁, w₂, w', f_small, hsz, hy, hys, hd1, hd2, hd3⟩
        · rcases Finset.mem_insert.mp hB with rfl | hB'
          · refine Or.inr
              ⟨r.input, w₁, w₂, [], [], t_sub.yield, t_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [ParseTree.size_node]; omega
            · simp [hy]
            · simp
            · simpa using ContextFreeGrammar.Derives.refl (g := g) [.nonterminal r.input]
            · exact hstep.trans hd
            · exact t_sub.derives_yield
          · exact Or.inl ⟨B, hB', t_sub, w₁, w₂, by simp only [ParseTree.size_node]; omega,
              by simpa only [ParseTree.yield_node] using hy, hstep.trans hd⟩
        · exact Or.inr ⟨B, u, v, w₁, w₂, w', .node r hr f_small,
            by simp only [ParseTree.size_node]; omega,
            by simpa only [ParseTree.yield_node] using hy,
            by simpa only [ParseTree.yield_node] using hys, hstep.trans hd1, hd2, hd3⟩

  private theorem parseForest_pigeonhole {g : ContextFreeGrammar T} [DecidableEq g.NT] :
      ∀ {w : List (Symbol T g.NT)} (f : ParseForest g w) (seen : Finset g.NT),
        ((g.rules.image ContextFreeRule.input) \ seen).card < f.ntHeight →
        ForestRepeat g w f seen
    | _, .nil, _, hlt => by simp [ParseForest.ntHeight] at hlt
    | s :: w, .cons t fs, seen, hlt => by
      simp only [ParseForest.ntHeight, lt_max_iff] at hlt
      rcases hlt with hlt_t | hlt_f
      · rcases parseTree_pigeonhole t seen hlt_t with
            ⟨A, hA, t_sub, w₁, w₂, hsz, hy, hd⟩ |
            ⟨A, u, v, w₁, w₂, w', t_small, hsz, hy, hys, hd1, hd2, hd3⟩
        · refine Or.inl ⟨A, hA, t_sub, w₁, w₂ ++ fs.yield,
            by simp only [ParseForest.size_cons]; omega,
            by simp [hy, List.append_assoc], ?_⟩
          have happ := ContextFreeGrammar.Derives.append (u := [s]) hd fs.derives_yield
          simpa [List.map_append, List.append_assoc] using happ
        · refine Or.inr ⟨A, u, v, w₁, w₂ ++ fs.yield, w', .cons t_small fs,
            by simp only [ParseForest.size_cons]; omega,
            by simp [hy, List.append_assoc],
            by simp [hys, List.append_assoc], ?_, hd2, hd3⟩
          have happ := ContextFreeGrammar.Derives.append (u := [s]) hd1 fs.derives_yield
          simpa [List.map_append, List.append_assoc] using happ
      · rcases parseForest_pigeonhole fs seen hlt_f with
            ⟨A, hA, t_sub, w₁, w₂, hsz, hy, hd⟩ |
            ⟨A, u, v, w₁, w₂, w', f_small, hsz, hy, hys, hd1, hd2, hd3⟩
        · refine Or.inl ⟨A, hA, t_sub, t.yield ++ w₁, w₂,
            by simp only [ParseForest.size_cons]; omega,
            by simp [hy, List.append_assoc], ?_⟩
          have happ := ContextFreeGrammar.Derives.append (u := [s]) t.derives_yield hd
          simpa [List.map_append, List.append_assoc] using happ
        · refine Or.inr ⟨A, u, v, t.yield ++ w₁, w₂, w', .cons t f_small,
            by simp only [ParseForest.size_cons]; omega,
            by simp [hy, List.append_assoc],
            by simp [hys, List.append_assoc], ?_, hd2, hd3⟩
          have happ := ContextFreeGrammar.Derives.append (u := [s]) t.derives_yield hd1
          simpa [List.map_append, List.append_assoc] using happ
end

/-- Repeating a self-embedding derivation `A ⇒* u A v` yields `A ⇒* u^k A v^k` for every
`k : ℕ`. -/
private theorem derives_pump_iter {g : ContextFreeGrammar T} {A : g.NT} {u v : List T}
    (h : g.Derives [.nonterminal A] (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal)) :
    ∀ k : ℕ, ∃ uk vk : List T, uk.length = k * u.length ∧ vk.length = k * v.length ∧
      g.Derives [.nonterminal A] (uk.map .terminal ++ [.nonterminal A] ++ vk.map .terminal)
  | 0 => ⟨[], [], by simp, by simp, by simpa using ContextFreeGrammar.Derives.refl _⟩
  | k + 1 => by
    obtain ⟨uk, vk, huk, hvk, hk⟩ := derives_pump_iter h k
    refine ⟨u ++ uk, vk ++ v, by simp [huk, Nat.succ_mul, Nat.add_comm],
      by simp [hvk, Nat.succ_mul], ?_⟩
    have hmid := (hk.append_left (u.map .terminal)).append_right (v.map .terminal)
    have hcomp := h.trans hmid
    simpa [List.map_append, List.append_assoc] using hcomp

/-- Hopcroft–Ullman Theorem 6.6 + `pre*` finiteness characterization (Section 5,
`main.tex:593-605`):
`L(G)` is infinite if and only if there is a useful variable `A` such that
`A ∈ pre*(T⁺ A T* ∪ T* A T⁺)`. -/
theorem language_infinite_iff_exists_useful_prestar_finiteness (g : ContextFreeGrammar T) :
    (g.language : Set (List T)).Infinite ↔
      ∃ A : g.NT, IsUseful g A ∧ [.nonterminal A] ∈ prestar g (finitenessLang g A) := by
  classical
  constructor
  · intro hinf
    let K := (g.rules.image ContextFreeRule.input).card
    let B := maxRhsLen g ^ K
    let L : Set (List T) := { w | w ∈ g.language }
    have hsub_fin : (L ∩ { w : List T | w.length ≤ B }).Finite := by
      refine (finite_lists_length_le (terminalsOfRules g) B).subset ?_
      rintro w ⟨hwL, hlen⟩
      refine ⟨hlen, ?_⟩
      obtain ⟨t, rfl⟩ := derives_singleton_iff_exists_parseTree.mp hwL
      exact parseTree_yield_mem_terminalsOfRules t (fun _ h => by cases h)
    have hex_long : ∃ w ∈ g.language, B < w.length := by
      by_contra hno
      push Not at hno
      have hsub : L ⊆ L ∩ { w | w.length ≤ B } :=
        fun w hw => ⟨hw, hno w hw⟩
      exact hinf (hsub_fin.subset hsub)
    obtain ⟨w, hwL, hlen⟩ := hex_long
    have hex_sz : ∃ n, ∃ t : ParseTree g (.nonterminal g.initial), t.yield = w ∧ t.size = n := by
      obtain ⟨t, ht⟩ := derives_singleton_iff_exists_parseTree.mp hwL
      exact ⟨t.size, t, ht, rfl⟩
    obtain ⟨t, hty, htsz⟩ := Nat.find_spec hex_sz
    have hmin : ∀ t' : ParseTree g (.nonterminal g.initial),
        t'.yield = w → t.size ≤ t'.size := by
      intro t' ht'
      rw [htsz]
      exact Nat.find_min' hex_sz ⟨t', ht', rfl⟩
    have hht : K < t.ntHeight := by
      by_contra hle
      push Not at hle
      have h1 := parseTree_yield_length_le t
      have h2 : maxRhsLen g ^ t.ntHeight ≤ B :=
        Nat.pow_le_pow_right (one_le_maxRhsLen g) hle
      rw [hty] at h1
      omega
    have hlt : ((g.rules.image ContextFreeRule.input) \ ∅).card < t.ntHeight := by
      simpa [K] using hht
    rcases parseTree_pigeonhole t ∅ hlt with
        ⟨_, hmem, _⟩ | ⟨A, u, v, w₁, w₂, w', t_small, hsz, hy, hys, hd1, hd2, hd3⟩
    · simp at hmem
    · have huv_ne : u ++ v ≠ [] := by
        intro huv
        have hu : u = [] := (List.append_eq_nil_iff.mp huv).1
        have hv : v = [] := (List.append_eq_nil_iff.mp huv).2
        subst hu; subst hv
        have hy_eq : t_small.yield = w := by
          rw [hys, ← hty, hy]; simp
        have := hmin t_small hy_eq
        omega
      refine ⟨A, (isUseful_iff_productive_and_reachable g A).mpr
        ⟨isProductive_iff.mpr ⟨w', hd3⟩, isReachable_iff.mpr ⟨w₁, w₂, hd1⟩⟩, ?_⟩
      exact mem_prestar_iff.mpr
        ⟨u.map .terminal ++ [.nonterminal A] ++ v.map .terminal, ⟨u, v, huv_ne, rfl⟩, hd2⟩
  · rintro ⟨A, huseful, hpre⟩
    obtain ⟨β, ⟨u, v, huv_ne, rfl⟩, hloop⟩ := mem_prestar_iff.mp hpre
    obtain ⟨hprod, hreach⟩ := (isUseful_iff_productive_and_reachable g A).mp huseful
    obtain ⟨w', hw'⟩ := isProductive_iff.mp hprod
    obtain ⟨w₁, w₂, hreach⟩ := isReachable_iff.mp hreach
    have huv_pos : 0 < u.length + v.length := by
      have : 0 < (u ++ v).length := List.length_pos_iff.mpr huv_ne
      simpa using this
    have hword_len : ∀ k : ℕ, ∃ w ∈ g.language,
        w.length = w₁.length + w'.length + w₂.length + k * (u.length + v.length) := by
      intro k
      obtain ⟨uk, vk, huk, hvk, hk⟩ := derives_pump_iter hloop k
      refine ⟨w₁ ++ uk ++ w' ++ vk ++ w₂, ?_, ?_⟩
      · have h1 : g.Derives [.nonterminal A]
            (uk.map .terminal ++ w'.map .terminal ++ vk.map .terminal) :=
          hk.trans ((hw'.append_left _).append_right _)
        have h2 := hreach.trans ((h1.append_left _).append_right _)
        simpa [ContextFreeGrammar.mem_language_iff, List.map_append, List.append_assoc] using h2
      · simp only [List.length_append, huk, hvk]
        ring
    let wordAt : ℕ → List T := fun k => (hword_len k).choose
    have hinj : Function.Injective wordAt := by
      intro k₁ k₂ heq
      have hl := congrArg List.length heq
      rw [(hword_len k₁).choose_spec.2, (hword_len k₂).choose_spec.2] at hl
      have hmul : k₁ * (u.length + v.length) = k₂ * (u.length + v.length) := by omega
      exact Nat.eq_of_mul_eq_mul_right huv_pos hmul
    exact (Set.infinite_range_of_injective hinj).mono
      (by rintro _ ⟨k, rfl⟩; exact (hword_len k).choose_spec.1)

/-- Finiteness characterization for trimmed grammars with no useless variables
(`main.tex:594-599`): if every variable occurring in `g.rules` is useful (for instance
after applying `trimUseless`), then `L(G)` is infinite iff
`∃ A, A ∈ pre*(T⁺ A T* ∪ T* A T⁺)`. -/
theorem language_infinite_iff_exists_prestar_finiteness_of_useful (g : ContextFreeGrammar T)
    (hall : ∀ r ∈ g.rules, IsUseful g r.input) :
    (g.language : Set (List T)).Infinite ↔
      ∃ A : g.NT, [.nonterminal A] ∈ prestar g (finitenessLang g A) := by
  rw [language_infinite_iff_exists_useful_prestar_finiteness]
  constructor
  · rintro ⟨A, _, h⟩; exact ⟨A, h⟩
  · rintro ⟨A, hpre⟩
    obtain ⟨β, ⟨u, v, huv_ne, rfl⟩, hder⟩ := mem_prestar_iff.mp hpre
    rcases hder.eq_or_head with heq | ⟨γ, hprod, _⟩
    · have hl := congrArg List.length heq
      simp only [List.length_singleton, List.length_append, List.length_map] at hl
      have : (u ++ v).length = 0 := by simp only [List.length_append]; omega
      exact absurd (List.eq_nil_of_length_eq_zero this) huv_ne
    · obtain ⟨r, hr, hA, _⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
      subst hA
      exact ⟨r.input, hall r hr, mem_prestar_iff.mpr
        ⟨u.map .terminal ++ [.nonterminal r.input] ++ v.map .terminal,
          ⟨u, v, huv_ne, rfl⟩, hder⟩⟩

/-- Automaton-transition form of the per-variable finiteness test (`main.tex:598-601`). -/
theorem mem_prestar_finiteness_iff_prestarStep (g : ContextFreeGrammar T) (A : g.NT) :
    [.nonterminal A] ∈ prestar g (finitenessLang g A) ↔
      PrestarStep g (finitenessNFA g A) (false, false) (.nonterminal A) (true, true) := by
  rw [← finitenessNFA_accepts, ← prestarNFA_accepts_eq, mem_accepts_iff_nfaReaches]
  simp only [prestarNFA_start, prestarNFA_accept, nfaReaches_singleton_iff, prestarNFA_step,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, hq₀, q₁, hq₁, h⟩
    have h0 : q₀ = (false, false) := hq₀
    have h1 : q₁ = (true, true) := hq₁
    subst h0; subst h1
    exact h
  · intro h
    exact ⟨(false, false), rfl, (true, true), rfl, h⟩

end Finiteness

section JointNonVacuityWitnesses

/-- Rule set of the concrete unambiguous extended-CNF witness grammar `{a^n b | n ≥ 1}`:
`0 → 1 2`, `0 → 1 0`, `1 → false`, `2 → true`. -/
@[expose] def witnessUnambigGrammarRules : Finset (ContextFreeRule Bool (Fin 3)) :=
  { ⟨0, [.nonterminal 1, .nonterminal 2]⟩,
    ⟨0, [.nonterminal 1, .nonterminal 0]⟩,
    ⟨1, [.terminal false]⟩,
    ⟨2, [.terminal true]⟩ }

/-- Concrete unambiguous extended-CNF grammar generating `{a^n b | n ≥ 1}`:
terminals `a = false`, `b = true`; nonterminals `0 = S`, `1 = A`, `2 = B` with rules
`S → A B`, `S → A S`, `A → a`, `B → b`. Every symbol occurs in some rule, every variable
is reachable and useful, and `L(G)` is infinite. -/
abbrev witnessUnambigGrammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 0
  rules := witnessUnambigGrammarRules

/-- Inversion helpers for `ParseTree` and `ParseForest` on small fixed symbol lists. -/
private theorem parseTree_nonterminal_elim {T : Type*} {g : ContextFreeGrammar T} {A : g.NT}
    (t : ParseTree g (.nonterminal A)) :
    ∃ (out : List (Symbol T g.NT)) (hr : ⟨A, out⟩ ∈ g.rules) (cs : ParseForest g out),
      t = ParseTree.node ⟨A, out⟩ hr cs := by
  have aux : ∀ {s : Symbol T g.NT} (t : ParseTree g s) (A : g.NT) (hs : s = .nonterminal A),
      ∃ (out : List (Symbol T g.NT)) (hr : ⟨A, out⟩ ∈ g.rules) (cs : ParseForest g out),
        hs ▸ t = ParseTree.node ⟨A, out⟩ hr cs := by
    intro s t
    cases t with
    | leaf _ => intro _ hs; cases hs
    | node r hr cs =>
      rcases r with ⟨inR, outR⟩
      intro A hs
      rcases Symbol.nonterminal.inj hs with rfl
      exact ⟨outR, hr, cs, rfl⟩
  exact aux t A rfl

private theorem parseTree_terminal_elim {T : Type*} {g : ContextFreeGrammar T} {a : T}
    (t : ParseTree g (.terminal a)) : t = .leaf a := by
  match t with
  | .leaf _ => rfl

private theorem parseForest_singleton_elim {T : Type*} {g : ContextFreeGrammar T}
    {s : Symbol T g.NT} (f : ParseForest g [s]) :
    ∃ t : ParseTree g s, f = .cons t .nil := by
  match f with
  | .cons t .nil => exact ⟨t, rfl⟩

private theorem parseForest_pair_elim {T : Type*} {g : ContextFreeGrammar T}
    {s₁ s₂ : Symbol T g.NT} (f : ParseForest g [s₁, s₂]) :
    ∃ (t₁ : ParseTree g s₁) (t₂ : ParseTree g s₂), f = .cons t₁ (.cons t₂ .nil) := by
  match f with
  | .cons t₁ (.cons t₂ .nil) => exact ⟨t₁, t₂, rfl⟩

/-- Joint intended-domain non-vacuity witness for our main Section 4 & Section 5 theorems:
`witnessUnambigGrammar` is in extended CNF, satisfies `AllSymbolsOccur`, is unambiguous,
has all variables reachable and useful, accepts `[false, false, true]`, rejects `[true]`,
and generates an infinite language. -/
theorem witnessUnambigGrammar_joint_nonvacuity :
    IsExtendedCNF witnessUnambigGrammar ∧
    AllSymbolsOccur witnessUnambigGrammar ∧
    IsUnambiguous witnessUnambigGrammar ∧
    (∀ A : Fin 3, IsReachable witnessUnambigGrammar A) ∧
    [false, false, true] ∈ witnessUnambigGrammar.language ∧
    [true] ∉ witnessUnambigGrammar.language ∧
    (witnessUnambigGrammar.language : Set (List Bool)).Infinite := by
  have hrSB : (⟨0, [.nonterminal 1, .nonterminal 2]⟩ : ContextFreeRule Bool (Fin 3)) ∈
      witnessUnambigGrammar.rules := by simp [witnessUnambigGrammarRules]
  have hrSS : (⟨0, [.nonterminal 1, .nonterminal 0]⟩ : ContextFreeRule Bool (Fin 3)) ∈
      witnessUnambigGrammar.rules := by simp [witnessUnambigGrammarRules]
  have hrA : (⟨1, [.terminal false]⟩ : ContextFreeRule Bool (Fin 3)) ∈
      witnessUnambigGrammar.rules := by simp [witnessUnambigGrammarRules]
  have hrB : (⟨2, [.terminal true]⟩ : ContextFreeRule Bool (Fin 3)) ∈
      witnessUnambigGrammar.rules := by simp [witnessUnambigGrammarRules]
  have hdA : witnessUnambigGrammar.Derives [.nonterminal 1] [.terminal false] :=
    ContextFreeGrammar.Produces.single ⟨_, hrA, ContextFreeRule.Rewrites.input_output⟩
  have hdB : witnessUnambigGrammar.Derives [.nonterminal 2] [.terminal true] :=
    ContextFreeGrammar.Produces.single ⟨_, hrB, ContextFreeRule.Rewrites.input_output⟩
  have h1_yield : ∀ t : ParseTree witnessUnambigGrammar (.nonterminal 1),
      t = ParseTree.node (g := witnessUnambigGrammar)
        ⟨(1 : Fin 3), [.terminal false]⟩ hrA (.cons (.leaf false) .nil) := by
    intro t
    obtain ⟨out, hr, cs, rfl⟩ := parseTree_nonterminal_elim t
    simp only [witnessUnambigGrammarRules, Finset.mem_insert, Finset.mem_singleton,
      ContextFreeRule.mk.injEq] at hr
    rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · obtain ⟨t1, rfl⟩ := parseForest_singleton_elim cs
      rw [parseTree_terminal_elim t1]
    · exact absurd h (by decide)
  have h2_yield : ∀ t : ParseTree witnessUnambigGrammar (.nonterminal 2),
      t = ParseTree.node (g := witnessUnambigGrammar)
        ⟨(2 : Fin 3), [.terminal true]⟩ hrB (.cons (.leaf true) .nil) := by
    intro t
    obtain ⟨out, hr, cs, rfl⟩ := parseTree_nonterminal_elim t
    simp only [witnessUnambigGrammarRules, Finset.mem_insert, Finset.mem_singleton,
      ContextFreeRule.mk.injEq] at hr
    rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · obtain ⟨t1, rfl⟩ := parseForest_singleton_elim cs
      rw [parseTree_terminal_elim t1]
  have h0_rules : ∀ (out : List (Symbol Bool (Fin 3))),
      (⟨(0 : Fin 3), out⟩ : ContextFreeRule Bool (Fin 3)) ∈ witnessUnambigGrammar.rules →
      out = [.nonterminal 1, .nonterminal 2] ∨ out = [.nonterminal 1, .nonterminal 0] := by
    intro out hr
    simp only [witnessUnambigGrammarRules, Finset.mem_insert, Finset.mem_singleton,
      ContextFreeRule.mk.injEq] at hr
    rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have h0_head_false : ∀ t : ParseTree witnessUnambigGrammar (.nonterminal 0),
      ∃ ws, t.yield = false :: ws := by
    intro t
    obtain ⟨out, hr, cs, rfl⟩ := parseTree_nonterminal_elim t
    rcases h0_rules out hr with rfl | rfl
    · obtain ⟨tA, tB, rfl⟩ := parseForest_pair_elim cs
      rw [h1_yield tA]
      exact ⟨tB.yield, by simp⟩
    · obtain ⟨tA, tS, rfl⟩ := parseForest_pair_elim cs
      rw [h1_yield tA]
      exact ⟨tS.yield, by simp⟩
  have h0_inj : ∀ (w : List Bool) (t₁ t₂ : ParseTree witnessUnambigGrammar (.nonterminal 0)),
      t₁.yield = w → t₂.yield = w → t₁ = t₂ := by
    intro w
    induction w with
    | nil =>
      intro t₁ _ hy₁ _
      obtain ⟨ws, hws⟩ := h0_head_false t₁
      rw [hws] at hy₁
      cases hy₁
    | cons c ws ih =>
      intro t₁ t₂ hy₁ hy₂
      obtain ⟨out₁, hr₁, cs₁, rfl⟩ := parseTree_nonterminal_elim t₁
      obtain ⟨out₂, hr₂, cs₂, rfl⟩ := parseTree_nonterminal_elim t₂
      rcases h0_rules out₁ hr₁ with rfl | rfl <;>
      rcases h0_rules out₂ hr₂ with rfl | rfl
      · obtain ⟨tA₁, tB₁, rfl⟩ := parseForest_pair_elim cs₁
        obtain ⟨tA₂, tB₂, rfl⟩ := parseForest_pair_elim cs₂
        rw [h1_yield tA₁, h1_yield tA₂, h2_yield tB₁, h2_yield tB₂]
      · obtain ⟨tA₁, tB₁, rfl⟩ := parseForest_pair_elim cs₁
        obtain ⟨tA₂, tS₂, rfl⟩ := parseForest_pair_elim cs₂
        rw [h1_yield tA₁, h2_yield tB₁] at hy₁
        rw [h1_yield tA₂] at hy₂
        simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseForest.yield_nil,
          ParseTree.yield_leaf, List.append_nil, List.cons_append, List.nil_append] at hy₁ hy₂
        have hts : tS₂.yield = [true] := by
          have := hy₂.trans hy₁.symm
          simpa using this
        obtain ⟨ws', hws'⟩ := h0_head_false tS₂
        rw [hws'] at hts
        simp at hts
      · obtain ⟨tA₁, tS₁, rfl⟩ := parseForest_pair_elim cs₁
        obtain ⟨tA₂, tB₂, rfl⟩ := parseForest_pair_elim cs₂
        rw [h1_yield tA₁] at hy₁
        rw [h1_yield tA₂, h2_yield tB₂] at hy₂
        simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseForest.yield_nil,
          ParseTree.yield_leaf, List.append_nil, List.cons_append, List.nil_append] at hy₁ hy₂
        have hts : tS₁.yield = [true] := by
          have := hy₁.trans hy₂.symm
          simpa using this
        obtain ⟨ws', hws'⟩ := h0_head_false tS₁
        rw [hws'] at hts
        simp at hts
      · obtain ⟨tA₁, tS₁, rfl⟩ := parseForest_pair_elim cs₁
        obtain ⟨tA₂, tS₂, rfl⟩ := parseForest_pair_elim cs₂
        rw [h1_yield tA₁] at hy₁
        rw [h1_yield tA₂] at hy₂
        simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseForest.yield_nil,
          ParseTree.yield_leaf, List.append_nil, List.cons_append, List.nil_append] at hy₁ hy₂
        have h1 : tS₁.yield = ws := (List.cons.inj hy₁).2
        have h2 : tS₂.yield = ws := (List.cons.inj hy₂).2
        rw [h1_yield tA₁, h1_yield tA₂, ih tS₁ tS₂ h1 h2]
  have hreach : ∀ A : Fin 3, IsReachable witnessUnambigGrammar A := by
    intro A
    rw [isReachable_iff]
    fin_cases A
    · exact ⟨[], [], by simpa using ContextFreeGrammar.Derives.refl _⟩
    · refine ⟨[], [true], ?_⟩
      have h1 : witnessUnambigGrammar.Derives [.nonterminal 0]
          [.nonterminal 1, .nonterminal 2] :=
        ContextFreeGrammar.Produces.single ⟨_, hrSB, ContextFreeRule.Rewrites.input_output⟩
      have h2 := h1.trans (hdB.append_left [.nonterminal 1])
      simpa using h2
    · refine ⟨[false], [], ?_⟩
      have h1 : witnessUnambigGrammar.Derives [.nonterminal 0]
          [.nonterminal 1, .nonterminal 2] :=
        ContextFreeGrammar.Produces.single ⟨_, hrSB, ContextFreeRule.Rewrites.input_output⟩
      have h2 := h1.trans (hdA.append_right [.nonterminal 2])
      simpa using h2
  have hmem_aab : [false, false, true] ∈ witnessUnambigGrammar.language := by
    have h1 : witnessUnambigGrammar.Derives [.nonterminal 0]
        [.nonterminal 1, .nonterminal 0] :=
      ContextFreeGrammar.Produces.single ⟨_, hrSS, ContextFreeRule.Rewrites.input_output⟩
    have h2 : witnessUnambigGrammar.Derives [.nonterminal 0]
        [.nonterminal 1, .nonterminal 2] :=
      ContextFreeGrammar.Produces.single ⟨_, hrSB, ContextFreeRule.Rewrites.input_output⟩
    have h3 : witnessUnambigGrammar.Derives [.nonterminal 0]
        ([.terminal false] ++ [.terminal true]) := h2.trans (hdA.append hdB)
    have h4 : witnessUnambigGrammar.Derives [.nonterminal 0]
        ([.terminal false] ++ ([.terminal false] ++ [.terminal true])) :=
      h1.trans (hdA.append h3)
    simpa [ContextFreeGrammar.mem_language_iff] using h4
  have hnot_b : [true] ∉ witnessUnambigGrammar.language := by
    intro h
    obtain ⟨t, ht⟩ := derives_singleton_iff_exists_parseTree.mp h
    obtain ⟨ws, hws⟩ := h0_head_false t
    rw [hws] at ht
    simp at ht
  have hinf : (witnessUnambigGrammar.language : Set (List Bool)).Infinite := by
    rw [language_infinite_iff_exists_useful_prestar_finiteness]
    refine ⟨0, (isUseful_iff_productive_and_reachable witnessUnambigGrammar 0).mpr
      ⟨isProductive_iff.mpr ⟨[false, false, true], hmem_aab⟩, hreach 0⟩, ?_⟩
    refine mem_prestar_iff.mpr
      ⟨[.terminal false, .nonterminal 0], ⟨[false], [], by simp, by simp⟩, ?_⟩
    have h1 : witnessUnambigGrammar.Derives [.nonterminal 0]
        [.nonterminal 1, .nonterminal 0] :=
      ContextFreeGrammar.Produces.single ⟨_, hrSS, ContextFreeRule.Rewrites.input_output⟩
    exact h1.trans (hdA.append_right [.nonterminal 0])
  refine ⟨isExtendedCNF_iff.mpr ?_, allSymbolsOccur_iff.mpr ?_, isUnambiguous_iff.mpr h0_inj,
    hreach, hmem_aab, hnot_b, hinf⟩
  · intro r hr
    rw [isExtendedCNFRule_iff]
    simp only [witnessUnambigGrammarRules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨1, 2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 0, rfl⟩))
    · exact Or.inr (Or.inl ⟨false, rfl⟩)
    · exact Or.inr (Or.inl ⟨true, rfl⟩)
  · intro x
    cases x with
    | terminal b =>
      cases b
      · exact ⟨_, hrA, Or.inr (by simp)⟩
      · exact ⟨_, hrB, Or.inr (by simp)⟩
    | nonterminal A =>
      fin_cases A
      · exact ⟨_, hrSB, Or.inl rfl⟩
      · exact ⟨_, hrA, Or.inl rfl⟩
      · exact ⟨_, hrB, Or.inl rfl⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2410_19386
