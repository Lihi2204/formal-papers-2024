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

public import Mathlib.Data.Finset.Union
public import Papers.arxiv_2409_06972.TreePending
public import Papers.arxiv_2409_06972.RegularBridges
import Mathlib.Data.Finset.Prod

/-!
# Context-Free Simulation of Context-Bounded Linear Core General Grammars

This module formalizes both the paper's unguarded construction (`paperSimGrammar`) and its
repaired terminal-guarded context-free simulation (`unboundedSimGrammar`), together with:

* `boundedLists` and `binaryRules`: finite sets of length-`≤ u` context lists over binary rules.
* `paperSimGrammar`, `paperHom` ($\gamma$), `PaperSyncDerives`, and **Claim 3**
  (`claim3_paperSim_sound`).
* `unboundedSimGrammar` (repaired guarded context-free simulation), `SyncDerives`, and
  `SyncDerives.merge`: soundness (`unboundedSimGrammar_sound`) and completeness
  (`unboundedSimGrammar_complete`) without slow-branching.
* `isContextFree_of_bounded_ctx`: every linear core GG whose words admit derivation trees
  satisfying Conditions (1) and (2) of Theorem 1 generates a `Language.IsContextFree` language
  (used in `theorem3_literal_iff_isContextFree` as well as in the soundness projection for
  `simGrammar`).
-/

public section

namespace Papers.arxiv_2409_06972

universe u v w

variable {T : Type u} {N : Type v}

/-! ### Bounded lists of binary context rules -/

/-- All lists of length at most `u` with elements drawn from a finite set `bs`. -/
def boundedLists {α : Type*} [DecidableEq α] (bs : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 =>
    let prev := boundedLists bs n
    prev ∪ bs.biUnion fun a => prev.image (a :: ·)

theorem mem_boundedLists_iff {α : Type*} [DecidableEq α] {bs : Finset α} {u : ℕ} {l : List α} :
    l ∈ boundedLists bs u ↔ l.length ≤ u ∧ ∀ x ∈ l, x ∈ bs := by
  induction u generalizing l with
  | zero =>
    simp only [boundedLists, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, by simp⟩
    · rintro ⟨h, _⟩; exact h
  | succ n ih =>
    simp only [boundedLists, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro (⟨hlen, hmem⟩ | ⟨a, ha, rest, ⟨hlen, hmem⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hlen, hmem⟩
      · refine ⟨Nat.succ_le_succ hlen, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hmem x hx'
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => exact Or.inl ⟨Nat.zero_le n, by simp⟩
      | cons a rest =>
        simp only [List.length_cons] at hlen
        exact Or.inr ⟨a, hmem a List.mem_cons_self, rest,
          ⟨Nat.le_of_succ_le_succ hlen, fun x hx => hmem x (List.mem_cons_of_mem a hx)⟩, rfl⟩

/-- The finite set $P_{cs}$ of binary context-dependent rules `AB → CD` in `G`. -/
noncomputable def binaryRules (G : GeneralGrammar T N) : Finset (GeneralRule T N) := by
  classical
  exact G.rules.filter fun r => r.IsBinaryNonCF

theorem mem_binaryRules_iff {G : GeneralGrammar T N} {r : GeneralRule T N} :
    r ∈ binaryRules G ↔ r ∈ G.rules ∧ r.IsBinaryNonCF := by
  classical
  simp [binaryRules]

/-- Finite set of all context strings of length at most `u` over binary rules of `G`. -/
noncomputable def ctxLists (G : GeneralGrammar T N) (u : ℕ) : Finset (List (GeneralRule T N)) := by
  classical
  exact boundedLists (binaryRules G) u

theorem mem_ctxLists_iff {G : GeneralGrammar T N} {u : ℕ} {l : List (GeneralRule T N)} :
    l ∈ ctxLists G u ↔ l.length ≤ u ∧ ∀ r ∈ l, r ∈ G.rules ∧ r.IsBinaryNonCF := by
  classical
  simp [ctxLists, mem_boundedLists_iff, mem_binaryRules_iff]

/-- Simulation nonterminal $A_{l|r}$ encoding a nonterminal `A` together with its pending left
context list `l` and pending right context list `r`. -/
abbrev SimNT (T : Type u) (N : Type v) :=
  N × List (GeneralRule T N) × List (GeneralRule T N)

/-- The homomorphism $\gamma : V' \to V$ from `arXiv:2409.06972` (L723–724) erasing context
annotations: $\gamma(A_{l|r}) = A$ and $\gamma(a) = a$. -/
def paperHom : Symbol T (SimNT T N) → Symbol T N :=
  mapSymbolNT Prod.fst

theorem paperHom_terminal (a : T) :
    paperHom (N := N) (.terminal a) = .terminal a := by simp [paperHom]

theorem paperHom_nonterminal (s : SimNT T N) :
    paperHom (.nonterminal s) = .nonterminal s.1 := by simp [paperHom]

/-! ### Auxiliary CFG structural induction on terminal derivations -/

/-- Structural induction principle for context-free general grammars deriving a terminal word:
if `P` is closed under every rule `A → rhs ∈ H.rules` when each nonterminal in `rhs` produces a
subword satisfying `P`, then `H.Derives [.nonterminal A] (w.map .terminal)` implies `P A w`. -/
theorem cf_derives_terminal_ind {N' : Type w} (H : GeneralGrammar T N')
    (hcf : H.IsContextFree) (P : N' → List T → Prop)
    (hstep : ∀ r ∈ H.rules, ∀ A : N', r.lhs = [.nonterminal A] →
      ∀ (subs : List (List T)) (hlen : subs.length = r.rhs.length),
        (∀ (k : ℕ) (hk : k < r.rhs.length),
          match r.rhs[k] with
          | .terminal a => subs[k]'(by omega) = [a]
          | .nonterminal B => P B (subs[k]'(by omega))) →
        P A subs.flatten) :
    ∀ A w, H.Derives [.nonterminal A] (w.map Symbol.terminal) → P A w := by
  have hmain : ∀ (n : ℕ) (U : List (Symbol T N')) (w : List T),
      H.DerivesN n U (w.map Symbol.terminal) →
      ∃ (subs : List (List T)) (hlen : subs.length = U.length), subs.flatten = w ∧
        ∀ (k : ℕ) (hk : k < U.length),
          match U[k] with
          | .terminal a => subs[k]'(by omega) = [a]
          | .nonterminal B => P B (subs[k]'(by omega)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U w hdn
      cases hdn with
      | zero =>
        refine ⟨w.map fun a => [a], ?_, ?_, ?_⟩
        · simp
        · induction w with
          | nil => rfl
          | cons a as iha => simp [iha]
        · intro k hk
          simp only [List.getElem_map]
      | @succ m _ V _ hdm hpr =>
        -- Wait: induction from the FRONT (first step `U ⇒ V' ⇒^m w`) is cleaner!
        -- Decompose `H.DerivesN (m + 1) U (w.map .terminal)` at the first step.
        have hfront : ∀ (k : ℕ) (U₀ V₀ : List (Symbol T N')),
            H.DerivesN (k + 1) U₀ V₀ → ∃ V', H.Produces U₀ V' ∧ H.DerivesN k V' V₀ := by
          intro k
          induction k with
          | zero =>
            intro U₀ V₀ h1
            cases h1 with
            | succ h0 hp0 =>
              cases h0 with
              | zero => exact ⟨V₀, hp0, .zero _⟩
          | succ m' ihm =>
            intro U₀ V₀ h1
            cases h1 with
            | succ hsub hlast =>
              rcases ihm _ _ hsub with ⟨V', hU, hV'⟩
              exact ⟨V', hU, .succ hV' hlast⟩
        rcases hfront m U (w.map Symbol.terminal) (.succ hdm hpr) with ⟨V', hU_pr, hV'_der⟩
        rcases GeneralGrammar.produces_iff.mp hU_pr with ⟨r, hr, hrw⟩
        rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
        rcases GeneralRule.isContextFree_iff.mp ((GeneralGrammar.isContextFree_iff.mp hcf) r hr)
          with ⟨A, hl⟩
        rw [hl]
        rcases ih m (Nat.lt_succ_self m) (p ++ r.rhs ++ q) w hV'_der with
          ⟨subs, hlen, hflat, hmatch⟩
        have hlen_p : p.length ≤ subs.length := by rw [hlen]; simp
        have hlen_pr : p.length + r.rhs.length ≤ subs.length := by rw [hlen]; simp
        set subsP := subs.take p.length
        set subsR := (subs.drop p.length).take r.rhs.length
        set subsQ := subs.drop (p.length + r.rhs.length)
        have hsubs_eq : subs = subsP ++ subsR ++ subsQ := by
          simp only [subsP, subsR, subsQ]
          rw [List.append_assoc, ← List.drop_drop,
            List.take_append_drop, List.take_append_drop]
        have hlenP : subsP.length = p.length := List.length_take_of_le hlen_p
        have hlenR : subsR.length = r.rhs.length := by
          simp only [subsR, List.length_take, List.length_drop]
          omega
        have hlenQ : subsQ.length = q.length := by
          simp only [subsQ, List.length_drop, hlen, List.length_append]
          omega
        have hPA : P A subsR.flatten := by
          refine hstep r hr A hl subsR hlenR fun k hk => ?_
          have hk' : p.length + k < (p ++ r.rhs ++ q).length := by simp; omega
          have hm := hmatch (p.length + k) hk'
          have hsym : (p ++ r.rhs ++ q)[p.length + k]'hk' = r.rhs[k] := by
            have hget : (p ++ r.rhs ++ q)[p.length + k]? = some r.rhs[k] := by
              rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
                List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
            rw [List.getElem?_eq_getElem hk'] at hget
            exact Option.some.inj hget
          have hsub : subs[p.length + k]'(by omega) = subsR[k]'(by omega) := by
            simp only [subsR, List.getElem_take, List.getElem_drop]
          rw [hsym, hsub] at hm
          exact hm
        refine ⟨subsP ++ [subsR.flatten] ++ subsQ, ?_, ?_, ?_⟩
        · simp [hlenP, hlenQ]
        · rw [← hflat, hsubs_eq]
          simp [List.flatten_append]
        · intro k hk
          have hk_s : k < (subsP ++ [subsR.flatten] ++ subsQ).length := by
            simp only [List.length_append, hlenP, List.length_singleton, hlenQ] at hk ⊢; exact hk
          by_cases h1 : k < p.length
          · have hsym : (p ++ [.nonterminal A] ++ q)[k]'hk = p[k] := by
              have hget : (p ++ [.nonterminal A] ++ q)[k]? = some p[k] := by
                rw [List.append_assoc, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
              rw [List.getElem?_eq_getElem hk] at hget
              exact Option.some.inj hget
            have hsub : (subsP ++ [subsR.flatten] ++ subsQ)[k]'hk_s = subs[k]'(by omega) := by
              have hget : (subsP ++ [subsR.flatten] ++ subsQ)[k]? = some (subs[k]'(by omega)) := by
                rw [List.append_assoc, List.getElem?_append_left (by omega),
                  List.getElem?_eq_getElem (by omega)]
                simp [subsP]
              rw [List.getElem?_eq_getElem hk_s] at hget
              exact Option.some.inj hget
            have hk_v : k < (p ++ r.rhs ++ q).length := by simp; omega
            have hm := hmatch k hk_v
            have hsym_v : (p ++ r.rhs ++ q)[k]'hk_v = p[k] := by
              have hget : (p ++ r.rhs ++ q)[k]? = some p[k] := by
                rw [List.append_assoc, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
              rw [List.getElem?_eq_getElem hk_v] at hget
              exact Option.some.inj hget
            rw [hsym, hsub]; rw [hsym_v] at hm; exact hm
          · by_cases h2 : k = p.length
            · subst h2
              have hsym : (p ++ [.nonterminal A] ++ q)[p.length]'hk = .nonterminal A := by
                have hget : (p ++ [.nonterminal A] ++ q)[p.length]? = some (.nonterminal A) := by
                  rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                rw [List.getElem?_eq_getElem hk] at hget
                exact Option.some.inj hget
              have hsub : (subsP ++ [subsR.flatten] ++ subsQ)[p.length]'hk_s = subsR.flatten := by
                have hget : (subsP ++ [subsR.flatten] ++ subsQ)[p.length]? =
                    some subsR.flatten := by
                  rw [List.append_assoc, List.getElem?_append_right (by omega), hlenP,
                    Nat.sub_self]; rfl
                rw [List.getElem?_eq_getElem hk_s] at hget
                exact Option.some.inj hget
              rw [hsym, hsub]; exact hPA
            · have hk_gt : p.length + 1 ≤ k := by omega
              have hq_idx : k - (p.length + 1) < q.length := by simp at hk; omega
              have hsym : (p ++ [.nonterminal A] ++ q)[k]'hk = q[k - (p.length + 1)] := by
                have hget : (p ++ [.nonterminal A] ++ q)[k]? = some q[k - (p.length + 1)] := by
                  rw [List.getElem?_append_right (by simp; omega), List.length_append,
                    List.length_singleton, List.getElem?_eq_getElem hq_idx]
                rw [List.getElem?_eq_getElem hk] at hget
                exact Option.some.inj hget
              have hk_v : p.length + r.rhs.length + (k - (p.length + 1)) <
                  (p ++ r.rhs ++ q).length := by simp; omega
              have hsub : (subsP ++ [subsR.flatten] ++ subsQ)[k]'hk_s =
                  subs[p.length + r.rhs.length + (k - (p.length + 1))]'(by omega) := by
                have hget : (subsP ++ [subsR.flatten] ++ subsQ)[k]? =
                    some (subs[p.length + r.rhs.length + (k - (p.length + 1))]'(by omega)) := by
                  rw [List.getElem?_append_right (by simp [hlenP]; omega), List.length_append,
                    hlenP, List.length_singleton, List.getElem?_eq_getElem (by omega)]
                  simp [subsQ]
                rw [List.getElem?_eq_getElem hk_s] at hget
                exact Option.some.inj hget
              have hm := hmatch _ hk_v
              have hsym_v : (p ++ r.rhs ++ q)[p.length + r.rhs.length + (k - (p.length + 1))]'hk_v =
                  q[k - (p.length + 1)] := by
                have hget : (p ++ r.rhs ++ q)[p.length + r.rhs.length + (k - (p.length + 1))]? =
                    some q[k - (p.length + 1)] := by
                  rw [List.getElem?_append_right (by simp), List.length_append,
                    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hq_idx]
                rw [List.getElem?_eq_getElem hk_v] at hget
                exact Option.some.inj hget
              rw [hsym, hsub]; rw [hsym_v] at hm; exact hm
  intro A w hder
  rcases (GeneralGrammar.derives_iff_exists_derivesN _ _ _).mp hder with ⟨n, hdn⟩
  rcases hmain n [.nonterminal A] w hdn with ⟨subs, hlen, hflat, hmatch⟩
  rcases List.length_eq_one_iff.mp hlen with ⟨s0, rfl⟩
  have hm := hmatch 0 (by simp)
  simp only [List.getElem_cons_zero] at hm
  simp only [List.flatten_singleton] at hflat
  exact hflat ▸ hm

/-! ### Paper's unguarded construction (`paperSimGrammar`) and Claim 3 -/

/-- The paper's literal unguarded context-free simulation grammar $G'$ (`arXiv:2409.06972`,
Section 4, L684–703). Note that rule (I) omits the terminal guard `(l = [] ∨ x = []) ∧
(r = [] ∨ y = [])`, which breaks Claim 2 and `L(G') ⊆ L(G)`;
see `Counterexamples.lean` and `unboundedSimGrammar` below for the repaired guarded version. -/
noncomputable def paperSimGrammar (G : GeneralGrammar T N) (u : ℕ) :
    GeneralGrammar T (SimNT T N) := by
  classical
  let ctx := ctxLists G u
  let rules1 : Finset (GeneralRule T (SimNT T N)) :=
    (G.rules ×ˢ (ctx ×ˢ ctx)).biUnion fun ⟨r, l, rctx⟩ =>
      if h : r.IsLinearRule then
        if hterm : ∃ (A : N) (x : List T),
            r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal then
          let A := Classical.choose hterm
          let x := Classical.choose (Classical.choose_spec hterm)
          if l = [] ∧ rctx = [] then
            {⟨[.nonterminal (A, [], [])], x.map Symbol.terminal, ⟨(A, [], []), by simp⟩⟩}
          else ∅
        else if hlin : ∃ (A : N) (x y : List T) (E : N),
            r.lhs = [.nonterminal A] ∧
            r.rhs = x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal then
          let A := Classical.choose hlin
          let x := Classical.choose (Classical.choose_spec hlin)
          let y := Classical.choose (Classical.choose_spec (Classical.choose_spec hlin))
          let E := Classical.choose (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec hlin)))
          {⟨[.nonterminal (A, l, rctx)],
            x.map Symbol.terminal ++ [.nonterminal (E, l, rctx)] ++ y.map Symbol.terminal,
            ⟨(A, l, rctx), by simp⟩⟩}
        else ∅
      else ∅
  let rules2 : Finset (GeneralRule T (SimNT T N)) :=
    (G.rules ×ˢ (ctx ×ˢ (ctx ×ˢ ctx))).biUnion fun ⟨r, l, rctx, m⟩ =>
      if hbr : ∃ (A B C : N),
          r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B, .nonterminal C] then
        let A := Classical.choose hbr
        let B := Classical.choose (Classical.choose_spec hbr)
        let C := Classical.choose (Classical.choose_spec (Classical.choose_spec hbr))
        {⟨[.nonterminal (A, l, rctx)],
          [.nonterminal (B, l, m), .nonterminal (C, m, rctx)],
          ⟨(A, l, rctx), by simp⟩⟩}
      else ∅
  let rules3 : Finset (GeneralRule T (SimNT T N)) :=
    (binaryRules G ×ˢ (ctx ×ˢ (ctx ×ˢ ctx))).biUnion fun ⟨p, l, rctx, y⟩ =>
      if hlen : (p :: y).length ≤ u then
        if hbin : ∃ A B C D : N,
            p.lhs = [.nonterminal A, .nonterminal B] ∧
            p.rhs = [.nonterminal C, .nonterminal D] then
          let A := Classical.choose hbin
          let B := Classical.choose (Classical.choose_spec hbin)
          let C := Classical.choose (Classical.choose_spec (Classical.choose_spec hbin))
          let D := Classical.choose (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec hbin)))
          {⟨[.nonterminal (A, l, p :: y)], [.nonterminal (C, l, y)],
              ⟨(A, l, p :: y), by simp⟩⟩,
           ⟨[.nonterminal (B, p :: y, rctx)], [.nonterminal (D, y, rctx)],
              ⟨(B, p :: y, rctx), by simp⟩⟩}
        else ∅
      else ∅
  exact
    { initial := (G.initial, [], [])
      rules := rules1 ∪ rules2 ∪ rules3 }

/-- The initial symbol of `paperSimGrammar G u` is `(G.initial, [], [])`. -/
theorem paperSimGrammar_initial (G : GeneralGrammar T N) (u : ℕ) :
    (paperSimGrammar G u).initial = (G.initial, [], []) := by
  classical
  rfl

/-- Synchronized derivation steps of Claim 2 / Claim 3 (`\label{pre:GG:sup:kL}`, L787–819): each
macro-step applies either (1) a single linear/terminating or
branching rule from `(I)`–`(II)` of $G'$, or (2) a synchronized adjacent pair of context rules
`A_{x|py} → C_{x|y}` and `B_{py|z} → D_{y|z}` from `(III)` corresponding to a single rule
`p : AB → CD ∈ G.rules`. -/
inductive PaperSyncStep (G : GeneralGrammar T N) (u : ℕ) :
    List (Symbol T (SimNT T N)) → List (Symbol T (SimNT T N)) → Prop where
  | linear {pre suf : List (Symbol T (SimNT T N))} {A E : N} {x y : List T}
      {l rctx : List (GeneralRule T N)}
      (hr : ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧
        r.rhs = x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal)
      (hl : l ∈ ctxLists G u) (hrc : rctx ∈ ctxLists G u) :
      PaperSyncStep G u
        (pre ++ [.nonterminal (A, l, rctx)] ++ suf)
        (pre ++ (x.map Symbol.terminal ++ [.nonterminal (E, l, rctx)] ++ y.map Symbol.terminal) ++
          suf)
  | term {pre suf : List (Symbol T (SimNT T N))} {A : N} {x : List T}
      (hr : ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal) :
      PaperSyncStep G u
        (pre ++ [.nonterminal (A, [], [])] ++ suf)
        (pre ++ x.map Symbol.terminal ++ suf)
  | branch {pre suf : List (Symbol T (SimNT T N))} {A B C : N}
      {l rctx m : List (GeneralRule T N)}
      (hr : ∃ r ∈ G.rules, r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B, .nonterminal C])
      (hl : l ∈ ctxLists G u) (hrc : rctx ∈ ctxLists G u) (hm : m ∈ ctxLists G u) :
      PaperSyncStep G u
        (pre ++ [.nonterminal (A, l, rctx)] ++ suf)
        (pre ++ [.nonterminal (B, l, m), .nonterminal (C, m, rctx)] ++ suf)
  | ctxPair {pre suf : List (Symbol T (SimNT T N))} {p : GeneralRule T N} {A B C D : N}
      {x y z : List (GeneralRule T N)}
      (hp : p ∈ G.rules)
      (hlhs : p.lhs = [.nonterminal A, .nonterminal B])
      (hrhs : p.rhs = [.nonterminal C, .nonterminal D])
      (hx : x ∈ ctxLists G u) (hz : z ∈ ctxLists G u) (hpy : p :: y ∈ ctxLists G u) :
      PaperSyncStep G u
        (pre ++ [.nonterminal (A, x, p :: y), .nonterminal (B, p :: y, z)] ++ suf)
        (pre ++ [.nonterminal (C, x, y), .nonterminal (D, y, z)] ++ suf)

/-- **Claim 3 (`\label{GG:sup:kL}`, L814–819):** Every synchronized derivation in $G'$
(`Relation.ReflTransGen (PaperSyncStep G u)`) projects via $\gamma$ (`paperHom`) to a valid
derivation in `G`. -/
theorem claim3_paperSim_sound {G : GeneralGrammar T N} {u : ℕ}
    {w' : List (Symbol T (SimNT T N))}
    (hder : Relation.ReflTransGen (PaperSyncStep G u) [.nonterminal (G.initial, [], [])] w') :
    G.Derives [.nonterminal G.initial] (w'.map paperHom) := by
  induction hder with
  | refl =>
    simp only [List.map_cons, List.map_nil, paperHom_nonterminal]
    exact .refl _ _
  | tail _ hstep ih =>
    apply ih.tail
    cases hstep with
    | @linear pre suf _ _ _ _ _ _ hr _ _ =>
      rcases hr with ⟨r, hmem, hl, hrhs⟩
      refine GeneralGrammar.produces_iff.mpr
        ⟨r, hmem, GeneralRule.rewrites_iff.mpr ⟨pre.map paperHom, suf.map paperHom, ?_, ?_⟩⟩
      · simp [hl, paperHom]
      · simp [hrhs, paperHom, List.map_map, Function.comp_def]
    | @term pre suf _ _ hr =>
      rcases hr with ⟨r, hmem, hl, hrhs⟩
      refine GeneralGrammar.produces_iff.mpr
        ⟨r, hmem, GeneralRule.rewrites_iff.mpr ⟨pre.map paperHom, suf.map paperHom, ?_, ?_⟩⟩
      · simp [hl, paperHom]
      · simp [hrhs, paperHom, List.map_map, Function.comp_def]
    | @branch pre suf _ _ _ _ _ _ hr _ _ _ =>
      rcases hr with ⟨r, hmem, hl, hrhs⟩
      refine GeneralGrammar.produces_iff.mpr
        ⟨r, hmem, GeneralRule.rewrites_iff.mpr ⟨pre.map paperHom, suf.map paperHom, ?_, ?_⟩⟩
      · simp [hl, paperHom]
      · simp [hrhs, paperHom]
    | @ctxPair pre suf p _ _ _ _ _ _ _ hp hlhs hrhs _ _ _ =>
      refine GeneralGrammar.produces_iff.mpr
        ⟨p, hp, GeneralRule.rewrites_iff.mpr ⟨pre.map paperHom, suf.map paperHom, ?_, ?_⟩⟩
      · simp [hlhs, paperHom]
      · simp [hrhs, paperHom]

/-! ### Repaired terminal-guarded unbounded context-free simulation -/

/-- Helper extracting the components of a linear rule `A → x E y` uniquely (since `r.rhs` has a
unique nonterminal `E`). -/
private theorem linear_nt_components_unique {A A' E E' : N} {x x' y y' : List T}
    (hl : ([Symbol.nonterminal A] : List (Symbol T N)) = [.nonterminal A'])
    (hr : x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal =
      x'.map Symbol.terminal ++ [.nonterminal E'] ++ y'.map Symbol.terminal) :
    A = A' ∧ x = x' ∧ y = y' ∧ E = E' := by
  have hA : A = A' := Symbol.nonterminal.inj (List.cons.inj hl).1
  have hlen : x.length = x'.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[x.length]?) hr
      have hL : (x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal)[x.length]? =
          some (.nonterminal E) := by
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
          Nat.sub_self]; rfl
      have hR : (x'.map Symbol.terminal ++ [.nonterminal E'] ++ y'.map Symbol.terminal)[x.length]? =
          some (.terminal x'[x.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]; rfl
      rw [hL, hR] at hget; cases hget
    · have hget := congrArg (fun l => l[x'.length]?) hr
      have hL : (x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal)[x'.length]? =
          some (.terminal x[x'.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
          List.getElem?_eq_getElem hgt]; rfl
      have hR : (x'.map Symbol.terminal ++ [.nonterminal E'] ++
          y'.map Symbol.terminal)[x'.length]? = some (.nonterminal E') := by
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
          Nat.sub_self]; rfl
      rw [hL, hR] at hget; cases hget
  rw [List.append_assoc, List.append_assoc] at hr
  rcases List.append_inj hr (by simp [hlen]) with ⟨hx_map, hrest⟩
  rcases List.cons.inj hrest with ⟨hE_sym, hy_map⟩
  have hE : E = E' := Symbol.nonterminal.inj hE_sym
  have hx : x = x' := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hx_map
  have hy : y = y' := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hy_map
  exact ⟨hA, hx, hy, hE⟩

/-- Repaired terminal-guarded context-free simulation grammar `unboundedSimGrammar G u`.
In rule (I) for `A → x E y`, terminal emission on the left (`x ≠ []`) is permitted only when
`l = []`, and terminal emission on the right (`y ≠ []`) is permitted only when `r = []`. -/
noncomputable def unboundedSimGrammar (G : GeneralGrammar T N) (u : ℕ) :
    GeneralGrammar T (SimNT T N) := by
  classical
  let ctx := ctxLists G u
  let rules1 : Finset (GeneralRule T (SimNT T N)) :=
    (G.rules ×ˢ (ctx ×ˢ ctx)).biUnion fun ⟨r, l, rctx⟩ =>
      if hterm : ∃ (A : N) (x : List T),
          r.lhs = [.nonterminal A] ∧ r.rhs = x.map Symbol.terminal then
        let A := Classical.choose hterm
        let x := Classical.choose (Classical.choose_spec hterm)
        if l = [] ∧ rctx = [] then
          {⟨[.nonterminal (A, [], [])], x.map Symbol.terminal, ⟨(A, [], []), by simp⟩⟩}
        else ∅
      else if hlin : ∃ (A : N) (x y : List T) (E : N),
          r.lhs = [.nonterminal A] ∧
          r.rhs = x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal then
        let A := Classical.choose hlin
        let x := Classical.choose (Classical.choose_spec hlin)
        let y := Classical.choose (Classical.choose_spec (Classical.choose_spec hlin))
        let E := Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec hlin)))
        if (l = [] ∨ x = []) ∧ (rctx = [] ∨ y = []) then
          {⟨[.nonterminal (A, l, rctx)],
            x.map Symbol.terminal ++ [.nonterminal (E, l, rctx)] ++ y.map Symbol.terminal,
            ⟨(A, l, rctx), by simp⟩⟩}
        else ∅
      else ∅
  let rules2 : Finset (GeneralRule T (SimNT T N)) :=
    (G.rules ×ˢ (ctx ×ˢ (ctx ×ˢ ctx))).biUnion fun ⟨r, l, rctx, m⟩ =>
      if hbr : ∃ (A B C : N),
          r.lhs = [.nonterminal A] ∧ r.rhs = [.nonterminal B, .nonterminal C] then
        let A := Classical.choose hbr
        let B := Classical.choose (Classical.choose_spec hbr)
        let C := Classical.choose (Classical.choose_spec (Classical.choose_spec hbr))
        {⟨[.nonterminal (A, l, rctx)],
          [.nonterminal (B, l, m), .nonterminal (C, m, rctx)],
          ⟨(A, l, rctx), by simp⟩⟩}
      else ∅
  let rules3 : Finset (GeneralRule T (SimNT T N)) :=
    (binaryRules G ×ˢ (ctx ×ˢ (ctx ×ˢ ctx))).biUnion fun ⟨p, l, rctx, y⟩ =>
      if hlen : (p :: y).length ≤ u then
        if hbin : ∃ A B C D : N,
            p.lhs = [.nonterminal A, .nonterminal B] ∧
            p.rhs = [.nonterminal C, .nonterminal D] then
          let A := Classical.choose hbin
          let B := Classical.choose (Classical.choose_spec hbin)
          let C := Classical.choose (Classical.choose_spec (Classical.choose_spec hbin))
          let D := Classical.choose (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec hbin)))
          {⟨[.nonterminal (A, l, p :: y)], [.nonterminal (C, l, y)],
              ⟨(A, l, p :: y), by simp⟩⟩,
           ⟨[.nonterminal (B, p :: y, rctx)], [.nonterminal (D, y, rctx)],
              ⟨(B, p :: y, rctx), by simp⟩⟩}
        else ∅
      else ∅
  exact
    { initial := (G.initial, [], [])
      rules := rules1 ∪ rules2 ∪ rules3 }

/-- The initial symbol of `unboundedSimGrammar G u` is `(G.initial, [], [])`. -/
theorem unboundedSimGrammar_initial (G : GeneralGrammar T N) (u : ℕ) :
    (unboundedSimGrammar G u).initial = (G.initial, [], []) := by
  classical
  rfl

/-- Rule (I) terminating production in `paperSimGrammar G u`. -/
theorem paperSimGrammar_rule_term {G : GeneralGrammar T N} {u : ℕ}
    {r₀ : GeneralRule T N} (hr₀ : r₀ ∈ G.rules) {A : N} {x : List T}
    (hl₀ : r₀.lhs = [.nonterminal A]) (hrhs₀ : r₀.rhs = x.map Symbol.terminal) :
    ⟨[.nonterminal (A, [], [])], x.map Symbol.terminal, ⟨(A, [], []), List.mem_cons_self⟩⟩ ∈
      (paperSimGrammar G u).rules := by
  classical
  unfold paperSimGrammar
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  left; left
  have hnil : ([] : List (GeneralRule T N)) ∈ ctxLists G u := by
    rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le u, by simp⟩
  refine ⟨(r₀, [], []), ⟨hr₀, hnil, hnil⟩, ?_⟩
  have hlin : r₀.IsLinearRule := GeneralRule.isLinearRule_iff.mpr ⟨A, x, [], none, hl₀, by simpa⟩
  have hterm : ∃ (A' : N) (x' : List T),
      r₀.lhs = [.nonterminal A'] ∧ r₀.rhs = x'.map Symbol.terminal := ⟨A, x, hl₀, hrhs₀⟩
  simp only [hlin, hterm, ↓reduceDIte, and_self, ↓reduceIte, Finset.mem_singleton]
  have hspec := Classical.choose_spec (Classical.choose_spec hterm)
  have hA : A = Classical.choose hterm :=
    Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hspec.1)).1
  have hx : x = Classical.choose (Classical.choose_spec hterm) :=
    List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) (hrhs₀.symm.trans hspec.2)
  ext1 <;> simp [hA, hx]

/-- Rule (I) unguarded linear-NT production in `paperSimGrammar G u`. -/
theorem paperSimGrammar_rule_linear {G : GeneralGrammar T N} {u : ℕ}
    {r₀ : GeneralRule T N} (hr₀ : r₀ ∈ G.rules) {A E : N} {x y : List T}
    {l rctx : List (GeneralRule T N)}
    (hl₀ : r₀.lhs = [.nonterminal A])
    (hrhs₀ : r₀.rhs = x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal)
    (hl_mem : l ∈ ctxLists G u) (hrc_mem : rctx ∈ ctxLists G u) :
    ⟨[.nonterminal (A, l, rctx)],
      x.map Symbol.terminal ++ [.nonterminal (E, l, rctx)] ++ y.map Symbol.terminal,
      ⟨(A, l, rctx), List.mem_cons_self⟩⟩ ∈ (paperSimGrammar G u).rules := by
  classical
  unfold paperSimGrammar
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  left; left
  refine ⟨(r₀, l, rctx), ⟨hr₀, hl_mem, hrc_mem⟩, ?_⟩
  have hlr : r₀.IsLinearRule :=
    GeneralRule.isLinearRule_iff.mpr ⟨A, x, y, some E, hl₀, by simpa using hrhs₀⟩
  have hnot_term : ¬ ∃ (A' : N) (x' : List T),
      r₀.lhs = [.nonterminal A'] ∧ r₀.rhs = x'.map Symbol.terminal := by
    rintro ⟨_, x', _, hr'⟩
    have hmem : Symbol.nonterminal E ∈ x'.map Symbol.terminal := by rw [← hr', hrhs₀]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
  have hlin : ∃ (A' : N) (x' y' : List T) (E' : N),
      r₀.lhs = [.nonterminal A'] ∧
      r₀.rhs = x'.map Symbol.terminal ++ [.nonterminal E'] ++ y'.map Symbol.terminal :=
    ⟨A, x, y, E, hl₀, hrhs₀⟩
  simp only [hlr, hnot_term, hlin, ↓reduceDIte, Finset.mem_singleton]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hlin)))
  rcases linear_nt_components_unique (hl₀.symm.trans hspec.1) (hrhs₀.symm.trans hspec.2)
    with ⟨hA, hx, hy, hE⟩
  ext1 <;> simp [hA, hx, hy, hE]

/-- Rule (II) branching production in `paperSimGrammar G u`. -/
theorem paperSimGrammar_rule_branch {G : GeneralGrammar T N} {u : ℕ}
    {r₀ : GeneralRule T N} (hr₀ : r₀ ∈ G.rules) {A B C : N}
    {l rctx m : List (GeneralRule T N)}
    (hl₀ : r₀.lhs = [.nonterminal A]) (hrhs₀ : r₀.rhs = [.nonterminal B, .nonterminal C])
    (hl_mem : l ∈ ctxLists G u) (hrc_mem : rctx ∈ ctxLists G u) (hm_mem : m ∈ ctxLists G u) :
    ⟨[.nonterminal (A, l, rctx)],
      [.nonterminal (B, l, m), .nonterminal (C, m, rctx)],
      ⟨(A, l, rctx), List.mem_cons_self⟩⟩ ∈ (paperSimGrammar G u).rules := by
  classical
  unfold paperSimGrammar
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  left; right
  refine ⟨(r₀, l, rctx, m), ⟨hr₀, hl_mem, hrc_mem, hm_mem⟩, ?_⟩
  have hbr : ∃ (A' B' C' : N),
      r₀.lhs = [.nonterminal A'] ∧ r₀.rhs = [.nonterminal B', .nonterminal C'] :=
    ⟨A, B, C, hl₀, hrhs₀⟩
  simp only [hbr, ↓reduceDIte, Finset.mem_singleton]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hbr))
  have hA : A = Classical.choose hbr :=
    Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hspec.1)).1
  have hB : B = Classical.choose (Classical.choose_spec hbr) :=
    Symbol.nonterminal.inj (List.cons.inj (hrhs₀.symm.trans hspec.2)).1
  have hC : C = Classical.choose (Classical.choose_spec (Classical.choose_spec hbr)) :=
    Symbol.nonterminal.inj (List.cons.inj (List.cons.inj (hrhs₀.symm.trans hspec.2)).2).1
  ext1 <;> simp [hA, hB, hC]

/-- Rule (III) left context-popping production in `paperSimGrammar G u`. -/
theorem paperSimGrammar_rule_ctx_left {G : GeneralGrammar T N} {u : ℕ}
    {p : GeneralRule T N} {A B C D : N} {l y : List (GeneralRule T N)}
    (hp : p ∈ G.rules) (hpl : p.lhs = [.nonterminal A, .nonterminal B])
    (hpr : p.rhs = [.nonterminal C, .nonterminal D])
    (hl_mem : l ∈ ctxLists G u) (hpy_mem : p :: y ∈ ctxLists G u) :
    ⟨[.nonterminal (A, l, p :: y)], [.nonterminal (C, l, y)],
      ⟨(A, l, p :: y), List.mem_cons_self⟩⟩ ∈ (paperSimGrammar G u).rules := by
  classical
  unfold paperSimGrammar
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  right
  have hnil : ([] : List (GeneralRule T N)) ∈ ctxLists G u := by
    rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le u, by simp⟩
  have hy_mem : y ∈ ctxLists G u := by
    rw [mem_ctxLists_iff] at hpy_mem ⊢
    exact ⟨by have := hpy_mem.1; simp at this; omega,
      fun q hq => hpy_mem.2 q (List.mem_cons_of_mem p hq)⟩
  have hp_bin : p ∈ binaryRules G :=
    mem_binaryRules_iff.mpr ⟨hp, GeneralRule.isBinaryNonCF_iff.mpr ⟨A, B, C, D, hpl, hpr⟩⟩
  refine ⟨(p, l, [], y), ⟨hp_bin, hl_mem, hnil, hy_mem⟩, ?_⟩
  have hlen : (p :: y).length ≤ u := (mem_ctxLists_iff.mp hpy_mem).1
  have hbin : ∃ A' B' C' D' : N,
      p.lhs = [.nonterminal A', .nonterminal B'] ∧ p.rhs = [.nonterminal C', .nonterminal D'] :=
    ⟨A, B, C, D, hpl, hpr⟩
  simp only [hlen, hbin, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
  left
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hbin)))
  have hA : A = Classical.choose hbin :=
    Symbol.nonterminal.inj (List.cons.inj (hpl.symm.trans hspec.1)).1
  have hC : C = Classical.choose (Classical.choose_spec (Classical.choose_spec hbin)) :=
    Symbol.nonterminal.inj (List.cons.inj (hpr.symm.trans hspec.2)).1
  ext1 <;> simp [hA, hC]

/-- Rule (III) right context-popping production in `paperSimGrammar G u`. -/
theorem paperSimGrammar_rule_ctx_right {G : GeneralGrammar T N} {u : ℕ}
    {p : GeneralRule T N} {A B C D : N} {rctx y : List (GeneralRule T N)}
    (hp : p ∈ G.rules) (hpl : p.lhs = [.nonterminal A, .nonterminal B])
    (hpr : p.rhs = [.nonterminal C, .nonterminal D])
    (hrc_mem : rctx ∈ ctxLists G u) (hpy_mem : p :: y ∈ ctxLists G u) :
    ⟨[.nonterminal (B, p :: y, rctx)], [.nonterminal (D, y, rctx)],
      ⟨(B, p :: y, rctx), List.mem_cons_self⟩⟩ ∈ (paperSimGrammar G u).rules := by
  classical
  unfold paperSimGrammar
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  right
  have hnil : ([] : List (GeneralRule T N)) ∈ ctxLists G u := by
    rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le u, by simp⟩
  have hy_mem : y ∈ ctxLists G u := by
    rw [mem_ctxLists_iff] at hpy_mem ⊢
    exact ⟨by have := hpy_mem.1; simp at this; omega,
      fun q hq => hpy_mem.2 q (List.mem_cons_of_mem p hq)⟩
  have hp_bin : p ∈ binaryRules G :=
    mem_binaryRules_iff.mpr ⟨hp, GeneralRule.isBinaryNonCF_iff.mpr ⟨A, B, C, D, hpl, hpr⟩⟩
  refine ⟨(p, [], rctx, y), ⟨hp_bin, hnil, hrc_mem, hy_mem⟩, ?_⟩
  have hlen : (p :: y).length ≤ u := (mem_ctxLists_iff.mp hpy_mem).1
  have hbin : ∃ A' B' C' D' : N,
      p.lhs = [.nonterminal A', .nonterminal B'] ∧ p.rhs = [.nonterminal C', .nonterminal D'] :=
    ⟨A, B, C, D, hpl, hpr⟩
  simp only [hlen, hbin, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
  right
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hbin)))
  have hB : B = Classical.choose (Classical.choose_spec hbin) :=
    Symbol.nonterminal.inj (List.cons.inj (List.cons.inj (hpl.symm.trans hspec.1)).2).1
  have hD : D = Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hbin))) :=
    Symbol.nonterminal.inj (List.cons.inj (List.cons.inj (hpr.symm.trans hspec.2)).2).1
  ext1 <;> simp [hB, hD]

/-- Every rule of `unboundedSimGrammar G u` is context-free. -/
theorem unboundedSimGrammar_isContextFree (G : GeneralGrammar T N) (u : ℕ) :
    (unboundedSimGrammar G u).IsContextFree := by
  classical
  rw [GeneralGrammar.isContextFree_iff]
  intro r hr
  unfold unboundedSimGrammar at hr
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product] at hr
  rcases hr with (⟨⟨r₀, l, rctx⟩, _, hr⟩ | ⟨⟨r₀, l, rctx, m⟩, _, hr⟩) |
    ⟨⟨p, l, rctx, y⟩, _, hr⟩
  · split_ifs at hr with hterm hlr hlin hguard
    · simp only [Finset.mem_singleton] at hr; subst hr
      exact GeneralRule.isContextFree_iff.mpr ⟨_, rfl⟩
    · simp at hr
    · simp only [Finset.mem_singleton] at hr; subst hr
      exact GeneralRule.isContextFree_iff.mpr ⟨_, rfl⟩
    · simp at hr
    · simp at hr
  · split_ifs at hr with hbr
    · simp only [Finset.mem_singleton] at hr; subst hr
      exact GeneralRule.isContextFree_iff.mpr ⟨_, rfl⟩
    · simp at hr
  · split_ifs at hr with hlen hbin
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact GeneralRule.isContextFree_iff.mpr ⟨_, rfl⟩
    · simp at hr
    · simp at hr

/-- Exact classification of rules belonging to `unboundedSimGrammar G u`. -/
theorem mem_unboundedSimGrammar_rules_iff {G : GeneralGrammar T N} {u : ℕ}
    {r : GeneralRule T (SimNT T N)} :
    r ∈ (unboundedSimGrammar G u).rules ↔
      (∃ (A : N) (x : List T),
        (∃ r₀ ∈ G.rules, r₀.lhs = [.nonterminal A] ∧ r₀.rhs = x.map Symbol.terminal) ∧
        r.lhs = [.nonterminal (A, [], [])] ∧ r.rhs = x.map Symbol.terminal) ∨
      (∃ (A E : N) (x y : List T) (l rctx : List (GeneralRule T N)),
        (∃ r₀ ∈ G.rules, r₀.lhs = [.nonterminal A] ∧
          r₀.rhs = x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal) ∧
        l ∈ ctxLists G u ∧ rctx ∈ ctxLists G u ∧
        (l = [] ∨ x = []) ∧ (rctx = [] ∨ y = []) ∧
        r.lhs = [.nonterminal (A, l, rctx)] ∧
        r.rhs = x.map Symbol.terminal ++ [.nonterminal (E, l, rctx)] ++ y.map Symbol.terminal) ∨
      (∃ (A B C : N) (l rctx m : List (GeneralRule T N)),
        (∃ r₀ ∈ G.rules, r₀.lhs = [.nonterminal A] ∧
          r₀.rhs = [.nonterminal B, .nonterminal C]) ∧
        l ∈ ctxLists G u ∧ rctx ∈ ctxLists G u ∧ m ∈ ctxLists G u ∧
        r.lhs = [.nonterminal (A, l, rctx)] ∧
        r.rhs = [.nonterminal (B, l, m), .nonterminal (C, m, rctx)]) ∨
      (∃ (p : GeneralRule T N) (A B C D : N) (l y : List (GeneralRule T N)),
        p ∈ G.rules ∧ p.lhs = [.nonterminal A, .nonterminal B] ∧
        p.rhs = [.nonterminal C, .nonterminal D] ∧
        l ∈ ctxLists G u ∧ p :: y ∈ ctxLists G u ∧
        r.lhs = [.nonterminal (A, l, p :: y)] ∧ r.rhs = [.nonterminal (C, l, y)]) ∨
      (∃ (p : GeneralRule T N) (A B C D : N) (rctx y : List (GeneralRule T N)),
        p ∈ G.rules ∧ p.lhs = [.nonterminal A, .nonterminal B] ∧
        p.rhs = [.nonterminal C, .nonterminal D] ∧
        rctx ∈ ctxLists G u ∧ p :: y ∈ ctxLists G u ∧
        r.lhs = [.nonterminal (B, p :: y, rctx)] ∧ r.rhs = [.nonterminal (D, y, rctx)]) := by
  classical
  unfold unboundedSimGrammar
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  constructor
  · rintro ((⟨⟨r₀, l, rctx⟩, ⟨hr₀, hl, hrc⟩, hr⟩ | ⟨⟨r₀, l, rctx, m⟩, ⟨hr₀, hl, hrc, hm⟩, hr⟩) |
      ⟨⟨p, l, rctx, y⟩, ⟨hp, hl, hrc, hy⟩, hr⟩)
    · split_ifs at hr with hterm hlr hlin hguard
      · simp only [Finset.mem_singleton] at hr
        have hspec := Classical.choose_spec (Classical.choose_spec hterm)
        subst hr
        exact Or.inl ⟨_, _, ⟨r₀, hr₀, hspec⟩, rfl, rfl⟩
      · simp at hr
      · simp only [Finset.mem_singleton] at hr
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec hlin)))
        subst hr
        exact Or.inr (Or.inl ⟨_, _, _, _, l, rctx, ⟨r₀, hr₀, hspec⟩, hl, hrc,
          hguard.1, hguard.2, rfl, rfl⟩)
      · simp at hr
      · simp at hr
    · split_ifs at hr with hbr
      · simp only [Finset.mem_singleton] at hr
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hbr))
        subst hr
        exact Or.inr (Or.inr (Or.inl ⟨_, _, _, l, rctx, m, ⟨r₀, hr₀, hspec⟩, hl, hrc, hm,
          rfl, rfl⟩))
      · simp at hr
    · split_ifs at hr with hlen hbin
      · rcases mem_binaryRules_iff.mp hp with ⟨hp_mem, hp_bin⟩
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec hbin)))
        have hpy : p :: y ∈ ctxLists G u := by
          rw [mem_ctxLists_iff] at hy ⊢
          refine ⟨hlen, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hp_mem, hp_bin⟩
          · exact hy.2 q hq'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, _, _, _, _, l, y, hp_mem, hspec.1, hspec.2,
            hl, hpy, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, _, _, _, _, rctx, y, hp_mem, hspec.1, hspec.2,
            hrc, hpy, rfl, rfl⟩)))
      · simp at hr
      · simp at hr
  · rintro (⟨A, x, ⟨r₀, hr₀, hl₀, hrhs₀⟩, hl, hrhs⟩ |
      ⟨A, E, x, y, l, rctx, ⟨r₀, hr₀, hl₀, hrhs₀⟩, hl_mem, hrc_mem, hgx, hgy, hl, hrhs⟩ |
      ⟨A, B, C, l, rctx, m, ⟨r₀, hr₀, hl₀, hrhs₀⟩, hl_mem, hrc_mem, hm_mem, hl, hrhs⟩ |
      ⟨p, A, B, C, D, l, y, hp, hpl, hpr, hl_mem, hpy_mem, hl, hrhs⟩ |
      ⟨p, A, B, C, D, rctx, y, hp, hpl, hpr, hrc_mem, hpy_mem, hl, hrhs⟩)
    · left; left
      have hnil : ([] : List (GeneralRule T N)) ∈ ctxLists G u := by
        rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le u, by simp⟩
      refine ⟨(r₀, [], []), ⟨hr₀, hnil, hnil⟩, ?_⟩
      have hterm : ∃ (A' : N) (x' : List T),
          r₀.lhs = [.nonterminal A'] ∧ r₀.rhs = x'.map Symbol.terminal := ⟨A, x, hl₀, hrhs₀⟩
      simp only [hterm, ↓reduceDIte, and_self, ↓reduceIte, Finset.mem_singleton]
      have hspec := Classical.choose_spec (Classical.choose_spec hterm)
      have hA : A = Classical.choose hterm :=
        Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hspec.1)).1
      have hx : x = Classical.choose (Classical.choose_spec hterm) :=
        List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) (hrhs₀.symm.trans hspec.2)
      ext1
      · rw [hl, hA]
      · rw [hrhs, hx]
    · left; left
      refine ⟨(r₀, l, rctx), ⟨hr₀, hl_mem, hrc_mem⟩, ?_⟩
      have hnot_term : ¬ ∃ (A' : N) (x' : List T),
          r₀.lhs = [.nonterminal A'] ∧ r₀.rhs = x'.map Symbol.terminal := by
        rintro ⟨_, x', _, hx'⟩
        have hmem : Symbol.nonterminal E ∈ x'.map Symbol.terminal := by
          rw [← hx', hrhs₀]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
      have hlin : ∃ (A' : N) (x' y' : List T) (E' : N),
          r₀.lhs = [.nonterminal A'] ∧
          r₀.rhs = x'.map Symbol.terminal ++ [.nonterminal E'] ++ y'.map Symbol.terminal :=
        ⟨A, x, y, E, hl₀, hrhs₀⟩
      simp only [hnot_term, ↓reduceDIte, hlin]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec hlin)))
      rcases linear_nt_components_unique (hl₀.symm.trans hspec.1) (hrhs₀.symm.trans hspec.2) with
        ⟨hA, hx, hy, hE⟩
      split_ifs with hguard
      · simp only [Finset.mem_singleton]
        ext1
        · rw [hl, hA]
        · rw [hrhs, hE, hx, hy]
      · exact (hguard ⟨by rw [← hx]; exact hgx, by rw [← hy]; exact hgy⟩).elim
    · left; right
      refine ⟨(r₀, l, rctx, m), ⟨hr₀, hl_mem, hrc_mem, hm_mem⟩, ?_⟩
      have hbr : ∃ (A' B' C' : N),
          r₀.lhs = [.nonterminal A'] ∧ r₀.rhs = [.nonterminal B', .nonterminal C'] :=
        ⟨A, B, C, hl₀, hrhs₀⟩
      simp only [hbr, ↓reduceDIte, Finset.mem_singleton]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hbr))
      have hA : A = Classical.choose hbr :=
        Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hspec.1)).1
      have hBC := hrhs₀.symm.trans hspec.2
      have hB : B = Classical.choose (Classical.choose_spec hbr) :=
        Symbol.nonterminal.inj (List.cons.inj hBC).1
      have hC : C = Classical.choose (Classical.choose_spec (Classical.choose_spec hbr)) :=
        Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hBC).2).1
      ext1
      · rw [hl, hA]
      · rw [hrhs, hB, hC]
    · right
      have hnil : ([] : List (GeneralRule T N)) ∈ ctxLists G u := by
        rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le u, by simp⟩
      have hpy' := (mem_ctxLists_iff.mp hpy_mem)
      have hy_mem : y ∈ ctxLists G u := by
        rw [mem_ctxLists_iff]
        exact ⟨Nat.le_of_succ_le (by simpa using hpy'.1),
          fun q hq => hpy'.2 q (List.mem_cons_of_mem p hq)⟩
      have hp_bin : p ∈ binaryRules G :=
        mem_binaryRules_iff.mpr ⟨hp, GeneralRule.isBinaryNonCF_iff.mpr ⟨A, B, C, D, hpl, hpr⟩⟩
      refine ⟨(p, l, [], y), ⟨hp_bin, hl_mem, hnil, hy_mem⟩, ?_⟩
      have hbin : ∃ A' B' C' D' : N,
          p.lhs = [.nonterminal A', .nonterminal B'] ∧
          p.rhs = [.nonterminal C', .nonterminal D'] := ⟨A, B, C, D, hpl, hpr⟩
      simp only [hpy'.1, ↓reduceDIte, hbin, Finset.mem_insert, Finset.mem_singleton]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec hbin)))
      have hA : A = Classical.choose hbin :=
        Symbol.nonterminal.inj (List.cons.inj (hpl.symm.trans hspec.1)).1
      have hC : C = Classical.choose (Classical.choose_spec (Classical.choose_spec hbin)) :=
        Symbol.nonterminal.inj (List.cons.inj (hpr.symm.trans hspec.2)).1
      left
      ext1
      · rw [hl, hA]
      · rw [hrhs, hC]
    · right
      have hnil : ([] : List (GeneralRule T N)) ∈ ctxLists G u := by
        rw [mem_ctxLists_iff]; exact ⟨Nat.zero_le u, by simp⟩
      have hpy' := (mem_ctxLists_iff.mp hpy_mem)
      have hy_mem : y ∈ ctxLists G u := by
        rw [mem_ctxLists_iff]
        exact ⟨Nat.le_of_succ_le (by simpa using hpy'.1),
          fun q hq => hpy'.2 q (List.mem_cons_of_mem p hq)⟩
      have hp_bin : p ∈ binaryRules G :=
        mem_binaryRules_iff.mpr ⟨hp, GeneralRule.isBinaryNonCF_iff.mpr ⟨A, B, C, D, hpl, hpr⟩⟩
      refine ⟨(p, [], rctx, y), ⟨hp_bin, hnil, hrc_mem, hy_mem⟩, ?_⟩
      have hbin : ∃ A' B' C' D' : N,
          p.lhs = [.nonterminal A', .nonterminal B'] ∧
          p.rhs = [.nonterminal C', .nonterminal D'] := ⟨A, B, C, D, hpl, hpr⟩
      simp only [hpy'.1, ↓reduceDIte, hbin, Finset.mem_insert, Finset.mem_singleton]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec hbin)))
      have hB : B = Classical.choose (Classical.choose_spec hbin) :=
        Symbol.nonterminal.inj (List.cons.inj (List.cons.inj (hpl.symm.trans hspec.1)).2).1
      have hD : D = Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec hbin))) :=
        Symbol.nonterminal.inj (List.cons.inj (List.cons.inj (hpr.symm.trans hspec.2)).2).1
      right
      ext1
      · rw [hl, hB]
      · rw [hrhs, hD]

/-! ### Synchronized derivation semantics and soundness of `unboundedSimGrammar` -/

/-- Synchronized open derivation `SyncDerives G l r s₁ s₂`: a sequence of internal `G`-steps
interleaved with left boundary context-rule events `l` (on the leftmost symbol) and right boundary
context-rule events `r` (on the rightmost symbol). -/
inductive SyncDerives (G : GeneralGrammar T N) :
    List (GeneralRule T N) → List (GeneralRule T N) →
    List (Symbol T N) → List (Symbol T N) → Prop where
  | refl (s : List (Symbol T N)) : SyncDerives G [] [] s s
  | internal {l r : List (GeneralRule T N)} {s₁ s₂ s₃ : List (Symbol T N)}
      (hstep : G.Produces s₁ s₂) (hrest : SyncDerives G l r s₂ s₃) :
      SyncDerives G l r s₁ s₃
  | leftEvent {p : GeneralRule T N} {l r : List (GeneralRule T N)}
      {A B C D : N} {s₁ s₂ : List (Symbol T N)}
      (hp : p ∈ G.rules) (hl : p.lhs = [.nonterminal A, .nonterminal B])
      (hrhs : p.rhs = [.nonterminal C, .nonterminal D])
      (hrest : SyncDerives G l r (.nonterminal D :: s₁) s₂) :
      SyncDerives G (p :: l) r (.nonterminal B :: s₁) s₂
  | rightEvent {p : GeneralRule T N} {l r : List (GeneralRule T N)}
      {A B C D : N} {s₁ s₂ : List (Symbol T N)}
      (hp : p ∈ G.rules) (hl : p.lhs = [.nonterminal A, .nonterminal B])
      (hrhs : p.rhs = [.nonterminal C, .nonterminal D])
      (hrest : SyncDerives G l r (s₁ ++ [.nonterminal C]) s₂) :
      SyncDerives G l (p :: r) (s₁ ++ [.nonterminal A]) s₂

theorem SyncDerives.to_derives {G : GeneralGrammar T N} {s₁ s₂ : List (Symbol T N)}
    (h : SyncDerives G [] [] s₁ s₂) : G.Derives s₁ s₂ := by
  have haux : ∀ l r s₁ s₂, SyncDerives G l r s₁ s₂ → l = [] → r = [] → G.Derives s₁ s₂ := by
    intro l r s₁ s₂ hd
    induction hd with
    | refl _ => intro _ _; exact .refl _ _
    | internal hstep _ ih =>
      intro hl hr; exact ((GeneralGrammar.Derives.refl _ _).tail hstep).trans (ih hl hr)
    | leftEvent => intro hl _; cases hl
    | rightEvent => intro _ hr; cases hr
  exact haux [] [] s₁ s₂ h rfl rfl

theorem SyncDerives.frame_left {G : GeneralGrammar T N} {r : List (GeneralRule T N)}
    {s₁ s₂ : List (Symbol T N)} (x : List (Symbol T N)) (h : SyncDerives G [] r s₁ s₂) :
    SyncDerives G [] r (x ++ s₁) (x ++ s₂) := by
  generalize hl : ([] : List (GeneralRule T N)) = l at h
  induction h with
  | refl s => exact .refl (x ++ s)
  | internal hstep _ ih => exact .internal (hstep.append_left x) (ih hl)
  | leftEvent => cases hl
  | rightEvent hp hlhs hrhs _ ih =>
    rw [← List.append_assoc]
    exact .rightEvent hp hlhs hrhs (by rw [List.append_assoc]; exact ih hl)

theorem SyncDerives.frame_right {G : GeneralGrammar T N} {l : List (GeneralRule T N)}
    {s₁ s₂ : List (Symbol T N)} (y : List (Symbol T N)) (h : SyncDerives G l [] s₁ s₂) :
    SyncDerives G l [] (s₁ ++ y) (s₂ ++ y) := by
  generalize hr : ([] : List (GeneralRule T N)) = r at h
  induction h with
  | refl s => exact .refl (s ++ y)
  | internal hstep _ ih => exact .internal (hstep.append_right y) (ih hr)
  | leftEvent hp hlhs hrhs _ ih =>
    rw [List.cons_append]
    exact .leftEvent hp hlhs hrhs (by rw [← List.cons_append]; exact ih hr)
  | rightEvent => cases hr

/-- Synchronized merge of two adjacent subderivations sharing an internal context channel `m`:
every right-boundary event `p` from the left subderivation meets its matching left-boundary event
`p` from the right subderivation to fire the genuine `G`-rule `p : AB → CD`. -/
theorem SyncDerives.merge {G : GeneralGrammar T N} {l m r : List (GeneralRule T N)}
    {s₁ t₁ s₂ t₂ : List (Symbol T N)}
    (h₁ : SyncDerives G l m s₁ t₁) (h₂ : SyncDerives G m r s₂ t₂) :
    SyncDerives G l r (s₁ ++ s₂) (t₁ ++ t₂) := by
  induction h₁ generalizing r s₂ t₂ with
  | refl s₁ =>
    generalize hm : ([] : List (GeneralRule T N)) = m at h₂
    induction h₂ with
    | refl s₂ => exact .refl (s₁ ++ s₂)
    | internal hstep _ ih2 => exact .internal (hstep.append_left s₁) (ih2 hm)
    | leftEvent => cases hm
    | rightEvent hp hlhs hrhs _ ih2 =>
      rw [← List.append_assoc]
      exact .rightEvent hp hlhs hrhs (by rw [List.append_assoc]; exact ih2 hm)
  | internal hstep _ ih1 =>
    exact .internal (hstep.append_right s₂) (ih1 h₂)
  | leftEvent hp hlhs hrhs _ ih1 =>
    rw [List.cons_append]
    exact .leftEvent hp hlhs hrhs (by rw [← List.cons_append]; exact ih1 h₂)
  | @rightEvent p l m' A B C D s₁' t₁ hp hlhs hrhs h₁' ih1 =>
    generalize hm : p :: m' = m at h₂
    induction h₂ with
    | refl _ => cases hm
    | internal hstep _ ih2 =>
      exact .internal (hstep.append_left (s₁' ++ [.nonterminal A])) (ih2 hm)
    | @leftEvent p' m'' r' A' B' C' D' s₂' t₂ hp' hlhs' hrhs' h₂' _ =>
      rcases List.cons.inj hm with ⟨rfl, rfl⟩
      have hAB := hlhs.symm.trans hlhs'
      have hCD := hrhs.symm.trans hrhs'
      have hA : A = A' := Symbol.nonterminal.inj (List.cons.inj hAB).1
      have hB : B = B' := Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hAB).2).1
      have hC : C = C' := Symbol.nonterminal.inj (List.cons.inj hCD).1
      have hD : D = D' := Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hCD).2).1
      subst hA; subst hB; subst hC; subst hD
      have hprod : G.Produces ((s₁' ++ [.nonterminal A]) ++ (.nonterminal B :: s₂'))
          ((s₁' ++ [.nonterminal C]) ++ (.nonterminal D :: s₂')) := by
        refine GeneralGrammar.produces_iff.mpr
          ⟨p, hp, GeneralRule.rewrites_iff.mpr ⟨s₁', s₂', ?_, ?_⟩⟩
        · simp [hlhs, List.append_assoc]
        · simp [hrhs, List.append_assoc]
      exact .internal hprod (ih1 h₂')
    | rightEvent hp' hlhs' hrhs' _ ih2 =>
      rw [← List.append_assoc]
      exact .rightEvent hp' hlhs' hrhs' (by rw [List.append_assoc]; exact ih2 hm)

/-- Soundness of the repaired guarded simulation `unboundedSimGrammar G u`: every word derived by
`unboundedSimGrammar G u` belongs to `G.language`. -/
theorem unboundedSimGrammar_sound (G : GeneralGrammar T N) (u : ℕ) :
    ∀ w ∈ (unboundedSimGrammar G u).language, w ∈ G.language := by
  have hsync : ∀ (s : SimNT T N) (w : List T),
      (unboundedSimGrammar G u).Derives [.nonterminal s] (w.map Symbol.terminal) →
      SyncDerives G s.2.1 s.2.2 [.nonterminal s.1] (w.map Symbol.terminal) := by
    refine cf_derives_terminal_ind (unboundedSimGrammar G u)
      (unboundedSimGrammar_isContextFree G u)
      (fun s w => SyncDerives G s.2.1 s.2.2 [.nonterminal s.1] (w.map Symbol.terminal)) ?_
    intro r hr s hl subs hlen hmatch
    rcases mem_unboundedSimGrammar_rules_iff.mp hr with
      ⟨A, x, ⟨r₀, hr₀, hl₀, hrhs₀⟩, hrl, hrr⟩ |
      ⟨A, E, x, y, l, rctx, ⟨r₀, hr₀, hl₀, hrhs₀⟩, _, _, hgx, hgy, hrl, hrr⟩ |
      ⟨A, B, C, l, rctx, m, ⟨r₀, hr₀, hl₀, hrhs₀⟩, _, _, _, hrl, hrr⟩ |
      ⟨p, A, B, C, D, l, y, hp, hpl, hpr, _, _, hrl, hrr⟩ |
      ⟨p, A, B, C, D, rctx, y, hp, hpl, hpr, _, _, hrl, hrr⟩
    · have hs : s = (A, [], []) := Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
      subst hs
      have hflat : subs.flatten = x := by
        have hgo : ∀ (k : ℕ) (hk : k ≤ x.length), (subs.take k).flatten = x.take k := by
          intro k hk
          induction k with
          | zero => simp
          | succ m ih =>
            have hm_r : m < r.rhs.length := by rw [hrr]; simp; omega
            have hm_s : m < subs.length := by omega
            have hmt := hmatch m hm_r
            have hget_r : r.rhs[m]'hm_r = .terminal x[m] := by simp [hrr]
            rw [hget_r] at hmt
            rw [List.take_succ_eq_append_getElem hm_s, List.flatten_append, ih (by omega),
              List.flatten_singleton, hmt, List.take_succ_eq_append_getElem (by omega)]
        have hxlen : subs.length = x.length := by rw [hlen, hrr, List.length_map]
        have h1 := hgo x.length le_rfl
        rwa [← hxlen, List.take_length, hxlen, List.take_length] at h1
      rw [hflat]
      have hprod : G.Produces [.nonterminal A] (x.map Symbol.terminal) :=
        GeneralGrammar.produces_iff.mpr
          ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [hl₀], by simp [hrhs₀]⟩⟩
      exact .internal hprod (.refl _)
    · have hs : s = (A, l, rctx) := Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
      subst hs
      have hlen_s : subs.length = x.length + 1 + y.length := by
        rw [hlen, hrr]; simp; omega
      have hE_idx : x.length < r.rhs.length := by rw [hrr]; simp
      have hE_sym : r.rhs[x.length]'hE_idx = .nonterminal (E, l, rctx) := by
        have hget : r.rhs[x.length]? = some (.nonterminal (E, l, rctx)) := by
          rw [hrr, List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
            Nat.sub_self]; rfl
        rw [List.getElem?_eq_getElem hE_idx] at hget
        exact Option.some.inj hget
      have hE_sync : SyncDerives G l rctx [.nonterminal E]
          ((subs[x.length]'(by omega)).map Symbol.terminal) := by
        have hm := hmatch x.length hE_idx
        rw [hE_sym] at hm
        exact hm
      have htake_x : (subs.take x.length).flatten = x := by
        have hgo : ∀ (k : ℕ) (hk : k ≤ x.length), (subs.take k).flatten = x.take k := by
          intro k hk
          induction k with
          | zero => simp
          | succ m ih =>
            have hm_r : m < r.rhs.length := by rw [hrr]; simp; omega
            have hm_s : m < subs.length := by omega
            have hmt := hmatch m hm_r
            have hget_r : r.rhs[m]'hm_r = .terminal x[m] := by
              have hget : r.rhs[m]? = some (.terminal x[m]) := by
                rw [hrr, List.append_assoc, List.getElem?_append_left (by simp; omega),
                  List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
              rw [List.getElem?_eq_getElem hm_r] at hget
              exact Option.some.inj hget
            rw [hget_r] at hmt
            rw [List.take_succ_eq_append_getElem hm_s, List.flatten_append, ih (by omega),
              List.flatten_singleton, hmt, List.take_succ_eq_append_getElem (by omega)]
        simpa using hgo x.length le_rfl
      have hdrop_y : (subs.drop (x.length + 1)).flatten = y := by
        have hgo : ∀ (k : ℕ) (hk : k ≤ y.length),
            ((subs.drop (x.length + 1)).take k).flatten = y.take k := by
          intro k hk
          induction k with
          | zero => simp
          | succ m ih =>
            have hm_r : x.length + 1 + m < r.rhs.length := by rw [hrr]; simp; omega
            have hm_d : m < (subs.drop (x.length + 1)).length := by simp; omega
            have hmt := hmatch (x.length + 1 + m) hm_r
            have hget_r : r.rhs[x.length + 1 + m]'hm_r = .terminal y[m] := by
              have hget : r.rhs[x.length + 1 + m]? = some (.terminal y[m]) := by
                rw [hrr, List.getElem?_append_right (by simp), List.length_append,
                  List.length_map, List.length_singleton, Nat.add_sub_cancel_left,
                  List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
              rw [List.getElem?_eq_getElem hm_r] at hget
              exact Option.some.inj hget
            rw [hget_r] at hmt
            rw [List.take_succ_eq_append_getElem hm_d, List.flatten_append, ih (by omega),
              List.flatten_singleton, List.getElem_drop, hmt,
              List.take_succ_eq_append_getElem (by omega)]
        have hylen : (subs.drop (x.length + 1)).length = y.length := by simp; omega
        have h1 := hgo y.length le_rfl
        rwa [← hylen, List.take_length, hylen, List.take_length] at h1
      have hflat : subs.flatten = x ++ subs[x.length]'(by omega) ++ y := by
        have hsplit : subs = subs.take x.length ++ [subs[x.length]'(by omega)] ++
            subs.drop (x.length + 1) := by
          have h := List.take_append_drop x.length subs
          rw [← List.cons_getElem_drop_succ (h := by omega)] at h
          exact h.symm.trans (by simp)
        have h1 := congrArg List.flatten hsplit
        rw [h1, List.flatten_append, List.flatten_append, List.flatten_singleton, htake_x, hdrop_y]
      have hprod : G.Produces [.nonterminal A]
          (x.map Symbol.terminal ++ [.nonterminal E] ++ y.map Symbol.terminal) :=
        GeneralGrammar.produces_iff.mpr
          ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [hl₀], by simp [hrhs₀]⟩⟩
      rw [hflat, List.map_append, List.map_append]
      refine .internal hprod ?_
      rcases hgx with rfl | rfl <;> rcases hgy with rfl | rfl
      · exact (hE_sync.frame_left (x.map Symbol.terminal)).frame_right (y.map Symbol.terminal)
      · simpa using hE_sync.frame_left (x.map Symbol.terminal)
      · simpa using hE_sync.frame_right (y.map Symbol.terminal)
      · simpa using hE_sync
    · have hs : s = (A, l, rctx) := Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
      subst hs
      have hlen2 : subs.length = 2 := by rw [hlen, hrr]; rfl
      rcases List.length_eq_two.mp hlen2 with ⟨wB, wC, rfl⟩
      have hB_sync : SyncDerives G l m [.nonterminal B] (wB.map Symbol.terminal) := by
        have hm := hmatch 0 (by rw [hrr]; simp)
        simpa [hrr] using hm
      have hC_sync : SyncDerives G m rctx [.nonterminal C] (wC.map Symbol.terminal) := by
        have hm := hmatch 1 (by rw [hrr]; simp)
        simpa [hrr] using hm
      have hprod : G.Produces [.nonterminal A] [.nonterminal B, .nonterminal C] :=
        GeneralGrammar.produces_iff.mpr
          ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [hl₀], by simp [hrhs₀]⟩⟩
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
      exact .internal hprod (hB_sync.merge hC_sync)
    · have hs : s = (A, l, p :: y) := Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
      subst hs
      have hlen1 : subs.length = 1 := by rw [hlen, hrr]; rfl
      rcases List.length_eq_one_iff.mp hlen1 with ⟨wC, rfl⟩
      have hC_sync : SyncDerives G l y [.nonterminal C] (wC.map Symbol.terminal) := by
        have hm := hmatch 0 (by rw [hrr]; simp)
        simpa [hrr] using hm
      simp only [List.flatten_singleton]
      exact .rightEvent (s₁ := []) hp hpl hpr hC_sync
    · have hs : s = (B, p :: y, rctx) :=
        Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
      subst hs
      have hlen1 : subs.length = 1 := by rw [hlen, hrr]; rfl
      rcases List.length_eq_one_iff.mp hlen1 with ⟨wD, rfl⟩
      have hD_sync : SyncDerives G y rctx [.nonterminal D] (wD.map Symbol.terminal) := by
        have hm := hmatch 0 (by rw [hrr]; simp)
        simpa [hrr] using hm
      simp only [List.flatten_singleton]
      exact .leftEvent (s₁ := []) hp hpl hpr hD_sync
  intro w hw
  exact (GeneralGrammar.mem_language_iff G w).mpr
    (hsync (G.initial, [], []) w ((GeneralGrammar.mem_language_iff _ w).mp hw)).to_derives

/-! ### Completeness of `unboundedSimGrammar` and CF characterization -/

/-- The root of any `IsDerivationTree G X d` is labeled `some X`. -/
theorem isDerivationTree_root_label {G : GeneralGrammar T N} {X : Symbol T N}
    {d : DerivationTree T N} (hd : IsDerivationTree G X d) :
    d.tree.labelAt [] = some (some X) := by
  induction hd with
  | single =>
    simp [LabeledOrderedTree.labelAt_iff, LabeledOrderedTree.subtreeAt_nil,
      LabeledOrderedTree.label_node]
  | @cfStep d _ r _ _ A _ i hi hlab ih =>
    have hu_leaf : d.tree.IsLeaf d.tree.nonEpsLeaves[i] :=
      ((LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree _).mp (List.getElem_mem hi)).1
    have hlab_u : d.tree.labelAt d.tree.nonEpsLeaves[i] = some (ruleTree A r.rhs).label := by
      rw [hlab, ruleTree_label]
    rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u
      (LabeledOrderedTree.isNode_nil d.tree), ih]
  | @csStep d _ r _ A B C D _ _ i hi hlabA hlabB ih =>
    have hi0 : i < d.tree.nonEpsLeaves.length := Nat.lt_of_succ_lt hi
    set u := d.tree.nonEpsLeaves[i]
    set v := d.tree.nonEpsLeaves[i + 1]
    have hu_leaf : d.tree.IsLeaf u :=
      ((LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree u).mp (List.getElem_mem hi0)).1
    have hv_leaf : d.tree.IsLeaf v :=
      ((LabeledOrderedTree.mem_nonEpsLeaves_iff d.tree v).mp (List.getElem_mem hi)).1
    have huv_ne : u ≠ v := by
      have hpw := d.tree.nonEpsLeaves_pairwise_addrLt
      rw [List.pairwise_iff_getElem] at hpw
      have hlt : addrLt u v := hpw i (i + 1) hi0 hi (Nat.lt_succ_self i)
      exact fun h => addrLt_irrefl u (h ▸ hlt)
    have hlab_u : d.tree.labelAt u = some (ruleTree (T := T) A [.nonterminal C]).label := by
      rw [hlabA, ruleTree_label]
    have hv_leaf1 : (d.tree.replaceAt u (ruleTree (T := T) A [.nonterminal C])).IsLeaf v := by
      rw [LabeledOrderedTree.isLeaf_iff_subtreeAt]
      have h1 : ¬ u <+: v := LabeledOrderedTree.not_prefix_of_isLeaf hu_leaf
        (LabeledOrderedTree.isNode_of_isLeaf hv_leaf) huv_ne
      have h2 : ¬ v <+: u := LabeledOrderedTree.not_prefix_of_isLeaf hv_leaf
        (LabeledOrderedTree.isNode_of_isLeaf hu_leaf) (Ne.symm huv_ne)
      rw [LabeledOrderedTree.subtreeAt_replaceAt_of_incomparable _ _ _ _ h1 h2]
      exact (LabeledOrderedTree.isLeaf_iff_subtreeAt _ _).mp hv_leaf
    have hlab_v1 : (d.tree.replaceAt u (ruleTree (T := T) A [.nonterminal C])).labelAt v =
        some (ruleTree (T := T) B [.nonterminal D]).label := by
      rw [LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u
        (LabeledOrderedTree.isNode_of_isLeaf hv_leaf), hlabB, ruleTree_label]
    rw [LabeledOrderedTree.labelAt_replaceAt_leaf hv_leaf1 hlab_v1
        (LabeledOrderedTree.isNode_nil _),
      LabeledOrderedTree.labelAt_replaceAt_leaf hu_leaf hlab_u (LabeledOrderedTree.isNode_nil _),
      ih]

/-- Completeness of `unboundedSimGrammar G u` for any terminal derivation tree of a linear core
grammar `G` satisfying Conditions (1) and (2) of Theorem 1. -/
theorem unboundedSimGrammar_complete {G : GeneralGrammar T N} {u : ℕ}
    (hlc : G.IsLinearCore) {d : DerivationTree T N} {w : List T}
    (hd : IsDerivationTree G (.nonterminal G.initial) d)
    (hfront : d.frontier = w.map Symbol.terminal)
    (honly : d.CtxOnlyOnNeighboring) (hbound : d.CtxBoundOnNeighboring u) :
    w ∈ (unboundedSimGrammar G u).language := by
  have inv : TreeInv G d := treeInv_of_isDerivationTree hlc hd
  have hroot_lab : d.tree.labelAt [] = some (some (.nonterminal G.initial)) :=
    isDerivationTree_root_label hd
  have hmem_ctx : ∀ (ps : List (TreeAddr × TreeAddr)),
      (∀ p ∈ ps, p ∈ d.ctxPairs) → ps.length ≤ u →
      ctxRulesOf d ps ∈ ctxLists G u := by
    intro ps hps hlen
    rw [mem_ctxLists_iff]
    exact ⟨by rw [ctxRulesOf_length inv hps]; exact hlen,
      fun r hr => ⟨mem_ctxRulesOf_mem_rules inv hps hr, mem_ctxRulesOf_isBinaryNonCF inv hps hr⟩⟩
  have hsub : ∀ (n : ℕ) (v : TreeAddr) (s : LabeledOrderedTree (Option (Symbol T N))) (A : N),
      sizeOf s = n →
      d.tree.subtreeAt v = some s →
      d.tree.labelAt v = some (some (.nonterminal A)) →
      ∃ wv : List T, subtreeFrontier d.tree v = wv.map Symbol.terminal ∧
        (unboundedSimGrammar G u).Derives
          [.nonterminal (A, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v))]
          (wv.map Symbol.terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v s A hsz hs hlab
      have hv_node : d.tree.IsNode v := by rw [LabeledOrderedTree.isNode_iff, hs]; rfl
      have hv_nl : ¬ d.tree.IsLeaf v :=
        not_isLeaf_of_isNonterminalNode_of_terminal_frontier
          (by simpa [DerivationTree.frontier_eq] using hfront)
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hlab⟩)
      have hl_mem : ctxRulesOf d (leftPending d v) ∈ ctxLists G u :=
        hmem_ctx _ (fun _ hp => mem_leftPending_mem d v hp)
          (leftPending_length_le inv honly hbound v)
      have hr_mem : ctxRulesOf d (rightPending d v) ∈ ctxLists G u :=
        hmem_ctx _ (fun _ hp => mem_rightPending_mem d v hp)
          (rightPending_length_le inv honly hbound v)
      rcases (nodeRuleAt_iff G d v A).mp (inv.node_rule v A hv_node hv_nl hlab) with
        ⟨hv_not_ctx, B, C, hdeg, hB, hC, r₀, hr₀, hl₀, hrhs₀⟩ |
        ⟨hv_not_ctx, x, y, E, hdeg, hx, hE, hy, r₀, hr₀, hl₀, hrhs₀⟩ |
        ⟨hv_not_ctx, x, hnil, hcons, r₀, hr₀, hl₀, hrhs₀⟩ |
        ⟨hctx, hdeg, C, hC⟩
      · -- Branching node `A → B C`
        have hv_br : d.tree.IsBranchingNonterminal v :=
          (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
            ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hlab⟩, hdeg,
              (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B, hB⟩,
              (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨C, hC⟩⟩
        have hm_mem : ctxRulesOf d (branchCtxPairs d v) ∈ ctxLists G u :=
          hmem_ctx _ (fun _ hp => mem_branchCtxPairs_mem d v hp)
            (branchCtxPairs_length_le inv honly hbound v)
        have hstep_rule :
            ⟨[.nonterminal (A, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v))],
             [.nonterminal (B, ctxRulesOf d (leftPending d v), ctxRulesOf d (branchCtxPairs d v)),
              .nonterminal (C, ctxRulesOf d (branchCtxPairs d v), ctxRulesOf d (rightPending d v))],
             ⟨(A, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v)),
              List.mem_cons_self⟩⟩ ∈ (unboundedSimGrammar G u).rules :=
          mem_unboundedSimGrammar_rules_iff.mpr (Or.inr (Or.inr (Or.inl
            ⟨A, B, C, _, _, _, ⟨r₀, hr₀, hl₀, hrhs₀⟩, hl_mem, hr_mem, hm_mem, rfl, rfl⟩)))
        have hprod : (unboundedSimGrammar G u).Produces
            [.nonterminal (A, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v))]
            [.nonterminal (B, ctxRulesOf d (leftPending d v), ctxRulesOf d (branchCtxPairs d v)),
             .nonterminal (C, ctxRulesOf d (branchCtxPairs d v),
               ctxRulesOf d (rightPending d v))] :=
          GeneralGrammar.produces_iff.mpr
            ⟨_, hstep_rule, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
        have h0_node : d.tree.IsNode (v ++ [0]) := isNode_child_of_lt_outDegree (by omega)
        have h1_node : d.tree.IsNode (v ++ [1]) := isNode_child_of_lt_outDegree (by omega)
        rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h0_node) with
          ⟨s₀, hs₀⟩
        rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h1_node) with
          ⟨s₁, hs₁⟩
        rcases ih (sizeOf s₀) (by rw [← hsz]; exact subtreeAt_child_sizeOf_lt hs hs₀)
          (v ++ [0]) s₀ B rfl hs₀ hB with ⟨w₀, hwf₀, hder0⟩
        rcases ih (sizeOf s₁) (by rw [← hsz]; exact subtreeAt_child_sizeOf_lt hs hs₁)
          (v ++ [1]) s₁ C rfl hs₁ hC with ⟨w₁, hwf₁, hder1⟩
        rw [leftPending_branch_left inv honly hv_br hv_not_ctx,
          rightPending_branch_left inv honly hv_br] at hder0
        rw [leftPending_branch_right inv honly hv_br,
          rightPending_branch_right inv honly hv_br hv_not_ctx] at hder1
        refine ⟨w₀ ++ w₁, by rw [subtreeFrontier_branch hdeg, hwf₀, hwf₁, List.map_append], ?_⟩
        rw [List.map_append]
        exact ((GeneralGrammar.Derives.refl _ _).tail hprod).trans
          (by simpa using hder0.append hder1)
      · -- Linear-NT node `A → x E y`
        have hgx : ctxRulesOf d (leftPending d v) = [] ∨ x = [] := by
          by_cases hlp : leftPending d v = []
          · exact Or.inl (by rw [hlp, ctxRulesOf_nil])
          · exact Or.inr (leftPending_linear_guard inv hv_not_ctx hdeg hx hy hlp)
        have hgy : ctxRulesOf d (rightPending d v) = [] ∨ y = [] := by
          by_cases hrp : rightPending d v = []
          · exact Or.inl (by rw [hrp, ctxRulesOf_nil])
          · exact Or.inr (rightPending_linear_guard inv hv_not_ctx hdeg hx hy hrp)
        have hstep_rule :
            ⟨[.nonterminal (A, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v))],
             x.map Symbol.terminal ++
               [.nonterminal (E, ctxRulesOf d (leftPending d v),
                 ctxRulesOf d (rightPending d v))] ++
               y.map Symbol.terminal,
             ⟨(A, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v)),
              List.mem_cons_self⟩⟩ ∈ (unboundedSimGrammar G u).rules :=
          mem_unboundedSimGrammar_rules_iff.mpr (Or.inr (Or.inl
            ⟨A, E, x, y, _, _, ⟨r₀, hr₀, hl₀, hrhs₀⟩, hl_mem, hr_mem, hgx, hgy, rfl, rfl⟩))
        have hprod : (unboundedSimGrammar G u).Produces
            [.nonterminal (A, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v))]
            (x.map Symbol.terminal ++
              [.nonterminal (E, ctxRulesOf d (leftPending d v), ctxRulesOf d (rightPending d v))] ++
              y.map Symbol.terminal) :=
          GeneralGrammar.produces_iff.mpr
            ⟨_, hstep_rule, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
        have hE_node : d.tree.IsNode (v ++ [x.length]) := isNode_child_of_lt_outDegree (by omega)
        rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp hE_node) with
          ⟨sE, hsE⟩
        rcases ih (sizeOf sE) (by rw [← hsz]; exact subtreeAt_child_sizeOf_lt hs hsE)
          (v ++ [x.length]) sE E rfl hsE hE with ⟨wE, hwfE, hderE⟩
        rcases pending_linear_nt inv hv_not_ctx hdeg hx hy with ⟨hl_eq, hr_eq⟩
        rw [hl_eq, hr_eq] at hderE
        refine ⟨x ++ wE ++ y,
          by rw [subtreeFrontier_linear_nt inv hdeg hx hy, hwfE, List.map_append, List.map_append],
          ?_⟩
        rw [List.map_append, List.map_append]
        exact ((GeneralGrammar.Derives.refl _ _).tail hprod).trans
          ((hderE.append_left (x.map Symbol.terminal)).append_right (y.map Symbol.terminal))
      · -- Terminating linear node `A → x`
        rcases pending_term inv hv_not_ctx hnil hcons with ⟨hl0, hr0⟩
        rw [hl0, hr0, ctxRulesOf_nil]
        have hstep_rule :
            ⟨[.nonterminal (A, [], [])], x.map Symbol.terminal,
              ⟨(A, [], []), List.mem_cons_self⟩⟩ ∈
              (unboundedSimGrammar G u).rules :=
          mem_unboundedSimGrammar_rules_iff.mpr (Or.inl ⟨A, x, ⟨r₀, hr₀, hl₀, hrhs₀⟩, rfl, rfl⟩)
        exact ⟨x, subtreeFrontier_term inv hnil hcons,
          (GeneralGrammar.Derives.refl _ _).tail (GeneralGrammar.produces_iff.mpr
            ⟨_, hstep_rule, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩)⟩
      · -- Context-dependent node (left or right half of `p : AB → CD`)
        have h0_node : d.tree.IsNode (v ++ [0]) := isNode_child_of_lt_outDegree (by omega)
        rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h0_node) with
          ⟨s₀, hs₀⟩
        rcases ih (sizeOf s₀) (by rw [← hsz]; exact subtreeAt_child_sizeOf_lt hs hs₀)
          (v ++ [0]) s₀ C rfl hs₀ hC with ⟨w₀, hwf₀, hder0⟩
        refine ⟨w₀, by rw [subtreeFrontier_unary hdeg, hwf₀], ?_⟩
        rcases hctx with ⟨w', hp₀⟩ | ⟨u', hp₀⟩
        · rcases pending_ctx_left inv hp₀ with ⟨hl_eq, hr_eq⟩
          rcases ctxRuleOfPair_eq_some inv hp₀ with
            ⟨A', B', C', D', hA', _, hC', _, hsome, hp_mem⟩
          dsimp only at hA' hC'
          have hAA' : A = A' :=
            Symbol.nonterminal.inj (Option.some.inj (Option.some.inj (hlab.symm.trans hA')))
          have hCC' : C = C' :=
            Symbol.nonterminal.inj (Option.some.inj (Option.some.inj (hC.symm.trans hC')))
          subst hAA'; subst hCC'
          set r_p : GeneralRule T N :=
            ⟨[.nonterminal A, .nonterminal B'], [.nonterminal C, .nonterminal D'],
              ⟨A, List.mem_cons_self⟩⟩
          have hr_rules : ctxRulesOf d (rightPending d v) =
              r_p :: ctxRulesOf d (rightPending d (v ++ [0])) := by
            rw [hr_eq, ctxRulesOf_cons_eq hsome]
          have hr_mem' : r_p :: ctxRulesOf d (rightPending d (v ++ [0])) ∈ ctxLists G u :=
            hr_rules ▸ hr_mem
          have hstep_rule :
              ⟨[.nonterminal (A, ctxRulesOf d (leftPending d v),
                  r_p :: ctxRulesOf d (rightPending d (v ++ [0])))],
               [.nonterminal (C, ctxRulesOf d (leftPending d v),
                  ctxRulesOf d (rightPending d (v ++ [0])))],
               ⟨(A, ctxRulesOf d (leftPending d v),
                  r_p :: ctxRulesOf d (rightPending d (v ++ [0]))),
                List.mem_cons_self⟩⟩ ∈ (unboundedSimGrammar G u).rules :=
            mem_unboundedSimGrammar_rules_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨r_p, A, B', C, D', _, _, hp_mem, rfl, rfl, hl_mem, hr_mem', rfl, rfl⟩))))
          rw [hr_rules]
          rw [hl_eq] at hder0
          exact ((GeneralGrammar.Derives.refl _ _).tail (GeneralGrammar.produces_iff.mpr
            ⟨_, hstep_rule, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩)).trans hder0
        · rcases pending_ctx_right inv hp₀ with ⟨hr_eq, hl_eq⟩
          rcases ctxRuleOfPair_eq_some inv hp₀ with
            ⟨A', B', C', D', _, hB', _, hD', hsome, hp_mem⟩
          dsimp only at hB' hD'
          have hAB' : A = B' :=
            Symbol.nonterminal.inj (Option.some.inj (Option.some.inj (hlab.symm.trans hB')))
          have hCD' : C = D' :=
            Symbol.nonterminal.inj (Option.some.inj (Option.some.inj (hC.symm.trans hD')))
          subst hAB'; subst hCD'
          set r_p : GeneralRule T N :=
            ⟨[.nonterminal A', .nonterminal A], [.nonterminal C', .nonterminal C],
              ⟨A', List.mem_cons_self⟩⟩
          have hl_rules : ctxRulesOf d (leftPending d v) =
              r_p :: ctxRulesOf d (leftPending d (v ++ [0])) := by
            rw [hl_eq, ctxRulesOf_cons_eq hsome]
          have hl_mem' : r_p :: ctxRulesOf d (leftPending d (v ++ [0])) ∈ ctxLists G u :=
            hl_rules ▸ hl_mem
          have hstep_rule :
              ⟨[.nonterminal (A, r_p :: ctxRulesOf d (leftPending d (v ++ [0])),
                  ctxRulesOf d (rightPending d v))],
               [.nonterminal (C, ctxRulesOf d (leftPending d (v ++ [0])),
                  ctxRulesOf d (rightPending d v))],
               ⟨(A, r_p :: ctxRulesOf d (leftPending d (v ++ [0])),
                  ctxRulesOf d (rightPending d v)),
                List.mem_cons_self⟩⟩ ∈ (unboundedSimGrammar G u).rules :=
            mem_unboundedSimGrammar_rules_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨r_p, A', A, C', C, _, _, hp_mem, rfl, rfl, hr_mem, hl_mem', rfl, rfl⟩))))
          rw [hl_rules]
          rw [hr_eq] at hder0
          exact ((GeneralGrammar.Derives.refl _ _).tail (GeneralGrammar.produces_iff.mpr
            ⟨_, hstep_rule, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩)).trans hder0
  rcases hsub (sizeOf d.tree) [] d.tree G.initial rfl
    (LabeledOrderedTree.subtreeAt_nil d.tree) hroot_lab with ⟨wv, hwf, hder⟩
  rw [leftPending_nil, rightPending_nil, ctxRulesOf_nil] at hder
  rw [subtreeFrontier_nil, ← DerivationTree.frontier_eq, hfront] at hwf
  have hwv : wv = w :=
    (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hwf).symm
  subst hwv
  exact (GeneralGrammar.mem_language_iff _ wv).mpr hder

/-- Any linear core general grammar whose words admit derivation trees satisfying Conditions (1)
and (2) of Theorem 1 (with no slow-branching restriction) generates a context-free language. -/
theorem isContextFree_of_bounded_ctx {G : GeneralGrammar T N} (hlc : G.IsLinearCore) (u : ℕ)
    (hcov : ∀ w ∈ G.language, ∃ d : DerivationTree T N,
      IsDerivationTree G (.nonterminal G.initial) d ∧
      d.frontier = w.map Symbol.terminal ∧
      d.CtxBoundOnNeighboring u ∧ d.CtxOnlyOnNeighboring) :
    G.language.IsContextFree := by
  have heq : (unboundedSimGrammar G u).language = G.language := by
    ext w
    constructor
    · exact fun hw => unboundedSimGrammar_sound G u w hw
    · intro hw
      rcases hcov w hw with ⟨d, hd, hfront, hbound, honly⟩
      exact unboundedSimGrammar_complete hlc hd hfront honly hbound
  rw [← heq]
  exact (unboundedSimGrammar_isContextFree G u).isContextFree_language

end Papers.arxiv_2409_06972
