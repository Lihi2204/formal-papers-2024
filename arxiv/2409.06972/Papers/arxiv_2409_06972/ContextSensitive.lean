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

public import Papers.arxiv_2409_06972.Grammars
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Papers.arxiv_2409_06972.NormalForms

/-!
# Context-Sensitive Equivalence (Lemma 2) and Linear `ε`-Elimination

This module proves Lemma 2 of `arXiv:2409.06972v1` by converting any
propagating linear core general grammar to an equivalent Chomsky context-sensitive grammar via a
five-rule locked-step simulation of each `AB → CD` production, together with `ε`-rule elimination
for linear grammars used in the propagating `k`-linear characterization (Theorem 2).

## Main results

* `exists_contextSensitive_of_propagating_linearCore`: every propagating linear core general
  grammar has an equivalent Chomsky context-sensitive grammar.
* `lemma2_cs_iff_propagatingLinearCore`: `L` is context-sensitive iff
  `L = L(G)` for a propagating linear core general grammar `G`.
* `exists_propagating_linear_of_linear`: eliminating `ε`-rules from a linear grammar on `L \ {ε}`.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

variable {T : Type u}

/-! ### Propagating linear core grammars → Chomsky context-sensitive grammars -/

private inductive CSChunk {N : Type v} (A B C D : N) :
    List (Symbol T (N ⊕ Fin 3)) → List (Symbol T N) → Prop
  | nil : CSChunk A B C D [] []
  | term (a : T) {u v} :
      CSChunk A B C D u v → CSChunk A B C D (.terminal a :: u) (.terminal a :: v)
  | orig (E : N) {u v} :
      CSChunk A B C D u v → CSChunk A B C D (.nonterminal (.inl E) :: u) (.nonterminal E :: v)
  | xOnly {u v} :
      CSChunk A B C D u v → CSChunk A B C D (.nonterminal (.inr 0) :: u) (.nonterminal A :: v)
  | zOnly {u v} :
      CSChunk A B C D u v → CSChunk A B C D (.nonterminal (.inr 2) :: u) (.nonterminal C :: v)
  | xy {u v} :
      CSChunk A B C D u v →
      CSChunk A B C D
        (.nonterminal (.inr 0) :: .nonterminal (.inr 1) :: u)
        (.nonterminal A :: .nonterminal B :: v)
  | zy {u v} :
      CSChunk A B C D u v →
      CSChunk A B C D
        (.nonterminal (.inr 2) :: .nonterminal (.inr 1) :: u)
        (.nonterminal C :: .nonterminal D :: v)

private theorem CSChunk.append {N : Type v} {A B C D : N}
    {u₁ u₂ : List (Symbol T (N ⊕ Fin 3))} {v₁ v₂ : List (Symbol T N)}
    (h₁ : CSChunk A B C D u₁ v₁) (h₂ : CSChunk A B C D u₂ v₂) :
    CSChunk A B C D (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | term a _ ih => exact .term a ih
  | orig E _ ih => exact .orig E ih
  | xOnly _ ih => exact .xOnly ih
  | zOnly _ ih => exact .zOnly ih
  | xy _ ih => exact .xy ih
  | zy _ ih => exact .zy ih

private theorem csChunk_map_inl {N : Type v} {A B C D : N} (s : List (Symbol T N)) :
    CSChunk A B C D (s.map (mapSymbolNT .inl)) s := by
  induction s with
  | nil => exact .nil
  | cons sym rest ih =>
    cases sym with
    | terminal a => simpa only [List.map_cons, mapSymbolNT_terminal] using CSChunk.term a ih
    | nonterminal E =>
      simpa only [List.map_cons, mapSymbolNT_nonterminal] using CSChunk.orig E ih

private theorem csChunk_terminal_eq {N : Type v} {A B C D : N}
    {w : List T} {v : List (Symbol T N)}
    (h : CSChunk A B C D (w.map Symbol.terminal) v) : v = w.map Symbol.terminal := by
  induction w generalizing v with
  | nil => cases h; rfl
  | cons a ws ih =>
    cases h with
    | term _ hrest => rw [List.map_cons, ih hrest]

private theorem csChunk_split_head {N : Type v} {A B C D : N}
    (u v : List (Symbol T (N ⊕ Fin 3))) {w : List (Symbol T N)}
    (h : CSChunk A B C D (u ++ v) w)
    (hhd : ∀ hd tl, v = hd :: tl → hd ≠ .nonterminal (.inr 1)) :
    ∃ wu wv, CSChunk A B C D u wu ∧ CSChunk A B C D v wv ∧ w = wu ++ wv := by
  induction hn : u.length using Nat.strong_induction_on generalizing u v w with
  | _ n ih =>
    cases u with
    | nil => exact ⟨[], w, .nil, by simpa using h, by simp⟩
    | cons x xs =>
      generalize hs_eq : (x :: xs) ++ v = s at h
      cases h with
      | nil => simp at hs_eq
      | term a hrest =>
        simp only [List.cons_append, List.cons.injEq] at hs_eq
        rcases hs_eq with ⟨rfl, rfl⟩
        rcases ih xs.length (by simp [← hn]) xs v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
        exact ⟨.terminal a :: wu, wv, .term a h1, h2, rfl⟩
      | orig E hrest =>
        simp only [List.cons_append, List.cons.injEq] at hs_eq
        rcases hs_eq with ⟨rfl, rfl⟩
        rcases ih xs.length (by simp [← hn]) xs v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
        exact ⟨.nonterminal E :: wu, wv, .orig E h1, h2, rfl⟩
      | xOnly hrest =>
        simp only [List.cons_append, List.cons.injEq] at hs_eq
        rcases hs_eq with ⟨rfl, rfl⟩
        rcases ih xs.length (by simp [← hn]) xs v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
        exact ⟨.nonterminal A :: wu, wv, .xOnly h1, h2, rfl⟩
      | zOnly hrest =>
        simp only [List.cons_append, List.cons.injEq] at hs_eq
        rcases hs_eq with ⟨rfl, rfl⟩
        rcases ih xs.length (by simp [← hn]) xs v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
        exact ⟨.nonterminal C :: wu, wv, .zOnly h1, h2, rfl⟩
      | xy hrest =>
        cases xs with
        | nil =>
          exfalso
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs_eq
          exact hhd (.nonterminal (.inr 1)) _ hs_eq.2 rfl
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hs_eq
          rcases hs_eq with ⟨rfl, rfl, rfl⟩
          rcases ih ys.length (by simp [← hn]; omega) ys v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
          exact ⟨.nonterminal A :: .nonterminal B :: wu, wv, .xy h1, h2, rfl⟩
      | zy hrest =>
        cases xs with
        | nil =>
          exfalso
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs_eq
          exact hhd (.nonterminal (.inr 1)) _ hs_eq.2 rfl
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hs_eq
          rcases hs_eq with ⟨rfl, rfl, rfl⟩
          rcases ih ys.length (by simp [← hn]; omega) ys v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
          exact ⟨.nonterminal C :: .nonterminal D :: wu, wv, .zy h1, h2, rfl⟩

private theorem csChunk_of_not_inr1_head {N : Type v} {A B C D : N}
    {s : List (Symbol T (N ⊕ Fin 3))} :
    (∃ v, CSChunk A B C D s v) ↔
      (∀ (p q : List (Symbol T (N ⊕ Fin 3))), s = p ++ .nonterminal (.inr 1) :: q →
        ∃ p₀, p = p₀ ++ [.nonterminal (.inr 0)] ∨ p = p₀ ++ [.nonterminal (.inr 2)]) := by
  constructor
  · rintro ⟨v, h⟩
    intro p q heq
    have haux : ∀ (u v' : List (Symbol T (N ⊕ Fin 3))) {w : List (Symbol T N)},
        CSChunk A B C D (u ++ .nonterminal (.inr 1) :: v') w →
        ∃ u₀, u = u₀ ++ [.nonterminal (.inr 0)] ∨ u = u₀ ++ [.nonterminal (.inr 2)] := by
      intro u
      induction hn : u.length using Nat.strong_induction_on generalizing u with
      | _ n ih =>
        intro v' w hc
        cases u with
        | nil => cases hc
        | cons x xs =>
          generalize hs_eq : (x :: xs) ++ .nonterminal (.inr 1) :: v' = s' at hc
          cases hc with
          | nil => simp at hs_eq
          | term a hrest =>
            simp only [List.cons_append, List.cons.injEq] at hs_eq
            rcases hs_eq with ⟨rfl, rfl⟩
            rcases ih xs.length (by simp [← hn]) xs rfl v' hrest with ⟨u₀, rfl | rfl⟩
            · exact ⟨.terminal a :: u₀, Or.inl rfl⟩
            · exact ⟨.terminal a :: u₀, Or.inr rfl⟩
          | orig E hrest =>
            simp only [List.cons_append, List.cons.injEq] at hs_eq
            rcases hs_eq with ⟨rfl, rfl⟩
            rcases ih xs.length (by simp [← hn]) xs rfl v' hrest with ⟨u₀, rfl | rfl⟩
            · exact ⟨.nonterminal (.inl E) :: u₀, Or.inl rfl⟩
            · exact ⟨.nonterminal (.inl E) :: u₀, Or.inr rfl⟩
          | xOnly hrest =>
            simp only [List.cons_append, List.cons.injEq] at hs_eq
            rcases hs_eq with ⟨rfl, rfl⟩
            rcases ih xs.length (by simp [← hn]) xs rfl v' hrest with ⟨u₀, rfl | rfl⟩
            · exact ⟨.nonterminal (.inr 0) :: u₀, Or.inl rfl⟩
            · exact ⟨.nonterminal (.inr 0) :: u₀, Or.inr rfl⟩
          | zOnly hrest =>
            simp only [List.cons_append, List.cons.injEq] at hs_eq
            rcases hs_eq with ⟨rfl, rfl⟩
            rcases ih xs.length (by simp [← hn]) xs rfl v' hrest with ⟨u₀, rfl | rfl⟩
            · exact ⟨.nonterminal (.inr 2) :: u₀, Or.inl rfl⟩
            · exact ⟨.nonterminal (.inr 2) :: u₀, Or.inr rfl⟩
          | xy hrest =>
            cases xs with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs_eq
              rcases hs_eq with ⟨rfl, _, _⟩
              exact ⟨[], Or.inl rfl⟩
            | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at hs_eq
              rcases hs_eq with ⟨rfl, rfl, rfl⟩
              rcases ih ys.length (by simp [← hn]; omega) ys rfl v' hrest with ⟨u₀, rfl | rfl⟩
              · exact ⟨.nonterminal (.inr 0) :: .nonterminal (.inr 1) :: u₀, Or.inl rfl⟩
              · exact ⟨.nonterminal (.inr 0) :: .nonterminal (.inr 1) :: u₀, Or.inr rfl⟩
          | zy hrest =>
            cases xs with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs_eq
              rcases hs_eq with ⟨rfl, _, _⟩
              exact ⟨[], Or.inr rfl⟩
            | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at hs_eq
              rcases hs_eq with ⟨rfl, rfl, rfl⟩
              rcases ih ys.length (by simp [← hn]; omega) ys rfl v' hrest with ⟨u₀, rfl | rfl⟩
              · exact ⟨.nonterminal (.inr 2) :: .nonterminal (.inr 1) :: u₀, Or.inl rfl⟩
              · exact ⟨.nonterminal (.inr 2) :: .nonterminal (.inr 1) :: u₀, Or.inr rfl⟩
    rw [heq] at h
    exact haux p q h
  · intro hall
    induction hn : s.length using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      cases s with
      | nil => exact ⟨[], .nil⟩
      | cons x xs =>
        cases x with
        | terminal a =>
          rcases ih xs.length (by simp [← hn]) (s := xs) (by
            intro p q heq
            rcases hall (.terminal a :: p) q (by simp [heq]) with ⟨p₀, hp | hp⟩
            · cases p₀ with
              | nil => simp at hp
              | cons _ rest =>
                simp only [List.cons_append, List.cons.injEq] at hp
                exact ⟨rest, Or.inl hp.2⟩
            · cases p₀ with
              | nil => simp at hp
              | cons _ rest =>
                simp only [List.cons_append, List.cons.injEq] at hp
                exact ⟨rest, Or.inr hp.2⟩) rfl with ⟨v, hv⟩
          exact ⟨.terminal a :: v, .term a hv⟩
        | nonterminal sym =>
          cases sym with
          | inl E =>
            rcases ih xs.length (by simp [← hn]) (s := xs) (by
              intro p q heq
              rcases hall (.nonterminal (.inl E) :: p) q (by simp [heq]) with ⟨p₀, hp | hp⟩
              · cases p₀ with
                | nil => simp at hp
                | cons _ rest =>
                  simp only [List.cons_append, List.cons.injEq] at hp
                  exact ⟨rest, Or.inl hp.2⟩
              · cases p₀ with
                | nil => simp at hp
                | cons _ rest =>
                  simp only [List.cons_append, List.cons.injEq] at hp
                  exact ⟨rest, Or.inr hp.2⟩) rfl with ⟨v, hv⟩
            exact ⟨.nonterminal E :: v, .orig E hv⟩
          | inr k =>
            fin_cases k
            · cases xs with
              | nil => exact ⟨[.nonterminal A], .xOnly .nil⟩
              | cons y ys =>
                by_cases hy : y = .nonterminal (.inr 1)
                · subst hy
                  rcases ih ys.length (by simp [← hn]; omega) (s := ys) (by
                    intro p q heq
                    rcases hall (.nonterminal (.inr 0) :: .nonterminal (.inr 1) :: p) q
                      (by simp [heq]) with ⟨p₀, hp | hp⟩
                    · cases p₀ with
                      | nil => simp at hp
                      | cons _ p₁ =>
                        cases p₁ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inl hp.2.2⟩
                    · cases p₀ with
                      | nil => simp at hp
                      | cons _ p₁ =>
                        cases p₁ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inr hp.2.2⟩) rfl with ⟨v, hv⟩
                  exact ⟨.nonterminal A :: .nonterminal B :: v, .xy hv⟩
                · rcases ih (y :: ys).length (by simp [← hn]) (s := y :: ys) (by
                    intro p q heq
                    cases p with
                    | nil =>
                      simp only [List.nil_append, List.cons.injEq] at heq
                      exact (hy heq.1).elim
                    | cons z zs =>
                      rcases hall (.nonterminal (.inr 0) :: z :: zs) q (by simp [heq]) with
                        ⟨p₀, hp | hp⟩
                      · cases p₀ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inl hp.2⟩
                      · cases p₀ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inr hp.2⟩) rfl with ⟨v, hv⟩
                  exact ⟨.nonterminal A :: v, .xOnly hv⟩
            · exfalso
              rcases hall [] xs rfl with ⟨p₀, hp | hp⟩ <;> simp at hp
            · cases xs with
              | nil => exact ⟨[.nonterminal C], .zOnly .nil⟩
              | cons y ys =>
                by_cases hy : y = .nonterminal (.inr 1)
                · subst hy
                  rcases ih ys.length (by simp [← hn]; omega) (s := ys) (by
                    intro p q heq
                    rcases hall (.nonterminal (.inr 2) :: .nonterminal (.inr 1) :: p) q
                      (by simp [heq]) with ⟨p₀, hp | hp⟩
                    · cases p₀ with
                      | nil => simp at hp
                      | cons _ p₁ =>
                        cases p₁ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inl hp.2.2⟩
                    · cases p₀ with
                      | nil => simp at hp
                      | cons _ p₁ =>
                        cases p₁ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inr hp.2.2⟩) rfl with ⟨v, hv⟩
                  exact ⟨.nonterminal C :: .nonterminal D :: v, .zy hv⟩
                · rcases ih (y :: ys).length (by simp [← hn]) (s := y :: ys) (by
                    intro p q heq
                    cases p with
                    | nil =>
                      simp only [List.nil_append, List.cons.injEq] at heq
                      exact (hy heq.1).elim
                    | cons z zs =>
                      rcases hall (.nonterminal (.inr 2) :: z :: zs) q (by simp [heq]) with
                        ⟨p₀, hp | hp⟩
                      · cases p₀ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inl hp.2⟩
                      · cases p₀ with
                        | nil => simp at hp
                        | cons _ rest =>
                          simp only [List.cons_append, List.cons.injEq] at hp
                          exact ⟨rest, Or.inr hp.2⟩) rfl with ⟨v, hv⟩
                  exact ⟨.nonterminal C :: v, .zOnly hv⟩

private theorem replace_one_binary_with_cs {N : Type v} (G : GeneralGrammar T N)
    (hprop : G.IsPropagating)
    (r₀ : GeneralRule T N) (hr₀ : r₀ ∈ G.rules)
    (A B C D : N)
    (hl : r₀.lhs = [.nonterminal A, .nonterminal B])
    (hr : r₀.rhs = [.nonterminal C, .nonterminal D]) :
    ∃ (G' : GeneralGrammar T (N ⊕ Fin 3)),
      G'.language = G.language ∧
      G'.IsPropagating ∧
      (∀ r' ∈ G'.rules, r'.IsContextSensitive ∨
        ∃ r ∈ G.rules, r ≠ r₀ ∧ r.mapNT .inl = r') := by
  classical
  let r₁ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := [.nonterminal (.inl A), .nonterminal (.inl B)]
      rhs := [.nonterminal (.inr 0), .nonterminal (.inl B)]
      lhs_has_nonterminal := ⟨.inl A, by simp⟩ }
  let r₂ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := [.nonterminal (.inr 0), .nonterminal (.inl B)]
      rhs := [.nonterminal (.inr 0), .nonterminal (.inr 1)]
      lhs_has_nonterminal := ⟨.inr 0, by simp⟩ }
  let r₃ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := [.nonterminal (.inr 0), .nonterminal (.inr 1)]
      rhs := [.nonterminal (.inr 2), .nonterminal (.inr 1)]
      lhs_has_nonterminal := ⟨.inr 0, by simp⟩ }
  let r₄ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := [.nonterminal (.inr 2), .nonterminal (.inr 1)]
      rhs := [.nonterminal (.inr 2), .nonterminal (.inl D)]
      lhs_has_nonterminal := ⟨.inr 2, by simp⟩ }
  let r₅ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := [.nonterminal (.inr 2)]
      rhs := [.nonterminal (.inl C)]
      lhs_has_nonterminal := ⟨.inr 2, by simp⟩ }
  let oldRules : Finset (GeneralRule T (N ⊕ Fin 3)) :=
    (G.rules.erase r₀).image (GeneralRule.mapNT .inl)
  let G' : GeneralGrammar T (N ⊕ Fin 3) :=
    ⟨.inl G.initial, insert r₁ (insert r₂ (insert r₃ (insert r₄ (insert r₅ oldRules))))⟩
  have hlast_safe : ∀ r ∈ G'.rules, ∃ pref last, r.rhs = pref ++ [last] ∧
      last ≠ .nonterminal (.inr 0) ∧ last ≠ .nonterminal (.inr 2) := by
    intro r hrmem
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hrmem
    rcases hrmem with rfl | rfl | rfl | rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · exact ⟨[.nonterminal (.inr 0)], .nonterminal (.inl B), rfl, by simp, by simp⟩
    · exact ⟨[.nonterminal (.inr 0)], .nonterminal (.inr 1), rfl, by simp, by simp⟩
    · exact ⟨[.nonterminal (.inr 2)], .nonterminal (.inr 1), rfl, by simp, by simp⟩
    · exact ⟨[.nonterminal (.inr 2)], .nonterminal (.inl D), rfl, by simp, by simp⟩
    · exact ⟨[], .nonterminal (.inl C), rfl, by simp, by simp⟩
    · have hne : r'.rhs ≠ [] :=
        GeneralRule.isPropagating_iff.mp ((GeneralGrammar.isPropagating_iff.mp hprop) r' hr')
      rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨last, rev, hrev⟩
      have heq_rhs : r'.rhs = rev.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa using this
      refine ⟨rev.reverse.map (mapSymbolNT .inl), mapSymbolNT .inl last, ?_, ?_, ?_⟩
      · simp [heq_rhs, List.map_append]
      · cases last <;> simp
      · cases last <;> simp
  have htrap : ∀ s s', (¬ ∃ v, CSChunk A B C D s v) → G'.Produces s s' →
      ¬ ∃ v, CSChunk A B C D s' v := by
    intro s s' hbad hstep hgood'
    apply hbad
    rw [csChunk_of_not_inr1_head]
    intro p q hs_eq
    rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hrmem, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p', q', hs_eq', hs'_eq⟩
    have heq_both : p ++ .nonterminal (.inr 1) :: q = p' ++ r.lhs ++ q' := hs_eq.symm.trans hs_eq'
    by_cases hlt : p.length < p'.length
    · have htake : p ++ [.nonterminal (.inr 1)] = p'.take (p.length + 1) := by
        have := congrArg (List.take (p.length + 1)) heq_both
        rw [show p ++ .nonterminal (.inr 1) :: q = (p ++ [.nonterminal (.inr 1)]) ++ q by simp,
            List.take_left' (by simp), List.append_assoc,
            List.take_append_of_le_length (by omega)] at this
        exact this
      have hs'_decomp : s' = p ++ .nonterminal (.inr 1) ::
          (p'.drop (p.length + 1) ++ r.rhs ++ q') := by
        rw [hs'_eq, ← List.take_append_drop (p.length + 1) p', ← htake]
        simp [List.append_assoc]
      exact (csChunk_of_not_inr1_head.mp hgood') p _ hs'_decomp
    · push Not at hlt
      by_cases hge : p'.length + r.lhs.length ≤ p.length
      · have hp_eq : p = p' ++ r.lhs ++ p.drop (p'.length + r.lhs.length) := by
          have := congrArg (List.take (p'.length + r.lhs.length)) heq_both
          rw [List.take_append_of_le_length hge, List.take_left' (by simp)] at this
          conv_lhs => rw [← List.take_append_drop (p'.length + r.lhs.length) p, this]
        have hq'_eq : q' = p.drop (p'.length + r.lhs.length) ++ .nonterminal (.inr 1) :: q := by
          have h' : (p' ++ r.lhs) ++ (p.drop (p'.length + r.lhs.length) ++
              .nonterminal (.inr 1) :: q) = (p' ++ r.lhs) ++ q' := by
            have := heq_both
            rw [hp_eq] at this
            simpa [List.append_assoc] using this
          exact (List.append_cancel_left h').symm
        have hs'_decomp : s' = (p' ++ r.rhs ++ p.drop (p'.length + r.lhs.length)) ++
            .nonterminal (.inr 1) :: q := by
          rw [hs'_eq, hq'_eq]; simp [List.append_assoc]
        rcases (csChunk_of_not_inr1_head.mp hgood') _ _ hs'_decomp with ⟨u₀, hu | hu⟩
        · by_cases hzero : p.drop (p'.length + r.lhs.length) = []
          · exfalso
            rw [hzero, List.append_nil] at hu
            rcases hlast_safe r hrmem with ⟨pref, last, hrhs, hne0, _⟩
            rw [hrhs, ← List.append_assoc] at hu
            have hlast_eq : last = .nonterminal (.inr 0) := by
              have h := List.append_inj_right' hu rfl
              simpa using h
            exact hne0 hlast_eq
          · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hzero) with
              ⟨last, rev, hrev⟩
            have hdrop : p.drop (p'.length + r.lhs.length) = rev.reverse ++ [last] := by
              have := congrArg List.reverse hrev; simpa using this
            rw [hdrop, ← List.append_assoc] at hu
            have hlast_eq : last = .nonterminal (.inr 0) := by
              have h := List.append_inj_right' hu rfl
              simpa using h
            refine ⟨p' ++ r.lhs ++ rev.reverse, Or.inl ?_⟩
            rw [hp_eq, hdrop, hlast_eq]; simp [List.append_assoc]
        · by_cases hzero : p.drop (p'.length + r.lhs.length) = []
          · exfalso
            rw [hzero, List.append_nil] at hu
            rcases hlast_safe r hrmem with ⟨pref, last, hrhs, _, hne2⟩
            rw [hrhs, ← List.append_assoc] at hu
            have hlast_eq : last = .nonterminal (.inr 2) := by
              have h := List.append_inj_right' hu rfl
              simpa using h
            exact hne2 hlast_eq
          · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hzero) with
              ⟨last, rev, hrev⟩
            have hdrop : p.drop (p'.length + r.lhs.length) = rev.reverse ++ [last] := by
              have := congrArg List.reverse hrev; simpa using this
            rw [hdrop, ← List.append_assoc] at hu
            have hlast_eq : last = .nonterminal (.inr 2) := by
              have h := List.append_inj_right' hu rfl
              simpa using h
            refine ⟨p' ++ r.lhs ++ rev.reverse, Or.inr ?_⟩
            rw [hp_eq, hdrop, hlast_eq]; simp [List.append_assoc]
      · push Not at hge
        have hget : r.lhs[p.length - p'.length]'(by omega) = .nonterminal (.inr 1) := by
          have hL := congrArg (fun l => l[p.length]?) heq_both
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hL
          rw [List.append_assoc, List.getElem?_append_right hlt,
              List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)] at hL
          exact (Option.some.inj hL).symm
        simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hrmem
        rcases hrmem with rfl | rfl | rfl | rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
        · have hmem : Symbol.nonterminal (.inr 1) ∈ r₁.lhs := List.mem_of_getElem hget
          simp [r₁] at hmem
        · have hmem : Symbol.nonterminal (.inr 1) ∈ r₂.lhs := List.mem_of_getElem hget
          simp [r₂] at hmem
        · have hidx : p.length - p'.length = 1 := by
            have hlt2 : p.length - p'.length < 2 := by
              simpa [r₃] using (show p.length - p'.length < r₃.lhs.length by omega)
            match hd : p.length - p'.length with
            | 0 => simp [r₃, hd] at hget
            | 1 => rfl
            | _ + 2 => omega
          have hp_eq : p = p' ++ [.nonterminal (.inr 0)] := by
            have h1 := congrArg (List.take (p'.length + 1)) heq_both
            rw [List.take_left' (by omega)] at h1
            have h2 : p' ++ r₃.lhs ++ q' =
                (p' ++ [.nonterminal (.inr 0)]) ++ .nonterminal (.inr 1) :: q' := by
              simp [r₃, List.append_assoc]
            rw [h2, List.take_left' (by simp)] at h1
            exact h1
          exact ⟨p', Or.inl hp_eq⟩
        · have hidx : p.length - p'.length = 1 := by
            have hlt2 : p.length - p'.length < 2 := by
              simpa [r₄] using (show p.length - p'.length < r₄.lhs.length by omega)
            match hd : p.length - p'.length with
            | 0 => simp [r₄, hd] at hget
            | 1 => rfl
            | _ + 2 => omega
          have hp_eq : p = p' ++ [.nonterminal (.inr 2)] := by
            have h1 := congrArg (List.take (p'.length + 1)) heq_both
            rw [List.take_left' (by omega)] at h1
            have h2 : p' ++ r₄.lhs ++ q' =
                (p' ++ [.nonterminal (.inr 2)]) ++ .nonterminal (.inr 1) :: q' := by
              simp [r₄, List.append_assoc]
            rw [h2, List.take_left' (by simp)] at h1
            exact h1
          exact ⟨p', Or.inr hp_eq⟩
        · have hmem : Symbol.nonterminal (.inr 1) ∈ r₅.lhs := List.mem_of_getElem hget
          simp [r₅] at hmem
        · have hmem : (Symbol.nonterminal (Sum.inr 1) : Symbol T (N ⊕ Fin 3)) ∈
              (r'.mapNT (Sum.inl : N → N ⊕ Fin 3)).lhs := List.mem_of_getElem hget
          rw [GeneralRule.mapNT_lhs] at hmem
          rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
          cases sym <;> simp at hsym
  have htrap_der : ∀ s s', (¬ ∃ v, CSChunk A B C D s v) → G'.Derives s s' →
      ¬ ∃ v, CSChunk A B C D s' v := by
    intro s s' hbad hder
    have h' := GeneralGrammar.derives_iff.mp hder
    clear hder
    induction h' with
    | refl => exact hbad
    | tail _ hstep ih => exact htrap _ _ ih hstep
  have hstep_sim : ∀ s s' v, CSChunk A B C D s v → G'.Produces s s' →
      (∃ v', CSChunk A B C D s' v') →
      ∃ v', CSChunk A B C D s' v' ∧ G.Derives v v' := by
    intro s s' v hgc hstep hgood'
    rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hrmem, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hrmem
    have huniq_inl : ∀ (s₀ : List (Symbol T N)) (q₀ : List (Symbol T (N ⊕ Fin 3)))
        {w : List (Symbol T N)},
        CSChunk A B C D (s₀.map (mapSymbolNT .inl) ++ q₀) w →
        ∃ wq, CSChunk A B C D q₀ wq ∧ w = s₀ ++ wq := by
      intro s₀
      induction s₀ with
      | nil => intro q₀ w h; exact ⟨w, by simpa using h, rfl⟩
      | cons sym rest ih =>
        intro q₀ w h
        cases sym with
        | terminal a =>
          simp only [List.map_cons, mapSymbolNT_terminal, List.cons_append] at h
          cases h with
          | term _ hrest =>
            rcases ih q₀ hrest with ⟨wq, hq, rfl⟩; exact ⟨wq, hq, rfl⟩
        | nonterminal E =>
          simp only [List.map_cons, mapSymbolNT_nonterminal, List.cons_append] at h
          cases h with
          | orig _ hrest =>
            rcases ih q₀ hrest with ⟨wq, hq, rfl⟩; exact ⟨wq, hq, rfl⟩
    rcases hrmem with rfl | rfl | rfl | rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · rw [List.append_assoc] at hgc
      rcases csChunk_split_head p (r₁.lhs ++ q) hgc
        (by
          intro hd tl heq
          simp only [r₁, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩; simp) with
        ⟨vp, vrest, hp, hrest, rfl⟩
      cases hrest with
      | orig _ hrest2 =>
        cases hrest2 with
        | orig _ hq =>
          rename_i vq
          refine ⟨vp ++ [.nonterminal A, .nonterminal B] ++ vq,
            by simpa [r₁, List.append_assoc] using hp.append (.xOnly (.orig B hq)), ?_⟩
          simpa [List.append_assoc] using GeneralGrammar.Derives.refl G _
    · rw [List.append_assoc] at hgc
      rcases csChunk_split_head p (r₂.lhs ++ q) hgc
        (by
          intro hd tl heq
          simp only [r₂, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩; simp) with
        ⟨vp, vrest, hp, hrest, rfl⟩
      cases hrest with
      | xOnly hrest2 =>
        cases hrest2 with
        | orig _ hq =>
          rename_i vq
          refine ⟨vp ++ [.nonterminal A, .nonterminal B] ++ vq,
            by simpa [r₂, List.append_assoc] using hp.append (.xy hq), ?_⟩
          simpa [List.append_assoc] using GeneralGrammar.Derives.refl G _
    · rw [List.append_assoc] at hgc
      rcases csChunk_split_head p (r₃.lhs ++ q) hgc
        (by
          intro hd tl heq
          simp only [r₃, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩; simp) with
        ⟨vp, vrest, hp, hrest, rfl⟩
      cases hrest with
      | xOnly hrest2 => cases hrest2
      | xy hq =>
        rename_i vq
        refine ⟨vp ++ [.nonterminal C, .nonterminal D] ++ vq,
          by simpa [r₃, List.append_assoc] using hp.append (.zy hq), ?_⟩
        exact GeneralGrammar.Produces.derives (GeneralGrammar.produces_iff.mpr
          ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨vp, vq, by simp [hl, List.append_assoc],
            by simp [hr, List.append_assoc]⟩⟩)
    · rw [List.append_assoc] at hgc
      rcases csChunk_split_head p (r₄.lhs ++ q) hgc
        (by
          intro hd tl heq
          simp only [r₄, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩; simp) with
        ⟨vp, vrest, hp, hrest, rfl⟩
      cases hrest with
      | zOnly hrest2 => cases hrest2
      | zy hq =>
        rename_i vq
        refine ⟨vp ++ [.nonterminal C, .nonterminal D] ++ vq,
          by simpa [r₄, List.append_assoc] using hp.append (.zOnly (.orig D hq)), ?_⟩
        simpa [List.append_assoc] using GeneralGrammar.Derives.refl G _
    · rw [List.append_assoc] at hgc
      rcases csChunk_split_head p (r₅.lhs ++ q) hgc
        (by
          intro hd tl heq
          simp only [r₅, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩; simp) with
        ⟨vp, vrest, hp, hrest, rfl⟩
      generalize hs_eq : r₅.lhs ++ q = s5 at hrest
      cases hrest with
      | nil => simp [r₅] at hs_eq
      | term _ _ => simp [r₅] at hs_eq
      | orig _ _ => simp [r₅] at hs_eq
      | xOnly _ => simp [r₅] at hs_eq
      | xy _ => simp [r₅] at hs_eq
      | zOnly hq =>
        simp only [r₅, List.singleton_append, List.cons.injEq, true_and] at hs_eq
        subst hs_eq
        rename_i vq
        refine ⟨vp ++ [.nonterminal C] ++ vq,
          by simpa [r₅, List.append_assoc] using hp.append (.orig C hq), ?_⟩
        simpa [List.append_assoc] using GeneralGrammar.Derives.refl G _
      | zy hq =>
        exfalso
        rename_i q_tail _
        simp only [r₅, List.singleton_append, List.cons.injEq, true_and] at hs_eq
        have hs'_eq : p ++ r₅.rhs ++ q =
            (p ++ [.nonterminal (.inl C)]) ++ .nonterminal (.inr 1) :: q_tail := by
          simp [r₅, hs_eq, List.append_assoc]
        rcases (csChunk_of_not_inr1_head.mp hgood') _ _ hs'_eq with ⟨p₀, hp₀ | hp₀⟩
        · have h := List.append_inj_right' hp₀ rfl; simp at h
        · have h := List.append_inj_right' hp₀ rfl; simp at h
    · rw [List.append_assoc] at hgc
      have hne : r'.lhs ≠ [] := by
        rcases r'.lhs_has_nonterminal with ⟨E, hE⟩
        exact List.ne_nil_of_mem hE
      have hhd : ∀ hd tl, (r'.mapNT .inl).lhs ++ q = hd :: tl → hd ≠ .nonterminal (.inr 1) := by
        intro hd tl heq
        cases hl' : r'.lhs with
        | nil => exact (hne hl').elim
        | cons sym rest =>
          rw [GeneralRule.mapNT_lhs, hl'] at heq
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          cases sym <;> simp
      rcases csChunk_split_head p ((r'.mapNT .inl).lhs ++ q) hgc hhd with
        ⟨vp, vrest, hp, hrest, rfl⟩
      rcases huniq_inl r'.lhs q (by simpa [GeneralRule.mapNT_lhs] using hrest) with
        ⟨vq, hq, rfl⟩
      refine ⟨vp ++ r'.rhs ++ vq, ?_, ?_⟩
      · simpa [GeneralRule.mapNT_rhs, List.append_assoc] using
          hp.append ((csChunk_map_inl r'.rhs).append hq)
      · exact GeneralGrammar.Produces.derives (GeneralGrammar.produces_iff.mpr
          ⟨r', hr', GeneralRule.rewrites_iff.mpr ⟨vp, vq, by simp [List.append_assoc],
            by simp [List.append_assoc]⟩⟩)
  have hlang : G'.language = G.language := by
    ext w
    rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mem_language_iff]
    constructor
    · intro hder
      have hgood_end : ∃ v, CSChunk A B C D (w.map Symbol.terminal) v :=
        ⟨w.map Symbol.terminal, by
          have := csChunk_map_inl (A := A) (B := B) (C := C) (D := D) (w.map Symbol.terminal)
          simpa [List.map_map, Function.comp_def] using this⟩
      have hwalk : ∀ s, G'.Derives s (w.map Symbol.terminal) →
          ∀ v, CSChunk A B C D s v → G.Derives v (w.map Symbol.terminal) := by
        intro s hds
        have h' := GeneralGrammar.derives_iff.mp hds
        clear hds
        induction h' using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro v hgc
          rw [csChunk_terminal_eq hgc]
          exact .refl _ _
        | @head _ c_mid hstep hrest ih =>
          intro v hgc
          have hgood_mid : ∃ v', CSChunk A B C D c_mid v' := by
            by_contra hbad
            exact htrap_der _ _ hbad (GeneralGrammar.derives_iff.mpr hrest) hgood_end
          rcases hstep_sim _ _ v hgc hstep hgood_mid with ⟨v', hgc', hvv'⟩
          exact hvv'.trans (ih v' hgc')
      exact hwalk [.nonterminal (.inl G.initial)] hder [.nonterminal G.initial] (.orig _ .nil)
    · intro hder
      have hsim : ∀ u v, G.Derives u v →
          G'.Derives (u.map (mapSymbolNT .inl)) (v.map (mapSymbolNT .inl)) := by
        intro u v h
        have h' := GeneralGrammar.derives_iff.mp h
        clear h
        induction h' with
        | refl => exact .refl _ _
        | tail _ hstep ih =>
          rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr', hrw⟩
          rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
          by_cases heq : r = r₀
          · subst r
            let pm := p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))
            let qm := q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))
            have s1 : G'.Produces (pm ++ [.nonterminal (.inl A), .nonterminal (.inl B)] ++ qm)
                (pm ++ [.nonterminal (.inr 0), .nonterminal (.inl B)] ++ qm) :=
              GeneralGrammar.produces_iff.mpr ⟨r₁, Finset.mem_insert_self _ _,
                GeneralRule.rewrites_iff.mpr ⟨pm, qm, rfl, rfl⟩⟩
            have s2 : G'.Produces (pm ++ [.nonterminal (.inr 0), .nonterminal (.inl B)] ++ qm)
                (pm ++ [.nonterminal (.inr 0), .nonterminal (.inr 1)] ++ qm) :=
              GeneralGrammar.produces_iff.mpr ⟨r₂,
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                GeneralRule.rewrites_iff.mpr ⟨pm, qm, rfl, rfl⟩⟩
            have s3 : G'.Produces (pm ++ [.nonterminal (.inr 0), .nonterminal (.inr 1)] ++ qm)
                (pm ++ [.nonterminal (.inr 2), .nonterminal (.inr 1)] ++ qm) :=
              GeneralGrammar.produces_iff.mpr ⟨r₃,
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
                GeneralRule.rewrites_iff.mpr ⟨pm, qm, rfl, rfl⟩⟩
            have s4 : G'.Produces (pm ++ [.nonterminal (.inr 2), .nonterminal (.inr 1)] ++ qm)
                (pm ++ [.nonterminal (.inr 2), .nonterminal (.inl D)] ++ qm) :=
              GeneralGrammar.produces_iff.mpr ⟨r₄,
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_self _ _))),
                GeneralRule.rewrites_iff.mpr ⟨pm, qm, rfl, rfl⟩⟩
            have s5 : G'.Produces (pm ++ [.nonterminal (.inr 2), .nonterminal (.inl D)] ++ qm)
                (pm ++ [.nonterminal (.inl C), .nonterminal (.inl D)] ++ qm) :=
              GeneralGrammar.produces_iff.mpr ⟨r₅,
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
                GeneralRule.rewrites_iff.mpr
                  ⟨pm, .nonterminal (.inl D) :: qm,
                    by simp [r₅, List.append_assoc], by simp [r₅, List.append_assoc]⟩⟩
            have hL : (p ++ r₀.lhs ++ q).map (mapSymbolNT .inl) =
                pm ++ [.nonterminal (.inl A), .nonterminal (.inl B)] ++ qm := by
              simp [pm, qm, hl, List.map_append]
            have hR : (p ++ r₀.rhs ++ q).map (mapSymbolNT .inl) =
                pm ++ [.nonterminal (.inl C), .nonterminal (.inl D)] ++ qm := by
              simp [pm, qm, hr, List.map_append]
            rw [hL] at ih
            rw [hR]
            exact ih.trans (s1.head (s2.head (s3.head (s4.head s5.derives))))
          · refine ih.tail (GeneralGrammar.produces_iff.mpr
              ⟨r.mapNT .inl, ?_, GeneralRule.rewrites_iff.mpr
                ⟨p.map (mapSymbolNT .inl), q.map (mapSymbolNT .inl),
                  by simp [List.map_append], by simp [List.map_append]⟩⟩)
            simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, ⟨heq, hr'⟩, rfl⟩))))
      simpa [G', List.map_map, Function.comp_def] using hsim _ _ hder
  have hprop' : G'.IsPropagating := by
    rw [GeneralGrammar.isPropagating_iff]
    intro r hrmem
    rcases hlast_safe r hrmem with ⟨pref, last, hrhs, _, _⟩
    exact GeneralRule.isPropagating_iff.mpr (by rw [hrhs]; simp)
  refine ⟨G', hlang, hprop', ?_⟩
  intro r' hr'
  simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | ⟨r, ⟨hne, hrmem⟩, rfl⟩
  · exact Or.inl (GeneralRule.isContextSensitive_iff.mpr
      ⟨[], [.nonterminal (.inl B)], .inl A, [.nonterminal (.inr 0)], by simp, rfl, rfl⟩)
  · exact Or.inl (GeneralRule.isContextSensitive_iff.mpr
      ⟨[.nonterminal (.inr 0)], [], .inl B, [.nonterminal (.inr 1)], by simp, rfl, rfl⟩)
  · exact Or.inl (GeneralRule.isContextSensitive_iff.mpr
      ⟨[], [.nonterminal (.inr 1)], .inr 0, [.nonterminal (.inr 2)], by simp, rfl, rfl⟩)
  · exact Or.inl (GeneralRule.isContextSensitive_iff.mpr
      ⟨[.nonterminal (.inr 2)], [], .inr 1, [.nonterminal (.inl D)], by simp, rfl, rfl⟩)
  · exact Or.inl (GeneralRule.isContextSensitive_iff.mpr
      ⟨[], [], .inr 2, [.nonterminal (.inl C)], by simp, rfl, rfl⟩)
  · exact Or.inr ⟨r, hrmem, hne, rfl⟩

/-- Every propagating linear core general grammar has an equivalent Chomsky context-sensitive
grammar. -/
theorem exists_contextSensitive_of_propagating_linearCore {N : Type v}
    (G : GeneralGrammar T N) (hprop : G.IsPropagating) (hlc : G.IsLinearCore) :
    ∃ (N' : Type) (G' : GeneralGrammar T N'), G'.IsContextSensitive ∧ G'.language = G.language := by
  classical
  rcases G.exists_fin_equiv with ⟨n, Gf, _, hlang_f, _, hrules_f⟩
  have hprop_f : Gf.IsPropagating := by
    rw [GeneralGrammar.isPropagating_iff]
    intro r' hr'
    rcases hrules_f r' hr' with ⟨r, hr, f, _, rfl⟩
    exact ((GeneralGrammar.isPropagating_iff.mp hprop) r hr).mapNT f
  have hlc_f : ∀ r' ∈ Gf.rules, r'.IsContextSensitive ∨ r'.IsBinaryNonCF := by
    intro r' hr'
    rcases hrules_f r' hr' with ⟨r, hr, f, _, rfl⟩
    have hpr := ((GeneralGrammar.isPropagating_iff.mp hprop) r hr).mapNT f
    rcases GeneralRule.isLinearCore_iff.mp ((GeneralGrammar.isLinearCore_iff.mp hlc) r hr) with
      hbin | hbr | hlin
    · exact Or.inr (hbin.mapNT f)
    · rcases GeneralRule.isBranching_iff.mp (hbr.mapNT f) with ⟨A, B, C, hl, hrhs⟩
      exact Or.inl (GeneralRule.isContextSensitive_iff.mpr
        ⟨[], [], A, [.nonterminal B, .nonterminal C], by simp, hl, hrhs⟩)
    · rcases GeneralRule.isLinearRule_iff.mp (hlin.mapNT f) with ⟨A, x, y, E, hl, hrhs⟩
      exact Or.inl (GeneralRule.isContextSensitive_iff.mpr
        ⟨[], [], A, (r.mapNT f).rhs, GeneralRule.isPropagating_iff.mp hpr, hl, by simp⟩)
  have hind : ∀ (m : ℕ) (M : Type) (H : GeneralGrammar T M),
      H.IsPropagating →
      (∀ r ∈ H.rules, r.IsContextSensitive ∨ r.IsBinaryNonCF) →
      (H.rules.filter fun r => ¬ r.IsContextSensitive).card ≤ m →
      ∃ (M' : Type) (H' : GeneralGrammar T M'),
        H'.IsContextSensitive ∧ H'.language = H.language := by
    intro m
    induction m with
    | zero =>
      intro M H _ _ hcard
      have hemp : H.rules.filter (fun r => ¬ r.IsContextSensitive) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨M, H, ?_, rfl⟩
      rw [GeneralGrammar.isContextSensitive_iff]
      intro r hr
      by_contra hncs
      have : r ∈ H.rules.filter (fun r => ¬ r.IsContextSensitive) :=
        Finset.mem_filter.mpr ⟨hr, hncs⟩
      rw [hemp] at this
      exact Finset.notMem_empty r this
    | succ m ih =>
      intro M H hhp hcls hcard
      by_cases hall : H.IsContextSensitive
      · exact ⟨M, H, hall, rfl⟩
      · rw [GeneralGrammar.isContextSensitive_iff] at hall
        push Not at hall
        rcases hall with ⟨r₀, hr₀, hncs₀⟩
        have hbin₀ : r₀.IsBinaryNonCF := (hcls r₀ hr₀).resolve_left hncs₀
        rcases GeneralRule.isBinaryNonCF_iff.mp hbin₀ with ⟨A, B, C, D, hl, hrhs⟩
        rcases replace_one_binary_with_cs H hhp r₀ hr₀ A B C D hl hrhs with
          ⟨H₁, hlang₁, hprop₁, hrules₁⟩
        have hcls₁ : ∀ r' ∈ H₁.rules, r'.IsContextSensitive ∨ r'.IsBinaryNonCF := by
          intro r' hr'
          rcases hrules₁ r' hr' with hcs | ⟨r, hrmem, _, rfl⟩
          · exact Or.inl hcs
          · rcases hcls r hrmem with hcs | hbin
            · exact Or.inl (hcs.mapNT (Sum.inl : M → M ⊕ Fin 3))
            · exact Or.inr (hbin.mapNT (Sum.inl : M → M ⊕ Fin 3))
        have hcard₁ : (H₁.rules.filter fun r => ¬ r.IsContextSensitive).card ≤ m := by
          have hsub : H₁.rules.filter (fun r => ¬ r.IsContextSensitive) ⊆
              ((H.rules.erase r₀).filter fun r => ¬ r.IsContextSensitive).image
                (GeneralRule.mapNT .inl) := by
            intro r' hr'
            rw [Finset.mem_filter] at hr'
            rcases hrules₁ r' hr'.1 with hcs | ⟨r, hrmem, hne, rfl⟩
            · exact (hr'.2 hcs).elim
            · refine Finset.mem_image.mpr
                ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hrmem⟩, ?_⟩, rfl⟩
              intro hcs
              exact hr'.2 (hcs.mapNT (Sum.inl : M → M ⊕ Fin 3))
          have hle_img : (H₁.rules.filter fun r => ¬ r.IsContextSensitive).card ≤
              ((H.rules.erase r₀).filter fun r => ¬ r.IsContextSensitive).card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have herase_eq : (H.rules.erase r₀).filter (fun r => ¬ r.IsContextSensitive) =
              (H.rules.filter fun r => ¬ r.IsContextSensitive).erase r₀ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          rw [herase_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hr₀, hncs₀⟩)] at hle_img
          omega
        rcases ih (M ⊕ Fin 3) H₁ hprop₁ hcls₁ hcard₁ with ⟨M', H', hcs', hlang'⟩
        exact ⟨M', H', hcs', hlang'.trans hlang₁⟩
  rcases hind _ (Fin n) Gf hprop_f hlc_f le_rfl with ⟨N', G', hcs', hlang'⟩
  exact ⟨N', G', hcs', hlang'.trans hlang_f⟩

/-- **Lemma 2:** A language `L` is context-sensitive iff `L = L(G)` for some
propagating linear core general grammar `G`. -/
theorem lemma2_cs_iff_propagatingLinearCore (L : Language T) :
    IsContextSensitiveLanguage L ↔
      ∃ (N : Type) (G : GeneralGrammar T N),
        G.IsPropagating ∧ G.IsLinearCore ∧ G.language = L := by
  rw [isContextSensitiveLanguage_iff]
  constructor
  · rintro ⟨N, G, hcs, rfl⟩
    rcases exists_knf_of_generalGrammar G with ⟨N', G', hknf, hlang, hprop, _⟩
    exact ⟨N', G', hprop hcs.isNoncontracting, hknf.isLinearCore, hlang⟩
  · rintro ⟨N, G, hprop, hlc, rfl⟩
    exact exists_contextSensitive_of_propagating_linearCore G hprop hlc

/-! ### Elimination of `ε`-rules in linear grammars (for Theorem 2) -/

private theorem linear_step_split {N : Type v} {G : GeneralGrammar T N} (hlin : G.IsLinear)
    {x y : List T} {u v : List (Symbol T N)}
    (hstep : G.Produces (x.map Symbol.terminal ++ u ++ y.map Symbol.terminal) v) :
    ∃ u', v = x.map Symbol.terminal ++ u' ++ y.map Symbol.terminal ∧ G.Produces u u' := by
  rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
  rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, heq, rfl⟩
  rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff.mp hlin) r hr) with
    ⟨A, _, _, _, hl, _⟩
  have hx_le : x.length ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have hL := congrArg (fun l => l[p.length]?) heq
    rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at hL
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self, hl] at hL
    simp at hL
  have hq_ge : y.length ≤ q.length := by
    by_contra hlt
    push Not at hlt
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_map, hl, List.length_singleton] at hlen
    have hp_ge : x.length + u.length ≤ p.length := by omega
    have hL := congrArg (fun l => l[p.length]?) heq
    rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at hL
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self, hl] at hL
    simp at hL
  have hp_split : p = x.map Symbol.terminal ++ p.drop x.length := by
    have := congrArg (List.take x.length) heq
    rw [List.append_assoc, List.take_left' (by simp),
        List.append_assoc, List.take_append_of_le_length hx_le] at this
    conv_lhs => rw [← List.take_append_drop x.length p, ← this]
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_map] at hlen
  have hq_split : q = q.take (q.length - y.length) ++ y.map Symbol.terminal := by
    have := congrArg (List.drop (x.length + u.length)) heq
    rw [List.drop_left' (by simp)] at this
    have hdrop_rhs :
        (p ++ r.lhs ++ q).drop (x.length + u.length) = q.drop (q.length - y.length) := by
      rw [List.drop_append,
        List.drop_eq_nil_of_le (by simp only [List.length_append]; omega), List.nil_append]
      congr 1; simp only [List.length_append]; omega
    rw [hdrop_rhs] at this
    conv_lhs => rw [← List.take_append_drop (q.length - y.length) q, ← this]
  have hu_eq : u = p.drop x.length ++ r.lhs ++ q.take (q.length - y.length) := by
    have heq' := heq
    rw [hp_split, hq_split] at heq'
    have h1 : u ++ y.map Symbol.terminal =
        (p.drop x.length ++ r.lhs ++ q.take (q.length - y.length)) ++
          y.map Symbol.terminal := by
      simpa [List.append_assoc] using heq'
    exact List.append_cancel_right h1
  refine ⟨p.drop x.length ++ r.rhs ++ q.take (q.length - y.length), ?_,
    GeneralGrammar.produces_iff.mpr
      ⟨r, hr, GeneralRule.rewrites_iff.mpr ⟨p.drop x.length, q.take (q.length - y.length),
        hu_eq, rfl⟩⟩⟩
  rw [hp_split, hq_split]
  simp [List.append_assoc]

private theorem linear_derivesN_split {N : Type v} {G : GeneralGrammar T N} (hlin : G.IsLinear)
    (k : ℕ) (x y : List T) (u v : List (Symbol T N))
    (hder : G.DerivesN k (x.map Symbol.terminal ++ u ++ y.map Symbol.terminal) v) :
    ∃ u', v = x.map Symbol.terminal ++ u' ++ y.map Symbol.terminal ∧ G.DerivesN k u u' := by
  generalize hs0 : x.map Symbol.terminal ++ u ++ y.map Symbol.terminal = s at hder
  induction hder generalizing u with
  | zero _ => exact ⟨u, hs0.symm, .zero _⟩
  | succ _ hstep ih =>
    rcases ih u hs0 with ⟨u', rfl, hu'⟩
    rcases linear_step_split hlin hstep with ⟨u'', rfl, hu''⟩
    exact ⟨u'', rfl, .succ hu' hu''⟩

/-- Eliminate `ε`-rules from a linear grammar `G`: returns a propagating linear grammar `G'` over
the same nonterminal type `N` generating `L(G) \ {ε}` (for every nonterminal `A`,
`G'.Derives [A] w ↔ w ≠ [] ∧ G.Derives [A] w`). -/
theorem exists_propagating_linear_of_linear {N : Type v} (G : GeneralGrammar T N)
    (hlin : G.IsLinear) :
    ∃ G' : GeneralGrammar T N,
      G'.initial = G.initial ∧
      G'.IsPropagating ∧
      G'.IsLinear ∧
      ∀ (A : N) (w : List T),
        G'.Derives [.nonterminal A] (w.map Symbol.terminal) ↔
          w ≠ [] ∧ G.Derives [.nonterminal A] (w.map Symbol.terminal) := by
  classical
  let nullable (B : N) : Prop := G.Derives [.nonterminal B] []
  let origProp : Finset (GeneralRule T N) := G.rules.filter fun r => r.rhs ≠ []
  let shortPred (r : GeneralRule T N) : Prop :=
    ∃ (A : N) (x y : List T) (B : N),
      r.lhs = [.nonterminal A] ∧
      r.rhs = x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal ∧
      nullable B ∧ x ++ y ≠ []
  let shortFn (r : GeneralRule T N) : GeneralRule T N :=
    { lhs := r.lhs
      rhs := r.rhs.filter fun s =>
        match s with | .terminal _ => true | .nonterminal _ => false
      lhs_has_nonterminal := r.lhs_has_nonterminal }
  let shortRules : Finset (GeneralRule T N) := (G.rules.filter shortPred).image shortFn
  let G' : GeneralGrammar T N := ⟨G.initial, origProp ∪ shortRules⟩
  have hfilt_term : ∀ (z : List T),
      (z.map (Symbol.terminal : T → Symbol T N)).filter (fun s =>
        match s with | .terminal _ => true | .nonterminal _ => false) =
      z.map Symbol.terminal := by
    intro z
    induction z with
    | nil => rfl
    | cons a zs ihz => simp [ihz]
  have hshort_form : ∀ r ∈ shortRules,
      ∃ (r₀ : GeneralRule T N) (A B : N) (x y : List T),
        r₀ ∈ G.rules ∧ nullable B ∧ x ++ y ≠ [] ∧
        r₀.lhs = [.nonterminal A] ∧
        r₀.rhs = x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal ∧
        r.lhs = [.nonterminal A] ∧ r.rhs = (x ++ y).map Symbol.terminal := by
    intro r hr
    simp only [shortRules, Finset.mem_image, Finset.mem_filter] at hr
    rcases hr with ⟨r₀, ⟨hr₀, A, x, y, B, hl, hrhs, hnull, hne⟩, rfl⟩
    refine ⟨r₀, A, B, x, y, hr₀, hnull, hne, hl, hrhs, hl, ?_⟩
    simp [shortFn, hrhs, List.filter_append, List.map_append, hfilt_term]
  have hprop' : G'.IsPropagating := by
    rw [GeneralGrammar.isPropagating_iff]
    intro r hr
    simp only [G', origProp, Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨_, hne⟩ | hs
    · exact GeneralRule.isPropagating_iff.mpr hne
    · rcases hshort_form r hs with ⟨_, _, _, x, y, _, _, hne, _, _, _, hrhs⟩
      exact GeneralRule.isPropagating_iff.mpr (by rw [hrhs, ne_eq, List.map_eq_nil_iff]; exact hne)
  have hlin' : G'.IsLinear := by
    rw [GeneralGrammar.isLinear_iff]
    intro r hr
    simp only [G', origProp, Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨hrG, _⟩ | hs
    · exact (GeneralGrammar.isLinear_iff.mp hlin) r hrG
    · rcases hshort_form r hs with ⟨_, A, _, x, y, _, _, _, _, _, hl, hrhs⟩
      exact GeneralRule.isLinearRule_iff.mpr ⟨A, x ++ y, [], none, hl, by simpa using hrhs⟩
  refine ⟨G', rfl, hprop', hlin', ?_⟩
  intro A w
  constructor
  · intro hder'
    refine ⟨?_, ?_⟩
    · intro hnil
      subst hnil
      have hnc' : G'.IsNoncontracting :=
        (hlin'.isLinearCore.isNoncontracting_iff_isPropagating).mpr hprop'
      have hlen := hnc'.length_le_of_derives hder'
      simp at hlen
    · have hsub : ∀ u v, G'.Derives u v → G.Derives u v := by
        intro u v h
        have h' := GeneralGrammar.derives_iff.mp h
        clear h
        induction h' with
        | refl => exact .refl _ _
        | tail _ hstep ih =>
          rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
          rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
          simp only [G', origProp, Finset.mem_union, Finset.mem_filter] at hr
          rcases hr with ⟨hrG, _⟩ | hs
          · exact ih.tail (GeneralGrammar.produces_iff.mpr
              ⟨r, hrG, GeneralRule.rewrites_iff.mpr ⟨p, q, rfl, rfl⟩⟩)
          · rcases hshort_form r hs with ⟨r₀, A₀, B₀, x, y, hr₀, hnull, _, hl₀, hrhs₀, hl, hrhs⟩
            have h1 : G.Produces (p ++ [.nonterminal A₀] ++ q)
                (p ++ (x.map Symbol.terminal ++ [.nonterminal B₀] ++ y.map Symbol.terminal) ++ q) :=
              GeneralGrammar.produces_iff.mpr
                ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨p, q, by simp [hl₀], by simp [hrhs₀]⟩⟩
            have h2 : G.Derives
                (p ++ (x.map Symbol.terminal ++ [.nonterminal B₀] ++ y.map Symbol.terminal) ++ q)
                (p ++ (x ++ y).map Symbol.terminal ++ q) := by
              have hmid := (hnull.append_left (p ++ x.map Symbol.terminal)).append_right
                (y.map Symbol.terminal ++ q)
              simpa [List.map_append, List.append_assoc] using hmid
            rw [hl] at ih
            rw [hrhs]
            exact ih.trans (h1.head h2)
      exact hsub _ _ hder'
  · rintro ⟨hwne, hder⟩
    rcases (G.derives_iff_exists_derivesN _ _).mp hder with ⟨n, hn⟩
    induction n generalizing A w with
    | zero =>
      exfalso
      have heq : ([.nonterminal A] : List (Symbol T N)) = w.map Symbol.terminal := by
        have h0 : ∀ u v, G.DerivesN 0 u v → u = v := by intro u v h; cases h; rfl
        exact h0 _ _ hn
      have hmem : Symbol.nonterminal A ∈ w.map Symbol.terminal := by rw [← heq]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    | succ m ih =>
      rcases GeneralGrammar.derivesN_succ_head_iff.mp hn with ⟨v, hprod, hrem⟩
      rcases GeneralGrammar.produces_iff.mp hprod with ⟨r, hr, hrw⟩
      rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, heq, rfl⟩
      rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff.mp hlin) r hr) with
        ⟨A', x, y, E, hl, hrhs⟩
      have hpq : p = [] ∧ q = [] ∧ A = A' := by
        rw [hl] at heq
        have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at hlen
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0; subst hq0
        simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true,
          Symbol.nonterminal.injEq] at heq
        exact ⟨rfl, rfl, heq⟩
      rcases hpq with ⟨rfl, rfl, rfl⟩
      simp only [List.nil_append, List.append_nil] at hrem
      cases E with
      | none =>
        simp only [Option.map_none, Option.toList_none, List.append_nil] at hrhs
        rw [hrhs, ← List.map_append] at hrem
        have hder_eq := (G.derives_map_terminal_iff (x ++ y) (w.map Symbol.terminal)).mp
          ((G.derives_iff_exists_derivesN _ _).mpr ⟨m, hrem⟩)
        have hwx : w = x ++ y :=
          List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hder_eq
        have hr_ne : r.rhs ≠ [] := by
          rw [hrhs, ← List.map_append, ← hwx]
          simp [hwne]
        refine GeneralGrammar.Produces.derives (GeneralGrammar.produces_iff.mpr
          ⟨r, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hr_ne⟩),
            GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [hl], ?_⟩⟩)
        simp [hrhs, ← List.map_append, hwx]
      | some B =>
        simp only [Option.map_some, Option.toList_some] at hrhs
        rw [hrhs] at hrem
        rcases linear_derivesN_split hlin m x y [.nonterminal B] (w.map Symbol.terminal) hrem with
          ⟨u', hueq, hB⟩
        have hlen_w : x.length + y.length ≤ w.length := by
          have := congrArg List.length hueq
          simp only [List.length_append, List.length_map] at this
          omega
        set w_mid := (w.drop x.length).take (w.length - x.length - y.length)
        have htx : w.take x.length = x := by
          have := congrArg (List.take x.length) hueq
          rw [List.append_assoc, List.take_left' (by simp), ← List.map_take] at this
          exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) this
        have hdy : w.drop (w.length - y.length) = y := by
          have := congrArg (List.drop (x.length + u'.length)) hueq
          have hlu : w.length - y.length = x.length + u'.length := by
            have := congrArg List.length hueq
            simp only [List.length_append, List.length_map] at this; omega
          rw [← hlu, List.drop_left' (by simp; omega), ← List.map_drop] at this
          exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) this
        have hw_eq : w = x ++ w_mid ++ y := by
          have h1 : w = w.take x.length ++
              (w.drop x.length).take (w.length - x.length - y.length) ++
              (w.drop x.length).drop (w.length - x.length - y.length) := by
            rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
          rw [htx] at h1
          have h2 : (w.drop x.length).drop (w.length - x.length - y.length) = y := by
            rw [List.drop_drop,
                show x.length + (w.length - x.length - y.length) = w.length - y.length by omega,
                hdy]
          rwa [h2] at h1
        have hu'_eq : u' = w_mid.map Symbol.terminal := by
          have hueq' := hueq
          rw [hw_eq, List.map_append, List.map_append] at hueq'
          exact (List.append_cancel_left (List.append_cancel_right hueq')).symm
        by_cases hmid : w_mid = []
        · have hnull : nullable B := by
            have : G.Derives [.nonterminal B] ([].map Symbol.terminal) :=
              (G.derives_iff_exists_derivesN _ _).mpr ⟨m, by rw [← hmid, ← hu'_eq]; exact hB⟩
            simpa using this
          have hxy_ne : x ++ y ≠ [] := by
            rwa [hw_eq, hmid, List.append_nil] at hwne
          let r_short : GeneralRule T N := shortFn r
          have hrs_mem : r_short ∈ shortRules :=
            Finset.mem_image.mpr
              ⟨r, Finset.mem_filter.mpr ⟨hr, ⟨A, x, y, B, hl, hrhs, hnull, hxy_ne⟩⟩, rfl⟩
          refine GeneralGrammar.Produces.derives (GeneralGrammar.produces_iff.mpr
            ⟨r_short, Finset.mem_union_right _ hrs_mem,
              GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [r_short, shortFn, hl], ?_⟩⟩)
          simp [r_short, shortFn, hrhs, hw_eq, hmid, List.filter_append, List.map_append,
            hfilt_term]
        · have hr_ne : r.rhs ≠ [] := by rw [hrhs]; simp
          have h1 : G'.Produces [.nonterminal A]
              (x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) :=
            GeneralGrammar.produces_iff.mpr
              ⟨r, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hr_ne⟩),
                GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [hl], by simp [hrhs]⟩⟩
          have hB' := ih B w_mid hmid
            ((G.derives_iff_exists_derivesN _ _).mpr ⟨m, hu'_eq ▸ hB⟩) (hu'_eq ▸ hB)
          have h2 := (hB'.append_left (x.map Symbol.terminal)).append_right (y.map Symbol.terminal)
          rw [hw_eq, List.map_append, List.map_append]
          exact h1.head h2

end Papers.arxiv_2409_06972
