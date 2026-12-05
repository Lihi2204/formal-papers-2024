module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "5' -> 3' Watson-Crick
   Automata accepting Necklaces", arXiv:2409.06976, https://arxiv.org/abs/2409.06976, DOI:
   https://doi.org/10.4204/EPTCS.407.12. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06976.Defs

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Equivalence of Linear Context-Free Grammars and Sensing $5' \to 3'$ WK Automata

This module proves the equivalence $\mathcal{L}_{LIN} = \mathcal{L}_* = \mathcal{L}_S =
\mathcal{L}_1$ recalled in Section 3 (`main.tex:241, 264-268`) and Section 4
(`main.tex:441, 580`) of Benedek Nagy, *"5' -> 3' Watson-Crick Automata accepting Necklaces"*
(`arXiv:2409.06976`).

## Main results

* `Papers.arxiv_2409_06976.SensingWKAutomaton.isLinearLanguage_language`,
  `IsLinearLanguage.mem_wkLanguages_star`: $\mathcal{L}_{LIN} = \mathcal{L}_*$.
* `Papers.arxiv_2409_06976.linearLanguages_eq_wkLanguages_star`:
  `linearLanguages T = wkLanguages T .star`.
* `Papers.arxiv_2409_06976.wkLanguages_star_eq_simple`:
  `wkLanguages T .star = wkLanguages T .simple`.
* `Papers.arxiv_2409_06976.wkLanguages_simple_eq_oneLimited`:
  `wkLanguages T .simple = wkLanguages T .oneLimited`.
* `Papers.arxiv_2409_06976.IsLinearLanguage.mem_wkLanguages_oneLimited`: every linear language
  is accepted by a 1-limited sensing WK automaton.
-/

public section

namespace Papers.arxiv_2409_06976

universe u

variable {T : Type u}

/-! ### Step-Indexed Context-Free Derivations -/

/-- `DerivesIn g n s t` holds when grammar `g` derives `t` from `s` in exactly `n` production
steps. -/
inductive DerivesIn (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | zero (s : List (Symbol T g.NT)) : DerivesIn g 0 s s
  | step {n : ℕ} {s₁ s₂ s₃ : List (Symbol T g.NT)} :
      g.Produces s₁ s₂ → DerivesIn g n s₂ s₃ → DerivesIn g (n + 1) s₁ s₃

/-- Every context-free derivation has a finite step count. -/
theorem derivesIn_of_derives {g : ContextFreeGrammar T} {s t : List (Symbol T g.NT)}
    (h : g.Derives s t) : ∃ n : ℕ, DerivesIn g n s t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | @head a b hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hab hn⟩

/-- Every step-indexed derivation is a context-free derivation. -/
theorem derives_of_derivesIn {g : ContextFreeGrammar T} {n : ℕ}
    {s t : List (Symbol T g.NT)} (h : DerivesIn g n s t) : g.Derives s t := by
  induction h with
  | zero s => exact .refl s
  | step hp _ ih => exact hp.trans_derives ih

/-- Terminal lifting `List.map Symbol.terminal` is injective. -/
private lemma list_map_terminal_injective {N : Type*} {u v : List T}
    (h : u.map (Symbol.terminal (N := N)) = v.map Symbol.terminal) : u = v :=
  List.map_injective_iff.mpr (fun _ _ hab ↦ Symbol.terminal.inj hab) h

/-- Zero-step derivation implies equality. -/
theorem derivesIn_zero_eq {g : ContextFreeGrammar T} {s t : List (Symbol T g.NT)}
    (h : DerivesIn g 0 s t) : s = t := by
  generalize hk : (0 : ℕ) = k at h
  cases h with
  | zero _ => rfl
  | step _ _ => exact absurd hk (by simp)

/-- Inversion of a `(n + 1)`-step derivation. -/
theorem derivesIn_succ_iff {g : ContextFreeGrammar T} {n : ℕ} {s t : List (Symbol T g.NT)} :
    DerivesIn g (n + 1) s t ↔ ∃ s', g.Produces s s' ∧ DerivesIn g n s' t := by
  constructor
  · intro h
    generalize hk : n + 1 = k at h
    cases h with
    | zero _ => exact absurd hk (by simp)
    | step hp hrest =>
      have hne : _ = n := Nat.succ.inj hk.symm
      subst hne
      exact ⟨_, hp, hrest⟩
  · rintro ⟨s', hp, hrest⟩
    exact .step hp hrest

private lemma produces_strip_terminals {g : ContextFreeGrammar T} {u v : List T}
    {s t : List (Symbol T g.NT)}
    (h : g.Produces (u.map Symbol.terminal ++ s ++ v.map Symbol.terminal) t) :
    ∃ s' : List (Symbol T g.NT),
      g.Produces s s' ∧ t = u.map Symbol.terminal ++ s' ++ v.map Symbol.terminal := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
  have hlen_u : u.length ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have hidx : p.length < (u.map (Symbol.terminal (N := g.NT))).length := by simpa using hlt
    have heq := congrArg (fun l ↦ l[p.length]?) hpq
    simp only [List.append_assoc, List.getElem?_append_left hidx,
      List.getElem?_eq_getElem hidx, List.getElem_map] at heq
    rw [List.getElem?_append_right (le_refl p.length), Nat.sub_self] at heq
    simp at heq
  have hp_split : ∃ p' : List (Symbol T g.NT), p = u.map Symbol.terminal ++ p' := by
    have hpref := congrArg (List.take u.length) hpq
    have htake_u : (u.map (Symbol.terminal (N := g.NT)) ++ s ++ v.map Symbol.terminal).take
        u.length = u.map Symbol.terminal := by
      rw [List.append_assoc, List.take_left' (by simp)]
    rw [htake_u, List.append_assoc, List.take_append_of_le_length (by simpa using hlen_u)] at hpref
    exact ⟨p.drop u.length, by rw [hpref, List.take_append_drop]⟩
  obtain ⟨p', rfl⟩ := hp_split
  simp only [List.append_assoc, List.append_cancel_left_eq] at hpq
  have hlen_v : v.length ≤ q.length := by
    by_contra hlt
    push Not at hlt
    have hrev := congrArg List.reverse hpq
    simp only [List.reverse_append, List.reverse_singleton, List.append_assoc] at hrev
    have hidx : q.length < (v.map (Symbol.terminal (N := g.NT))).reverse.length := by
      simpa using hlt
    have heq := congrArg (fun l ↦ l[q.length]?) hrev
    rw [List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx,
      List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self] at heq
    have hmem : Symbol.nonterminal r.input ∈ (v.map (Symbol.terminal (N := g.NT))).reverse := by
      have hget := List.getElem_mem hidx
      have hval : ((v.map (Symbol.terminal (N := g.NT))).reverse)[q.length]'hidx =
          Symbol.nonterminal r.input := by
        simp at heq
      rw [← hval]
      exact hget
    simp at hmem
  have hq_split : ∃ q' : List (Symbol T g.NT), q = q' ++ v.map Symbol.terminal := by
    have hrev := congrArg List.reverse hpq
    simp only [List.reverse_append, List.reverse_singleton, List.append_assoc] at hrev
    have hpref := congrArg (List.take v.length) hrev
    have htake_v : ((v.map (Symbol.terminal (N := g.NT))).reverse ++ s.reverse).take v.length =
        (v.map Symbol.terminal).reverse := by
      rw [List.take_left' (by simp)]
    rw [htake_v, List.take_append_of_le_length (by simpa using hlen_v)] at hpref
    refine ⟨(q.reverse.drop v.length).reverse, ?_⟩
    have hqrev : q.reverse = (v.map Symbol.terminal).reverse ++ q.reverse.drop v.length := by
      rw [hpref, List.take_append_drop]
    have := congrArg List.reverse hqrev
    simpa [List.reverse_append] using this
  obtain ⟨q', rfl⟩ := hq_split
  have hs : s = p' ++ [Symbol.nonterminal r.input] ++ q' := by
    have h1 : s ++ v.map Symbol.terminal =
        (p' ++ [Symbol.nonterminal r.input] ++ q') ++ v.map Symbol.terminal := by
      simpa [List.append_assoc] using hpq
    exact List.append_cancel_right h1
  refine ⟨p' ++ r.output ++ q', ⟨r, hr, hs ▸ ContextFreeRule.rewrites_of_exists_parts r p' q'⟩, ?_⟩
  simp [List.append_assoc]

/-- Stripping surrounding terminal strings from a step-indexed derivation preserves step count. -/
theorem derivesIn_strip_terminals {g : ContextFreeGrammar T} {n : ℕ} {u v w : List T}
    {s : List (Symbol T g.NT)}
    (h : DerivesIn g n (u.map Symbol.terminal ++ s ++ v.map Symbol.terminal)
      (w.map Symbol.terminal)) :
    ∃ w' : List T, w = u ++ w' ++ v ∧ DerivesIn g n s (w'.map Symbol.terminal) := by
  induction n generalizing s with
  | zero =>
    have heq := derivesIn_zero_eq h
    have hterm : ∀ x ∈ s, ∃ a : T, x = Symbol.terminal a := by
      intro x hx
      have hmem : x ∈ w.map (Symbol.terminal (N := g.NT)) := by
        rw [← heq]; simp [hx]
      rcases List.mem_map.mp hmem with ⟨a, -, rfl⟩
      exact ⟨a, rfl⟩
    have hs_eq : ∃ w' : List T, s = w'.map Symbol.terminal := by
      clear * - hterm
      induction s with
      | nil => exact ⟨[], rfl⟩
      | cons x xs ih =>
        obtain ⟨a, rfl⟩ := hterm x (by simp)
        obtain ⟨w', rfl⟩ := ih (fun y hy ↦ hterm y (by simp [hy]))
        exact ⟨a :: w', rfl⟩
    obtain ⟨w', rfl⟩ := hs_eq
    have hmap : (u ++ w' ++ v).map (Symbol.terminal (N := g.NT)) = w.map Symbol.terminal := by
      simpa [List.map_append] using heq
    exact ⟨w', (list_map_terminal_injective hmap).symm, .zero _⟩
  | succ n ih =>
    obtain ⟨t, hp, hrest⟩ := derivesIn_succ_iff.mp h
    obtain ⟨s', hs', rfl⟩ := produces_strip_terminals hp
    obtain ⟨w', hw, hder⟩ := ih hrest
    exact ⟨w', hw, .step hs' hder⟩

/-! ### Part 1: $\mathcal{L}_* \subseteq \mathcal{L}_{LIN}$ -/

/-- Every sensing $5' \to 3'$ WK automaton language is linear context-free. -/
theorem SensingWKAutomaton.isLinearLanguage_language {Q : Type*} [Finite Q]
    (M : SensingWKAutomaton T Q) : IsLinearLanguage M.language := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let M' := M.ofEquiv e
  rw [← M.ofEquiv_language e]
  let supp := M'.finite_support.toFinset
  let stepRules : Finset (ContextFreeRule T (Fin n)) :=
    supp.biUnion fun t ↦
      (Finset.univ.filter fun q' ↦ q' ∈ M'.delta t.1 t.2.1 t.2.2).image fun q' ↦
        ⟨t.1, t.2.1.map Symbol.terminal ++ [Symbol.nonterminal q'] ++ t.2.2.map Symbol.terminal⟩
  let accRules : Finset (ContextFreeRule T (Fin n)) :=
    (Finset.univ.filter fun qf ↦ qf ∈ M'.accept).image fun qf ↦ ⟨qf, []⟩
  let g : ContextFreeGrammar T := ⟨Fin n, M'.init, stepRules ∪ accRules⟩
  have hg_lin : IsLinearGrammar g := by
    rw [isLinearGrammar_iff]
    intro r hr
    rw [isLinearRule_iff]
    rcases Finset.mem_union.mp hr with hstep | hacc
    · rcases Finset.mem_biUnion.mp hstep with ⟨t, -, ht⟩
      rcases Finset.mem_image.mp ht with ⟨q', -, rfl⟩
      exact Or.inr ⟨t.2.1, q', t.2.2, rfl⟩
    · rcases Finset.mem_image.mp hacc with ⟨qf, -, rfl⟩
      exact Or.inl ⟨[], rfl⟩
  have hcons_derives : ∀ {q q' : Fin n} {p s : List T}, M'.Consumes q p s q' →
      g.Derives [Symbol.nonterminal q]
        (p.map Symbol.terminal ++ [Symbol.nonterminal q'] ++ s.map Symbol.terminal) := by
    intro q q' p s hcons
    induction hcons with
    | refl q => simpa using ContextFreeGrammar.Derives.refl (g := g) [Symbol.nonterminal q]
    | @step qa qb qc x y p' s' hδ _ ih =>
      have hsupp : (qa, x, y) ∈ supp := M'.finite_support.mem_toFinset.mpr ⟨qb, hδ⟩
      have hr : (⟨qa, x.map Symbol.terminal ++ [Symbol.nonterminal qb] ++
          y.map Symbol.terminal⟩ : ContextFreeRule T (Fin n)) ∈ g.rules := by
        apply Finset.mem_union_left
        refine Finset.mem_biUnion.mpr ⟨(qa, x, y), hsupp, ?_⟩
        exact Finset.mem_image.mpr ⟨qb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ⟩, rfl⟩
      have hprod : g.Produces [Symbol.nonterminal qa]
          (x.map Symbol.terminal ++ [Symbol.nonterminal qb] ++ y.map Symbol.terminal) :=
        ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      have hmid := (ih.append_left (x.map Symbol.terminal)).append_right (y.map Symbol.terminal)
      have hcomb := hprod.trans_derives hmid
      simpa [List.map_append, List.append_assoc] using hcomb
  have hderives_accepts : ∀ {k : ℕ} {q : Fin n} {w : List T},
      DerivesIn g k [Symbol.nonterminal q] (w.map Symbol.terminal) →
      ∃ qf ∈ M'.accept, ∃ p s : List T, w = p ++ s ∧ M'.Consumes q p s qf := by
    intro k
    induction k with
    | zero =>
      intro q w h
      have heq := derivesIn_zero_eq h
      have hmem : Symbol.nonterminal q ∈ w.map (Symbol.terminal (N := Fin n)) := by
        rw [← heq]; simp
      simp at hmem
    | succ k ih =>
      intro q w h
      obtain ⟨v, hp, hrest⟩ := derivesIn_succ_iff.mp h
      obtain ⟨r, hr, hq, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      subst hq
      rcases Finset.mem_union.mp hr with hstep | hacc
      · rcases Finset.mem_biUnion.mp hstep with ⟨t, -, ht⟩
        rcases Finset.mem_image.mp ht with ⟨q', hq', rfl⟩
        have hδ : q' ∈ M'.delta t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp hq').2
        obtain ⟨w', hw', hder'⟩ := derivesIn_strip_terminals hrest
        obtain ⟨qf, hqf, p, s, rfl, hcons⟩ := ih hder'
        refine ⟨qf, hqf, t.2.1 ++ p, s ++ t.2.2, ?_, .step hδ hcons⟩
        rw [hw']
        simp [List.append_assoc]
      · rcases Finset.mem_image.mp hacc with ⟨qf, hqf, rfl⟩
        have hacc' : qf ∈ M'.accept := (Finset.mem_filter.mp hqf).2
        have hder := derives_of_derivesIn hrest
        have hnil : w.map (Symbol.terminal (N := Fin n)) = [] := by
          have := (ContextFreeGrammar.derives_map_terminal_iff (w := []) (g := g)).mp
            (by simpa using hder)
          simpa using this
        have hw : w = [] := List.map_eq_nil_iff.mp hnil
        exact ⟨qf, hacc', [], [], hw, .refl qf⟩
  rw [isLinearLanguage_iff]
  refine ⟨g, hg_lin, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff, SensingWKAutomaton.mem_language_iff,
    SensingWKAutomaton.accepts_iff_exists_consumes]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := derivesIn_of_derives h
    exact hderives_accepts hk
  · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
    have h1 := hcons_derives hcons
    have hr : (⟨qf, []⟩ : ContextFreeRule T (Fin n)) ∈ g.rules := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨qf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqf⟩, rfl⟩
    have h2 : g.Produces [Symbol.nonterminal qf] [] :=
      ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
    have h3 := (h2.append_left (p.map Symbol.terminal)).append_right (s.map Symbol.terminal)
    simpa [List.map_append, List.append_assoc] using h1.trans_produces h3

/-! ### Part 2: $\mathcal{L}_{LIN} \subseteq \mathcal{L}_*$ -/

private lemma linear_output_unique {N : Type*} {u₁ v₁ u₂ v₂ : List T} {B₁ B₂ : N}
    (h : u₁.map Symbol.terminal ++ [Symbol.nonterminal B₁] ++ v₁.map Symbol.terminal =
      u₂.map Symbol.terminal ++ [Symbol.nonterminal B₂] ++ v₂.map Symbol.terminal) :
    u₁ = u₂ ∧ B₁ = B₂ ∧ v₁ = v₂ := by
  have hu_len : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l ↦ l[u₁.length]?) h
      have hlt' : u₁.length < (u₂.map (Symbol.terminal (N := N))).length := by simpa using hlt
      rw [List.append_assoc, List.getElem?_append_right (by simp),
        show u₁.length - (u₁.map (Symbol.terminal (N := N))).length = 0 by simp,
        List.append_assoc, List.getElem?_append_left hlt',
        List.getElem?_eq_getElem hlt', List.getElem_map] at hget
      simp at hget
    · have hget := congrArg (fun l ↦ l[u₂.length]?) h
      have hgt' : u₂.length < (u₁.map (Symbol.terminal (N := N))).length := by simpa using hgt
      rw [List.append_assoc, List.getElem?_append_left hgt',
        List.getElem?_eq_getElem hgt', List.getElem_map,
        List.append_assoc, List.getElem?_append_right (by simp),
        show u₂.length - (u₂.map (Symbol.terminal (N := N))).length = 0 by simp] at hget
      simp at hget
  have htake := congrArg (List.take u₁.length) h
  rw [List.append_assoc, List.take_left' (by simp),
    List.append_assoc, List.take_left' (by simp [hu_len])] at htake
  have hu_eq : u₁ = u₂ := list_map_terminal_injective htake
  subst hu_eq
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
    List.cons.injEq, Symbol.nonterminal.injEq] at h
  exact ⟨rfl, h.1, list_map_terminal_injective h.2⟩

/-- Every linear context-free language is accepted by a sensing $5' \to 3'$ WK automaton. -/
theorem IsLinearLanguage.mem_wkLanguages_star {L : Language T} (hL : IsLinearLanguage L) :
    L ∈ wkLanguages T .star := by
  classical
  rw [isLinearLanguage_iff] at hL
  rcases hL with ⟨g, hg_lin, rfl⟩
  rw [isLinearGrammar_iff] at hg_lin
  let ruleNTs : ContextFreeRule T g.NT → Finset g.NT := fun r ↦
    insert r.input
      (r.output.filterMap fun
        | .nonterminal B => some B
        | .terminal _ => none).toFinset
  let activeNT : Finset g.NT := insert g.initial (g.rules.biUnion ruleNTs)
  have hinit_mem : g.initial ∈ activeNT := Finset.mem_insert_self _ _
  have hinput_mem : ∀ r ∈ g.rules, r.input ∈ activeNT := by
    intro r hr
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)
  have hout_mem : ∀ r ∈ g.rules, ∀ B : g.NT, Symbol.nonterminal B ∈ r.output → B ∈ activeNT := by
    intro r hr B hB
    apply Finset.mem_insert_of_mem
    refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem ?_⟩
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨Symbol.nonterminal B, hB, rfl⟩
  let Q := Option {A : g.NT // A ∈ activeNT}
  have : Finite Q := inferInstance
  let M : SensingWKAutomaton T Q := {
    init := some ⟨g.initial, hinit_mem⟩
    accept := {none}
    delta := fun q u v ↦
      match q with
      | none => ∅
      | some A =>
        {q' | match q' with
          | none => (⟨A.1, u.map Symbol.terminal⟩ : ContextFreeRule T g.NT) ∈ g.rules ∧ v = []
          | some B =>
            (⟨A.1, u.map Symbol.terminal ++ [Symbol.nonterminal B.1] ++ v.map Symbol.terminal⟩ :
              ContextFreeRule T g.NT) ∈ g.rules}
    finite_support := by
      let fRule : ContextFreeRule T g.NT → Q × List T × List T := fun r ↦
        if hr : r ∈ g.rules then
          let qA : Q := some ⟨r.input, hinput_mem r hr⟩
          if h₁ : ∃ u : List T, r.output = u.map Symbol.terminal then
            (qA, h₁.choose, [])
          else
            have h₃ : ∃ (u : List T) (B : g.NT) (v : List T),
                r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++
                  v.map Symbol.terminal :=
              (isLinearRule_iff.mp (hg_lin r hr)).resolve_left h₁
            (qA, h₃.choose, h₃.choose_spec.choose_spec.choose)
        else (none, [], [])
      refine ((g.rules.finite_toSet).image fRule).subset ?_
      rintro ⟨q, u, v⟩ ⟨q', hq'⟩
      cases q with
      | none => exact False.elim hq'
      | some A =>
        cases q' with
        | none =>
          obtain ⟨hr, rfl⟩ := hq'
          refine ⟨⟨A.1, u.map Symbol.terminal⟩, hr, ?_⟩
          have h₁ : ∃ u' : List T, (u.map (Symbol.terminal (N := g.NT))) = u'.map Symbol.terminal :=
            ⟨u, rfl⟩
          simp only [fRule, hr, ↓reduceDIte, h₁]
          have hu : h₁.choose = u := (list_map_terminal_injective h₁.choose_spec).symm
          simp [hu]
        | some B =>
          have hr : (⟨A.1, u.map Symbol.terminal ++ [Symbol.nonterminal B.1] ++
              v.map Symbol.terminal⟩ : ContextFreeRule T g.NT) ∈ g.rules := hq'
          refine ⟨_, hr, ?_⟩
          have hnot : ¬ ∃ u' : List T,
              u.map Symbol.terminal ++ [Symbol.nonterminal B.1] ++ v.map Symbol.terminal =
                u'.map Symbol.terminal := by
            rintro ⟨u', hu'⟩
            have hmem : Symbol.nonterminal B.1 ∈ u'.map (Symbol.terminal (N := g.NT)) := by
              rw [← hu']; simp
            simp at hmem
          simp only [fRule, hr, ↓reduceDIte, hnot]
          have huniq := linear_output_unique
            (((isLinearRule_iff.mp (hg_lin _ hr)).resolve_left
              hnot).choose_spec.choose_spec.choose_spec)
          simp only [Prod.mk.injEq, true_and]
          exact ⟨huniq.1.symm, huniq.2.2.symm⟩
  }
  have hlang : M.language = g.language := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes,
      ContextFreeGrammar.mem_language_iff]
    constructor
    · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
      have hqf_none : qf = none := hqf
      subst hqf_none
      suffices ∀ {q : Q} {p s : List T}, M.Consumes q p s none →
          ∀ (A : {A : g.NT // A ∈ activeNT}), q = some A →
            g.Derives [Symbol.nonterminal A.1] ((p ++ s).map Symbol.terminal) from
        this hcons ⟨g.initial, hinit_mem⟩ rfl
      intro q p s hcons
      generalize hnone : (none : Q) = tgt at hcons
      induction hcons with
      | refl q =>
        intro A hq
        rw [← hnone] at hq
        simp at hq
      | @step qa qb qc x y p' s' hδ hrest ih =>
        subst hnone
        intro A hqa
        subst hqa
        cases qb with
        | none =>
          obtain ⟨hr, rfl⟩ := hδ
          generalize ha : (none : Q) = a at hrest
          cases hrest with
          | refl =>
            have hprod : g.Produces [Symbol.nonterminal A.1] (x.map Symbol.terminal) :=
              ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
            simpa using hprod.single
          | step hδ' _ =>
            rw [← ha] at hδ'
            exact False.elim hδ'
        | some B =>
          have hr : (⟨A.1, x.map Symbol.terminal ++ [Symbol.nonterminal B.1] ++
              y.map Symbol.terminal⟩ : ContextFreeRule T g.NT) ∈ g.rules := hδ
          have hprod : g.Produces [Symbol.nonterminal A.1]
              (x.map Symbol.terminal ++ [Symbol.nonterminal B.1] ++ y.map Symbol.terminal) :=
            ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
          have hsub := ih rfl B rfl
          have hmid := (hsub.append_left (x.map Symbol.terminal)).append_right
            (y.map Symbol.terminal)
          simpa [List.map_append, List.append_assoc] using hprod.trans_derives hmid
    · intro hder
      obtain ⟨k, hk⟩ := derivesIn_of_derives hder
      suffices ∀ {k : ℕ} {A : {A : g.NT // A ∈ activeNT}} {w : List T},
          DerivesIn g k [Symbol.nonterminal A.1] (w.map Symbol.terminal) →
          ∃ p s : List T, w = p ++ s ∧ M.Consumes (some A) p s none by
        obtain ⟨p, s, hw, hcons⟩ := this (A := ⟨g.initial, hinit_mem⟩) hk
        exact ⟨none, rfl, p, s, hw, hcons⟩
      intro k
      induction k with
      | zero =>
        intro A w h
        have heq := derivesIn_zero_eq h
        have hmem : Symbol.nonterminal A.1 ∈ w.map (Symbol.terminal (N := g.NT)) := by
          rw [← heq]; simp
        simp at hmem
      | succ k ih =>
        intro A w h
        obtain ⟨v, hp, hrest⟩ := derivesIn_succ_iff.mp h
        obtain ⟨r, hr, hA, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
        rcases isLinearRule_iff.mp (hg_lin r hr) with ⟨u, hu⟩ | ⟨u, B, v, huv⟩
        · rw [hu] at hrest
          have hder' := derives_of_derivesIn hrest
          have heq := (ContextFreeGrammar.derives_map_terminal_iff (g := g)).mp hder'
          have hw : w = u := list_map_terminal_injective heq
          have hδ : none ∈ M.delta (some A) u [] := by
            refine ⟨?_, rfl⟩
            have hr' : (⟨A.1, u.map Symbol.terminal⟩ : ContextFreeRule T g.NT) = r := by
              ext <;> simp [hA, hu]
            exact hr' ▸ hr
          exact ⟨u, [], by simp [hw], .single hδ⟩
        · rw [huv] at hrest
          obtain ⟨w', hw', hder'⟩ := derivesIn_strip_terminals hrest
          have hB_mem : B ∈ activeNT := hout_mem r hr B (by rw [huv]; simp)
          obtain ⟨p, s, rfl, hcons⟩ := ih (A := ⟨B, hB_mem⟩) hder'
          have hδ : some ⟨B, hB_mem⟩ ∈ M.delta (some A) u v := by
            change (⟨A.1, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++
              v.map Symbol.terminal⟩ : ContextFreeRule T g.NT) ∈ g.rules
            have hr' : (⟨A.1, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++
                v.map Symbol.terminal⟩ : ContextFreeRule T g.NT) = r := by
              ext <;> simp [hA, huv]
            exact hr' ▸ hr
          refine ⟨u ++ p, s ++ v, ?_, .step hδ hcons⟩
          rw [hw']
          simp [List.append_assoc]
  rw [← hlang]
  exact mem_wkLanguages_of_finite M (M.satisfies_star_iff.mpr trivial)

/-- $\mathcal{L}_{LIN} = \mathcal{L}_*$ (`main.tex:241, 268`). -/
theorem linearLanguages_eq_wkLanguages_star (T : Type u) :
    linearLanguages T = wkLanguages T .star := by
  ext L
  rw [mem_linearLanguages_iff, mem_wkLanguages_iff]
  constructor
  · intro hL
    exact mem_wkLanguages_iff.mp hL.mem_wkLanguages_star
  · rintro ⟨_, _, M, -, rfl⟩
    exact M.isLinearLanguage_language

/-! ### Part 3: $\mathcal{L}_* = \mathcal{L}_S = \mathcal{L}_1$ -/

private lemma exists_simple_of_wk {Q : Type*} [Finite Q] (M : SensingWKAutomaton T Q) :
    M.language ∈ wkLanguages T .simple := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let M₀ := M.ofEquiv e
  rw [← M.ofEquiv_language e]
  let S := M₀.finite_support.toFinset
  let Q₁ := Fin n ⊕ {t // t ∈ S}
  let M₁ : SensingWKAutomaton T Q₁ := {
    init := Sum.inl M₀.init
    accept := Sum.inl '' M₀.accept
    delta := fun q u v ↦
      match q with
      | Sum.inl q₀ =>
        {q' | ∃ t : {t // t ∈ S}, q' = Sum.inr t ∧ t.1.1 = q₀ ∧ t.1.2.1 = u ∧ v = []}
      | Sum.inr t =>
        {q' | ∃ q₁ : Fin n, q' = Sum.inl q₁ ∧ u = [] ∧ t.1.2.2 = v ∧
          q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2}
    finite_support := by
      let fL : {t // t ∈ S} → Q₁ × List T × List T := fun t ↦ (Sum.inl t.1.1, t.1.2.1, [])
      let fR : {t // t ∈ S} → Q₁ × List T × List T := fun t ↦ (Sum.inr t, [], t.1.2.2)
      refine ((Set.finite_univ.image fL).union (Set.finite_univ.image fR)).subset ?_
      rintro ⟨q, u, v⟩ ⟨q', hq'⟩
      cases q with
      | inl q₀ =>
        rcases hq' with ⟨t, -, rfl, rfl, rfl⟩
        exact Or.inl ⟨t, Set.mem_univ _, rfl⟩
      | inr t =>
        rcases hq' with ⟨q₁, -, rfl, rfl, -⟩
        exact Or.inr ⟨t, Set.mem_univ _, rfl⟩
  }
  have hsimple : M₁.IsSimple := by
    rw [SensingWKAutomaton.isSimple_iff]
    rintro (q₀ | t) u v ⟨q', hq'⟩
    · rcases hq' with ⟨-, -, -, -, rfl⟩
      exact Or.inr rfl
    · rcases hq' with ⟨-, -, rfl, -, -⟩
      exact Or.inl rfl
  have hfwd : ∀ {q₁ q₂ : Fin n} {p s : List T}, M₀.Consumes q₁ p s q₂ →
      M₁.Consumes (Sum.inl q₁) p s (Sum.inl q₂) := by
    intro q₁ q₂ p s hcons
    induction hcons with
    | refl q => exact .refl (Sum.inl q)
    | @step qa qb qc x y p' s' hδ _ ih =>
      have ht : (qa, x, y) ∈ S := M₀.finite_support.mem_toFinset.mpr ⟨qb, hδ⟩
      have hstep₁ : Sum.inr ⟨(qa, x, y), ht⟩ ∈ M₁.delta (Sum.inl qa) x [] :=
        ⟨⟨(qa, x, y), ht⟩, rfl, rfl, rfl, rfl⟩
      have hstep₂ : Sum.inl qb ∈ M₁.delta (Sum.inr ⟨(qa, x, y), ht⟩) [] y :=
        ⟨qb, rfl, rfl, rfl, hδ⟩
      simpa [List.append_assoc] using
        SensingWKAutomaton.Consumes.step hstep₁ (SensingWKAutomaton.Consumes.step hstep₂ ih)
  have hlang : M₁.language = M₀.language := by
    ext w
    simp only [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf', ⟨qf, hqf, rfl⟩, p, s, rfl, hcons⟩
      suffices ∀ {a : Q₁} {p s : List T}, M₁.Consumes a p s (Sum.inl qf) →
          match a with
          | Sum.inl q₁ => M₀.Consumes q₁ p s qf
          | Sum.inr t =>
            ∃ s' : List T, s = s' ++ t.1.2.2 ∧
              ∃ q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2, M₀.Consumes q₁ p s' qf by
        exact ⟨qf, hqf, p, s, rfl, this hcons⟩
      intro a p s hcons
      generalize hb : (Sum.inl qf : Q₁) = b at hcons
      induction hcons with
      | refl q =>
        subst hb
        exact .refl qf
      | @step qa qb qc x y p' s' hδ hrest ih =>
        subst hb
        have ih' := ih rfl
        cases qa with
        | inl q₀ =>
          rcases hδ with ⟨t, rfl, rfl, rfl, rfl⟩
          obtain ⟨s'', hs'', q₁, hδ₁, hsub⟩ := ih'
          rw [hs'', List.append_nil]
          exact SensingWKAutomaton.Consumes.step hδ₁ hsub
        | inr t =>
          rcases hδ with ⟨q₁, rfl, rfl, rfl, hδ₁⟩
          exact ⟨s', rfl, q₁, hδ₁, by simpa using ih'⟩
    · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
      exact ⟨Sum.inl qf, ⟨qf, hqf, rfl⟩, p, s, rfl, hfwd hcons⟩
  rw [← hlang]
  exact mem_wkLanguages_of_finite M₁ (M₁.satisfies_simple_iff.mpr hsimple)

private lemma exists_le_one_of_simple {Q : Type*} [Finite Q] (M : SensingWKAutomaton T Q)
    (hS : M.IsSimple) :
    ∃ (n : ℕ) (M' : SensingWKAutomaton T (Fin n)),
      (∀ q u v, (M'.delta q u v).Nonempty → u.length + v.length ≤ 1) ∧
      M'.language = M.language := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let M₀ := M.ofEquiv e
  have hS₀ : M₀.IsSimple := M.ofEquiv_isSimple e hS
  rw [← M.ofEquiv_language e]
  let S := M₀.finite_support.toFinset
  obtain ⟨r, hr⟩ := M₀.exists_max_step_length
  let Q₂ := Fin n ⊕ ({t // t ∈ S} × Fin (r + 1))
  let M₂ : SensingWKAutomaton T Q₂ := {
    init := Sum.inl M₀.init
    accept := Sum.inl '' M₀.accept
    delta := fun q u v ↦
      match q with
      | Sum.inl q₀ =>
        {q' | ∃ t : {t // t ∈ S},
          q' = Sum.inr (t, ⟨0, Nat.zero_lt_succ r⟩) ∧ t.1.1 = q₀ ∧ u = [] ∧ v = []}
      | Sum.inr (t, k) =>
        if hleft : t.1.2.2 = [] then
          if hlt : k.1 < t.1.2.1.length then
            {q' | ∃ hk' : k.1 + 1 < r + 1,
              q' = Sum.inr (t, ⟨k.1 + 1, hk'⟩) ∧ u = [t.1.2.1[k.1]'hlt] ∧ v = []}
          else if k.1 = t.1.2.1.length then
            {q' | ∃ q₁ : Fin n, q' = Sum.inl q₁ ∧ u = [] ∧ v = [] ∧
              q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2}
          else ∅
        else
          if hlt : k.1 < t.1.2.2.length then
            {q' | ∃ hk' : k.1 + 1 < r + 1,
              q' = Sum.inr (t, ⟨k.1 + 1, hk'⟩) ∧ u = [] ∧
              v = [t.1.2.2[t.1.2.2.length - 1 - k.1]'(by omega)]}
          else if k.1 = t.1.2.2.length then
            {q' | ∃ q₁ : Fin n, q' = Sum.inl q₁ ∧ u = [] ∧ v = [] ∧
              q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2}
          else ∅
    finite_support := by
      let letters : Finset T :=
        S.biUnion fun t ↦ t.2.1.toFinset ∪ t.2.2.toFinset
      let words : Set (List T) := {[]} ∪ (fun a : T ↦ [a]) '' (letters : Set T)
      have hwords : words.Finite :=
        (Set.finite_singleton []).union (letters.finite_toSet.image _)
      have hall : (Set.univ ×ˢ (words ×ˢ words) : Set (Q₂ × List T × List T)).Finite :=
        Set.Finite.prod Set.finite_univ (Set.Finite.prod hwords hwords)
      refine hall.subset ?_
      rintro ⟨q, u, v⟩ ⟨q', hq'⟩
      refine ⟨Set.mem_univ _, ?_, ?_⟩
      · cases q with
        | inl q₀ =>
          rcases hq' with ⟨-, -, -, rfl, -⟩
          exact Or.inl rfl
        | inr p =>
          rcases p with ⟨t, k⟩
          by_cases hleft : t.1.2.2 = []
          · simp only [hleft, ↓reduceDIte] at hq'
            split_ifs at hq' with hlt heq
            · rcases hq' with ⟨-, -, rfl, -⟩
              refine Or.inr ⟨t.1.2.1[k.1]'hlt, ?_, rfl⟩
              exact Finset.mem_biUnion.mpr ⟨t.1, t.2,
                Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hlt))⟩
            · rcases hq' with ⟨-, -, rfl, -⟩
              exact Or.inl rfl
            · exact False.elim hq'
          · simp only [hleft, ↓reduceDIte] at hq'
            split_ifs at hq' with hlt heq
            · rcases hq' with ⟨-, -, rfl, -⟩
              exact Or.inl rfl
            · rcases hq' with ⟨-, -, rfl, -⟩
              exact Or.inl rfl
            · exact False.elim hq'
      · cases q with
        | inl q₀ =>
          rcases hq' with ⟨-, -, -, -, rfl⟩
          exact Or.inl rfl
        | inr p =>
          rcases p with ⟨t, k⟩
          by_cases hleft : t.1.2.2 = []
          · simp only [hleft, ↓reduceDIte] at hq'
            split_ifs at hq' with hlt heq
            · rcases hq' with ⟨-, -, -, rfl⟩
              exact Or.inl rfl
            · rcases hq' with ⟨-, -, -, rfl, -⟩
              exact Or.inl rfl
            · exact False.elim hq'
          · simp only [hleft, ↓reduceDIte] at hq'
            split_ifs at hq' with hlt heq
            · rcases hq' with ⟨-, -, -, rfl⟩
              refine Or.inr ⟨t.1.2.2[t.1.2.2.length - 1 - k.1]'(by omega), ?_, rfl⟩
              exact Finset.mem_biUnion.mpr ⟨t.1, t.2,
                Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))⟩
            · rcases hq' with ⟨-, -, -, rfl, -⟩
              exact Or.inl rfl
            · exact False.elim hq'
  }
  have hle1 : ∀ q u v, (M₂.delta q u v).Nonempty → u.length + v.length ≤ 1 := by
    rintro (q₀ | ⟨t, k⟩) u v ⟨q', hq'⟩
    · rcases hq' with ⟨-, -, -, rfl, rfl⟩
      simp
    · by_cases hleft : t.1.2.2 = []
      · simp only [M₂, hleft, ↓reduceDIte] at hq'
        split_ifs at hq' with hlt heq
        · rcases hq' with ⟨-, -, rfl, rfl⟩; simp
        · rcases hq' with ⟨-, -, rfl, rfl, -⟩; simp
        · exact False.elim hq'
      · simp only [M₂, hleft, ↓reduceDIte] at hq'
        split_ifs at hq' with hlt heq
        · rcases hq' with ⟨-, -, rfl, rfl⟩; simp
        · rcases hq' with ⟨-, -, rfl, rfl, -⟩; simp
        · exact False.elim hq'
  have hwalk_left : ∀ (t : {t // t ∈ S}), t.1.2.2 = [] →
      ∀ (m : ℕ) (hm : m ≤ t.1.2.1.length) (k : ℕ) (hk : k + m = t.1.2.1.length),
      ∀ (q₁ : Fin n), q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2 →
      M₂.Consumes (Sum.inr (t, ⟨k, by
        have hlen := hr t.1.1 t.1.2.1 t.1.2.2 (M₀.finite_support.mem_toFinset.mp t.2)
        omega⟩)) (t.1.2.1.drop k) [] (Sum.inl q₁) := by
    intro t hleft m
    induction m with
    | zero =>
      intro hm k hk q₁ hδ
      have hk_eq : k = t.1.2.1.length := by omega
      have hdrop : t.1.2.1.drop k = [] := by simp [hk_eq]
      rw [hdrop]
      apply SensingWKAutomaton.Consumes.single
      have hnotlt : ¬ t.1.2.1.length < t.1.2.1.length := Nat.lt_irrefl _
      simp only [M₂, hleft, ↓reduceDIte, hk_eq, hnotlt, ↓reduceIte]
      exact ⟨q₁, rfl, trivial, trivial, hleft ▸ hδ⟩
    | succ m ih =>
      intro hm k hk q₁ hδ
      have hlt : k < t.1.2.1.length := by omega
      have hlen := hr t.1.1 t.1.2.1 t.1.2.2 (M₀.finite_support.mem_toFinset.mp t.2)
      have hk' : k + 1 < r + 1 := by omega
      have hstep : Sum.inr (t, ⟨k + 1, hk'⟩) ∈ M₂.delta (Sum.inr (t, ⟨k, by omega⟩))
          [t.1.2.1[k]'hlt] [] := by
        simp only [M₂, hleft, ↓reduceDIte, hlt]
        exact ⟨hk', rfl, trivial, trivial⟩
      have hrest := ih (by omega) (k + 1) (by omega) q₁ hδ
      have hcons := SensingWKAutomaton.Consumes.step hstep hrest
      have hdrop : [t.1.2.1[k]'hlt] ++ t.1.2.1.drop (k + 1) = t.1.2.1.drop k := by
        rw [List.singleton_append, List.cons_getElem_drop_succ]
      simpa [hdrop] using hcons
  have hwalk_right : ∀ (t : {t // t ∈ S}), t.1.2.2 ≠ [] →
      ∀ (m : ℕ) (hm : m ≤ t.1.2.2.length) (k : ℕ) (hk : k + m = t.1.2.2.length),
      ∀ (q₁ : Fin n), q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2 →
      M₂.Consumes (Sum.inr (t, ⟨k, by
        have hlen := hr t.1.1 t.1.2.1 t.1.2.2 (M₀.finite_support.mem_toFinset.mp t.2)
        omega⟩)) [] (t.1.2.2.take (t.1.2.2.length - k)) (Sum.inl q₁) := by
    intro t hleft m
    induction m with
    | zero =>
      intro hm k hk q₁ hδ
      have hk_eq : k = t.1.2.2.length := by omega
      have htake : t.1.2.2.take (t.1.2.2.length - k) = [] := by simp [hk_eq]
      rw [htake]
      apply SensingWKAutomaton.Consumes.single
      have hnotlt : ¬ t.1.2.2.length < t.1.2.2.length := Nat.lt_irrefl _
      simp only [M₂, hleft, ↓reduceDIte, hk_eq, hnotlt, ↓reduceIte]
      exact ⟨q₁, rfl, trivial, trivial, hδ⟩
    | succ m ih =>
      intro hm k hk q₁ hδ
      have hlt : k < t.1.2.2.length := by omega
      have hlen := hr t.1.1 t.1.2.1 t.1.2.2 (M₀.finite_support.mem_toFinset.mp t.2)
      have hk' : k + 1 < r + 1 := by omega
      have hstep : Sum.inr (t, ⟨k + 1, hk'⟩) ∈ M₂.delta (Sum.inr (t, ⟨k, by omega⟩))
          [] [t.1.2.2[t.1.2.2.length - 1 - k]'(by omega)] := by
        simp only [M₂, hleft, ↓reduceDIte, hlt]
        exact ⟨hk', rfl, trivial, trivial⟩
      have hrest := ih (by omega) (k + 1) (by omega) q₁ hδ
      have hcons := SensingWKAutomaton.Consumes.step hstep hrest
      have hidx : t.1.2.2.length - (k + 1) + 1 = t.1.2.2.length - k := by omega
      have h1 : t.1.2.2.length - 1 - k = t.1.2.2.length - (k + 1) := by omega
      have htake : t.1.2.2.take (t.1.2.2.length - (k + 1)) ++
          [t.1.2.2[t.1.2.2.length - 1 - k]'(by omega)] =
          t.1.2.2.take (t.1.2.2.length - k) := by
        rw [← hidx, List.take_add_one]
        simp [h1, List.getElem?_eq_getElem
          (show t.1.2.2.length - (k + 1) < t.1.2.2.length by omega)]
      simpa [htake] using hcons
  have hfwd : ∀ {q₁ q₂ : Fin n} {p s : List T}, M₀.Consumes q₁ p s q₂ →
      M₂.Consumes (Sum.inl q₁) p s (Sum.inl q₂) := by
    intro q₁ q₂ p s hcons
    induction hcons with
    | refl q => exact .refl (Sum.inl q)
    | @step qa qb qc x y p' s' hδ _ ih =>
      have ht : (qa, x, y) ∈ S := M₀.finite_support.mem_toFinset.mpr ⟨qb, hδ⟩
      let t : {t // t ∈ S} := ⟨(qa, x, y), ht⟩
      have hstart : Sum.inr (t, ⟨0, Nat.zero_lt_succ r⟩) ∈ M₂.delta (Sum.inl qa) [] [] :=
        ⟨t, rfl, rfl, rfl, rfl⟩
      by_cases hleft : y = []
      · have hwalk := hwalk_left t hleft x.length (le_refl _) 0 (by simp [t]) qb hδ
        have hstep : M₂.Consumes (Sum.inl qa) x [] (Sum.inl qb) := by
          simpa [t] using SensingWKAutomaton.Consumes.step hstart hwalk
        simpa [hleft] using hstep.trans ih
      · have hu : x = [] :=
          (SensingWKAutomaton.isSimple_iff.mp hS₀ qa x y ⟨qb, hδ⟩).resolve_right hleft
        have hwalk := hwalk_right t hleft y.length (le_refl _) 0 (by simp [t]) qb hδ
        have hstep : M₂.Consumes (Sum.inl qa) [] y (Sum.inl qb) := by
          simpa [t] using SensingWKAutomaton.Consumes.step hstart hwalk
        simpa [hu] using hstep.trans ih
  have hlang : M₂.language = M₀.language := by
    ext w
    simp only [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf', ⟨qf, hqf, rfl⟩, p, s, rfl, hcons⟩
      suffices ∀ {a : Q₂} {p s : List T}, M₂.Consumes a p s (Sum.inl qf) →
          match a with
          | Sum.inl q₁ => M₀.Consumes q₁ p s qf
          | Sum.inr (t, k) =>
            (t.1.2.2 = [] → k.1 ≤ t.1.2.1.length →
              ∃ p' : List T, p = t.1.2.1.drop k.1 ++ p' ∧
                ∃ q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2, M₀.Consumes q₁ p' s qf) ∧
            (t.1.2.2 ≠ [] → k.1 ≤ t.1.2.2.length →
              ∃ s' : List T, s = s' ++ t.1.2.2.take (t.1.2.2.length - k.1) ∧
                ∃ q₁ ∈ M₀.delta t.1.1 t.1.2.1 t.1.2.2, M₀.Consumes q₁ p s' qf) by
        exact ⟨qf, hqf, p, s, rfl, this hcons⟩
      intro a p s hcons
      generalize hb : (Sum.inl qf : Q₂) = b at hcons
      induction hcons with
      | refl q =>
        subst hb
        exact .refl qf
      | @step qa qb qc x y p' s' hδ hrest ih =>
        subst hb
        have ih' := ih rfl
        cases qa with
        | inl q₀ =>
          rcases hδ with ⟨t, rfl, rfl, rfl, rfl⟩
          by_cases hleft : t.1.2.2 = []
          · obtain ⟨p'', hp'', q₁, hδ₁, hsub⟩ := ih'.1 hleft (Nat.zero_le _)
            simp only [List.nil_append, List.append_nil, List.drop_zero] at hp'' ⊢
            rw [hp'']
            have hstep := SensingWKAutomaton.Consumes.step hδ₁ hsub
            simpa [hleft] using hstep
          · have hu : t.1.2.1 = [] := (SensingWKAutomaton.isSimple_iff.mp hS₀ t.1.1 t.1.2.1
              t.1.2.2 (M₀.finite_support.mem_toFinset.mp t.2)).resolve_right hleft
            obtain ⟨s'', hs'', q₁, hδ₁, hsub⟩ := ih'.2 hleft (Nat.zero_le _)
            simp only [List.nil_append, List.append_nil, Nat.sub_zero, List.take_length] at hs'' ⊢
            rw [hs'']
            have hstep := SensingWKAutomaton.Consumes.step hδ₁ hsub
            simpa [hu] using hstep
        | inr pk =>
          rcases pk with ⟨t, k⟩
          refine ⟨fun hleft hk ↦ ?_, fun hleft hk ↦ ?_⟩
          · simp only [M₂, hleft, ↓reduceDIte] at hδ
            by_cases hlt : k.1 < t.1.2.1.length
            · simp only [hlt, ↓reduceDIte] at hδ
              rcases hδ with ⟨hk', rfl, rfl, rfl⟩
              obtain ⟨p'', hp'', q₁, hδ₁, hsub⟩ :=
                ih'.1 hleft (show k.1 + 1 ≤ t.1.2.1.length by omega)
              refine ⟨p'', ?_, q₁, hδ₁, by simpa using hsub⟩
              rw [hp'', ← List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ]
            · have hk_eq : k.1 = t.1.2.1.length := by omega
              have hnotlt : ¬ t.1.2.1.length < t.1.2.1.length := Nat.lt_irrefl _
              simp only [hk_eq, hnotlt, ↓reduceDIte, ↓reduceIte] at hδ
              rcases hδ with ⟨q₁, rfl, rfl, rfl, hδ₁⟩
              refine ⟨p', by simp [hk_eq], q₁, hleft.symm ▸ hδ₁, by simpa using ih'⟩
          · simp only [M₂, hleft, ↓reduceDIte] at hδ
            by_cases hlt : k.1 < t.1.2.2.length
            · simp only [hlt, ↓reduceDIte] at hδ
              rcases hδ with ⟨hk', rfl, rfl, rfl⟩
              obtain ⟨s'', hs'', q₁, hδ₁, hsub⟩ :=
                ih'.2 hleft (show k.1 + 1 ≤ t.1.2.2.length by omega)
              refine ⟨s'', ?_, q₁, hδ₁, by simpa using hsub⟩
              have hidx : t.1.2.2.length - (k.1 + 1) + 1 = t.1.2.2.length - k.1 := by omega
              have h1 : t.1.2.2.length - 1 - k.1 = t.1.2.2.length - (k.1 + 1) := by omega
              have htake : t.1.2.2.take (t.1.2.2.length - (k.1 + 1)) ++
                  [t.1.2.2[t.1.2.2.length - 1 - k.1]'(by omega)] =
                  t.1.2.2.take (t.1.2.2.length - k.1) := by
                rw [← hidx, List.take_add_one]
                simp [h1, List.getElem?_eq_getElem
                  (show t.1.2.2.length - (k.1 + 1) < t.1.2.2.length by omega)]
              rw [hs'', List.append_assoc, htake]
            · have hk_eq : k.1 = t.1.2.2.length := by omega
              have hnotlt : ¬ t.1.2.2.length < t.1.2.2.length := Nat.lt_irrefl _
              simp only [hk_eq, hnotlt, ↓reduceDIte, ↓reduceIte] at hδ
              rcases hδ with ⟨q₁, rfl, rfl, rfl, hδ₁⟩
              refine ⟨s', by simp [hk_eq], q₁, hδ₁, by simpa using ih'⟩
    · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
      exact ⟨Sum.inl qf, ⟨qf, hqf, rfl⟩, p, s, rfl, hfwd hcons⟩
  obtain ⟨m, ⟨e₂⟩⟩ := Finite.exists_equiv_fin Q₂
  refine ⟨m, M₂.ofEquiv e₂, ?_, (M₂.ofEquiv_language e₂).trans hlang⟩
  intro q' u v hne
  exact hle1 (e₂.symm q') u v ((M₂.ofEquiv_delta_nonempty_iff e₂).mp hne)

private lemma exists_oneLimited_of_le_one {Q : Type*} [Finite Q] (M : SensingWKAutomaton T Q)
    (hle1 : ∀ q u v, (M.delta q u v).Nonempty → u.length + v.length ≤ 1) :
    ∃ M' : SensingWKAutomaton T Q, M'.IsOneLimited ∧ M'.language = M.language := by
  classical
  let M' : SensingWKAutomaton T Q := {
    init := M.init
    accept := {q | ∃ qf ∈ M.accept, M.Consumes q [] [] qf}
    delta := fun q u v ↦
      if u.length + v.length = 1 then
        {q' | ∃ q₁ : Q, M.Consumes q [] [] q₁ ∧ q' ∈ M.delta q₁ u v}
      else ∅
    finite_support := by
      let pairs : Set (List T × List T) :=
        Prod.snd '' {t : Q × List T × List T | (M.delta t.1 t.2.1 t.2.2).Nonempty}
      have hpairs : pairs.Finite := M.finite_support.image Prod.snd
      refine (Set.Finite.prod Set.finite_univ hpairs).subset ?_
      rintro ⟨q, u, v⟩ ⟨q', hq'⟩
      split_ifs at hq' with hlen
      · rcases hq' with ⟨q₁, -, hδ⟩
        exact ⟨Set.mem_univ _, ⟨(q₁, u, v), ⟨q', hδ⟩, rfl⟩⟩
      · exact False.elim hq'
  }
  have h1 : M'.IsOneLimited := by
    rw [SensingWKAutomaton.isOneLimited_iff_length_add_eq_one]
    intro q u v ⟨q', hq'⟩
    simp only [M'] at hq'
    split_ifs at hq' with hlen
    · exact hlen
    · exact False.elim hq'
  have hsound : ∀ {q q' : Q} {p s : List T}, M'.Consumes q p s q' → M.Consumes q p s q' := by
    intro q q' p s hcons
    induction hcons with
    | refl q => exact .refl q
    | @step qa qb qc x y p' s' hδ _ ih =>
      simp only [M'] at hδ
      split_ifs at hδ with hlen
      · rcases hδ with ⟨q₁, heps, hδ₁⟩
        simpa using heps.trans (SensingWKAutomaton.Consumes.step hδ₁ ih)
      · exact False.elim hδ
  have hprepend : ∀ {q₀ q₁ q₂ : Q} {p s : List T},
      M.Consumes q₀ [] [] q₁ → M'.Consumes q₁ p s q₂ →
      (p = [] ∧ s = [] ∧ q₁ = q₂) ∨ M'.Consumes q₀ p s q₂ := by
    intro q₀ q₁ q₂ p s heps hcons
    cases hcons with
    | refl => exact Or.inl ⟨rfl, rfl, rfl⟩
    | @step _ qb _ x y p' s' hδ hrest =>
      refine Or.inr ?_
      simp only [M'] at hδ
      split_ifs at hδ with hlen
      · rcases hδ with ⟨qmid, heps', hδ'⟩
        have hδ₀ : qb ∈ M'.delta q₀ x y := by
          simp only [M', hlen, ↓reduceIte]
          exact ⟨qmid, by simpa using heps.trans heps', hδ'⟩
        exact .step hδ₀ hrest
      · exact False.elim hδ
  have hcomp : ∀ {q q' : Q} {p s : List T}, M.Consumes q p s q' →
      ∃ q₀ : Q, M'.Consumes q p s q₀ ∧ M.Consumes q₀ [] [] q' := by
    intro q q' p s hcons
    induction hcons with
    | refl q => exact ⟨q, .refl q, .refl q⟩
    | @step qa qb qc x y p' s' hδ _ ih =>
      obtain ⟨q₀, hcons', heps⟩ := ih
      have hlen := hle1 qa x y ⟨qb, hδ⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen with h0 | h1eq
      · have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hx
        subst hy
        rcases hprepend (.single hδ) hcons' with ⟨rfl, rfl, rfl⟩ | hcons''
        · exact ⟨qa, .refl qa, by simpa using SensingWKAutomaton.Consumes.step hδ heps⟩
        · exact ⟨q₀, by simpa using hcons'', heps⟩
      · have hδ' : qb ∈ M'.delta qa x y := by
          simp only [M', h1eq, ↓reduceIte]
          exact ⟨qa, .refl qa, hδ⟩
        exact ⟨q₀, .step hδ' hcons', heps⟩
  have hlang : M'.language = M.language := by
    ext w
    simp only [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨q₀, ⟨qf, hqf, heps⟩, p, s, rfl, hcons⟩
      exact ⟨qf, hqf, p, s, rfl, by simpa using (hsound hcons).trans heps⟩
    · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
      obtain ⟨q₀, hcons', heps⟩ := hcomp hcons
      exact ⟨q₀, ⟨qf, hqf, heps⟩, p, s, rfl, hcons'⟩
  exact ⟨M', h1, hlang⟩

/-- $\mathcal{L}_* = \mathcal{L}_S$ (`main.tex:268`). -/
theorem wkLanguages_star_eq_simple (T : Type u) :
    wkLanguages T .star = wkLanguages T .simple := by
  ext L
  rw [mem_wkLanguages_iff, mem_wkLanguages_iff]
  constructor
  · rintro ⟨Q, _, M, -, rfl⟩
    exact mem_wkLanguages_iff.mp (exists_simple_of_wk M)
  · rintro ⟨Q, _, M, -, rfl⟩
    exact ⟨Q, inferInstance, M, M.satisfies_star_iff.mpr trivial, rfl⟩

/-- $\mathcal{L}_S = \mathcal{L}_1$ (`main.tex:268`). -/
theorem wkLanguages_simple_eq_oneLimited (T : Type u) :
    wkLanguages T .simple = wkLanguages T .oneLimited := by
  ext L
  rw [mem_wkLanguages_iff, mem_wkLanguages_iff]
  constructor
  · rintro ⟨Q, _, M, hS, rfl⟩
    obtain ⟨m, M', hle1, hlang⟩ :=
      exists_le_one_of_simple M (M.satisfies_simple_iff.mp hS)
    obtain ⟨M'', h1, hlang'⟩ := exists_oneLimited_of_le_one M' hle1
    exact ⟨Fin m, inferInstance, M'', M''.satisfies_oneLimited_iff.mpr h1, hlang'.trans hlang⟩
  · rintro ⟨Q, _, M, h1, rfl⟩
    exact ⟨Q, inferInstance, M,
      M.satisfies_simple_iff.mpr (M.satisfies_oneLimited_iff.mp h1).isSimple, rfl⟩

/-- Every linear language is accepted by a 1-limited sensing WK automaton. -/
theorem IsLinearLanguage.mem_wkLanguages_oneLimited {L : Language T} (hL : IsLinearLanguage L) :
    L ∈ wkLanguages T .oneLimited := by
  rw [← wkLanguages_simple_eq_oneLimited, ← wkLanguages_star_eq_simple,
    ← linearLanguages_eq_wkLanguages_star, mem_linearLanguages_iff]
  exact hL

end Papers.arxiv_2409_06976
