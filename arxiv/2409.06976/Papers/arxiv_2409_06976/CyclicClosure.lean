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

public import Papers.arxiv_2409_06976.LinearEquivalence

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Cyclic Closure of Linear Languages, Pumping Lemma, and Propositions 1–3

This module proves that the cyclic closure of every linear context-free language is context-free,
proves the pumping lemma for linear context-free languages, and establishes Propositions 1, 2,
and 3 from Section 3 (`main.tex:243-273`) of Benedek Nagy, *"5' -> 3' Watson-Crick Automata
accepting Necklaces"* (`arXiv:2409.06976`).

## Main results

* `Papers.arxiv_2409_06976.IsLinearLanguage.cyclicClosure_isContextFree`: the cyclic closure of
  every linear context-free language is context-free.
* `Papers.arxiv_2409_06976.linear_pumping_lemma`: pumping lemma for linear context-free
  languages.
* `Papers.arxiv_2409_06976.equalPowerLang`, `not_isLinearLanguage_cyclicClosure_equalPowerLang`:
  the cyclic closure of $\{a^n b^n \mid n \in \mathbb{N}_0\}$ is not linear context-free.
* `Papers.arxiv_2409_06976.proposition1_weak_eq_cyclicClosure`,
  `proposition1_weakStar_eq_cyclicClosure_linear`: Proposition 1 (`main.tex:243-250`).
* `Papers.arxiv_2409_06976.proposition2_weakStar_subset_contextFree`,
  `proposition2_weakStar_ssubset_contextFree`,
  `proposition2_weakStar_incomparable_linear`: Proposition 2 (`main.tex:255-259`).
* `Papers.arxiv_2409_06976.proposition3_weak_top_eq`: Proposition 3 (`main.tex:271-273`).
-/

public section

namespace Papers.arxiv_2409_06976

universe u

variable {T : Type u}

/-! ### Context-Free Grammar for the Cyclic Closure of Linear Languages -/

private lemma list_map_terminal_injective {N : Type*} {u v : List T}
    (h : u.map (Symbol.terminal (N := N)) = v.map Symbol.terminal) : u = v :=
  List.map_injective_iff.mpr (fun _ _ hab ↦ Symbol.terminal.inj hab) h

private lemma consumes_split_left {Q : Type*} {M : SensingWKAutomaton T Q} (h1 : M.IsOneLimited)
    {q qf : Q} {p₁ p₂ s : List T} (h : M.Consumes q (p₁ ++ p₂) s qf) :
    ∃ (qm : Q) (s₁ s₂ : List T),
      s = s₂ ++ s₁ ∧ M.Consumes q p₁ s₁ qm ∧ M.Consumes qm p₂ s₂ qf := by
  generalize hp : p₁ ++ p₂ = p at h
  induction h generalizing p₁ p₂ with
  | refl q =>
    have hp₁ : p₁ = [] := (List.append_eq_nil_iff.mp hp).1
    have hp₂ : p₂ = [] := (List.append_eq_nil_iff.mp hp).2
    subst hp₁; subst hp₂
    exact ⟨q, [], [], rfl, .refl q, .refl q⟩
  | @step qa qb qc x y p' s' hδ hrest ih =>
    rcases SensingWKAutomaton.isOneLimited_iff.mp h1 qa x y ⟨qb, hδ⟩ with ⟨hx, rfl⟩ | ⟨rfl, hy⟩
    · cases x with
      | nil => simp at hx
      | cons a x' =>
        have hx' : x' = [] :=
          List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hx; omega)
        subst hx'
        cases p₁ with
        | nil =>
          refine ⟨qa, [], s' ++ [], by simp, .refl qa, ?_⟩
          simpa [← hp] using SensingWKAutomaton.Consumes.step hδ hrest
        | cons b p₁' =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
          obtain ⟨rfl, hp'⟩ := hp
          obtain ⟨qm, s₁, s₂, rfl, hL, hR⟩ := ih hp'
          exact ⟨qm, s₁ ++ [], s₂, by simp,
            by simpa using SensingWKAutomaton.Consumes.step hδ hL, hR⟩
    · simp only [List.nil_append] at hp
      obtain ⟨qm, s₁, s₂, rfl, hL, hR⟩ := ih hp
      refine ⟨qm, s₁ ++ y, s₂, by simp [List.append_assoc], ?_, hR⟩
      simpa using SensingWKAutomaton.Consumes.step hδ hL

private lemma consumes_split_right {Q : Type*} {M : SensingWKAutomaton T Q} (h1 : M.IsOneLimited)
    {q qf : Q} {p s₁ s₂ : List T} (h : M.Consumes q p (s₂ ++ s₁) qf) :
    ∃ (qm : Q) (p₁ p₂ : List T),
      p = p₁ ++ p₂ ∧ M.Consumes q p₁ s₁ qm ∧ M.Consumes qm p₂ s₂ qf := by
  generalize hs : s₂ ++ s₁ = s at h
  induction h generalizing s₁ s₂ with
  | refl q =>
    have hs₂ : s₂ = [] := (List.append_eq_nil_iff.mp hs).1
    have hs₁ : s₁ = [] := (List.append_eq_nil_iff.mp hs).2
    subst hs₂; subst hs₁
    exact ⟨q, [], [], rfl, .refl q, .refl q⟩
  | @step qa qb qc x y p' s' hδ hrest ih =>
    rcases SensingWKAutomaton.isOneLimited_iff.mp h1 qa x y ⟨qb, hδ⟩ with ⟨hx, rfl⟩ | ⟨rfl, hy⟩
    · simp only [List.append_nil] at hs
      obtain ⟨qm, p₁, p₂, rfl, hL, hR⟩ := ih hs
      refine ⟨qm, x ++ p₁, p₂, by simp [List.append_assoc], ?_, hR⟩
      simpa using SensingWKAutomaton.Consumes.step hδ hL
    · cases y with
      | nil => simp at hy
      | cons b y' =>
        have hy' : y' = [] :=
          List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hy; omega)
        subst hy'
        rcases List.eq_nil_or_concat s₁ with rfl | ⟨s₁', c, rfl⟩
        · refine ⟨qa, [], [] ++ p', by simp, .refl qa, ?_⟩
          simpa [← hs] using SensingWKAutomaton.Consumes.step hδ hrest
        · rw [List.concat_eq_append, ← List.append_assoc] at hs
          have hlast := List.append_inj_right' hs rfl
          have hfront := List.append_inj_left' hs rfl
          simp only [List.cons.injEq, and_true] at hlast
          subst hlast
          obtain ⟨qm, p₁, p₂, rfl, hL, hR⟩ := ih hfront
          exact ⟨qm, [] ++ p₁, p₂, by simp,
            by simpa using SensingWKAutomaton.Consumes.step hδ hL, hR⟩

/-- The cyclic closure of every linear context-free language is context-free (`main.tex:157, 254`).
Proved constructively via a direct `ContextFreeGrammar` built from a 1-limited sensing WK
automaton. -/
theorem IsLinearLanguage.cyclicClosure_isContextFree {L : Language T} (hL : IsLinearLanguage L) :
    (cyclicClosure L).IsContextFree := by
  classical
  obtain ⟨Q, _, M, h1_sat, rfl⟩ := mem_wkLanguages_iff.mp hL.mem_wkLanguages_oneLimited
  have h1 : M.IsOneLimited := M.satisfies_oneLimited_iff.mp h1_sat
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let M₀ := M.ofEquiv e
  have h1₀ : M₀.IsOneLimited := M.ofEquiv_isOneLimited e h1
  rw [← M.ofEquiv_language e]
  let supp := M₀.finite_support.toFinset
  let NT := Option (Fin n ⊕ Fin n)
  let fwd (q : Fin n) : NT := some (Sum.inl q)
  let up (q : Fin n) : NT := some (Sum.inr q)
  let startRules : Finset (ContextFreeRule T NT) :=
    Finset.univ.biUnion fun q : Fin n ↦
      {⟨none, [Symbol.nonterminal (fwd q), Symbol.nonterminal (up q)]⟩,
       ⟨none, [Symbol.nonterminal (up q), Symbol.nonterminal (fwd q)]⟩}
  let fwdAccRules : Finset (ContextFreeRule T NT) :=
    (Finset.univ.filter fun qf : Fin n ↦ qf ∈ M₀.accept).image fun qf ↦ ⟨fwd qf, []⟩
  let fwdStepRules : Finset (ContextFreeRule T NT) :=
    supp.biUnion fun t ↦
      (Finset.univ.filter fun q' : Fin n ↦ q' ∈ M₀.delta t.1 t.2.1 t.2.2).image fun q' ↦
        ⟨fwd t.1, t.2.1.map Symbol.terminal ++ [Symbol.nonterminal (fwd q')] ++
          t.2.2.map Symbol.terminal⟩
  let upBaseRule : Finset (ContextFreeRule T NT) := {⟨up M₀.init, []⟩}
  let upStepRules : Finset (ContextFreeRule T NT) :=
    supp.biUnion fun t ↦
      (Finset.univ.filter fun q' : Fin n ↦ q' ∈ M₀.delta t.1 t.2.1 t.2.2).image fun q' ↦
        ⟨up q', t.2.2.map Symbol.terminal ++ [Symbol.nonterminal (up t.1)] ++
          t.2.1.map Symbol.terminal⟩
  let g : ContextFreeGrammar T :=
    ⟨NT, none, startRules ∪ fwdAccRules ∪ fwdStepRules ∪ upBaseRule ∪ upStepRules⟩
  have hfwd_of_consumes : ∀ {q q' : Fin n} {p s : List T}, M₀.Consumes q p s q' →
      g.Derives [Symbol.nonterminal (fwd q)]
        (p.map Symbol.terminal ++ [Symbol.nonterminal (fwd q')] ++ s.map Symbol.terminal) := by
    intro q q' p s hcons
    induction hcons with
    | refl q => simpa using ContextFreeGrammar.Derives.refl (g := g) [Symbol.nonterminal (fwd q)]
    | @step qa qb qc x y p' s' hδ _ ih =>
      have hsupp : (qa, x, y) ∈ supp := M₀.finite_support.mem_toFinset.mpr ⟨qb, hδ⟩
      have hr : (⟨fwd qa, x.map Symbol.terminal ++ [Symbol.nonterminal (fwd qb)] ++
          y.map Symbol.terminal⟩ : ContextFreeRule T NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        left; left; right
        refine Finset.mem_biUnion.mpr ⟨(qa, x, y), hsupp, ?_⟩
        exact Finset.mem_image.mpr ⟨qb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ⟩, rfl⟩
      have hprod : g.Produces [Symbol.nonterminal (fwd qa)]
          (x.map Symbol.terminal ++ [Symbol.nonterminal (fwd qb)] ++ y.map Symbol.terminal) :=
        ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      have hmid := (ih.append_left (x.map Symbol.terminal)).append_right (y.map Symbol.terminal)
      simpa [List.map_append, List.append_assoc] using hprod.trans_derives hmid
  have hfwd_accept : ∀ {q qf : Fin n} {p s : List T}, qf ∈ M₀.accept → M₀.Consumes q p s qf →
      g.Derives [Symbol.nonterminal (fwd q)] ((p ++ s).map Symbol.terminal) := by
    intro q qf p s hqf hcons
    have h1' := hfwd_of_consumes hcons
    have hr : (⟨fwd qf, []⟩ : ContextFreeRule T NT) ∈ g.rules := by
      simp only [g, Finset.mem_union]
      left; left; left; right
      exact Finset.mem_image.mpr ⟨qf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqf⟩, rfl⟩
    have hprod : g.Produces [Symbol.nonterminal (fwd qf)] [] :=
      ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
    have h2 := (hprod.append_left (p.map Symbol.terminal)).append_right (s.map Symbol.terminal)
    simpa [List.map_append, List.append_assoc] using h1'.trans_produces h2
  have hup_of_consumes : ∀ {q : Fin n} {p s : List T}, M₀.Consumes M₀.init p s q →
      g.Derives [Symbol.nonterminal (up q)] ((s ++ p).map Symbol.terminal) := by
    suffices ∀ {q₁ q₂ : Fin n} {p s : List T}, M₀.Consumes q₁ p s q₂ →
        g.Derives [Symbol.nonterminal (up q₂)]
          (s.map Symbol.terminal ++ [Symbol.nonterminal (up q₁)] ++ p.map Symbol.terminal) by
      intro q p s hcons
      have h1' := this hcons
      have hr : (⟨up M₀.init, []⟩ : ContextFreeRule T NT) ∈ g.rules := by
        simp only [g, Finset.mem_union, upBaseRule, Finset.mem_singleton]
        left; right; trivial
      have hprod : g.Produces [Symbol.nonterminal (up M₀.init)] [] :=
        ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      have h2 := (hprod.append_left (s.map Symbol.terminal)).append_right (p.map Symbol.terminal)
      simpa [List.map_append, List.append_assoc] using h1'.trans_produces h2
    intro q₁ q₂ p s hcons
    induction hcons with
    | refl q => simpa using ContextFreeGrammar.Derives.refl (g := g) [Symbol.nonterminal (up q)]
    | @step qa qb qc x y p' s' hδ _ ih =>
      have hsupp : (qa, x, y) ∈ supp := M₀.finite_support.mem_toFinset.mpr ⟨qb, hδ⟩
      have hr : (⟨up qb, y.map Symbol.terminal ++ [Symbol.nonterminal (up qa)] ++
          x.map Symbol.terminal⟩ : ContextFreeRule T NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        right
        refine Finset.mem_biUnion.mpr ⟨(qa, x, y), hsupp, ?_⟩
        exact Finset.mem_image.mpr ⟨qb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ⟩, rfl⟩
      have hprod : g.Produces [Symbol.nonterminal (up qb)]
          (y.map Symbol.terminal ++ [Symbol.nonterminal (up qa)] ++ x.map Symbol.terminal) :=
        ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      have hmid := (hprod.append_left (s'.map Symbol.terminal)).append_right
        (p'.map Symbol.terminal)
      simpa [List.map_append, List.append_assoc] using ih.trans_produces hmid
  have hfwd_sound : ∀ {k : ℕ} {q : Fin n} {w : List T},
      DerivesIn g k [Symbol.nonterminal (fwd q)] (w.map Symbol.terminal) →
      ∃ qf ∈ M₀.accept, ∃ p s : List T, w = p ++ s ∧ M₀.Consumes q p s qf := by
    intro k
    induction k with
    | zero =>
      intro q w h
      have heq := derivesIn_zero_eq h
      have hmem : Symbol.nonterminal (fwd q) ∈ w.map (Symbol.terminal (N := NT)) := by
        rw [← heq]; simp
      simp at hmem
    | succ k ih =>
      intro q w h
      obtain ⟨v, hp, hrest⟩ := derivesIn_succ_iff.mp h
      obtain ⟨r, hr, hq, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      simp only [g, Finset.mem_union] at hr
      rcases hr with (((hstart | hacc) | hfstep) | hubase) | hustep
      · rcases Finset.mem_biUnion.mp hstart with ⟨q', -, hmem⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> simp [fwd] at hq
      · rcases Finset.mem_image.mp hacc with ⟨qf, hqf, rfl⟩
        have hqf_eq : qf = q := Sum.inl.inj (Option.some.inj hq)
        subst hqf_eq
        have hacc' : qf ∈ M₀.accept := (Finset.mem_filter.mp hqf).2
        have hder := derives_of_derivesIn hrest
        have hnil : w.map (Symbol.terminal (N := NT)) = [] := by
          have := (ContextFreeGrammar.derives_map_terminal_iff (w := []) (g := g)).mp
            (by simpa using hder)
          simpa using this
        exact ⟨qf, hacc', [], [], List.map_eq_nil_iff.mp hnil, .refl qf⟩
      · rcases Finset.mem_biUnion.mp hfstep with ⟨t, -, ht⟩
        rcases Finset.mem_image.mp ht with ⟨q', hq', rfl⟩
        have hteq : t.1 = q := Sum.inl.inj (Option.some.inj hq)
        have hδ : q' ∈ M₀.delta q t.2.1 t.2.2 := hteq ▸ (Finset.mem_filter.mp hq').2
        obtain ⟨w', hw', hder'⟩ := derivesIn_strip_terminals hrest
        obtain ⟨qf, hqf, p, s, rfl, hcons⟩ := ih hder'
        exact ⟨qf, hqf, t.2.1 ++ p, s ++ t.2.2, by rw [hw']; simp [List.append_assoc],
          .step hδ hcons⟩
      · simp only [upBaseRule, Finset.mem_singleton] at hubase
        subst hubase
        simp only [fwd, up] at hq
        cases hq
      · rcases Finset.mem_biUnion.mp hustep with ⟨t, -, ht⟩
        rcases Finset.mem_image.mp ht with ⟨q', -, rfl⟩
        simp only [fwd, up] at hq
        cases hq
  have hup_sound : ∀ {k : ℕ} {q : Fin n} {w : List T},
      DerivesIn g k [Symbol.nonterminal (up q)] (w.map Symbol.terminal) →
      ∃ p s : List T, w = s ++ p ∧ M₀.Consumes M₀.init p s q := by
    intro k
    induction k with
    | zero =>
      intro q w h
      have heq := derivesIn_zero_eq h
      have hmem : Symbol.nonterminal (up q) ∈ w.map (Symbol.terminal (N := NT)) := by
        rw [← heq]; simp
      simp at hmem
    | succ k ih =>
      intro q w h
      obtain ⟨v, hp, hrest⟩ := derivesIn_succ_iff.mp h
      obtain ⟨r, hr, hq, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      simp only [g, Finset.mem_union] at hr
      rcases hr with (((hstart | hacc) | hfstep) | hubase) | hustep
      · rcases Finset.mem_biUnion.mp hstart with ⟨q', -, hmem⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> simp [up] at hq
      · rcases Finset.mem_image.mp hacc with ⟨qf, -, rfl⟩
        simp only [fwd, up] at hq
        cases hq
      · rcases Finset.mem_biUnion.mp hfstep with ⟨t, -, ht⟩
        rcases Finset.mem_image.mp ht with ⟨q', -, rfl⟩
        simp only [fwd, up] at hq
        cases hq
      · simp only [upBaseRule, Finset.mem_singleton] at hubase
        subst hubase
        have hq_eq : M₀.init = q := Sum.inr.inj (Option.some.inj hq)
        subst hq_eq
        have hder := derives_of_derivesIn hrest
        have hnil := (ContextFreeGrammar.derives_map_terminal_iff (w := []) (g := g)).mp
          (by simpa using hder)
        exact ⟨[], [], list_map_terminal_injective hnil, .refl M₀.init⟩
      · rcases Finset.mem_biUnion.mp hustep with ⟨t, -, ht⟩
        rcases Finset.mem_image.mp ht with ⟨q', hq', rfl⟩
        have hq'eq : q' = q := Sum.inr.inj (Option.some.inj hq)
        subst hq'eq
        have hδ : q' ∈ M₀.delta t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp hq').2
        obtain ⟨w', hw', hder'⟩ := derivesIn_strip_terminals hrest
        obtain ⟨p, s, rfl, hcons⟩ := ih hder'
        refine ⟨p ++ t.2.1, t.2.2 ++ s, ?_, hcons.trans (.single hδ)⟩
        rw [hw']
        simp [List.append_assoc]
  refine ⟨g, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff, mem_cyclicClosure_iff_exists_append]
  constructor
  · intro hder
    rcases ContextFreeGrammar.derives_nonterminal_iff.mp hder with hnil | ⟨r, hr, hinit, hrest⟩
    · have hmem : Symbol.nonterminal g.initial ∈ w.map (Symbol.terminal (N := NT)) := by
        rw [hnil]; simp
      simp at hmem
    · simp only [g, Finset.mem_union] at hr
      rcases hr with (((hstart | hacc) | hfstep) | hubase) | hustep
      · rcases Finset.mem_biUnion.mp hstart with ⟨q, -, hmem⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have liftT : ∀ {l : List (Symbol T NT)}, (∀ s ∈ l, ∃ a : T, s = Symbol.terminal a) →
            ∃ u : List T, l = u.map Symbol.terminal := by
          intro l hl
          induction l with
          | nil => exact ⟨[], rfl⟩
          | cons s ss ih =>
            obtain ⟨a, rfl⟩ := hl s (by simp)
            obtain ⟨u, rfl⟩ := ih (fun t ht ↦ hl t (by simp [ht]))
            exact ⟨a :: u, rfl⟩
        rcases hmem with rfl | rfl
        · have hsplit := (ContextFreeGrammar.derives_append_iff (g := g)
            (u := [Symbol.nonterminal (fwd q)]) (v := [Symbol.nonterminal (up q)])).mp hrest
          obtain ⟨x, y, hx, hy, hxy⟩ := hsplit
          obtain ⟨w₁, rfl⟩ := liftT (l := x) (by
            intro s hs
            have hmem' : s ∈ w.map (Symbol.terminal (N := NT)) := by rw [hxy]; simp [hs]
            rcases List.mem_map.mp hmem' with ⟨a, -, rfl⟩; exact ⟨a, rfl⟩)
          obtain ⟨w₂, rfl⟩ := liftT (l := y) (by
            intro s hs
            have hmem' : s ∈ w.map (Symbol.terminal (N := NT)) := by rw [hxy]; simp [hs]
            rcases List.mem_map.mp hmem' with ⟨a, -, rfl⟩; exact ⟨a, rfl⟩)
          have hw : w = w₁ ++ w₂ :=
            list_map_terminal_injective (by simpa [List.map_append] using hxy)
          obtain ⟨k₁, hk₁⟩ := derivesIn_of_derives hx
          obtain ⟨k₂, hk₂⟩ := derivesIn_of_derives hy
          obtain ⟨qf, hqf, p₂, s₂, rfl, hcons₂⟩ := hfwd_sound hk₁
          obtain ⟨p₁, s₁, rfl, hcons₁⟩ := hup_sound hk₂
          refine ⟨p₂ ++ s₂ ++ s₁, p₁, by rw [hw]; simp [List.append_assoc], ?_⟩
          rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
          exact ⟨qf, hqf, p₁ ++ p₂, s₂ ++ s₁, by simp [List.append_assoc], hcons₁.trans hcons₂⟩
        · have hsplit := (ContextFreeGrammar.derives_append_iff (g := g)
            (u := [Symbol.nonterminal (up q)]) (v := [Symbol.nonterminal (fwd q)])).mp hrest
          obtain ⟨x, y, hx, hy, hxy⟩ := hsplit
          obtain ⟨w₂, rfl⟩ := liftT (l := x) (by
            intro s hs
            have hmem' : s ∈ w.map (Symbol.terminal (N := NT)) := by rw [hxy]; simp [hs]
            rcases List.mem_map.mp hmem' with ⟨a, -, rfl⟩; exact ⟨a, rfl⟩)
          obtain ⟨w₁, rfl⟩ := liftT (l := y) (by
            intro s hs
            have hmem' : s ∈ w.map (Symbol.terminal (N := NT)) := by rw [hxy]; simp [hs]
            rcases List.mem_map.mp hmem' with ⟨a, -, rfl⟩; exact ⟨a, rfl⟩)
          have hw : w = w₂ ++ w₁ :=
            list_map_terminal_injective (by simpa [List.map_append] using hxy)
          obtain ⟨k₂, hk₂⟩ := derivesIn_of_derives hx
          obtain ⟨k₁, hk₁⟩ := derivesIn_of_derives hy
          obtain ⟨p₁, s₁, rfl, hcons₁⟩ := hup_sound hk₂
          obtain ⟨qf, hqf, p₂, s₂, rfl, hcons₂⟩ := hfwd_sound hk₁
          refine ⟨s₁, p₁ ++ p₂ ++ s₂, by rw [hw]; simp [List.append_assoc], ?_⟩
          rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
          exact ⟨qf, hqf, p₁ ++ p₂, s₂ ++ s₁, by simp [List.append_assoc], hcons₁.trans hcons₂⟩
      · rcases Finset.mem_image.mp hacc with ⟨qf, -, rfl⟩
        exact False.elim (by simp [g, fwd] at hinit)
      · rcases Finset.mem_biUnion.mp hfstep with ⟨t, -, ht⟩
        rcases Finset.mem_image.mp ht with ⟨q', -, rfl⟩
        exact False.elim (by simp [g, fwd] at hinit)
      · simp only [upBaseRule, Finset.mem_singleton] at hubase
        subst hubase
        exact False.elim (by simp [g, up] at hinit)
      · rcases Finset.mem_biUnion.mp hustep with ⟨t, -, ht⟩
        rcases Finset.mem_image.mp ht with ⟨q', -, rfl⟩
        exact False.elim (by simp [g, up] at hinit)
  · rintro ⟨u, v, rfl, hvu⟩
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes] at hvu
    obtain ⟨qf, hqf, p, s, hvu_eq, hcons⟩ := hvu
    rcases List.append_eq_append_iff.mp hvu_eq with ⟨p₂, rfl, rfl⟩ | ⟨s₂, rfl, rfl⟩
    · obtain ⟨qm, s₁, s₂, rfl, hL, hR⟩ := consumes_split_left h1₀ hcons
      have hr : (⟨none, [Symbol.nonterminal (fwd qm), Symbol.nonterminal (up qm)]⟩ :
          ContextFreeRule T NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        left; left; left; left
        exact Finset.mem_biUnion.mpr ⟨qm, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      have hstart : g.Produces [Symbol.nonterminal none]
          ([Symbol.nonterminal (fwd qm)] ++ [Symbol.nonterminal (up qm)]) :=
        ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      have hcomb := (hfwd_accept hqf hR).append (hup_of_consumes hL)
      simpa [List.map_append, List.append_assoc] using hstart.trans_derives hcomb
    · obtain ⟨qm, p₁, p₂, rfl, hL, hR⟩ := consumes_split_right h1₀ hcons
      have hr : (⟨none, [Symbol.nonterminal (up qm), Symbol.nonterminal (fwd qm)]⟩ :
          ContextFreeRule T NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        left; left; left; left
        exact Finset.mem_biUnion.mpr ⟨qm, Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hstart : g.Produces [Symbol.nonterminal none]
          ([Symbol.nonterminal (up qm)] ++ [Symbol.nonterminal (fwd qm)]) :=
        ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
      have hcomb := (hup_of_consumes hL).append (hfwd_accept hqf hR)
      simpa [List.map_append, List.append_assoc] using hstart.trans_derives hcomb

/-! ### Pumping Lemma for Linear Context-Free Languages -/

private inductive ConsumesN {Q : Type*} (M : SensingWKAutomaton T Q) :
    ℕ → Q → List T → List T → Q → Prop
  | zero (q : Q) : ConsumesN M 0 q [] [] q
  | succ {n : ℕ} {q q₁ q₂ : Q} {x y p s : List T} :
      q₁ ∈ M.delta q x y → ConsumesN M n q₁ p s q₂ →
      ConsumesN M (n + 1) q (x ++ p) (s ++ y) q₂

private lemma consumesN_of_consumes {Q : Type*} {M : SensingWKAutomaton T Q}
    {q q' : Q} {p s : List T} (h : M.Consumes q p s q') :
    ∃ n : ℕ, ConsumesN M n q p s q' := by
  induction h with
  | refl q => exact ⟨0, .zero q⟩
  | step hδ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hδ hn⟩

private lemma consumes_of_consumesN {Q : Type*} {M : SensingWKAutomaton T Q}
    {n : ℕ} {q q' : Q} {p s : List T} (h : ConsumesN M n q p s q') :
    M.Consumes q p s q' := by
  induction h with
  | zero q => exact .refl q
  | succ hδ _ ih => exact .step hδ ih

private lemma consumesN_length_eq {Q : Type*} {M : SensingWKAutomaton T Q} (h1 : M.IsOneLimited)
    {n : ℕ} {q q' : Q} {p s : List T} (h : ConsumesN M n q p s q') :
    p.length + s.length = n := by
  induction h with
  | zero => simp
  | @succ n qa qb qc x y p' s' hδ _ ih =>
    have hxy := SensingWKAutomaton.isOneLimited_iff_length_add_eq_one.mp h1 qa x y ⟨qb, hδ⟩
    simp only [List.length_append]
    omega

private lemma consumesN_exists_trace {Q : Type*} {M : SensingWKAutomaton T Q}
    {n : ℕ} {q q' : Q} {p s : List T} (h : ConsumesN M n q p s q') :
    ∃ (st : Fin (n + 1) → Q) (lp ls : Fin (n + 1) → List T),
      st 0 = q ∧ st ⟨n, Nat.lt_succ_self n⟩ = q' ∧
      lp 0 = [] ∧ ls 0 = [] ∧
      lp ⟨n, Nat.lt_succ_self n⟩ = p ∧ ls ⟨n, Nat.lt_succ_self n⟩ = s ∧
      ∀ (i j : Fin (n + 1)), i.1 ≤ j.1 →
        ∃ (dp ds : List T),
          lp j = lp i ++ dp ∧ ls j = ds ++ ls i ∧
          ConsumesN M (j.1 - i.1) (st i) dp ds (st j) := by
  induction h with
  | zero q =>
    refine ⟨fun _ ↦ q, fun _ ↦ [], fun _ ↦ [], rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro i j hij
    have hi : i.1 = 0 := by omega
    have hj : j.1 = 0 := by omega
    exact ⟨[], [], rfl, rfl, by simpa [hi, hj] using ConsumesN.zero (M := M) q⟩
  | @succ n qa qb qc x y p' s' hδ hrest ih =>
    obtain ⟨st, lp, ls, hst0, hstn, hlp0, hls0, hlpn, hlsn, hseg⟩ := ih
    let st' : Fin (n + 2) → Q := fun k ↦
      if hk : k = 0 then qa else st ⟨k.1 - 1, by
        have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
        omega⟩
    let lp' : Fin (n + 2) → List T := fun k ↦
      if hk : k = 0 then [] else x ++ lp ⟨k.1 - 1, by
        have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
        omega⟩
    let ls' : Fin (n + 2) → List T := fun k ↦
      if hk : k = 0 then [] else ls ⟨k.1 - 1, by
        have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
        omega⟩ ++ y
    have hlast_ne : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) ≠ 0 := by
      intro h0
      exact Nat.succ_ne_zero n (congrArg Fin.val h0)
    refine ⟨st', lp', ls', by simp [st'], by simp [st', hlast_ne, hstn],
      by simp [lp'], by simp [ls'],
      by simp [lp', hlast_ne, hlpn], by simp [ls', hlast_ne, hlsn], ?_⟩
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        exact ⟨[], [], by simp [lp'], by simp [ls'],
          by simpa [st'] using ConsumesN.zero (M := M) qa⟩
      · have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        let j1 : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
        obtain ⟨dp, ds, hdp, hds, hc⟩ := hseg 0 j1 (Nat.zero_le _)
        rw [hlp0, List.nil_append] at hdp
        rw [hls0, List.append_nil] at hds
        rw [hst0] at hc
        refine ⟨x ++ dp, ds ++ y, ?_, ?_, ?_⟩
        · simp [lp', hj, j1, hdp]
        · simp [ls', hj, j1, hds]
        · simp only [st', ↓reduceDIte, hj]
          have heq : j.1 - (0 : Fin (n + 2)).1 = (j1.1 - (0 : Fin (n + 1)).1) + 1 := by
            simp only [j1, Fin.val_zero, Nat.sub_zero]
            omega
          rw [heq]
          exact .succ hδ hc
    · have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      have hj : j ≠ 0 := fun h0 ↦ hi0 (by rw [h0] at hij; simp at hij; omega)
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      let i1 : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
      let j1 : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
      obtain ⟨dp, ds, hdp, hds, hc⟩ := hseg i1 j1 (show i.1 - 1 ≤ j.1 - 1 by omega)
      refine ⟨dp, ds, ?_, ?_, ?_⟩
      · simp [lp', hi, hj, i1, j1, hdp, List.append_assoc]
      · simp [ls', hi, hj, i1, j1, hds, List.append_assoc]
      · simp only [st', hi, hj, ↓reduceDIte]
        have heq : j.1 - i.1 = j1.1 - i1.1 := by
          simp only [i1, j1]
          omega
        rw [heq]
        exact hc

private lemma consumes_loop_replicate {Q : Type*} {M : SensingWKAutomaton T Q}
    {q : Q} {v y : List T} (h : M.Consumes q v y q) (k : ℕ) :
    M.Consumes q (List.replicate k v).flatten (List.replicate k y).flatten q := by
  induction k with
  | zero => exact .refl q
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ', List.flatten_concat]
    exact h.trans ih

/-- Pumping lemma for linear context-free languages: every linear language `L` has a pumping
length `p` such that every word `w ∈ L` of length `≥ p` decomposes as `w = u ++ v ++ x ++ y ++ z`
with `u.length + v.length + y.length + z.length ≤ p`, `v ≠ [] ∨ y ≠ []`, and
`u ++ v^k ++ x ++ y^k ++ z ∈ L` for all `k : ℕ`. -/
theorem linear_pumping_lemma {L : Language T} (hL : IsLinearLanguage L) :
    ∃ p : ℕ, ∀ w ∈ L, p ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        u.length + v.length + y.length + z.length ≤ p ∧
        (v ≠ [] ∨ y ≠ []) ∧
        ∀ k : ℕ,
          u ++ (List.replicate k v).flatten ++ x ++ (List.replicate k y).flatten ++ z ∈ L := by
  classical
  obtain ⟨Q, _, M, h1_sat, rfl⟩ := mem_wkLanguages_iff.mp hL.mem_wkLanguages_oneLimited
  have h1 : M.IsOneLimited := M.satisfies_oneLimited_iff.mp h1_sat
  let _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨Fintype.card Q, ?_⟩
  intro w hw hlen
  rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes] at hw
  obtain ⟨qf, hqf, p, s, rfl, hcons⟩ := hw
  obtain ⟨n, hn⟩ := consumesN_of_consumes hcons
  have hn_eq : p.length + s.length = n := consumesN_length_eq h1 hn
  have hcard_le : Fintype.card Q ≤ n := by
    simp only [List.length_append] at hlen
    omega
  obtain ⟨st, lp, ls, hst0, hstn, hlp0, hls0, hlpn, hlsn, hseg⟩ := consumesN_exists_trace hn
  let f : Fin (Fintype.card Q + 1) → Q := fun i ↦ st ⟨i.1, by omega⟩
  have hlt_card : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  wlog hij_lt : i.1 < j.1 generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by omega)
  let i' : Fin (n + 1) := ⟨i.1, by omega⟩
  let j' : Fin (n + 1) := ⟨j.1, by omega⟩
  let endIdx : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  obtain ⟨u, z, hu, hz, hc1⟩ := hseg 0 i' (Nat.zero_le _)
  obtain ⟨v, y, hv, hy, hc2⟩ := hseg i' j' (show i.1 ≤ j.1 by omega)
  obtain ⟨x₁, x₂, hx₁, hx₂, hc3⟩ := hseg j' endIdx (show j.1 ≤ n by omega)
  rw [hlp0, List.nil_append] at hu
  rw [hls0, List.append_nil] at hz
  rw [hlpn] at hx₁
  rw [hlsn] at hx₂
  rw [hst0] at hc1
  rw [hstn] at hc3
  have hst_eq : st i' = st j' := hij_eq
  refine ⟨u, v, x₁ ++ x₂, y, z, ?_, ?_, ?_, ?_⟩
  · rw [hx₁, hv, ← hu, hx₂, hy, ← hz]
    simp [List.append_assoc]
  · have hlen1 := consumesN_length_eq h1 hc1
    have hlen2 := consumesN_length_eq h1 hc2
    simp only [i', j', Fin.val_zero, Nat.sub_zero] at hlen1 hlen2
    omega
  · have hlen2 := consumesN_length_eq h1 hc2
    simp only [i', j'] at hlen2
    by_contra hboth
    push Not at hboth
    obtain ⟨rfl, rfl⟩ := hboth
    simp at hlen2
    omega
  · intro k
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    have hloop : M.Consumes (st i') v y (st i') := by
      have hc2' := consumes_of_consumesN hc2
      rw [← hst_eq] at hc2'
      exact hc2'
    have hrep := consumes_loop_replicate hloop k
    have htail : M.Consumes (st i') x₁ x₂ qf := by
      have hc3' := consumes_of_consumesN hc3
      rw [← hst_eq] at hc3'
      exact hc3'
    have hfull := ((consumes_of_consumesN hc1).trans hrep).trans htail
    refine ⟨qf, hqf, u ++ (List.replicate k v).flatten ++ x₁,
      x₂ ++ (List.replicate k y).flatten ++ z, ?_, ?_⟩
    · simp [List.append_assoc]
    · simpa [List.append_assoc] using hfull

/-! ### Helper: `cycl({a^n b^n})` is in $\mathcal{W}_* \setminus \mathcal{L}_{LIN}$ -/

/-- The language $\{a^n b^n \mid n \in \mathbb{N}_0\}$ over two letters `a, b : T`. -/
def equalPowerLang (a b : T) : Language T :=
  {w | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b}

/-- Membership in `equalPowerLang a b`. -/
theorem mem_equalPowerLang_iff {a b : T} {w : List T} :
    w ∈ equalPowerLang a b ↔ ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b := by
  rfl

/-- `equalPowerLang a b` is accepted by a stateless sensing WK automaton (hence is linear). -/
theorem equalPowerLang_mem_wkLanguages_stateless (a b : T) :
    equalPowerLang a b ∈ wkLanguages T .stateless := by
  classical
  let M : SensingWKAutomaton T Unit := {
    init := ()
    accept := Set.univ
    delta := fun _ u v ↦ if u = [a] ∧ v = [b] then Set.univ else ∅
    finite_support := by
      refine (Set.finite_singleton ((), [a], [b])).subset ?_
      rintro ⟨q, u, v⟩ ⟨q', hq'⟩
      split_ifs at hq' with h
      · rcases h with ⟨rfl, rfl⟩
        exact Set.mem_singleton_iff.mpr rfl
      · exact False.elim hq'
  }
  have hN : M.IsStateless := SensingWKAutomaton.isStateless_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
  have hlang : M.language = equalPowerLang a b := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, -, p, s, rfl, hcons⟩
      suffices ∀ {q₁ q₂ : Unit} {p s : List T}, M.Consumes q₁ p s q₂ →
          ∃ n : ℕ, p = List.replicate n a ∧ s = List.replicate n b by
        obtain ⟨n, rfl, rfl⟩ := this hcons
        exact ⟨n, rfl⟩
      intro q₁ q₂ p s hcons
      induction hcons with
      | refl => exact ⟨0, rfl, rfl⟩
      | @step _ _ _ x y p' s' hδ _ ih =>
        simp only [M] at hδ
        split_ifs at hδ with hxy
        · rcases hxy with ⟨rfl, rfl⟩
          obtain ⟨n, rfl, rfl⟩ := ih
          exact ⟨n + 1, by simp [List.replicate_succ], by simp [List.replicate_succ']⟩
        · exact False.elim hδ
    · rintro ⟨n, rfl⟩
      refine ⟨(), Set.mem_univ _, List.replicate n a, List.replicate n b, rfl, ?_⟩
      induction n with
      | zero => exact .refl ()
      | succ n ih =>
        have hδ : () ∈ M.delta () [a] [b] := by simp [M]
        have hstep := SensingWKAutomaton.Consumes.step hδ ih
        rw [List.replicate_succ, List.replicate_succ']
        exact hstep
  rw [← hlang]
  exact mem_wkLanguages_of_finite M (M.satisfies_stateless_iff.mpr hN)

/-- Every word in `cyclicClosure (equalPowerLang a b)` has equal counts of `a` and `b`. -/
theorem count_eq_of_mem_cyclicClosure_equalPowerLang [DecidableEq T] {a b : T} (hab : a ≠ b)
    {w : List T} (hw : w ∈ cyclicClosure (equalPowerLang a b)) :
    w.count a = w.count b := by
  rw [mem_cyclicClosure_iff] at hw
  rcases hw with ⟨w', ⟨n, rfl⟩, hrot⟩
  rw [← hrot.perm.count_eq, ← hrot.perm.count_eq]
  simp [List.count_append, List.count_replicate, hab, hab.symm]

/-- `cyclicClosure (equalPowerLang a b)` is NOT linear context-free when `a ≠ b`. -/
theorem not_isLinearLanguage_cyclicClosure_equalPowerLang {a b : T} (hab : a ≠ b) :
    ¬ IsLinearLanguage (cyclicClosure (equalPowerLang a b)) := by
  classical
  intro hlin
  obtain ⟨p, hp⟩ := linear_pumping_lemma hlin
  let m := p + 1
  let w : List T :=
    List.replicate m a ++ List.replicate (2 * m) b ++ List.replicate m a
  have hw_mem : w ∈ cyclicClosure (equalPowerLang a b) := by
    rw [mem_cyclicClosure_iff]
    refine ⟨List.replicate (2 * m) a ++ List.replicate (2 * m) b, ⟨2 * m, rfl⟩, ?_⟩
    have h2m : List.replicate (2 * m) a = List.replicate m a ++ List.replicate m a := by
      rw [← List.replicate_add, show m + m = 2 * m by omega]
    rw [h2m]
    have hrot : List.replicate m a ++ (List.replicate m a ++ List.replicate (2 * m) b) ~r
        (List.replicate m a ++ List.replicate (2 * m) b) ++ List.replicate m a :=
      List.isRotated_append
    rw [List.append_assoc]
    exact hrot
  have hw_len : p ≤ w.length := by
    simp [w, m]
    omega
  obtain ⟨u, v, x, y, z, hw_eq, hlen, hne, hpump⟩ := hp w hw_mem hw_len
  have huv_sub : ∀ c ∈ u ++ v, c = a := by
    intro c hc
    have hpref : u ++ v <+: w := ⟨x ++ y ++ z, by rw [hw_eq]; simp [List.append_assoc]⟩
    have hlen_uv : (u ++ v).length ≤ m := by simp [m]; omega
    have htake : (u ++ v) <+: w.take m := by
      rcases hpref with ⟨t, ht⟩
      refine ⟨t.take (m - (u ++ v).length), ?_⟩
      rw [← ht, List.take_append, List.take_of_length_le hlen_uv]
    have hwm : w.take m = List.replicate m a := by
      simp [w, List.append_assoc, List.take_left']
    rw [hwm] at htake
    exact List.eq_of_mem_replicate (htake.subset hc)
  have hyz_sub : ∀ c ∈ y ++ z, c = a := by
    intro c hc
    have hsuff : y ++ z <:+ w := ⟨u ++ v ++ x, by rw [hw_eq]; simp [List.append_assoc]⟩
    have hlen_yz : (y ++ z).length ≤ m := by simp [m]; omega
    have hrev : (y ++ z).reverse <+: w.reverse := List.reverse_prefix.mpr hsuff
    have hwrev_take : w.reverse.take m = List.replicate m a := by
      have hwrev : w.reverse =
          List.replicate m a ++ (List.replicate (2 * m) b ++ List.replicate m a) := by
        simp [w, List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hwrev, List.take_left' (by simp)]
    have hc_rev : c ∈ (y ++ z).reverse := List.mem_reverse.mpr hc
    have htake : (y ++ z).reverse <+: w.reverse.take m := by
      rcases hrev with ⟨t, ht⟩
      have hlen_rev : (y ++ z).reverse.length ≤ m := by
        simp only [List.length_reverse]
        exact hlen_yz
      refine ⟨t.take (m - (y ++ z).reverse.length), ?_⟩
      rw [← ht, List.take_append, List.take_of_length_le hlen_rev]
    rw [hwrev_take] at htake
    exact List.eq_of_mem_replicate (htake.subset hc_rev)
  have hv_all_a : ∀ c ∈ v, c = a := fun c hc ↦ huv_sub c (List.mem_append_right _ hc)
  have hy_all_a : ∀ c ∈ y, c = a := fun c hc ↦ hyz_sub c (List.mem_append_left _ hc)
  have hv_ca : v.count a = v.length := by
    rw [List.count_eq_length]
    intro c hc
    exact (hv_all_a c hc).symm
  have hv_cb : v.count b = 0 := by
    rw [List.count_eq_zero]
    intro hb
    exact hab (hv_all_a b hb).symm
  have hy_ca : y.count a = y.length := by
    rw [List.count_eq_length]
    intro c hc
    exact (hy_all_a c hc).symm
  have hy_cb : y.count b = 0 := by
    rw [List.count_eq_zero]
    intro hb
    exact hab (hy_all_a b hb).symm
  have hw2_mem := hpump 2
  have hcnt1 := count_eq_of_mem_cyclicClosure_equalPowerLang hab hw_mem
  have hcnt2 := count_eq_of_mem_cyclicClosure_equalPowerLang hab hw2_mem
  rw [hw_eq] at hcnt1
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.count_append] at hcnt1 hcnt2
  have hpos : 0 < v.length + y.length := by
    rcases hne with hvne | hyne
    · have := List.length_pos_of_ne_nil hvne; omega
    · have := List.length_pos_of_ne_nil hyne; omega
  omega

/-! ### Propositions 1, 2, and 3 (`main.tex:243-273`) -/

/-- **Proposition 1 (Part 2)** (`main.tex:247-250`): for every restriction class `x`,
$\mathcal{W}_x = \mathrm{cycl}(\mathcal{L}_x)$. -/
theorem proposition1_weak_eq_cyclicClosure (T : Type u) (r : SensingWKAutomaton.WKRestriction) :
    weakWKLanguages T r = cyclicClosureClass (wkLanguages T r) := by
  ext L
  rw [mem_weakWKLanguages_iff, mem_cyclicClosureClass_iff]
  constructor
  · rintro ⟨Q, _, M, hr, rfl⟩
    exact ⟨M.language, mem_wkLanguages_iff.mpr ⟨Q, inferInstance, M, hr, rfl⟩,
      M.weakLanguage_eq_cyclicClosure.symm⟩
  · rintro ⟨L', hL', rfl⟩
    obtain ⟨Q, _, M, hr, rfl⟩ := mem_wkLanguages_iff.mp hL'
    exact ⟨Q, inferInstance, M, hr, M.weakLanguage_eq_cyclicClosure⟩

/-- **Proposition 1 (Part 1)** (`main.tex:243-246`):
$\mathcal{W}_* = \mathrm{cycl}(\mathcal{L}_{LIN})$. -/
theorem proposition1_weakStar_eq_cyclicClosure_linear (T : Type u) :
    weakWKLanguages T .star = cyclicClosureClass (linearLanguages T) := by
  rw [proposition1_weak_eq_cyclicClosure, linearLanguages_eq_wkLanguages_star]

/-- **Proposition 2 (inclusion)** (`main.tex:255-259`):
$\mathcal{W}_* \subseteq \mathcal{L}_{context\text{-}free}$ over any alphabet `T`. -/
theorem proposition2_weakStar_subset_contextFree (T : Type u) :
    weakWKLanguages T .star ⊆ contextFreeLanguages T := by
  intro L hL
  rw [proposition1_weakStar_eq_cyclicClosure_linear, mem_cyclicClosureClass_iff] at hL
  rcases hL with ⟨L', hL', rfl⟩
  rw [mem_contextFreeLanguages_iff]
  exact (mem_linearLanguages_iff.mp hL').cyclicClosure_isContextFree

private lemma singleton_two_letter_isLinear (a b : T) :
    IsLinearLanguage ({[a, b]} : Language T) := by
  let g : ContextFreeGrammar T :=
    ⟨Unit, (), {⟨(), [Symbol.terminal a, Symbol.terminal b]⟩}⟩
  rw [isLinearLanguage_iff]
  refine ⟨g, ?_, ?_⟩
  · rw [isLinearGrammar_iff]
    intro r hr
    rw [isLinearRule_iff]
    simp only [g, Finset.mem_singleton] at hr
    subst hr
    exact Or.inl ⟨[a, b], rfl⟩
  · ext w
    rw [ContextFreeGrammar.mem_language_iff]
    constructor
    · intro hder
      rcases ContextFreeGrammar.derives_nonterminal_iff.mp hder with hnil | ⟨r, hr, -, hrest⟩
      · have hmem : Symbol.nonterminal g.initial ∈ w.map (Symbol.terminal (N := Unit)) := by
          rw [hnil]; simp
        simp at hmem
      · simp only [g, Finset.mem_singleton] at hr
        subst hr
        have heq := (ContextFreeGrammar.derives_map_terminal_iff (w := [a, b]) (g := g)).mp hrest
        exact list_map_terminal_injective heq
    · intro hw
      have hweq : w = [a, b] := hw
      subst hweq
      exact ContextFreeGrammar.Produces.single
        ⟨⟨(), [Symbol.terminal a, Symbol.terminal b]⟩, Finset.mem_singleton_self _,
          ContextFreeRule.Rewrites.input_output⟩

/-- **Proposition 2 (properness)** (`main.tex:255-259`): for every alphabet `T` with at least two
symbols, the inclusion $\mathcal{W}_* \subsetneq \mathcal{L}_{context\text{-}free}$ is proper. -/
theorem proposition2_weakStar_ssubset_contextFree (T : Type u) [Nontrivial T] :
    weakWKLanguages T .star ⊂ contextFreeLanguages T := by
  refine ⟨proposition2_weakStar_subset_contextFree T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hcf : ({[a, b]} : Language T) ∈ contextFreeLanguages T :=
    mem_contextFreeLanguages_iff.mpr (singleton_two_letter_isLinear a b).isContextFree
  have hneck := isNecklaceLanguage_iff.mp (isNecklaceLanguage_of_mem_weakWKLanguages (hsub hcf))
  have hba : [b, a] ∈ ({[a, b]} : Language T) :=
    hneck (Set.mem_singleton [a, b]) (List.isRotated_append (l := [a]) (l' := [b]))
  have hba_eq : [b, a] = [a, b] := hba
  exact hab (List.cons.inj hba_eq).1.symm

/-- **Proposition 2 (incomparability)** (`main.tex:255-259`): for every alphabet `T` with at least
two symbols, $\mathcal{W}_*$ and $\mathcal{L}_{LIN}$ are incomparable under set inclusion. -/
theorem proposition2_weakStar_incomparable_linear (T : Type u) [Nontrivial T] :
    ¬ (weakWKLanguages T .star ⊆ linearLanguages T) ∧
      ¬ (linearLanguages T ⊆ weakWKLanguages T .star) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  constructor
  · intro hsub
    have hlin_eq : equalPowerLang a b ∈ linearLanguages T := by
      rw [linearLanguages_eq_wkLanguages_star, mem_wkLanguages_iff]
      obtain ⟨Q, _, M, -, hM⟩ :=
        mem_wkLanguages_iff.mp (equalPowerLang_mem_wkLanguages_stateless a b)
      exact ⟨Q, inferInstance, M, M.satisfies_star_iff.mpr trivial, hM⟩
    have hW : cyclicClosure (equalPowerLang a b) ∈ weakWKLanguages T .star := by
      rw [proposition1_weakStar_eq_cyclicClosure_linear, mem_cyclicClosureClass_iff]
      exact ⟨equalPowerLang a b, hlin_eq, rfl⟩
    exact not_isLinearLanguage_cyclicClosure_equalPowerLang hab
      (mem_linearLanguages_iff.mp (hsub hW))
  · intro hsub
    have hlin : ({[a, b]} : Language T) ∈ linearLanguages T :=
      mem_linearLanguages_iff.mpr (singleton_two_letter_isLinear a b)
    have hneck := isNecklaceLanguage_iff.mp (isNecklaceLanguage_of_mem_weakWKLanguages (hsub hlin))
    have hba : [b, a] ∈ ({[a, b]} : Language T) :=
      hneck (Set.mem_singleton [a, b]) (List.isRotated_append (l := [a]) (l' := [b]))
    have hba_eq : [b, a] = [a, b] := hba
    exact hab (List.cons.inj hba_eq).1.symm

/-- **Proposition 3** (`main.tex:271-273`):
$\mathrm{cycl}(\mathcal{L}_{LIN}) = \mathcal{W}_* = \mathcal{W}_S = \mathcal{W}_1$. -/
theorem proposition3_weak_top_eq (T : Type u) :
    cyclicClosureClass (linearLanguages T) = weakWKLanguages T .star ∧
      weakWKLanguages T .star = weakWKLanguages T .simple ∧
      weakWKLanguages T .simple = weakWKLanguages T .oneLimited := by
  refine ⟨(proposition1_weakStar_eq_cyclicClosure_linear T).symm, ?_, ?_⟩
  · rw [proposition1_weak_eq_cyclicClosure, proposition1_weak_eq_cyclicClosure,
      wkLanguages_star_eq_simple]
  · rw [proposition1_weak_eq_cyclicClosure, proposition1_weak_eq_cyclicClosure,
      wkLanguages_simple_eq_oneLimited]

end Papers.arxiv_2409_06976
