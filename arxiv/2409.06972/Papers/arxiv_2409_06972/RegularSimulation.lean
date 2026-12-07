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

public import Papers.arxiv_2409_06972.Simulation
import Mathlib.Data.Finset.Prod

/-!
# Regularity Extraction for Left Linear Core Slow-Branching Simulations

This module proves `isRegular_of_simGrammar_leftLinearCore`: whenever `G.IsLeftLinearCore`, every
rule of `botGrammar G u` is right-linear, so the finite concatenation of bottom-phase derivations
from `reachableBotWords G u k` is accepted by a single right-linear grammar and is therefore
`Language.IsRegular` (without requiring `[Finite T]`).
-/

public section

namespace Papers.arxiv_2409_06972

universe u v w

variable {T : Type u} {N : Type v}

/-- All suffixes of a list `l` as a `Finset`. -/
def listSuffixes {α : Type*} [DecidableEq α] : List α → Finset (List α)
  | [] => {[]}
  | a :: as => insert (a :: as) (listSuffixes as)

theorem self_mem_listSuffixes {α : Type*} [DecidableEq α] (l : List α) :
    l ∈ listSuffixes l := by
  cases l <;> simp [listSuffixes]

theorem tail_mem_listSuffixes {α : Type*} [DecidableEq α] {a : α} {as l : List α}
    (h : a :: as ∈ listSuffixes l) : as ∈ listSuffixes l := by
  induction l with
  | nil => simp [listSuffixes] at h
  | cons b bs ih =>
    simp only [listSuffixes, Finset.mem_insert] at h ⊢
    rcases h with heq | h'
    · rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact Or.inr (self_mem_listSuffixes as)
    · exact Or.inr (ih h')

private theorem bot_rule_right_linear_cases {G : GeneralGrammar T N} (hlc : G.IsLeftLinearCore)
    {u : ℕ} {r : GeneralRule T (SimNT T N)} (hr : r ∈ botRules G u) :
    (∃ (s : SimNT T N) (x : List T), r.lhs = [.nonterminal s] ∧ r.rhs = x.map Symbol.terminal) ∨
    (∃ (s s' : SimNT T N) (x : List T), r.lhs = [.nonterminal s] ∧
      r.rhs = x.map Symbol.terminal ++ [.nonterminal s']) := by
  have hrl := (GeneralGrammar.isRightLinear_iff.mp (botRules_isRightLinear hlc u)) r
    (by rw [botGrammar_rules]; exact hr)
  rcases GeneralRule.isRightLinearRule_iff.mp hrl with ⟨s, x, E, hl, hrhs⟩
  cases E with
  | none =>
    simp only [Option.map_none, Option.toList_none, List.append_nil] at hrhs
    exact Or.inl ⟨s, x, hl, hrhs⟩
  | some s' =>
    simp only [Option.map_some, Option.toList_some] at hrhs
    exact Or.inr ⟨s, s', x, hl, hrhs⟩

private theorem rightLinear_rhs_inj {N' : Type w} {x x' : List T} {s s' : N'}
    (heq : x.map Symbol.terminal ++ [.nonterminal s] =
      x'.map Symbol.terminal ++ [.nonterminal s']) :
    x = x' ∧ s = s' := by
  have hlen : x.length = x'.length := by
    have h := congrArg List.length heq
    simp only [List.length_append, List.length_map, List.length_singleton,
      Nat.add_right_cancel_iff] at h
    exact h
  rcases List.append_inj heq (by simp [hlen]) with ⟨hx, hs⟩
  exact ⟨List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hx,
    Symbol.nonterminal.inj (List.cons.inj hs).1⟩

/-- For any left linear core general grammar `G` and bounds `u, k`, the language
`(simGrammar G u k).language` is regular (`Language.IsRegular`). -/
theorem isRegular_of_simGrammar_leftLinearCore {G : GeneralGrammar T N}
    (hlc : G.IsLeftLinearCore) (u k : ℕ) :
    (simGrammar G u k).language.IsRegular := by
  classical
  let reach := reachableBotWords G u k
  let sufs : Finset (List (SimNT T N)) := reach.biUnion listSuffixes
  have hmem_sufs_of_reach : ∀ W ∈ reach, W ∈ sufs := fun W hW =>
    Finset.mem_biUnion.mpr ⟨W, hW, self_mem_listSuffixes W⟩
  have htail_sufs : ∀ {a : SimNT T N} {as : List (SimNT T N)}, a :: as ∈ sufs → as ∈ sufs := by
    intro a as h
    rcases Finset.mem_biUnion.mp h with ⟨W, hW, hmem⟩
    exact Finset.mem_biUnion.mpr ⟨W, hW, tail_mem_listSuffixes hmem⟩
  let Q := Option (SimNT T N × List (SimNT T N))
  let startR : Finset (GeneralRule T Q) :=
    reach.biUnion fun W =>
      match W with
      | [] => ∅
      | s :: rest =>
        {⟨[.nonterminal none], [.nonterminal (some (s, rest))], ⟨none, List.mem_cons_self⟩⟩}
  let stepR : Finset (GeneralRule T Q) :=
    (botRules G u ×ˢ sufs).biUnion fun ⟨r, rest⟩ =>
      if h : ∃ (s s' : SimNT T N) (x : List T),
          r.lhs = [.nonterminal s] ∧ r.rhs = x.map Symbol.terminal ++ [.nonterminal s'] then
        let s := Classical.choose h
        let s' := Classical.choose (Classical.choose_spec h)
        let x := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
        {⟨[.nonterminal (some (s, rest))],
          x.map Symbol.terminal ++ [.nonterminal (some (s', rest))],
          ⟨some (s, rest), List.mem_cons_self⟩⟩}
      else ∅
  let contNilR : Finset (GeneralRule T Q) :=
    (botRules G u).biUnion fun r =>
      if h : ∃ (s : SimNT T N) (x : List T),
          r.lhs = [.nonterminal s] ∧ r.rhs = x.map Symbol.terminal then
        let s := Classical.choose h
        let x := Classical.choose (Classical.choose_spec h)
        {⟨[.nonterminal (some (s, []))], x.map Symbol.terminal,
          ⟨some (s, []), List.mem_cons_self⟩⟩}
      else ∅
  let contConsR : Finset (GeneralRule T Q) :=
    (botRules G u ×ˢ sufs).biUnion fun ⟨r, rest⟩ =>
      match rest with
      | [] => ∅
      | s₂ :: rest' =>
        if h : ∃ (s : SimNT T N) (x : List T),
            r.lhs = [.nonterminal s] ∧ r.rhs = x.map Symbol.terminal then
          let s := Classical.choose h
          let x := Classical.choose (Classical.choose_spec h)
          {⟨[.nonterminal (some (s, s₂ :: rest'))],
            x.map Symbol.terminal ++ [.nonterminal (some (s₂, rest'))],
            ⟨some (s, s₂ :: rest'), List.mem_cons_self⟩⟩}
        else ∅
  let H : GeneralGrammar T Q :=
    { initial := none
      rules := startR ∪ stepR ∪ contNilR ∪ contConsR }
  have hH_rl : H.IsRightLinear := by
    rw [GeneralGrammar.isRightLinear_iff]
    intro r hr
    simp only [H, startR, stepR, contNilR, contConsR, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_product] at hr
    rcases hr with (((⟨W, _, hr⟩ | ⟨⟨r₀, rest⟩, _, hr⟩) | ⟨r₀, _, hr⟩) | ⟨⟨r₀, rest⟩, _, hr⟩)
    · cases W with
      | nil => simp at hr
      | cons s rest =>
        simp only [Finset.mem_singleton] at hr; subst hr
        exact GeneralRule.isRightLinearRule_iff.mpr ⟨none, [], some (some (s, rest)), rfl, rfl⟩
    · split_ifs at hr with h
      · simp only [Finset.mem_singleton] at hr; subst hr
        exact GeneralRule.isRightLinearRule_iff.mpr ⟨_, _, some _, rfl, rfl⟩
      · simp at hr
    · split_ifs at hr with h
      · simp only [Finset.mem_singleton] at hr; subst hr
        exact GeneralRule.isRightLinearRule_iff.mpr
          ⟨_, Classical.choose (Classical.choose_spec h), none, rfl, by simp⟩
      · simp at hr
    · cases rest with
      | nil => simp at hr
      | cons s₂ rest' =>
        split_ifs at hr with h
        · simp only [Finset.mem_singleton] at hr; subst hr
          exact GeneralRule.isRightLinearRule_iff.mpr ⟨_, _, some _, rfl, rfl⟩
        · simp at hr
  have hH_cf : H.IsContextFree := by
    rw [GeneralGrammar.isContextFree_iff]
    intro r hr
    rcases GeneralRule.isRightLinearRule_iff.mp ((GeneralGrammar.isRightLinear_iff.mp hH_rl) r hr)
      with ⟨A, _, _, hl, _⟩
    exact GeneralRule.isContextFree_iff.mpr ⟨A, hl⟩
  have hmem_start : ∀ {s : SimNT T N} {rest : List (SimNT T N)}, s :: rest ∈ reach →
      ⟨[.nonterminal none], [.nonterminal (some (s, rest))], ⟨none, List.mem_cons_self⟩⟩ ∈
        H.rules := by
    intro s rest hW
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s :: rest, hW, Finset.mem_singleton_self _⟩)))
  have hmem_step : ∀ {r₀ : GeneralRule T (SimNT T N)} {s s' : SimNT T N} {x : List T}
      {rest : List (SimNT T N)},
      r₀ ∈ botRules G u → rest ∈ sufs → r₀.lhs = [.nonterminal s] →
      r₀.rhs = x.map Symbol.terminal ++ [.nonterminal s'] →
      ⟨[.nonterminal (some (s, rest))],
        x.map Symbol.terminal ++ [.nonterminal (some (s', rest))],
        ⟨some (s, rest), List.mem_cons_self⟩⟩ ∈ H.rules := by
    intro r₀ s s' x rest hr₀ hrest hl₀ hrhs₀
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(r₀, rest), Finset.mem_product.mpr ⟨hr₀, hrest⟩, ?_⟩)))
    have h : ∃ (s₀ s₀' : SimNT T N) (x₀ : List T),
        r₀.lhs = [.nonterminal s₀] ∧ r₀.rhs = x₀.map Symbol.terminal ++ [.nonterminal s₀'] :=
      ⟨s, s', x, hl₀, hrhs₀⟩
    simp only [h, ↓reduceDIte, Finset.mem_singleton]
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    have hs : s = Classical.choose h :=
      Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hspec.1)).1
    rcases rightLinear_rhs_inj (hrhs₀.symm.trans hspec.2) with ⟨hx, hs'⟩
    ext1 <;> simp [hs, hs', hx]
  have hmem_contNil : ∀ {r₀ : GeneralRule T (SimNT T N)} {s : SimNT T N} {x : List T},
      r₀ ∈ botRules G u → r₀.lhs = [.nonterminal s] → r₀.rhs = x.map Symbol.terminal →
      ⟨[.nonterminal (some (s, []))], x.map Symbol.terminal,
        ⟨some (s, []), List.mem_cons_self⟩⟩ ∈ H.rules := by
    intro r₀ s x hr₀ hl₀ hrhs₀
    refine Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r₀, hr₀, ?_⟩))
    have h : ∃ (s₀ : SimNT T N) (x₀ : List T),
        r₀.lhs = [.nonterminal s₀] ∧ r₀.rhs = x₀.map Symbol.terminal := ⟨s, x, hl₀, hrhs₀⟩
    simp only [h, ↓reduceDIte, Finset.mem_singleton]
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    have hs : s = Classical.choose h :=
      Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hspec.1)).1
    have hx : x = Classical.choose (Classical.choose_spec h) :=
      List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) (hrhs₀.symm.trans hspec.2)
    ext1 <;> simp [hs, hx]
  have hmem_contCons : ∀ {r₀ : GeneralRule T (SimNT T N)} {s s₂ : SimNT T N} {x : List T}
      {rest' : List (SimNT T N)},
      r₀ ∈ botRules G u → s₂ :: rest' ∈ sufs →
      r₀.lhs = [.nonterminal s] → r₀.rhs = x.map Symbol.terminal →
      ⟨[.nonterminal (some (s, s₂ :: rest'))],
        x.map Symbol.terminal ++ [.nonterminal (some (s₂, rest'))],
        ⟨some (s, s₂ :: rest'), List.mem_cons_self⟩⟩ ∈ H.rules := by
    intro r₀ s s₂ x rest' hr₀ hrest hl₀ hrhs₀
    refine Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(r₀, s₂ :: rest'), Finset.mem_product.mpr ⟨hr₀, hrest⟩, ?_⟩)
    have h : ∃ (s₀ : SimNT T N) (x₀ : List T),
        r₀.lhs = [.nonterminal s₀] ∧ r₀.rhs = x₀.map Symbol.terminal := ⟨s, x, hl₀, hrhs₀⟩
    simp only [h, ↓reduceDIte, Finset.mem_singleton]
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    have hs : s = Classical.choose h :=
      Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hspec.1)).1
    have hx : x = Classical.choose (Classical.choose_spec h) :=
      List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) (hrhs₀.symm.trans hspec.2)
    ext1 <;> simp [hs, hx]
  have hlang : H.language = (simGrammar G u k).language := by
    ext w
    rw [mem_simGrammar_language_iff, GeneralGrammar.mem_language_iff]
    constructor
    · let P : Q → List T → Prop
        | none, x => ∃ W ∈ reach,
            (botGrammar G u).Derives (W.map Symbol.nonterminal) (x.map Symbol.terminal)
        | some (s, rest), x =>
            (botGrammar G u).Derives ((s :: rest).map Symbol.nonterminal) (x.map Symbol.terminal)
      have hP : ∀ q x, H.Derives [.nonterminal q] (x.map Symbol.terminal) → P q x := by
        refine cf_derives_terminal_ind H hH_cf P ?_
        intro r hr q hl subs hlen hmatch
        simp only [H, startR, stepR, contNilR, contConsR, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_product] at hr
        rcases hr with (((⟨W, hW, hr⟩ | ⟨⟨r₀, rest⟩, ⟨hr₀, _⟩, hr⟩) | ⟨r₀, hr₀, hr⟩) |
          ⟨⟨r₀, rest⟩, ⟨hr₀, _⟩, hr⟩)
        · cases W with
          | nil => simp at hr
          | cons s rest =>
            simp only [Finset.mem_singleton] at hr; subst hr
            have hq : q = none := Symbol.nonterminal.inj (List.cons.inj hl).1.symm
            subst hq
            rcases subs_flatten_rightLinear (x := []) rfl hlen hmatch with ⟨w', hflat, hPw'⟩
            dsimp only [P] at hPw' ⊢
            exact ⟨s :: rest, hW, by simpa [hflat] using hPw'⟩
        · split_ifs at hr with h
          · simp only [Finset.mem_singleton] at hr; subst hr
            set s₀ := Classical.choose h
            set s₀' := Classical.choose (Classical.choose_spec h)
            set x₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
            have hspec : r₀.lhs = [.nonterminal s₀] ∧
                r₀.rhs = x₀.map Symbol.terminal ++ [.nonterminal s₀'] :=
              Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
            have hq : q = some (s₀, rest) := Symbol.nonterminal.inj (List.cons.inj hl).1.symm
            subst hq
            rcases subs_flatten_rightLinear rfl hlen hmatch with ⟨w', hflat, hPw'⟩
            dsimp only [P] at hPw' ⊢
            rw [hflat, List.map_append]
            have hprod : (botGrammar G u).Produces
                ((s₀ :: rest).map Symbol.nonterminal)
                (x₀.map Symbol.terminal ++ (s₀' :: rest).map Symbol.nonterminal) :=
              GeneralGrammar.produces_iff.mpr
                ⟨r₀, by rw [botGrammar_rules]; exact hr₀, GeneralRule.rewrites_iff.mpr
                  ⟨[], rest.map Symbol.nonterminal,
                    by simp [hspec.1], by simp [hspec.2]⟩⟩
            exact hprod.head (hPw'.append_left _)
          · simp at hr
        · split_ifs at hr with h
          · simp only [Finset.mem_singleton] at hr; subst hr
            set s₀ := Classical.choose h
            set x₀ := Classical.choose (Classical.choose_spec h)
            have hspec : r₀.lhs = [.nonterminal s₀] ∧ r₀.rhs = x₀.map Symbol.terminal :=
              Classical.choose_spec (Classical.choose_spec h)
            have hq : q = some (s₀, []) := Symbol.nonterminal.inj (List.cons.inj hl).1.symm
            subst hq
            dsimp only [P]
            rw [subs_flatten_terminals rfl hlen hmatch]
            exact (GeneralGrammar.Derives.refl _ _).tail (GeneralGrammar.produces_iff.mpr
              ⟨r₀, by rw [botGrammar_rules]; exact hr₀, GeneralRule.rewrites_iff.mpr
                ⟨[], [], by simp [hspec.1], by simp [hspec.2]⟩⟩)
          · simp at hr
        · cases rest with
          | nil => simp at hr
          | cons s₂ rest' =>
            split_ifs at hr with h
            · simp only [Finset.mem_singleton] at hr; subst hr
              set s₀ := Classical.choose h
              set x₀ := Classical.choose (Classical.choose_spec h)
              have hspec : r₀.lhs = [.nonterminal s₀] ∧ r₀.rhs = x₀.map Symbol.terminal :=
                Classical.choose_spec (Classical.choose_spec h)
              have hq : q = some (s₀, s₂ :: rest') :=
                Symbol.nonterminal.inj (List.cons.inj hl).1.symm
              subst hq
              rcases subs_flatten_rightLinear rfl hlen hmatch with ⟨w', hflat, hPw'⟩
              dsimp only [P] at hPw' ⊢
              rw [hflat, List.map_append]
              have hprod : (botGrammar G u).Produces
                  ((s₀ :: s₂ :: rest').map Symbol.nonterminal)
                  (x₀.map Symbol.terminal ++ (s₂ :: rest').map Symbol.nonterminal) :=
                GeneralGrammar.produces_iff.mpr
                  ⟨r₀, by rw [botGrammar_rules]; exact hr₀, GeneralRule.rewrites_iff.mpr
                    ⟨[], (s₂ :: rest').map Symbol.nonterminal,
                      by simp [hspec.1], by simp [hspec.2]⟩⟩
              exact hprod.head (hPw'.append_left _)
            · simp at hr
      intro hw_H
      exact hP none w hw_H
    · rintro ⟨W, hW, hbot⟩
      have hchain : ∀ (rest : List (SimNT T N)) (_ : rest ∈ sufs) (w₂ : List T),
          (rest = [] → w₂ = []) →
          (∀ s₂ rest', rest = s₂ :: rest' →
            H.Derives [.nonterminal (some (s₂, rest'))] (w₂.map Symbol.terminal)) →
          ∀ (s : SimNT T N) (w₁ : List T),
            (botGrammar G u).Derives [.nonterminal s] (w₁.map Symbol.terminal) →
            H.Derives [.nonterminal (some (s, rest))] ((w₁ ++ w₂).map Symbol.terminal) := by
        intro rest hrest w₂ hcontNil hcontCons
        let Pc : SimNT T N → List T → Prop := fun s w₁ =>
          H.Derives [.nonterminal (some (s, rest))] ((w₁ ++ w₂).map Symbol.terminal)
        refine cf_derives_terminal_ind (botGrammar G u) (botGrammar_isContextFree G u) Pc ?_
        intro r₀ hr₀ s hl₀ subs hlen hmatch
        rw [botGrammar_rules] at hr₀
        rcases bot_rule_right_linear_cases hlc hr₀ with ⟨s₁, x, hl₁, hrhs₁⟩ |
          ⟨s₁, s', x, hl₁, hrhs₁⟩
        · have hs : s = s₁ := Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hl₁)).1
          subst hs
          dsimp only [Pc]
          rw [subs_flatten_terminals (P := Pc) hrhs₁ hlen hmatch]
          cases rest with
          | nil =>
            have hw₂ : w₂ = [] := hcontNil rfl
            subst hw₂
            simp only [List.append_nil]
            exact (GeneralGrammar.Derives.refl _ _).tail (GeneralGrammar.produces_iff.mpr
              ⟨_, hmem_contNil hr₀ hl₁ hrhs₁,
                GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩)
          | cons s₂ rest' =>
            have hcont := hcontCons s₂ rest' rfl
            have hprod : H.Produces [.nonterminal (some (s, s₂ :: rest'))]
                (x.map Symbol.terminal ++ [.nonterminal (some (s₂, rest'))]) :=
              GeneralGrammar.produces_iff.mpr
                ⟨_, hmem_contCons hr₀ hrest hl₁ hrhs₁,
                  GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
            rw [List.map_append]
            exact hprod.head (hcont.append_left (x.map Symbol.terminal))
        · have hs : s = s₁ := Symbol.nonterminal.inj (List.cons.inj (hl₀.symm.trans hl₁)).1
          subst hs
          rcases subs_flatten_rightLinear (P := Pc) hrhs₁ hlen hmatch with ⟨w', hflat, hder'⟩
          dsimp only [Pc] at hder' ⊢
          rw [hflat, List.append_assoc, List.map_append]
          have hprod : H.Produces [.nonterminal (some (s, rest))]
              (x.map Symbol.terminal ++ [.nonterminal (some (s', rest))]) :=
            GeneralGrammar.produces_iff.mpr
              ⟨_, hmem_step hr₀ hrest hl₁ hrhs₁,
                GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
          exact hprod.head (hder'.append_left (x.map Symbol.terminal))
      have hfold : ∀ (U : List (SimNT T N)) (_ : U ∈ sufs) (s : SimNT T N)
          (rest : List (SimNT T N)), U = s :: rest → ∀ x : List T,
          (botGrammar G u).Derives (U.map Symbol.nonterminal) (x.map Symbol.terminal) →
          H.Derives [.nonterminal (some (s, rest))] (x.map Symbol.terminal) := by
        intro U
        induction U with
        | nil => intro _ _ _ h; cases h
        | cons a as ih =>
          intro hU s rest heq x hder
          rcases List.cons.inj heq.symm with ⟨rfl, rfl⟩
          rcases (cf_derives_list_nt_iff (botGrammar_isContextFree G u) (s :: rest) x).mp hder
            with ⟨ws, hlen, rfl, hall⟩
          cases ws with
          | nil => simp at hlen
          | cons w₁ ws' =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            have hw₁ : (botGrammar G u).Derives [.nonterminal s] (w₁.map Symbol.terminal) := by
              simpa using hall 0 (Nat.zero_lt_succ _)
            cases rest with
            | nil =>
              have hws' : ws' = [] := List.eq_nil_of_length_eq_zero hlen
              subst hws'
              simpa using hchain [] (htail_sufs hU) [] (fun _ => rfl) (fun _ _ h => by cases h)
                s w₁ hw₁
            | cons s₂ rest' =>
              have hrest_bot : (botGrammar G u).Derives ((s₂ :: rest').map Symbol.nonterminal)
                  (ws'.flatten.map Symbol.terminal) :=
                (cf_derives_list_nt_iff (botGrammar_isContextFree G u) _ _).mpr
                  ⟨ws', hlen, rfl, fun j hj => by simpa using hall (j + 1) (Nat.succ_lt_succ hj)⟩
              have hrest_H := ih (htail_sufs hU) s₂ rest' rfl ws'.flatten hrest_bot
              simpa [List.flatten_cons] using hchain (s₂ :: rest') (htail_sufs hU) ws'.flatten
                (fun h => by cases h)
                (fun s₂' rest'' heq' => by
                  rcases List.cons.inj heq' with ⟨rfl, rfl⟩; exact hrest_H)
                s w₁ hw₁
      cases W with
      | nil =>
        have hlen := (mem_reachableBotWords_iff.mp hW).1
        simp at hlen
      | cons s rest =>
        have hstart : H.Produces [.nonterminal none] [.nonterminal (some (s, rest))] :=
          GeneralGrammar.produces_iff.mpr
            ⟨_, hmem_start hW, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
        exact hstart.head (hfold (s :: rest) (hmem_sufs_of_reach _ hW) s rest rfl w hbot)
  rw [← hlang]
  exact hH_rl.isRegular_language

end Papers.arxiv_2409_06972
