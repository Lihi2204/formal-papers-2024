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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Kuroda Normal Form and Lemma 1

This module proves that every general (type-0) grammar can be converted to Kuroda normal form
(KNF) preserving noncontractingness (as propagating KNF) and context-freeness (as context-free
KNF), and deduces Lemma 1 of `arXiv:2409.06972v1`.

## Main results

* `exists_knf_of_generalGrammar`: every general grammar has an equivalent KNF grammar, preserving
  noncontractingness (as propagating KNF) and context-freeness (as CF KNF).
* `lemma1_re_iff_linearCore`: `L` is recursively enumerable iff `L = L(G)`
  for a linear core general grammar `G`.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

variable {T : Type u}

/-! ### Auxiliary predicates for the KNF pipeline -/

private def isPureNT {N : Type v} (s : List (Symbol T N)) : Prop :=
  ∀ sym ∈ s, ∃ A : N, sym = .nonterminal A

private def IsPreKNF {N : Type v} (G : GeneralGrammar T N) : Prop :=
  ∀ r ∈ G.rules,
    (isPureNT r.lhs ∧ isPureNT r.rhs ∧ r.lhs.length ≤ r.rhs.length) ∨
    (∃ (A : N) (a : T), r.lhs = [.nonterminal A] ∧ r.rhs = [.terminal a]) ∨
    (∃ A : N, r.lhs = [.nonterminal A] ∧ r.rhs = [])

private def terminalsOfList {N : Type v} (s : List (Symbol T N)) : List T :=
  s.filterMap fun sym =>
    match sym with
    | .terminal a => some a
    | .nonterminal _ => none

private theorem mem_terminalsOfList {N : Type v} {s : List (Symbol T N)} {a : T} :
    a ∈ terminalsOfList s ↔ Symbol.terminal a ∈ s := by
  simp only [terminalsOfList, List.mem_filterMap]
  constructor
  · rintro ⟨sym, hsym, heq⟩
    cases sym with
    | terminal b =>
      simp only [Option.some.injEq] at heq
      rwa [← heq]
    | nonterminal _ => cases heq
  · intro ha
    exact ⟨.terminal a, ha, rfl⟩

private noncomputable def activeT {N : Type v} (G : GeneralGrammar T N) : Finset T := by
  classical
  exact G.rules.biUnion fun r =>
    (terminalsOfList r.lhs).toFinset ∪ (terminalsOfList r.rhs).toFinset

private theorem mem_activeT_of_derives {N : Type v} {G : GeneralGrammar T N}
    {u v : List (Symbol T N)} (hder : G.Derives u v) :
    ∀ a : T, Symbol.terminal a ∈ v → Symbol.terminal a ∈ u ∨ a ∈ activeT G := by
  classical
  have h' := GeneralGrammar.derives_iff.mp hder
  clear hder
  induction h' with
  | refl => intro a ha; exact Or.inl ha
  | tail _ hstep ih =>
    intro a ha
    rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
    rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact ih a (by simp [ha])
    · right
      simp only [activeT, Finset.mem_biUnion, Finset.mem_union, List.mem_toFinset,
        mem_terminalsOfList]
      exact ⟨r, hr, Or.inr ha⟩
    · exact ih a (by simp [ha])

/-! ### Stage 1: Separate terminals from nonterminal rules -/

private def liftSym {N : Type v} : Symbol T N → Symbol T (N ⊕ T)
  | .terminal a => .nonterminal (.inr a)
  | .nonterminal A => .nonterminal (.inl A)

private def projSym {N : Type v} : Symbol T (N ⊕ T) → Symbol T N
  | .terminal a => .terminal a
  | .nonterminal (.inl A) => .nonterminal A
  | .nonterminal (.inr a) => .terminal a

private theorem proj_liftSym {N : Type v} (s : Symbol T N) : projSym (liftSym s) = s := by
  cases s <;> rfl

private theorem stage1_terminalSeparated {N : Type v} (G : GeneralGrammar T N) :
    ∃ (G₁ : GeneralGrammar T (N ⊕ T)),
      G₁.language = G.language ∧
      (∀ r ∈ G₁.rules,
        (isPureNT r.lhs ∧ isPureNT r.rhs) ∨
        (∃ (A : N ⊕ T) (a : T), r.lhs = [.nonterminal A] ∧ r.rhs = [.terminal a])) ∧
      (G.IsNoncontracting → G₁.IsNoncontracting) ∧
      (G.IsContextFree → G₁.IsContextFree) := by
  classical
  let liftedRules : Finset (GeneralRule T (N ⊕ T)) :=
    G.rules.image fun r =>
      { lhs := r.lhs.map liftSym
        rhs := r.rhs.map liftSym
        lhs_has_nonterminal := by
          rcases r.lhs_has_nonterminal with ⟨A, hA⟩
          exact ⟨.inl A, List.mem_map.mpr ⟨.nonterminal A, hA, rfl⟩⟩ }
  let termRules : Finset (GeneralRule T (N ⊕ T)) :=
    (activeT G).image fun a =>
      { lhs := [.nonterminal (.inr a)]
        rhs := [.terminal a]
        lhs_has_nonterminal := ⟨.inr a, by simp⟩ }
  let G₁ : GeneralGrammar T (N ⊕ T) := ⟨.inl G.initial, liftedRules ∪ termRules⟩
  have hproj_derives : ∀ u v, G₁.Derives u v → G.Derives (u.map projSym) (v.map projSym) := by
    intro u v h
    have h' := GeneralGrammar.derives_iff.mp h
    clear h
    induction h' with
    | refl => exact .refl _ _
    | tail _ hstep ih =>
      rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
      rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
      simp only [G₁, liftedRules, termRules, Finset.mem_union, Finset.mem_image] at hr
      rcases hr with ⟨r₀, hr₀, rfl⟩ | ⟨a, _, rfl⟩
      · have hL : (r₀.lhs.map liftSym).map projSym = r₀.lhs := by
          simp [List.map_map, Function.comp_def, proj_liftSym]
        have hR : (r₀.rhs.map liftSym).map projSym = r₀.rhs := by
          simp [List.map_map, Function.comp_def, proj_liftSym]
        refine ih.tail (GeneralGrammar.produces_iff.mpr
          ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨p.map projSym, q.map projSym, ?_, ?_⟩⟩)
        · simp [List.map_append, hL]
        · simp [List.map_append, hR]
      · simpa [List.map_append, projSym] using ih
  have hlift_derives : ∀ u v, G.Derives u v → G₁.Derives (u.map liftSym) (v.map liftSym) := by
    intro u v h
    have h' := GeneralGrammar.derives_iff.mp h
    clear h
    induction h' with
    | refl => exact .refl _ _
    | tail _ hstep ih =>
      rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
      rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
      refine ih.tail (GeneralGrammar.produces_iff.mpr
        ⟨⟨r.lhs.map liftSym, r.rhs.map liftSym, ?_⟩, ?_,
          GeneralRule.rewrites_iff.mpr ⟨p.map liftSym, q.map liftSym,
            by simp [List.map_append], by simp [List.map_append]⟩⟩)
      · rcases r.lhs_has_nonterminal with ⟨A, hA⟩
        exact ⟨.inl A, List.mem_map.mpr ⟨.nonterminal A, hA, rfl⟩⟩
      · simp only [G₁, liftedRules, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨r, hr, rfl⟩
  have hterm_derives : ∀ w : List T, (∀ a ∈ w, a ∈ activeT G) →
      G₁.Derives (w.map (fun a => Symbol.nonterminal (.inr a))) (w.map Symbol.terminal) := by
    intro w hw
    induction w with
    | nil => exact .refl _ _
    | cons a ws ih =>
      have h1 : G₁.Produces [.nonterminal (.inr a)] [.terminal a] := by
        refine GeneralGrammar.produces_iff.mpr
          ⟨⟨[.nonterminal (.inr a)], [.terminal a], ⟨.inr a, by simp⟩⟩, ?_,
            GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
        simp only [G₁, termRules, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨a, hw a (by simp), rfl⟩
      exact h1.derives.append (ih (fun b hb => hw b (by simp [hb])))
  refine ⟨G₁, ?_, ?_, ?_, ?_⟩
  · ext w
    rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mem_language_iff]
    constructor
    · intro h
      have hp := hproj_derives _ _ h
      simpa [G₁, projSym, List.map_map, Function.comp_def] using hp
    · intro h
      have hl := hlift_derives _ _ h
      have hact : ∀ a ∈ w, a ∈ activeT G := by
        intro a ha
        rcases mem_activeT_of_derives h a (List.mem_map_of_mem ha) with hmem | hmem
        · simp at hmem
        · exact hmem
      have hl' : G₁.Derives [.nonterminal (.inl G.initial)]
          (w.map fun a => Symbol.nonterminal (.inr a)) := by
        simpa [liftSym, List.map_map, Function.comp_def] using hl
      exact hl'.trans (hterm_derives w hact)
  · intro r hr
    simp only [G₁, liftedRules, termRules, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with ⟨r₀, _, rfl⟩ | ⟨a, _, rfl⟩
    · refine Or.inl ⟨?_, ?_⟩
      · intro sym hsym
        rcases List.mem_map.mp hsym with ⟨s, _, rfl⟩
        cases s with
        | terminal a => exact ⟨.inr a, rfl⟩
        | nonterminal A => exact ⟨.inl A, rfl⟩
      · intro sym hsym
        rcases List.mem_map.mp hsym with ⟨s, _, rfl⟩
        cases s with
        | terminal a => exact ⟨.inr a, rfl⟩
        | nonterminal A => exact ⟨.inl A, rfl⟩
    · exact Or.inr ⟨.inr a, a, rfl, rfl⟩
  · intro hnc
    rw [GeneralGrammar.isNoncontracting_iff] at hnc ⊢
    intro r hr
    simp only [G₁, liftedRules, termRules, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with ⟨r₀, hr₀, rfl⟩ | ⟨a, _, rfl⟩
    · rw [GeneralRule.isNoncontracting_iff]
      simpa using GeneralRule.isNoncontracting_iff.mp (hnc r₀ hr₀)
    · exact GeneralRule.isNoncontracting_iff.mpr le_rfl
  · intro hcf
    rw [GeneralGrammar.isContextFree_iff] at hcf ⊢
    intro r hr
    simp only [G₁, liftedRules, termRules, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with ⟨r₀, hr₀, rfl⟩ | ⟨a, _, rfl⟩
    · rcases GeneralRule.isContextFree_iff.mp (hcf r₀ hr₀) with ⟨A, hl⟩
      exact GeneralRule.isContextFree_iff.mpr ⟨.inl A, by simp [hl, liftSym]⟩
    · exact GeneralRule.isContextFree_iff.mpr ⟨.inr a, rfl⟩

/-! ### Stage 2: Pad short right-hand sides (`2 ≤ |lhs|` and `|rhs| < |lhs|`) -/

private theorem stage2_preKNF {N : Type v} (G : GeneralGrammar T N)
    (hsep : ∀ r ∈ G.rules,
      (isPureNT r.lhs ∧ isPureNT r.rhs) ∨
      (∃ (A : N) (a : T), r.lhs = [.nonterminal A] ∧ r.rhs = [.terminal a])) :
    ∃ (N₂ : Type v) (G₂ : GeneralGrammar T N₂),
      G₂.language = G.language ∧
      IsPreKNF G₂ ∧
      (G.IsNoncontracting → G₂.IsNoncontracting ∧ G₂.IsPropagating) ∧
      (G.IsContextFree → G₂.IsContextFree) := by
  classical
  by_cases hnc : G.IsNoncontracting
  · refine ⟨N, G, rfl, ?_, fun _ => ⟨hnc, ?_⟩, id⟩
    · intro r hr
      rcases hsep r hr with ⟨hpl, hpr⟩ | hterm
      · exact Or.inl ⟨hpl, hpr, GeneralRule.isNoncontracting_iff.mp
          ((GeneralGrammar.isNoncontracting_iff.mp hnc) r hr)⟩
      · exact Or.inr (Or.inl hterm)
    · rw [GeneralGrammar.isPropagating_iff]
      intro r hr
      rw [GeneralRule.isPropagating_iff]
      intro hnil
      have hlen := GeneralRule.isNoncontracting_iff.mp
        ((GeneralGrammar.isNoncontracting_iff.mp hnc) r hr)
      rw [hnil, List.length_nil] at hlen
      rcases r.lhs_has_nonterminal with ⟨A, hA⟩
      have hpos := List.length_pos_of_mem hA
      omega
  · let eraseRule : GeneralRule T (Option N) :=
      { lhs := [.nonterminal none]
        rhs := []
        lhs_has_nonterminal := ⟨none, by simp⟩ }
    let padRule : GeneralRule T N → GeneralRule T (Option N) := fun r =>
      if 2 ≤ r.lhs.length ∧ r.rhs.length < r.lhs.length then
        { lhs := r.lhs.map (mapSymbolNT some)
          rhs := r.rhs.map (mapSymbolNT some) ++
            List.replicate (r.lhs.length - r.rhs.length) (.nonterminal none)
          lhs_has_nonterminal := by
            rcases r.lhs_has_nonterminal with ⟨A, hA⟩
            exact ⟨some A, List.mem_map.mpr ⟨.nonterminal A, hA, mapSymbolNT_nonterminal some A⟩⟩ }
      else
        r.mapNT some
    let G₂ : GeneralGrammar T (Option N) :=
      ⟨some G.initial, insert eraseRule (G.rules.image padRule)⟩
    let strip : List (Symbol T (Option N)) → List (Symbol T (Option N)) :=
      List.filter fun s => decide (s ≠ .nonterminal none)
    have hlang : G₂.language = G.language := by
      ext w
      rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mem_language_iff]
      constructor
      · intro hder
        have hproj : ∀ u v, G₂.Derives u v → (G.mapNT some).Derives (strip u) (strip v) := by
          intro u v h
          have h' := GeneralGrammar.derives_iff.mp h
          clear h
          induction h' with
          | refl => exact .refl _ _
          | tail _ hstep ih =>
            rcases GeneralGrammar.produces_iff.mp hstep with ⟨r', hr', hrw⟩
            rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
            simp only [G₂, Finset.mem_insert, Finset.mem_image] at hr'
            rcases hr' with rfl | ⟨r, hr, rfl⟩
            · have hst : strip (p ++ eraseRule.lhs ++ q) = strip (p ++ eraseRule.rhs ++ q) := by
                simp [strip, eraseRule]
              rwa [← hst]
            · have h1 : ∀ s : List (Symbol T N),
                  strip (s.map (mapSymbolNT some)) = s.map (mapSymbolNT some) := by
                intro s
                simp only [strip, List.filter_eq_self, List.mem_map, decide_eq_true_eq]
                rintro sym ⟨sym₀, _, rfl⟩
                cases sym₀ <;> simp
              have hr_strip : strip (padRule r).lhs = (r.mapNT some).lhs ∧
                  strip (padRule r).rhs = (r.mapNT some).rhs := by
                by_cases hc : 2 ≤ r.lhs.length ∧ r.rhs.length < r.lhs.length
                · simp only [padRule, hc, and_self, ↓reduceIte]
                  refine ⟨by rw [GeneralRule.mapNT_lhs]; exact h1 r.lhs, ?_⟩
                  have happ : strip (r.rhs.map (mapSymbolNT some) ++
                      List.replicate (r.lhs.length - r.rhs.length) (.nonterminal none)) =
                      strip (r.rhs.map (mapSymbolNT some)) ++
                        strip (List.replicate (r.lhs.length - r.rhs.length) (.nonterminal none)) :=
                    List.filter_append ..
                  rw [happ, h1 r.rhs, GeneralRule.mapNT_rhs]
                  simp [strip]
                · simp only [padRule, hc, ↓reduceIte, GeneralRule.mapNT_lhs, GeneralRule.mapNT_rhs]
                  exact ⟨h1 r.lhs, h1 r.rhs⟩
              refine ih.tail (GeneralGrammar.produces_iff.mpr
                ⟨r.mapNT some, GeneralGrammar.mem_mapNT_rules.mpr ⟨r, hr, rfl⟩,
                  GeneralRule.rewrites_iff.mpr ⟨strip p, strip q, ?_, ?_⟩⟩)
              · simp only [strip, List.filter_append] at hr_strip ⊢
                rw [hr_strip.1]
              · simp only [strip, List.filter_append] at hr_strip ⊢
                rw [hr_strip.2]
        have hmap := hproj _ _ hder
        have hs1 : strip [.nonterminal (some G.initial)] = [.nonterminal (some G.initial)] := by
          simp [strip]
        have hs2 : strip (w.map Symbol.terminal) = w.map Symbol.terminal := by
          simp only [strip, List.filter_eq_self, List.mem_map, decide_eq_true_eq]
          rintro s ⟨a, _, rfl⟩; simp
        rw [hs1, hs2] at hmap
        have hw : w ∈ (G.mapNT some).language := by
          rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mapNT_initial]
          exact hmap
        rw [GeneralGrammar.language_mapNT (G := G) (Option.some_injective _),
          GeneralGrammar.mem_language_iff] at hw
        exact hw
      · intro hder
        have herase_rep : ∀ m, G₂.Derives (List.replicate m (.nonterminal none)) [] := by
          intro m
          induction m with
          | zero => exact .refl _ _
          | succ m' ihm =>
            have h1 : G₂.Produces (.nonterminal none :: List.replicate m' (.nonterminal none))
                (List.replicate m' (.nonterminal none)) :=
              GeneralGrammar.produces_iff.mpr
                ⟨eraseRule, Finset.mem_insert_self _ _,
                  GeneralRule.rewrites_iff.mpr ⟨[], List.replicate m' (.nonterminal none),
                    by simp [eraseRule], by simp [eraseRule]⟩⟩
            simpa [List.replicate_succ] using h1.head ihm
        have hsim : ∀ u v, (G.mapNT some).Derives u v → G₂.Derives u v := by
          intro u v h
          have h' := GeneralGrammar.derives_iff.mp h
          clear h
          induction h' with
          | refl => exact .refl _ _
          | tail _ hstep ih =>
            rcases GeneralGrammar.produces_iff.mp hstep with ⟨r', hr', hrw⟩
            rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
            rcases GeneralGrammar.mem_mapNT_rules.mp hr' with ⟨r, hr, rfl⟩
            by_cases hc : 2 ≤ r.lhs.length ∧ r.rhs.length < r.lhs.length
            · have h1 : G₂.Produces (p ++ (r.mapNT some).lhs ++ q)
                  (p ++ ((r.mapNT some).rhs ++
                    List.replicate (r.lhs.length - r.rhs.length) (.nonterminal none)) ++ q) :=
                GeneralGrammar.produces_iff.mpr
                  ⟨padRule r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr),
                    GeneralRule.rewrites_iff.mpr
                      ⟨p, q, by simp [padRule, hc], by simp [padRule, hc]⟩⟩
              have h2 : G₂.Derives
                  (p ++ ((r.mapNT some).rhs ++
                    List.replicate (r.lhs.length - r.rhs.length) (.nonterminal none)) ++ q)
                  (p ++ (r.mapNT some).rhs ++ q) := by
                have hmid :=
                  (herase_rep (r.lhs.length - r.rhs.length)).append_left (p ++ (r.mapNT some).rhs)
                simpa [List.append_assoc] using hmid.append_right q
              exact ih.trans (h1.head h2)
            · exact ih.tail (GeneralGrammar.produces_iff.mpr
                ⟨padRule r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr),
                  GeneralRule.rewrites_iff.mpr
                    ⟨p, q, by simp [padRule, hc], by simp [padRule, hc]⟩⟩)
        have hmap : (G.mapNT some).Derives [.nonterminal (some G.initial)]
            (w.map Symbol.terminal) := by
          have := hder.mapNT some
          simpa [List.map_map, Function.comp_def] using this
        exact hsim _ _ hmap
    have hpre : IsPreKNF G₂ := by
      intro r' hr'
      simp only [G₂, Finset.mem_insert, Finset.mem_image] at hr'
      rcases hr' with rfl | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr ⟨none, rfl, rfl⟩)
      · rcases hsep r hr with ⟨hpl, hpr⟩ | ⟨A, a, hl, hrhs⟩
        · by_cases hc : 2 ≤ r.lhs.length ∧ r.rhs.length < r.lhs.length
          · simp only [padRule, hc, and_self, ↓reduceIte]
            refine Or.inl ⟨?_, ?_, ?_⟩
            · intro sym hsym
              rcases List.mem_map.mp hsym with ⟨s, hs, rfl⟩
              rcases hpl s hs with ⟨A, rfl⟩
              exact ⟨some A, mapSymbolNT_nonterminal some A⟩
            · intro sym hsym
              simp only [List.mem_append, List.mem_map, List.mem_replicate] at hsym
              rcases hsym with ⟨s, hs, rfl⟩ | ⟨_, rfl⟩
              · rcases hpr s hs with ⟨A, rfl⟩
                exact ⟨some A, mapSymbolNT_nonterminal some A⟩
              · exact ⟨none, rfl⟩
            · simp; omega
          · simp only [padRule, hc, ↓reduceIte]
            by_cases hlen : r.lhs.length ≤ r.rhs.length
            · refine Or.inl ⟨?_, ?_, by simpa using hlen⟩
              · intro sym hsym
                rw [GeneralRule.mapNT_lhs] at hsym
                rcases List.mem_map.mp hsym with ⟨s, hs, rfl⟩
                rcases hpl s hs with ⟨A, rfl⟩
                exact ⟨some A, mapSymbolNT_nonterminal some A⟩
              · intro sym hsym
                rw [GeneralRule.mapNT_rhs] at hsym
                rcases List.mem_map.mp hsym with ⟨s, hs, rfl⟩
                rcases hpr s hs with ⟨A, rfl⟩
                exact ⟨some A, mapSymbolNT_nonterminal some A⟩
            · rcases r.lhs_has_nonterminal with ⟨A, hA⟩
              have hl1 : r.lhs.length = 1 := by
                have hpos := List.length_pos_of_mem hA
                omega
              have hr0 : r.rhs = [] := List.eq_nil_of_length_eq_zero (by omega)
              cases hle : r.lhs with
              | nil => simp [hle] at hl1
              | cons s ss =>
                have hss_len : ss.length = 0 := by
                  have := congrArg List.length hle
                  simp only [List.length_cons] at this
                  omega
                have hss : ss = [] := List.eq_nil_of_length_eq_zero hss_len
                subst hss
                rcases hpl s (by simp [hle]) with ⟨A', rfl⟩
                exact Or.inr (Or.inr ⟨some A', by simp [hle], by simp [hr0]⟩)
        · have hnot : ¬ (2 ≤ r.lhs.length ∧ r.rhs.length < r.lhs.length) := by simp [hl]
          simp only [padRule, hnot, ↓reduceIte]
          exact Or.inr (Or.inl ⟨some A, a, by simp [hl], by simp [hrhs]⟩)
    refine ⟨Option N, G₂, hlang, hpre, fun hnc' => (hnc hnc').elim, ?_⟩
    intro hcf
    rw [GeneralGrammar.isContextFree_iff] at hcf ⊢
    intro r' hr'
    simp only [G₂, Finset.mem_insert, Finset.mem_image] at hr'
    rcases hr' with rfl | ⟨r, hr, rfl⟩
    · exact GeneralRule.isContextFree_iff.mpr ⟨none, rfl⟩
    · rcases GeneralRule.isContextFree_iff.mp (hcf r hr) with ⟨A, hl⟩
      have hnot : ¬ (2 ≤ r.lhs.length ∧ r.rhs.length < r.lhs.length) := by simp [hl]
      simp only [padRule, hnot, ↓reduceIte]
      exact GeneralRule.isContextFree_iff.mpr ⟨some A, by simp [hl]⟩

/-! ### Stage 3: Reduce rules with `|lhs| ≥ 3` via `GoodChunk` -/

private inductive GoodChunk {N : Type v} (A₁ A₂ B₁ B₂ : N) :
    List (Symbol T (N ⊕ Fin 3)) → List (Symbol T N) → Prop
  | nil : GoodChunk A₁ A₂ B₁ B₂ [] []
  | term (a : T) {u v} :
      GoodChunk A₁ A₂ B₁ B₂ u v → GoodChunk A₁ A₂ B₁ B₂ (.terminal a :: u) (.terminal a :: v)
  | orig (A : N) {u v} :
      GoodChunk A₁ A₂ B₁ B₂ u v →
      GoodChunk A₁ A₂ B₁ B₂ (.nonterminal (.inl A) :: u) (.nonterminal A :: v)
  | uv {u v} :
      GoodChunk A₁ A₂ B₁ B₂ u v →
      GoodChunk A₁ A₂ B₁ B₂
        (.nonterminal (.inr 0) :: .nonterminal (.inr 1) :: u)
        (.nonterminal A₁ :: .nonterminal A₂ :: v)
  | uw {u v} :
      GoodChunk A₁ A₂ B₁ B₂ u v →
      GoodChunk A₁ A₂ B₁ B₂
        (.nonterminal (.inr 0) :: .nonterminal (.inr 2) :: u)
        (.nonterminal B₁ :: .nonterminal B₂ :: v)

private theorem GoodChunk.append {N : Type v} {A₁ A₂ B₁ B₂ : N}
    {u₁ u₂ : List (Symbol T (N ⊕ Fin 3))} {v₁ v₂ : List (Symbol T N)}
    (h₁ : GoodChunk A₁ A₂ B₁ B₂ u₁ v₁) (h₂ : GoodChunk A₁ A₂ B₁ B₂ u₂ v₂) :
    GoodChunk A₁ A₂ B₁ B₂ (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | term a _ ih => exact .term a ih
  | orig A _ ih => exact .orig A ih
  | uv _ ih => exact .uv ih
  | uw _ ih => exact .uw ih

private theorem goodChunk_map_inl {N : Type v} {A₁ A₂ B₁ B₂ : N} (s : List (Symbol T N)) :
    GoodChunk A₁ A₂ B₁ B₂ (s.map (mapSymbolNT .inl)) s := by
  induction s with
  | nil => exact .nil
  | cons sym rest ih =>
    cases sym with
    | terminal a => simpa only [List.map_cons, mapSymbolNT_terminal] using GoodChunk.term a ih
    | nonterminal A =>
      simpa only [List.map_cons, mapSymbolNT_nonterminal] using GoodChunk.orig A ih

private theorem goodChunk_split_head {N : Type v} {A₁ A₂ B₁ B₂ : N}
    (u v : List (Symbol T (N ⊕ Fin 3))) {w : List (Symbol T N)}
    (h : GoodChunk A₁ A₂ B₁ B₂ (u ++ v) w)
    (hhd : ∀ hd tl, v = hd :: tl → hd ≠ .nonterminal (.inr 1) ∧ hd ≠ .nonterminal (.inr 2)) :
    ∃ wu wv, GoodChunk A₁ A₂ B₁ B₂ u wu ∧ GoodChunk A₁ A₂ B₁ B₂ v wv ∧ w = wu ++ wv := by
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
      | orig A hrest =>
        simp only [List.cons_append, List.cons.injEq] at hs_eq
        rcases hs_eq with ⟨rfl, rfl⟩
        rcases ih xs.length (by simp [← hn]) xs v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
        exact ⟨.nonterminal A :: wu, wv, .orig A h1, h2, rfl⟩
      | uv hrest =>
        cases xs with
        | nil =>
          exfalso
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs_eq
          exact (hhd (.nonterminal (.inr 1)) _ hs_eq.2).1 rfl
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hs_eq
          rcases hs_eq with ⟨rfl, rfl, rfl⟩
          rcases ih ys.length (by simp [← hn]; omega) ys v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
          exact ⟨.nonterminal A₁ :: .nonterminal A₂ :: wu, wv, .uv h1, h2, rfl⟩
      | uw hrest =>
        cases xs with
        | nil =>
          exfalso
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs_eq
          exact (hhd (.nonterminal (.inr 2)) _ hs_eq.2).2 rfl
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hs_eq
          rcases hs_eq with ⟨rfl, rfl, rfl⟩
          rcases ih ys.length (by simp [← hn]; omega) ys v hrest hhd rfl with ⟨wu, wv, h1, h2, rfl⟩
          exact ⟨.nonterminal B₁ :: .nonterminal B₂ :: wu, wv, .uw h1, h2, rfl⟩

private theorem goodChunk_uniq_inl {N : Type v} {A₁ A₂ B₁ B₂ : N}
    (s₀ : List (Symbol T N)) (q₀ : List (Symbol T (N ⊕ Fin 3))) {w : List (Symbol T N)}
    (h : GoodChunk A₁ A₂ B₁ B₂ (s₀.map (mapSymbolNT .inl) ++ q₀) w) :
    ∃ wq, GoodChunk A₁ A₂ B₁ B₂ q₀ wq ∧ w = s₀ ++ wq := by
  induction s₀ generalizing w with
  | nil => exact ⟨w, by simpa using h, rfl⟩
  | cons sym rest ih =>
    cases sym with
    | terminal a =>
      simp only [List.map_cons, mapSymbolNT_terminal, List.cons_append] at h
      cases h with
      | term _ hrest =>
        rcases ih hrest with ⟨wq, hq, rfl⟩
        exact ⟨wq, hq, rfl⟩
    | nonterminal A =>
      simp only [List.map_cons, mapSymbolNT_nonterminal, List.cons_append] at h
      cases h with
      | orig _ hrest =>
        rcases ih hrest with ⟨wq, hq, rfl⟩
        exact ⟨wq, hq, rfl⟩

private theorem goodChunk_split_inl {N : Type v} {A₁ A₂ B₁ B₂ : N}
    (p q : List (Symbol T (N ⊕ Fin 3))) (s : List (Symbol T N)) (hs : s ≠ [])
    {v : List (Symbol T N)}
    (h : GoodChunk A₁ A₂ B₁ B₂ (p ++ s.map (mapSymbolNT .inl) ++ q) v) :
    ∃ vp vq, GoodChunk A₁ A₂ B₁ B₂ p vp ∧ GoodChunk A₁ A₂ B₁ B₂ q vq ∧ v = vp ++ s ++ vq := by
  rw [List.append_assoc] at h
  have hhd : ∀ hd tl, s.map (mapSymbolNT .inl) ++ q = hd :: tl →
      hd ≠ .nonterminal (.inr 1) ∧ hd ≠ .nonterminal (.inr 2) := by
    intro hd tl heq
    cases s with
    | nil => exact (hs rfl).elim
    | cons sym rest =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      cases sym <;> simp
  rcases goodChunk_split_head p (s.map (mapSymbolNT .inl) ++ q) h hhd with
    ⟨vp, vrest, hp, hrest, rfl⟩
  rcases goodChunk_uniq_inl s q hrest with ⟨vq, hq, rfl⟩
  exact ⟨vp, vq, hp, hq, by simp [List.append_assoc]⟩

private theorem goodChunk_split_inr0 {N : Type v} {A₁ A₂ B₁ B₂ : N}
    (p q : List (Symbol T (N ⊕ Fin 3))) {v : List (Symbol T N)}
    (h : GoodChunk A₁ A₂ B₁ B₂ (p ++ [.nonterminal (.inr 0), .nonterminal (.inr 2)] ++ q) v) :
    ∃ vp vq, GoodChunk A₁ A₂ B₁ B₂ p vp ∧ GoodChunk A₁ A₂ B₁ B₂ q vq ∧
      v = vp ++ [.nonterminal B₁, .nonterminal B₂] ++ vq := by
  rw [List.append_assoc] at h
  rcases goodChunk_split_head p ([.nonterminal (.inr 0), .nonterminal (.inr 2)] ++ q) h
    (by
      intro hd tl heq
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      simp) with
    ⟨vp, vrest, hp, hrest, rfl⟩
  cases hrest with
  | uw hq => exact ⟨vp, _, hp, hq, by simp [List.append_assoc]⟩

private theorem goodChunk_split_inr1 {N : Type v} {A₁ A₂ B₁ B₂ : N}
    (p q : List (Symbol T (N ⊕ Fin 3))) (u' : List (Symbol T N)) {v : List (Symbol T N)}
    (h : GoodChunk A₁ A₂ B₁ B₂
      (p ++ (.nonterminal (.inr 1) :: u'.map (mapSymbolNT .inl)) ++ q) v) :
    ∃ p₀ vp vq, p = p₀ ++ [.nonterminal (.inr 0)] ∧
      GoodChunk A₁ A₂ B₁ B₂ p₀ vp ∧ GoodChunk A₁ A₂ B₁ B₂ q vq ∧
      v = vp ++ ([.nonterminal A₁, .nonterminal A₂] ++ u') ++ vq := by
  have haux : ∀ (u tail : List (Symbol T (N ⊕ Fin 3))) {w : List (Symbol T N)},
      GoodChunk A₁ A₂ B₁ B₂ (u ++ .nonterminal (.inr 1) :: tail) w →
      ∃ u₀ wu wtail, u = u₀ ++ [.nonterminal (.inr 0)] ∧
        GoodChunk A₁ A₂ B₁ B₂ u₀ wu ∧ GoodChunk A₁ A₂ B₁ B₂ tail wtail ∧
        w = wu ++ [.nonterminal A₁, .nonterminal A₂] ++ wtail := by
    intro u
    induction hn : u.length using Nat.strong_induction_on generalizing u with
    | _ n ih =>
      intro tail w hgc
      cases u with
      | nil => cases hgc
      | cons x xs =>
        generalize hs_eq : (x :: xs) ++ .nonterminal (.inr 1) :: tail = s at hgc
        cases hgc with
        | nil => simp at hs_eq
        | term a hrest =>
          simp only [List.cons_append, List.cons.injEq] at hs_eq
          rcases hs_eq with ⟨rfl, rfl⟩
          rcases ih xs.length (by simp [← hn]) xs rfl tail hrest with
            ⟨u₀, wu, wt, rfl, h1, h2, rfl⟩
          exact ⟨.terminal a :: u₀, .terminal a :: wu, wt, rfl, .term a h1, h2, rfl⟩
        | orig A hrest =>
          simp only [List.cons_append, List.cons.injEq] at hs_eq
          rcases hs_eq with ⟨rfl, rfl⟩
          rcases ih xs.length (by simp [← hn]) xs rfl tail hrest with
            ⟨u₀, wu, wt, rfl, h1, h2, rfl⟩
          exact ⟨.nonterminal (.inl A) :: u₀, .nonterminal A :: wu, wt, rfl, .orig A h1, h2, rfl⟩
        | uv hrest =>
          cases xs with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs_eq
            rcases hs_eq with ⟨rfl, _, rfl⟩
            exact ⟨[], [], _, rfl, .nil, hrest, rfl⟩
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at hs_eq
            rcases hs_eq with ⟨rfl, rfl, rfl⟩
            rcases ih ys.length (by simp [← hn]; omega) ys rfl tail hrest with
              ⟨u₀, wu, wt, rfl, h1, h2, rfl⟩
            exact ⟨.nonterminal (.inr 0) :: .nonterminal (.inr 1) :: u₀,
              .nonterminal A₁ :: .nonterminal A₂ :: wu, wt, rfl, .uv h1, h2, rfl⟩
        | uw hrest =>
          cases xs with
          | nil => simp at hs_eq
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at hs_eq
            rcases hs_eq with ⟨rfl, rfl, rfl⟩
            rcases ih ys.length (by simp [← hn]; omega) ys rfl tail hrest with
              ⟨u₀, wu, wt, rfl, h1, h2, rfl⟩
            exact ⟨.nonterminal (.inr 0) :: .nonterminal (.inr 2) :: u₀,
              .nonterminal B₁ :: .nonterminal B₂ :: wu, wt, rfl, .uw h1, h2, rfl⟩
  rw [List.append_assoc, List.cons_append] at h
  rcases haux p (u'.map (mapSymbolNT .inl) ++ q) h with ⟨p₀, vp, vtail, rfl, hp₀, htail, rfl⟩
  rcases goodChunk_uniq_inl u' q htail with ⟨vq, hq, rfl⟩
  exact ⟨p₀, vp, vq, rfl, hp₀, hq, by simp [List.append_assoc]⟩

private theorem goodChunk_terminal_eq {N : Type v} {A₁ A₂ B₁ B₂ : N}
    {w : List T} {v : List (Symbol T N)}
    (h : GoodChunk A₁ A₂ B₁ B₂ (w.map Symbol.terminal) v) : v = w.map Symbol.terminal := by
  induction w generalizing v with
  | nil => cases h; rfl
  | cons a ws ih =>
    cases h with
    | term _ hrest => rw [List.map_cons, ih hrest]

private def lhsExcess {N : Type v} (G : GeneralGrammar T N) : ℕ :=
  G.rules.sum fun r => r.lhs.length - 2

private theorem sum_insert_le_nat {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (f : α → ℕ) :
    (insert a s).sum f ≤ f a + s.sum f := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.sum_insert h]

private theorem reduce_one_large_lhs {N : Type v} (G : GeneralGrammar T N)
    (hpre : IsPreKNF G) (r₀ : GeneralRule T N) (hr₀ : r₀ ∈ G.rules) (hbig : 3 ≤ r₀.lhs.length) :
    ∃ (G' : GeneralGrammar T (N ⊕ Fin 3)),
      G'.language = G.language ∧
      IsPreKNF G' ∧
      (G.IsPropagating → G'.IsPropagating) ∧
      lhsExcess G' < lhsExcess G := by
  classical
  have hr₀_pure : isPureNT r₀.lhs ∧ isPureNT r₀.rhs ∧ r₀.lhs.length ≤ r₀.rhs.length := by
    rcases hpre r₀ hr₀ with h | ⟨_, _, hl, _⟩ | ⟨_, hl, _⟩
    · exact h
    · simp [hl] at hbig
    · simp [hl] at hbig
  rcases hr₀_pure with ⟨hpl, hpr, hle⟩
  have hl_decomp : ∃ A₁ A₂ u', r₀.lhs = [.nonterminal A₁, .nonterminal A₂] ++ u' ∧
      1 ≤ u'.length := by
    match h : r₀.lhs with
    | s₁ :: s₂ :: u' =>
      rcases hpl s₁ (by simp [h]) with ⟨A₁, rfl⟩
      rcases hpl s₂ (by simp [h]) with ⟨A₂, rfl⟩
      refine ⟨A₁, A₂, u', rfl, ?_⟩
      simp [h] at hbig; omega
    | [] | [_] => simp [h] at hbig
  have hr_decomp : ∃ B₁ B₂ v', r₀.rhs = [.nonterminal B₁, .nonterminal B₂] ++ v' ∧
      1 ≤ v'.length := by
    match h : r₀.rhs with
    | s₁ :: s₂ :: v' =>
      rcases hpr s₁ (by simp [h]) with ⟨B₁, rfl⟩
      rcases hpr s₂ (by simp [h]) with ⟨B₂, rfl⟩
      refine ⟨B₁, B₂, v', rfl, ?_⟩
      simp [h] at hle; omega
    | [] | [_] => rw [h] at hle; simp only [List.length_nil, List.length_singleton] at hle; omega
  rcases hl_decomp with ⟨A₁, A₂, u', hl_eq, hu'⟩
  rcases hr_decomp with ⟨B₁, B₂, v', hr_eq, hv'⟩
  let r₁ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := [.nonterminal (.inl A₁), .nonterminal (.inl A₂)]
      rhs := [.nonterminal (.inr 0), .nonterminal (.inr 1)]
      lhs_has_nonterminal := ⟨.inl A₁, by simp⟩ }
  let r₂ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := .nonterminal (.inr 1) :: u'.map (mapSymbolNT .inl)
      rhs := .nonterminal (.inr 2) :: v'.map (mapSymbolNT .inl)
      lhs_has_nonterminal := ⟨.inr 1, by simp⟩ }
  let r₃ : GeneralRule T (N ⊕ Fin 3) :=
    { lhs := [.nonterminal (.inr 0), .nonterminal (.inr 2)]
      rhs := [.nonterminal (.inl B₁), .nonterminal (.inl B₂)]
      lhs_has_nonterminal := ⟨.inr 0, by simp⟩ }
  let oldRules : Finset (GeneralRule T (N ⊕ Fin 3)) :=
    (G.rules.erase r₀).image (GeneralRule.mapNT .inl)
  let G' : GeneralGrammar T (N ⊕ Fin 3) :=
    ⟨.inl G.initial, insert r₁ (insert r₂ (insert r₃ oldRules))⟩
  have hlang : G'.language = G.language := by
    ext w
    rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mem_language_iff]
    constructor
    · intro hder
      have hsim : ∀ s', G'.Derives [.nonterminal (.inl G.initial)] s' →
          ∃ v, GoodChunk A₁ A₂ B₁ B₂ s' v ∧ G.Derives [.nonterminal G.initial] v := by
        intro s' h
        have h' := GeneralGrammar.derives_iff.mp h
        clear h
        induction h' with
        | refl => exact ⟨[.nonterminal G.initial], .orig _ .nil, .refl _ _⟩
        | tail _ hstep ih =>
          rcases ih with ⟨v, hgc, hv⟩
          rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
          rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
          simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
          rcases hr with rfl | rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
          · have hsp := goodChunk_split_inl p q [.nonterminal A₁, .nonterminal A₂] (by simp)
              (by simpa [r₁] using hgc)
            rcases hsp with ⟨vp, vq, hp, hq, rfl⟩
            refine ⟨vp ++ [.nonterminal A₁, .nonterminal A₂] ++ vq, ?_, hv⟩
            simpa [r₁, List.append_assoc] using hp.append (.uv hq)
          · rcases goodChunk_split_inr1 p q u' (by simpa [r₂] using hgc) with
              ⟨p₀, vp, vq, rfl, hp₀, hq, rfl⟩
            refine ⟨vp ++ ([.nonterminal B₁, .nonterminal B₂] ++ v') ++ vq, ?_, ?_⟩
            · have hmid : GoodChunk A₁ A₂ B₁ B₂
                  ([.nonterminal (.inr 0), .nonterminal (.inr 2)] ++
                    v'.map (mapSymbolNT .inl) ++ q)
                  ([.nonterminal B₁, .nonterminal B₂] ++ v' ++ vq) := by
                simpa [List.append_assoc] using
                  GoodChunk.uw (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂)
                    ((goodChunk_map_inl v').append hq)
              simpa [r₂, List.append_assoc] using hp₀.append hmid
            · refine hv.tail (GeneralGrammar.produces_iff.mpr
                ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨vp, vq, by simp [hl_eq], by simp [hr_eq]⟩⟩)
          · rcases goodChunk_split_inr0 p q (by simpa [r₃] using hgc) with ⟨vp, vq, hp, hq, rfl⟩
            refine ⟨vp ++ [.nonterminal B₁, .nonterminal B₂] ++ vq, ?_, hv⟩
            simpa [r₃, List.append_assoc] using hp.append (.orig B₁ (.orig B₂ hq))
          · have hne : r'.lhs ≠ [] := by
              rcases r'.lhs_has_nonterminal with ⟨A, hA⟩
              exact List.ne_nil_of_mem hA
            rcases goodChunk_split_inl p q r'.lhs hne (by simpa [GeneralRule.mapNT_lhs] using hgc)
              with ⟨vp, vq, hp, hq, rfl⟩
            refine ⟨vp ++ r'.rhs ++ vq, ?_, ?_⟩
            · simpa [GeneralRule.mapNT_rhs, List.append_assoc] using
                hp.append ((goodChunk_map_inl r'.rhs).append hq)
            · exact hv.tail (GeneralGrammar.produces_iff.mpr
                ⟨r', hr', GeneralRule.rewrites_iff.mpr ⟨vp, vq, rfl, rfl⟩⟩)
      rcases hsim _ hder with ⟨v, hgc, hv⟩
      rwa [goodChunk_terminal_eq hgc] at hv
    · intro hder
      have hsim : ∀ u v, G.Derives u v →
          G'.Derives (u.map (mapSymbolNT .inl)) (v.map (mapSymbolNT .inl)) := by
        intro u v h
        have h' := GeneralGrammar.derives_iff.mp h
        clear h
        induction h' with
        | refl => exact .refl _ _
        | tail _ hstep ih =>
          rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
          rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
          by_cases heq : r = r₀
          · subst r
            have hs1 : G'.Produces
                (p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inl A₁), .nonterminal (.inl A₂)] ++
                    u'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)))
                (p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inr 0), .nonterminal (.inr 1)] ++
                    u'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) :=
              GeneralGrammar.produces_iff.mpr
                ⟨r₁, Finset.mem_insert_self _ _, GeneralRule.rewrites_iff.mpr
                  ⟨p.map (mapSymbolNT .inl), u'.map (mapSymbolNT .inl) ++ q.map (mapSymbolNT .inl),
                    by simp [r₁, List.append_assoc], by simp [r₁, List.append_assoc]⟩⟩
            have hs2 : G'.Produces
                (p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inr 0), .nonterminal (.inr 1)] ++
                    u'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)))
                (p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inr 0), .nonterminal (.inr 2)] ++
                    v'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) :=
              GeneralGrammar.produces_iff.mpr
                ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                  GeneralRule.rewrites_iff.mpr
                    ⟨p.map (mapSymbolNT .inl) ++ [.nonterminal (.inr 0)], q.map (mapSymbolNT .inl),
                      by simp [r₂, List.append_assoc], by simp [r₂, List.append_assoc]⟩⟩
            have hs3 : G'.Produces
                (p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inr 0), .nonterminal (.inr 2)] ++
                    v'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)))
                (p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inl B₁), .nonterminal (.inl B₂)] ++
                    v'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) :=
              GeneralGrammar.produces_iff.mpr
                ⟨r₃,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
                  GeneralRule.rewrites_iff.mpr
                    ⟨p.map (mapSymbolNT .inl),
                      v'.map (mapSymbolNT .inl) ++ q.map (mapSymbolNT .inl),
                      by simp [r₃, List.append_assoc], by simp [r₃, List.append_assoc]⟩⟩
            have hburst := hs1.head (hs2.head hs3.derives)
            have hL : (p ++ r₀.lhs ++ q).map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) =
                p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inl A₁), .nonterminal (.inl A₂)] ++
                    u'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) := by
              simp [hl_eq, List.map_append]
            have hR : (p ++ r₀.rhs ++ q).map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) =
                p.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) ++
                  ([.nonterminal (.inl B₁), .nonterminal (.inl B₂)] ++
                    v'.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3))) ++
                  q.map (mapSymbolNT (Sum.inl : N → N ⊕ Fin 3)) := by
              simp [hr_eq, List.map_append]
            rw [hL] at ih
            rw [hR]
            exact ih.trans hburst
          · refine ih.tail (GeneralGrammar.produces_iff.mpr
              ⟨r.mapNT .inl, ?_, GeneralRule.rewrites_iff.mpr
                ⟨p.map (mapSymbolNT .inl), q.map (mapSymbolNT .inl),
                  by simp [List.map_append], by simp [List.map_append]⟩⟩)
            simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            exact Or.inr (Or.inr (Or.inr ⟨r, ⟨heq, hr⟩, rfl⟩))
      simpa [G', List.map_map, Function.comp_def] using hsim _ _ hder
  have hpre' : IsPreKNF G' := by
    intro r hr
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with rfl | rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · refine Or.inl ⟨?_, ?_, by simp [r₁]⟩
      · intro s hs
        simp only [r₁, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩
      · intro s hs
        simp only [r₁, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · intro s hs
        simp only [r₂, List.mem_cons, List.mem_map] at hs
        rcases hs with rfl | ⟨sym, hsym, rfl⟩
        · exact ⟨.inr 1, rfl⟩
        · rcases hpl sym (by rw [hl_eq]; simp [hsym]) with ⟨A, rfl⟩
          exact ⟨.inl A, mapSymbolNT_nonterminal (Sum.inl : N → N ⊕ Fin 3) A⟩
      · intro s hs
        simp only [r₂, List.mem_cons, List.mem_map] at hs
        rcases hs with rfl | ⟨sym, hsym, rfl⟩
        · exact ⟨.inr 2, rfl⟩
        · rcases hpr sym (by rw [hr_eq]; simp [hsym]) with ⟨A, rfl⟩
          exact ⟨.inl A, mapSymbolNT_nonterminal (Sum.inl : N → N ⊕ Fin 3) A⟩
      · simp [r₂]; simp [hl_eq, hr_eq] at hle; omega
    · refine Or.inl ⟨?_, ?_, by simp [r₃]⟩
      · intro s hs
        simp only [r₃, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩
      · intro s hs
        simp only [r₃, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩
    · rcases hpre r' hr' with ⟨hl', hr'', hlen'⟩ | ⟨A, a, hl', hr''⟩ | ⟨A, hl', hr''⟩
      · refine Or.inl ⟨?_, ?_, by simpa using hlen'⟩
        · intro s hs
          rw [GeneralRule.mapNT_lhs] at hs
          rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
          rcases hl' sym hsym with ⟨A, rfl⟩
          exact ⟨.inl A, mapSymbolNT_nonterminal (Sum.inl : N → N ⊕ Fin 3) A⟩
        · intro s hs
          rw [GeneralRule.mapNT_rhs] at hs
          rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
          rcases hr'' sym hsym with ⟨A, rfl⟩
          exact ⟨.inl A, mapSymbolNT_nonterminal (Sum.inl : N → N ⊕ Fin 3) A⟩
      · exact Or.inr (Or.inl ⟨.inl A, a, by simp [hl'], by simp [hr'']⟩)
      · exact Or.inr (Or.inr ⟨.inl A, by simp [hl'], by simp [hr'']⟩)
  have hprop' : G.IsPropagating → G'.IsPropagating := by
    intro hp
    rw [GeneralGrammar.isPropagating_iff] at hp ⊢
    intro r hr
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with rfl | rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · exact GeneralRule.isPropagating_iff.mpr (by simp [r₁])
    · exact GeneralRule.isPropagating_iff.mpr (by simp [r₂])
    · exact GeneralRule.isPropagating_iff.mpr (by simp [r₃])
    · exact (hp r' hr').mapNT (Sum.inl : N → N ⊕ Fin 3)
  have hdec : lhsExcess G' < lhsExcess G := by
    have hsum_ins : lhsExcess G' ≤ (r₁.lhs.length - 2) + (r₂.lhs.length - 2) +
        (r₃.lhs.length - 2) + oldRules.sum (fun r => r.lhs.length - 2) := by
      unfold lhsExcess
      dsimp only [G']
      calc
        _ ≤ (r₁.lhs.length - 2) +
            (insert r₂ (insert r₃ oldRules)).sum (fun r => r.lhs.length - 2) :=
          sum_insert_le_nat ..
        _ ≤ (r₁.lhs.length - 2) + ((r₂.lhs.length - 2) +
            (insert r₃ oldRules).sum (fun r => r.lhs.length - 2)) :=
          Nat.add_le_add_left (sum_insert_le_nat ..) _
        _ ≤ (r₁.lhs.length - 2) + ((r₂.lhs.length - 2) + ((r₃.lhs.length - 2) +
            oldRules.sum (fun r => r.lhs.length - 2))) :=
          Nat.add_le_add_left (Nat.add_le_add_left (sum_insert_le_nat ..) _) _
        _ = _ := by omega
    have hold : oldRules.sum (fun r => r.lhs.length - 2) ≤
        (G.rules.erase r₀).sum (fun r => r.lhs.length - 2) := by
      calc
        oldRules.sum (fun r => r.lhs.length - 2)
            ≤ (G.rules.erase r₀).sum
                (fun r => (r.mapNT (Sum.inl : N → N ⊕ Fin 3)).lhs.length - 2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
        _ = (G.rules.erase r₀).sum (fun r => r.lhs.length - 2) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp
    have hG_split : lhsExcess G = (r₀.lhs.length - 2) +
        (G.rules.erase r₀).sum (fun r => r.lhs.length - 2) := by
      unfold lhsExcess
      rw [← Finset.add_sum_erase G.rules _ hr₀]
    have hr1_len : r₁.lhs.length - 2 = 0 := by simp [r₁]
    have hr3_len : r₃.lhs.length - 2 = 0 := by simp [r₃]
    have hr2_len : r₂.lhs.length = r₀.lhs.length - 1 := by simp [r₂, hl_eq]
    omega
  exact ⟨G', hlang, hpre', hprop', hdec⟩

private theorem stage3_lhs_le_two {N : Type} (G : GeneralGrammar T N) (hpre : IsPreKNF G) :
    ∃ (N₃ : Type) (G₃ : GeneralGrammar T N₃),
      G₃.language = G.language ∧
      IsPreKNF G₃ ∧
      (∀ r ∈ G₃.rules, r.lhs.length ≤ 2) ∧
      (G.IsPropagating → G₃.IsPropagating) ∧
      (G.IsContextFree → G₃.IsContextFree) := by
  classical
  suffices h : ∀ (m : ℕ) (N : Type) (G : GeneralGrammar T N),
      IsPreKNF G → lhsExcess G ≤ m →
      ∃ (N₃ : Type) (G₃ : GeneralGrammar T N₃),
        G₃.language = G.language ∧
        IsPreKNF G₃ ∧
        (∀ r ∈ G₃.rules, r.lhs.length ≤ 2) ∧
        (G.IsPropagating → G₃.IsPropagating) ∧
        (G.IsContextFree → G₃.IsContextFree) from
    h (lhsExcess G) N G hpre le_rfl
  intro m
  induction m with
  | zero =>
    intro N G hpre hm
    have hle2 : ∀ r ∈ G.rules, r.lhs.length ≤ 2 := by
      intro r hr
      have h0 : r.lhs.length - 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun r : GeneralRule T N => r.lhs.length - 2)
          (fun _ _ => Nat.zero_le _) hr
        have hm' : G.rules.sum (fun r => r.lhs.length - 2) = 0 := Nat.eq_zero_of_le_zero hm
        omega
      omega
    exact ⟨N, G, rfl, hpre, hle2, id, id⟩
  | succ m ih =>
    intro N G hpre hm
    by_cases hall : ∀ r ∈ G.rules, r.lhs.length ≤ 2
    · exact ⟨N, G, rfl, hpre, hall, id, id⟩
    · push Not at hall
      rcases hall with ⟨r₀, hr₀, hbig⟩
      have hnotcf : ¬ G.IsContextFree := by
        intro hcf
        rcases GeneralRule.isContextFree_iff.mp
          ((GeneralGrammar.isContextFree_iff.mp hcf) r₀ hr₀) with ⟨A, hl⟩
        simp [hl] at hbig
      rcases reduce_one_large_lhs G hpre r₀ hr₀ (by omega) with ⟨G', hlang, hpre', hprop', hdec⟩
      rcases ih (N ⊕ Fin 3) G' hpre' (by omega) with ⟨N₃, G₃, hlang₃, hpre₃, hle₃, hprop₃, _⟩
      exact ⟨N₃, G₃, hlang₃.trans hlang, hpre₃, hle₃, fun hp => hprop₃ (hprop' hp),
        fun hcf => (hnotcf hcf).elim⟩

/-! ### Stage 4: Reduce rules with `|rhs| ≥ 3` to obtain KNF -/

private def rhsExcess {N : Type v} (G : GeneralGrammar T N) : ℕ :=
  G.rules.sum fun r => r.rhs.length - 2

private theorem reduce_one_large_rhs {N : Type v} (G : GeneralGrammar T N)
    (hpre : IsPreKNF G) (hle2 : ∀ r ∈ G.rules, r.lhs.length ≤ 2)
    (r₀ : GeneralRule T N) (hr₀ : r₀ ∈ G.rules) (hbig : 3 ≤ r₀.rhs.length) :
    ∃ (G' : GeneralGrammar T (Option N)),
      G'.language = G.language ∧
      IsPreKNF G' ∧
      (∀ r ∈ G'.rules, r.lhs.length ≤ 2) ∧
      (G.IsPropagating → G'.IsPropagating) ∧
      (G.IsContextFree → G'.IsContextFree) ∧
      rhsExcess G' < rhsExcess G := by
  classical
  have hr₀_pure : isPureNT r₀.lhs ∧ isPureNT r₀.rhs ∧ r₀.lhs.length ≤ r₀.rhs.length := by
    rcases hpre r₀ hr₀ with h | ⟨_, _, _, hr⟩ | ⟨_, _, hr⟩
    · exact h
    · simp [hr] at hbig
    · simp [hr] at hbig
  rcases hr₀_pure with ⟨hpl, hpr, _⟩
  have hr_decomp : ∃ B₁ v', r₀.rhs = .nonterminal B₁ :: v' ∧ 2 ≤ v'.length := by
    match h : r₀.rhs with
    | s₁ :: v' =>
      rcases hpr s₁ (by simp [h]) with ⟨B₁, rfl⟩
      refine ⟨B₁, v', rfl, ?_⟩
      simp [h] at hbig; omega
    | [] => simp [h] at hbig
  rcases hr_decomp with ⟨B₁, v', hr_eq, hv'⟩
  let r₁ : GeneralRule T (Option N) :=
    { lhs := r₀.lhs.map (mapSymbolNT some)
      rhs := [.nonterminal (some B₁), .nonterminal none]
      lhs_has_nonterminal := by
        rcases r₀.lhs_has_nonterminal with ⟨A, hA⟩
        exact ⟨some A, List.mem_map.mpr ⟨.nonterminal A, hA, mapSymbolNT_nonterminal some A⟩⟩ }
  let r₂ : GeneralRule T (Option N) :=
    { lhs := [.nonterminal none]
      rhs := v'.map (mapSymbolNT some)
      lhs_has_nonterminal := ⟨none, by simp⟩ }
  let oldRules : Finset (GeneralRule T (Option N)) :=
    (G.rules.erase r₀).image (GeneralRule.mapNT some)
  let G' : GeneralGrammar T (Option N) := ⟨some G.initial, insert r₁ (insert r₂ oldRules)⟩
  let dec : Symbol T (Option N) → List (Symbol T N)
    | .terminal a => [.terminal a]
    | .nonterminal (some A) => [.nonterminal A]
    | .nonterminal none => v'
  let decList : List (Symbol T (Option N)) → List (Symbol T N) := fun s => (s.map dec).flatten
  have hdec_append : ∀ a b, decList (a ++ b) = decList a ++ decList b := by
    intro a b; simp [decList, List.map_append, List.flatten_append]
  have hdec_map : ∀ s : List (Symbol T N), decList (s.map (mapSymbolNT some)) = s := by
    intro s
    induction s with
    | nil => rfl
    | cons sym rest ih =>
      cases sym with
      | terminal a =>
        simp only [List.map_cons, mapSymbolNT_terminal, decList, dec, List.flatten_cons,
          List.singleton_append]
        exact congrArg (.terminal a :: ·) ih
      | nonterminal A =>
        simp only [List.map_cons, mapSymbolNT_nonterminal, decList, dec, List.flatten_cons,
          List.singleton_append]
        exact congrArg (.nonterminal A :: ·) ih
  have hdec_term : ∀ w : List T, decList (w.map Symbol.terminal) = w.map Symbol.terminal := by
    intro w
    induction w with
    | nil => rfl
    | cons a ws ih =>
      simp only [List.map_cons, decList, dec, List.flatten_cons, List.singleton_append]
      exact congrArg (.terminal a :: ·) ih
  have hlang : G'.language = G.language := by
    ext w
    rw [GeneralGrammar.mem_language_iff, GeneralGrammar.mem_language_iff]
    constructor
    · intro hder
      have hproj : ∀ u v, G'.Derives u v → G.Derives (decList u) (decList v) := by
        intro u v h
        have h' := GeneralGrammar.derives_iff.mp h
        clear h
        induction h' with
        | refl => exact .refl _ _
        | tail _ hstep ih =>
          rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
          rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
          simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
          rcases hr with rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
          · refine ih.tail (GeneralGrammar.produces_iff.mpr
              ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨decList p, decList q, ?_, ?_⟩⟩)
            · rw [hdec_append, hdec_append]
              simp [r₁, hdec_map]
            · rw [hdec_append, hdec_append]
              simp [r₁, decList, dec, hr_eq]
          · have heq_dec : decList (p ++ r₂.lhs ++ q) = decList (p ++ r₂.rhs ++ q) := by
              rw [hdec_append, hdec_append, hdec_append, hdec_append]
              simp [r₂, decList, dec, hdec_map]
            rwa [← heq_dec]
          · refine ih.tail (GeneralGrammar.produces_iff.mpr
              ⟨r', hr', GeneralRule.rewrites_iff.mpr ⟨decList p, decList q, ?_, ?_⟩⟩)
            · rw [hdec_append, hdec_append, GeneralRule.mapNT_lhs, hdec_map]
            · rw [hdec_append, hdec_append, GeneralRule.mapNT_rhs, hdec_map]
      have hp := hproj _ _ hder
      simpa [G', decList, dec, hdec_term w] using hp
    · intro hder
      have hsim : ∀ u v, G.Derives u v →
          G'.Derives (u.map (mapSymbolNT some)) (v.map (mapSymbolNT some)) := by
        intro u v h
        have h' := GeneralGrammar.derives_iff.mp h
        clear h
        induction h' with
        | refl => exact .refl _ _
        | tail _ hstep ih =>
          rcases GeneralGrammar.produces_iff.mp hstep with ⟨r, hr, hrw⟩
          rcases GeneralRule.rewrites_iff.mp hrw with ⟨p, q, rfl, rfl⟩
          by_cases heq : r = r₀
          · subst r
            have hs1 : G'.Produces
                (p.map (mapSymbolNT some) ++ r₀.lhs.map (mapSymbolNT some) ++
                  q.map (mapSymbolNT some))
                (p.map (mapSymbolNT some) ++ [.nonterminal (some B₁), .nonterminal none] ++
                  q.map (mapSymbolNT some)) :=
              GeneralGrammar.produces_iff.mpr
                ⟨r₁, Finset.mem_insert_self _ _,
                  GeneralRule.rewrites_iff.mpr
                    ⟨p.map (mapSymbolNT some), q.map (mapSymbolNT some), rfl, rfl⟩⟩
            have hs2 : G'.Produces
                (p.map (mapSymbolNT some) ++ [.nonterminal (some B₁), .nonterminal none] ++
                  q.map (mapSymbolNT some))
                (p.map (mapSymbolNT some) ++
                  (.nonterminal (some B₁) :: v'.map (mapSymbolNT some)) ++
                  q.map (mapSymbolNT some)) :=
              GeneralGrammar.produces_iff.mpr
                ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                  GeneralRule.rewrites_iff.mpr
                    ⟨p.map (mapSymbolNT some) ++ [.nonterminal (some B₁)],
                      q.map (mapSymbolNT some),
                      by simp [r₂, List.append_assoc], by simp [r₂, List.append_assoc]⟩⟩
            have hL : (p ++ r₀.lhs ++ q).map (mapSymbolNT some) =
                p.map (mapSymbolNT some) ++ r₀.lhs.map (mapSymbolNT some) ++
                  q.map (mapSymbolNT some) := by simp [List.map_append]
            have hR : (p ++ r₀.rhs ++ q).map (mapSymbolNT some) =
                p.map (mapSymbolNT some) ++
                  (.nonterminal (some B₁) :: v'.map (mapSymbolNT some)) ++
                  q.map (mapSymbolNT some) := by simp [hr_eq, List.map_append]
            rw [hL] at ih
            rw [hR]
            exact ih.trans (hs1.head hs2.derives)
          · refine ih.tail (GeneralGrammar.produces_iff.mpr
              ⟨r.mapNT some, ?_, GeneralRule.rewrites_iff.mpr
                ⟨p.map (mapSymbolNT some), q.map (mapSymbolNT some),
                  by simp [List.map_append], by simp [List.map_append]⟩⟩)
            simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            exact Or.inr (Or.inr ⟨r, ⟨heq, hr⟩, rfl⟩)
      simpa [G', List.map_map, Function.comp_def] using hsim _ _ hder
  have hpre' : IsPreKNF G' := by
    intro r hr
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
        rcases hpl sym hsym with ⟨A, rfl⟩
        exact ⟨some A, mapSymbolNT_nonterminal some A⟩
      · intro s hs
        simp only [r₁, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩
      · have := hle2 r₀ hr₀
        simp [r₁]; omega
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · intro s hs
        simp only [r₂, List.mem_singleton] at hs
        subst hs; exact ⟨none, rfl⟩
      · intro s hs
        rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
        rcases hpr sym (by rw [hr_eq]; simp [hsym]) with ⟨A, rfl⟩
        exact ⟨some A, mapSymbolNT_nonterminal some A⟩
      · simp [r₂]; omega
    · rcases hpre r' hr' with ⟨hl', hr'', hlen'⟩ | ⟨A, a, hl', hr''⟩ | ⟨A, hl', hr''⟩
      · refine Or.inl ⟨?_, ?_, by simpa using hlen'⟩
        · intro s hs
          rw [GeneralRule.mapNT_lhs] at hs
          rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
          rcases hl' sym hsym with ⟨A, rfl⟩
          exact ⟨some A, mapSymbolNT_nonterminal some A⟩
        · intro s hs
          rw [GeneralRule.mapNT_rhs] at hs
          rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
          rcases hr'' sym hsym with ⟨A, rfl⟩
          exact ⟨some A, mapSymbolNT_nonterminal some A⟩
      · exact Or.inr (Or.inl ⟨some A, a, by simp [hl'], by simp [hr'']⟩)
      · exact Or.inr (Or.inr ⟨some A, by simp [hl'], by simp [hr'']⟩)
  have hle2' : ∀ r ∈ G'.rules, r.lhs.length ≤ 2 := by
    intro r hr
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · simpa [r₁] using hle2 r₀ hr₀
    · simp [r₂]
    · simpa using hle2 r' hr'
  have hprop' : G.IsPropagating → G'.IsPropagating := by
    intro hp
    rw [GeneralGrammar.isPropagating_iff] at hp ⊢
    intro r hr
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · exact GeneralRule.isPropagating_iff.mpr (by simp [r₁])
    · refine GeneralRule.isPropagating_iff.mpr ?_
      intro hnil
      have hlen : v'.length = 0 := by simpa [r₂] using congrArg List.length hnil
      omega
    · exact (hp r' hr').mapNT some
  have hcf' : G.IsContextFree → G'.IsContextFree := by
    intro hcf
    rw [GeneralGrammar.isContextFree_iff] at hcf ⊢
    intro r hr
    simp only [G', oldRules, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with rfl | rfl | ⟨r', ⟨_, hr'⟩, rfl⟩
    · rcases GeneralRule.isContextFree_iff.mp (hcf r₀ hr₀) with ⟨A, hl⟩
      exact GeneralRule.isContextFree_iff.mpr ⟨some A, by simp [r₁, hl]⟩
    · exact GeneralRule.isContextFree_iff.mpr ⟨none, rfl⟩
    · exact (hcf r' hr').mapNT some
  have hdec : rhsExcess G' < rhsExcess G := by
    have hsum_ins : rhsExcess G' ≤ (r₁.rhs.length - 2) + (r₂.rhs.length - 2) +
        oldRules.sum (fun r => r.rhs.length - 2) := by
      unfold rhsExcess
      dsimp only [G']
      calc
        _ ≤ (r₁.rhs.length - 2) +
            (insert r₂ oldRules).sum (fun r => r.rhs.length - 2) :=
          sum_insert_le_nat ..
        _ ≤ (r₁.rhs.length - 2) + ((r₂.rhs.length - 2) +
            oldRules.sum (fun r => r.rhs.length - 2)) :=
          Nat.add_le_add_left (sum_insert_le_nat ..) _
        _ = _ := by omega
    have hold : oldRules.sum (fun r => r.rhs.length - 2) ≤
        (G.rules.erase r₀).sum (fun r => r.rhs.length - 2) := by
      calc
        oldRules.sum (fun r => r.rhs.length - 2)
            ≤ (G.rules.erase r₀).sum (fun r => (r.mapNT some).rhs.length - 2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
        _ = (G.rules.erase r₀).sum (fun r => r.rhs.length - 2) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp
    have hG_split : rhsExcess G = (r₀.rhs.length - 2) +
        (G.rules.erase r₀).sum (fun r => r.rhs.length - 2) := by
      unfold rhsExcess
      rw [← Finset.add_sum_erase G.rules _ hr₀]
    have hr1_len : r₁.rhs.length - 2 = 0 := by simp [r₁]
    have hr2_len : r₂.rhs.length = r₀.rhs.length - 1 := by simp [r₂, hr_eq]
    omega
  exact ⟨G', hlang, hpre', hle2', hprop', hcf', hdec⟩

private theorem isKurodaNormalForm_of_bounds {N : Type v} {G : GeneralGrammar T N}
    (hpre : IsPreKNF G) (hl2 : ∀ r ∈ G.rules, r.lhs.length ≤ 2)
    (hr2 : ∀ r ∈ G.rules, r.rhs.length ≤ 2) : G.IsKurodaNormalForm := by
  rw [GeneralGrammar.isKurodaNormalForm_iff]
  intro r hr
  rw [GeneralRule.isKurodaNormalForm_iff]
  rcases hpre r hr with ⟨hpl, hpr, hle⟩ | ⟨A, a, hl, hrhs⟩ | ⟨A, hl, hrhs⟩
  · have hl_le := hl2 r hr
    have hr_le := hr2 r hr
    rcases r.lhs_has_nonterminal with ⟨A₀, hA₀⟩
    have hl_pos := List.length_pos_of_mem hA₀
    match hl_eq : r.lhs, hr_eq : r.rhs with
    | [s₁, s₂], [t₁, t₂] =>
      rcases hpl s₁ (by simp [hl_eq]) with ⟨A, rfl⟩
      rcases hpl s₂ (by simp [hl_eq]) with ⟨B, rfl⟩
      rcases hpr t₁ (by simp [hr_eq]) with ⟨C, rfl⟩
      rcases hpr t₂ (by simp [hr_eq]) with ⟨D, rfl⟩
      exact Or.inl (GeneralRule.isBinaryNonCF_iff.mpr ⟨A, B, C, D, hl_eq, hr_eq⟩)
    | [s₁], [t₁, t₂] =>
      rcases hpl s₁ (by simp [hl_eq]) with ⟨A, rfl⟩
      rcases hpr t₁ (by simp [hr_eq]) with ⟨B, rfl⟩
      rcases hpr t₂ (by simp [hr_eq]) with ⟨C, rfl⟩
      exact Or.inr (Or.inl (GeneralRule.isBranching_iff.mpr ⟨A, B, C, hl_eq, hr_eq⟩))
    | [s₁], [t₁] =>
      rcases hpl s₁ (by simp [hl_eq]) with ⟨A, rfl⟩
      rcases hpr t₁ (by simp [hr_eq]) with ⟨B, rfl⟩
      exact Or.inr (Or.inr (Or.inl ⟨A, B, rfl, rfl⟩))
    | [], _ => simp [hl_eq] at hl_pos
    | [_], [] => simp [hl_eq, hr_eq] at hle
    | [_, _], [] => simp [hl_eq, hr_eq] at hle
    | [_, _], [_] => simp [hl_eq, hr_eq] at hle
    | _ :: _ :: _ :: _, _ => simp [hl_eq] at hl_le
    | _, _ :: _ :: _ :: _ => simp [hr_eq] at hr_le
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨A, a, hl, hrhs⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hl, hrhs⟩)))

/-- Every general grammar has an equivalent Kuroda normal form (KNF) grammar; moreover,
noncontracting grammars convert to propagating KNF grammars and context-free grammars convert to
context-free KNF grammars. -/
theorem exists_knf_of_generalGrammar {N : Type v} (G : GeneralGrammar T N) :
    ∃ (N' : Type) (G' : GeneralGrammar T N'),
      G'.IsKurodaNormalForm ∧
      G'.language = G.language ∧
      (G.IsNoncontracting → G'.IsPropagating) ∧
      (G.IsContextFree → G'.IsContextFree) := by
  classical
  rcases G.exists_fin_equiv with ⟨n, Gf, _, hlang_f, _, hrules_f⟩
  have hnc_f : G.IsNoncontracting → Gf.IsNoncontracting := by
    intro hnc
    rw [GeneralGrammar.isNoncontracting_iff] at hnc ⊢
    intro r' hr'
    rcases hrules_f r' hr' with ⟨r, hr, f, _, rfl⟩
    exact (hnc r hr).mapNT f
  have hcf_f : G.IsContextFree → Gf.IsContextFree := by
    intro hcf
    rw [GeneralGrammar.isContextFree_iff] at hcf ⊢
    intro r' hr'
    rcases hrules_f r' hr' with ⟨r, hr, f, _, rfl⟩
    exact (hcf r hr).mapNT f
  rcases stage1_terminalSeparated Gf with ⟨G₁, hlang₁, hsep₁, hnc₁, hcf₁⟩
  rcases stage2_preKNF G₁ hsep₁ with ⟨N₂, G₂, hlang₂, hpre₂, hnc₂, hcf₂⟩
  rcases G₂.exists_fin_equiv with ⟨n₂, G₂f, _, hlang₂f, _, hrules₂f⟩
  have hpre₂f : IsPreKNF G₂f := by
    intro r' hr'
    rcases hrules₂f r' hr' with ⟨r, hr, f, _, rfl⟩
    rcases hpre₂ r hr with ⟨hpl, hpr, hle⟩ | ⟨A, a, hl, hrhs⟩ | ⟨A, hl, hrhs⟩
    · refine Or.inl ⟨?_, ?_, by simpa using hle⟩
      · intro s hs
        rw [GeneralRule.mapNT_lhs] at hs
        rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
        rcases hpl sym hsym with ⟨A, rfl⟩
        exact ⟨f A, mapSymbolNT_nonterminal f A⟩
      · intro s hs
        rw [GeneralRule.mapNT_rhs] at hs
        rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
        rcases hpr sym hsym with ⟨A, rfl⟩
        exact ⟨f A, mapSymbolNT_nonterminal f A⟩
    · exact Or.inr (Or.inl ⟨f A, a, by simp [hl], by simp [hrhs]⟩)
    · exact Or.inr (Or.inr ⟨f A, by simp [hl], by simp [hrhs]⟩)
  have hprop₂f : G₂.IsPropagating → G₂f.IsPropagating := by
    intro hp
    rw [GeneralGrammar.isPropagating_iff] at hp ⊢
    intro r' hr'
    rcases hrules₂f r' hr' with ⟨r, hr, f, _, rfl⟩
    exact (hp r hr).mapNT f
  have hcf₂f : G₂.IsContextFree → G₂f.IsContextFree := by
    intro hcf
    rw [GeneralGrammar.isContextFree_iff] at hcf ⊢
    intro r' hr'
    rcases hrules₂f r' hr' with ⟨r, hr, f, _, rfl⟩
    exact (hcf r hr).mapNT f
  rcases stage3_lhs_le_two G₂f hpre₂f with ⟨N₃, G₃, hlang₃, hpre₃, hl2₃, hprop₃, hcf₃⟩
  have hstage4 : ∀ (m : ℕ) (M : Type) (H : GeneralGrammar T M),
      IsPreKNF H → (∀ r ∈ H.rules, r.lhs.length ≤ 2) → rhsExcess H ≤ m →
      ∃ (M' : Type) (H' : GeneralGrammar T M'),
        H'.IsKurodaNormalForm ∧
        H'.language = H.language ∧
        (H.IsPropagating → H'.IsPropagating) ∧
        (H.IsContextFree → H'.IsContextFree) := by
    intro m
    induction m with
    | zero =>
      intro M H hpre hl2 hm
      have hr2 : ∀ r ∈ H.rules, r.rhs.length ≤ 2 := by
        intro r hr
        have hle := Finset.single_le_sum (f := fun r : GeneralRule T M => r.rhs.length - 2)
          (fun _ _ => Nat.zero_le _) hr
        have hm' : H.rules.sum (fun r => r.rhs.length - 2) = 0 := Nat.eq_zero_of_le_zero hm
        omega
      exact ⟨M, H, isKurodaNormalForm_of_bounds hpre hl2 hr2, rfl, id, id⟩
    | succ m ih =>
      intro M H hpre hl2 hm
      by_cases hall : ∀ r ∈ H.rules, r.rhs.length ≤ 2
      · exact ⟨M, H, isKurodaNormalForm_of_bounds hpre hl2 hall, rfl, id, id⟩
      · push Not at hall
        rcases hall with ⟨r₀, hr₀, hbig⟩
        rcases reduce_one_large_rhs H hpre hl2 r₀ hr₀ (by omega) with
          ⟨H₁, hlang₁, hpre₁, hl2₁, hprop₁, hcf₁, hdec⟩
        rcases ih (Option M) H₁ hpre₁ hl2₁ (by omega) with
          ⟨M', H', hknf', hlang', hprop', hcf'⟩
        exact ⟨M', H', hknf', hlang'.trans hlang₁, fun hp => hprop' (hprop₁ hp),
          fun hc => hcf' (hcf₁ hc)⟩
  rcases hstage4 (rhsExcess G₃) N₃ G₃ hpre₃ hl2₃ le_rfl with
    ⟨N', G', hknf', hlang', hprop', hcf'⟩
  refine ⟨N', G', hknf', ?_, ?_, ?_⟩
  · rw [hlang', hlang₃, hlang₂f, hlang₂, hlang₁, hlang_f]
  · intro hnc
    exact hprop' (hprop₃ (hprop₂f (hnc₂ (hnc₁ (hnc_f hnc))).2))
  · intro hcf
    exact hcf' (hcf₃ (hcf₂f (hcf₂ (hcf₁ (hcf_f hcf)))))

/-- **Lemma 1:** A language `L` is recursively enumerable (Chomsky type-0)
iff `L = L(G)` for some linear core general grammar `G`. -/
theorem lemma1_re_iff_linearCore (L : Language T) :
    IsRecursivelyEnumerable L ↔
      ∃ (N : Type) (G : GeneralGrammar T N), G.IsLinearCore ∧ G.language = L := by
  rw [isRecursivelyEnumerable_iff]
  constructor
  · rintro ⟨N, G, rfl⟩
    rcases exists_knf_of_generalGrammar G with ⟨N', G', hknf, hlang, _, _⟩
    exact ⟨N', G', hknf.isLinearCore, hlang⟩
  · rintro ⟨N, G, _, rfl⟩
    exact ⟨N, G, rfl⟩

end Papers.arxiv_2409_06972
