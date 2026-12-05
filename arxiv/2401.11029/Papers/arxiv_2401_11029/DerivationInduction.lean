module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Muravev, "Optimization of the
   Context-Free Language Reachability Matrix-Based Algorithm", arXiv:2401.11029,
   https://arxiv.org/abs/2401.11029. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11029.Defs

import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Derivation Induction Principles for Context-Free Grammars (`arXiv:2401.11029`)

This module provides structural induction and rule-introduction principles over terminal-word
derivations `w ∈ languageFrom g A` for arbitrary Mathlib `ContextFreeGrammar`s, used to prove the
four CFG-to-WCNF language equivalences in Optimization 5 and Appendix B of `arXiv:2401.11029`.

## Main definitions

* `Papers.arxiv_2401_11029.RhsHolds`: lifts a nonterminal-indexed word predicate `P` across an
  arbitrary production right-hand side `rhs : List (Symbol T g.NT)`.

## Main results

* `Papers.arxiv_2401_11029.languageFrom_induction`: rule-driven induction principle for proving
  invariants `P A w` of all words `w ∈ languageFrom g A`.
* `Papers.arxiv_2401_11029.mem_languageFrom_of_rule`: derives `w ∈ languageFrom g A` directly
  from a production `⟨A, rhs⟩ ∈ g.rules` and `RhsHolds` on `rhs`.
-/

public section

namespace Papers.arxiv_2401_11029

variable {T : Type*}

private inductive GDerivesN (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | refl (u : List (Symbol T g.NT)) : GDerivesN g 0 u u
  | step {n : ℕ} {u v w : List (Symbol T g.NT)} :
      g.Produces u v → GDerivesN g n v w → GDerivesN g (n + 1) u w

private theorem gDerivesN_to_derives {g : ContextFreeGrammar T} {n : ℕ}
    {u w : List (Symbol T g.NT)} (h : GDerivesN g n u w) : g.Derives u w := by
  induction h with
  | refl u => exact ContextFreeGrammar.Derives.refl u
  | step hp _ ih => exact ContextFreeGrammar.Produces.trans_derives hp ih

private theorem derives_to_gDerivesN {g : ContextFreeGrammar T}
    {u w : List (Symbol T g.NT)} (h : g.Derives u w) : ∃ n, GDerivesN g n u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head hp _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hp hn⟩

private theorem gDerivesN_append_split {g : ContextFreeGrammar T} {n : ℕ}
    {u v w : List (Symbol T g.NT)} (h : GDerivesN g n (u ++ v) w) :
    ∃ n₁ n₂ x y, n₁ + n₂ = n ∧ GDerivesN g n₁ u x ∧ GDerivesN g n₂ v y ∧ w = x ++ y := by
  generalize hs : u ++ v = s at h
  induction h generalizing u v with
  | refl _ => exact ⟨0, 0, u, v, rfl, .refl u, .refl v, hs.symm⟩
  | @step m s₁ s₂ w hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, hs₂⟩ := hrw.exists_parts
    rw [← hs] at hpq
    have hsplit : u ++ v = p ++ ([.nonterminal r.input] ++ q) := by
      simpa [List.append_assoc] using hpq
    rcases List.append_eq_append_iff.mp hsplit with ⟨s, hp_eq, hv_eq⟩ | ⟨t, hu_eq, htv⟩
    · have hpv : g.Produces v (s ++ r.output ++ q) := by
        refine ⟨r, hr, ?_⟩
        rw [hv_eq]
        simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r s q
      have hs₂' : s₂ = u ++ (s ++ r.output ++ q) := by
        rw [hs₂, hp_eq]; simp [List.append_assoc]
      obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hw⟩ := ih hs₂'.symm
      exact ⟨n₁, n₂ + 1, x, y, by omega, hx, .step hpv hy, hw⟩
    · cases t with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hu_eq htv
        have hpv : g.Produces v (r.output ++ q) := by
          refine ⟨r, hr, ?_⟩
          rw [← htv]
          simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
        have hs₂' : s₂ = u ++ (r.output ++ q) := by
          rw [hs₂, hu_eq]; simp [List.append_assoc]
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hw⟩ := ih hs₂'.symm
        exact ⟨n₁, n₂ + 1, x, y, by omega, hx, .step hpv hy, hw⟩
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at htv
        rcases htv with ⟨rfl, hq_eq⟩
        simp only [List.nil_append] at hq_eq
        have hpu : g.Produces u (p ++ r.output ++ tl) := by
          refine ⟨r, hr, ?_⟩
          rw [hu_eq]
          simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p tl
        have hs₂' : s₂ = (p ++ r.output ++ tl) ++ v := by
          rw [hs₂, hq_eq]; simp [List.append_assoc]
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hw⟩ := ih hs₂'.symm
        exact ⟨n₁ + 1, n₂, x, y, by omega, .step hpu hx, hy, hw⟩

/-- Lifts a nonterminal-indexed predicate `P : g.NT → List T → Prop` across a production
right-hand side `rhs`, matching terminals literally and splitting words across nonterminals. -/
@[expose] def RhsHolds (g : ContextFreeGrammar T) (P : g.NT → List T → Prop) :
    List (Symbol T g.NT) → List T → Prop
  | [], w => w = []
  | .terminal t :: rhs, w => ∃ v, w = t :: v ∧ RhsHolds g P rhs v
  | .nonterminal B :: rhs, w => ∃ u v, w = u ++ v ∧ P B u ∧ RhsHolds g P rhs v

/-- Empty right-hand side holds iff the word is empty. -/
theorem rhsHolds_nil_iff {g : ContextFreeGrammar T} {P : g.NT → List T → Prop} {w : List T} :
    RhsHolds g P [] w ↔ w = [] := by
  rfl

/-- Leading terminal right-hand side holds iff the word begins with that terminal. -/
theorem rhsHolds_terminal_iff {g : ContextFreeGrammar T} {P : g.NT → List T → Prop}
    {t : T} {rhs : List (Symbol T g.NT)} {w : List T} :
    RhsHolds g P (.terminal t :: rhs) w ↔ ∃ v, w = t :: v ∧ RhsHolds g P rhs v := by
  rfl

/-- Leading nonterminal right-hand side holds iff the word splits into a `P B`-prefix and a
matching suffix. -/
theorem rhsHolds_nonterminal_iff {g : ContextFreeGrammar T} {P : g.NT → List T → Prop}
    {B : g.NT} {rhs : List (Symbol T g.NT)} {w : List T} :
    RhsHolds g P (.nonterminal B :: rhs) w ↔
      ∃ u v, w = u ++ v ∧ P B u ∧ RhsHolds g P rhs v := by
  rfl

private theorem rhsHolds_of_gDerivesN {g : ContextFreeGrammar T}
    {P : g.NT → List T → Prop} {bound : ℕ}
    (hIH : ∀ k < bound, ∀ B u, GDerivesN g k [.nonterminal B] (u.map Symbol.terminal) → P B u) :
    ∀ rhs : List (Symbol T g.NT), ∀ {n : ℕ} {w : List T}, n < bound →
      GDerivesN g n rhs (w.map Symbol.terminal) → RhsHolds g P rhs w := by
  intro rhs
  induction rhs with
  | nil =>
    intro n w _ hder
    have hmap : w.map (Symbol.terminal : T → Symbol T g.NT) = [].map Symbol.terminal :=
      (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [])).mp
        (gDerivesN_to_derives hder)
    change w = []
    simpa using hmap
  | cons sym rhs ih =>
    intro n w hnb hder
    have hder' : GDerivesN g n ([sym] ++ rhs) (w.map Symbol.terminal) := hder
    obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hxy⟩ := gDerivesN_append_split hder'
    obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
    cases sym with
    | terminal t =>
      have hu : u = [t] := by
        have hmap : u.map (Symbol.terminal : T → Symbol T g.NT) = [t].map Symbol.terminal :=
          (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [t])).mp
            (gDerivesN_to_derives hx)
        exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
      subst hu
      exact ⟨v, rfl, ih (by omega) hy⟩
    | nonterminal B =>
      exact ⟨u, v, rfl, hIH n₁ (by omega) B u hx, ih (by omega) hy⟩

/-- Rule-driven structural induction over terminal derivations `w ∈ languageFrom g A`: if `P` is
preserved by every rule `r ∈ g.rules`, then `P A w` holds for every word `w ∈ languageFrom g A`. -/
theorem languageFrom_induction (g : ContextFreeGrammar T)
    (P : g.NT → List T → Prop)
    (hstep : ∀ r ∈ g.rules, ∀ w, RhsHolds g P r.output w → P r.input w)
    {A : g.NT} {w : List T} (hw : w ∈ languageFrom g A) : P A w := by
  obtain ⟨n, hn⟩ := derives_to_gDerivesN (mem_languageFrom_iff.mp hw)
  clear hw
  induction n using Nat.strong_induction_on generalizing A w with
  | ind n ih =>
    generalize hsrc : ([Symbol.nonterminal A] : List (Symbol T g.NT)) = src at hn
    generalize hdst : w.map Symbol.terminal = dst at hn
    cases hn with
    | refl =>
      exfalso
      have heq : [Symbol.nonterminal A] = w.map Symbol.terminal := hsrc.trans hdst.symm
      cases w <;> simp at heq
    | @step m _ _ _ hp hrest =>
      subst hsrc; subst hdst
      obtain ⟨r, hr, hA, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      subst hA
      have hrhs : RhsHolds g P r.output w :=
        rhsHolds_of_gDerivesN (bound := m + 1) (fun k hk B u hbu ↦ ih k hk hbu)
          r.output (Nat.lt_succ_self m) hrest
      exact hstep r hr w hrhs

private theorem derives_of_rhsHolds (g : ContextFreeGrammar T) :
    ∀ rhs : List (Symbol T g.NT), ∀ {w : List T},
      RhsHolds g (fun B u ↦ u ∈ languageFrom g B) rhs w →
      g.Derives rhs (w.map Symbol.terminal) := by
  intro rhs
  induction rhs with
  | nil =>
    intro w hw
    subst hw
    exact ContextFreeGrammar.Derives.refl []
  | cons sym rhs ih =>
    intro w hw
    cases sym with
    | terminal t =>
      rcases hw with ⟨v, rfl, hv⟩
      have h1 : g.Derives [.terminal t] ([t].map Symbol.terminal) :=
        ContextFreeGrammar.Derives.refl _
      simpa using ContextFreeGrammar.Derives.append h1 (ih hv)
    | nonterminal B =>
      rcases hw with ⟨u, v, rfl, hu, hv⟩
      rw [List.map_append]
      exact ContextFreeGrammar.Derives.append (u := [.nonterminal B]) (v := rhs)
        (mem_languageFrom_iff.mp hu) (ih hv)

/-- Introduces `w ∈ languageFrom g A` from a single grammar production `⟨A, rhs⟩ ∈ g.rules` and
derivations matching `rhs`. -/
theorem mem_languageFrom_of_rule (g : ContextFreeGrammar T)
    {A : g.NT} (rhs : List (Symbol T g.NT)) {w : List T}
    (hr : ⟨A, rhs⟩ ∈ g.rules)
    (h : RhsHolds g (fun B u ↦ u ∈ languageFrom g B) rhs w) :
    w ∈ languageFrom g A :=
  mem_languageFrom_iff.mpr <|
    ContextFreeGrammar.Produces.trans_derives
      (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨⟨A, rhs⟩, hr, rfl, rfl⟩)
      (derives_of_rhsHolds g rhs h)

/-- Introduces `[] ∈ languageFrom g A` from an `ε`-production `⟨A, []⟩ ∈ g.rules`. -/
theorem mem_languageFrom_nil {g : ContextFreeGrammar T} {A : g.NT}
    (hr : ⟨A, []⟩ ∈ g.rules) : [] ∈ languageFrom g A :=
  mem_languageFrom_of_rule g [] hr rfl

/-- Introduces `[t] ∈ languageFrom g A` from a terminal production
`⟨A, [.terminal t]⟩ ∈ g.rules`. -/
theorem mem_languageFrom_terminal {g : ContextFreeGrammar T} {A : g.NT} {t : T}
    (hr : ⟨A, [.terminal t]⟩ ∈ g.rules) : [t] ∈ languageFrom g A :=
  mem_languageFrom_of_rule g [.terminal t] hr ⟨[], rfl, rfl⟩

/-- Introduces `u ∈ languageFrom g A` from a unit production `⟨A, [.nonterminal B]⟩ ∈ g.rules`. -/
theorem mem_languageFrom_unary {g : ContextFreeGrammar T} {A B : g.NT} {u : List T}
    (hr : ⟨A, [.nonterminal B]⟩ ∈ g.rules) (hu : u ∈ languageFrom g B) :
    u ∈ languageFrom g A :=
  mem_languageFrom_of_rule g [.nonterminal B] hr ⟨u, [], by simp, hu, rfl⟩

/-- Introduces `u ++ v ∈ languageFrom g A` from a binary production
`⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules`. -/
theorem mem_languageFrom_binary {g : ContextFreeGrammar T} {A B C : g.NT} {u v : List T}
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules)
    (hu : u ∈ languageFrom g B) (hv : v ∈ languageFrom g C) :
    u ++ v ∈ languageFrom g A :=
  mem_languageFrom_of_rule g [.nonterminal B, .nonterminal C] hr
    ⟨u, v, rfl, hu, v, [], by simp, hv, rfl⟩

end Papers.arxiv_2401_11029
