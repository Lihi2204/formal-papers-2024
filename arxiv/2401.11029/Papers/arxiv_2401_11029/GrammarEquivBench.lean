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
public import Mathlib.Data.Fintype.Basic

import Papers.arxiv_2401_11029.DerivationInduction
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Image

/-!
# Benchmark Grammar Equivalences: FSCA & CSCVF (Figures 3–4, `arXiv:2401.11029`)

This module formalizes Appendix B Figures 3 and 4 (`main.tex:321-376`) of Ilia Muravev,
*Optimization of the Context-Free Language Reachability Matrix-Based Algorithm*
(`arXiv:2401.11029`).

## Main definitions

* `Papers.arxiv_2401_11029.FscaTerm`, `fscaOrigGrammar`, `fscaWcnfGrammar`,
  `fscaStrictWcnfGrammar`: Figure 3 (`fig:cfg:fsca` and `fig:wcnf:fsca`, `main.tex:321-349`) for
  Field-Sensitive C/C++ Alias analysis, parameterized over an arbitrary finite field-index type `ι`,
  together with its unit-rule-eliminated strict-WCNF form.
* `Papers.arxiv_2401_11029.CscvfTerm`, `cscvfOrigGrammar`, `cscvfWcnfGrammar`: Figure 4
  (`fig:cfg:cscvf` and `fig:wcnf:cscvf`, `main.tex:351-376`) for Context-Sensitive C/C++
  Value-Flow analysis, parameterized over an arbitrary finite call-site index type `ι`.

## Main results

* `Papers.arxiv_2401_11029.fscaStrictWcnfGrammar_isWCNF`, `fsca_language_M_eq`,
  `fsca_language_V_eq`, `fsca_language_A_eq`, `fsca_language_ABar_eq`, `fsca_cflr_equiv`: exact
  language and CFL-reachability equivalences across all four shared nonterminals of Figure 3.
* `Papers.arxiv_2401_11029.cscvfWcnfGrammar_isWCNF`, `cscvf_language_eq`, `cscvf_cflr_equiv`:
  exact WCNF, language, and CFL-reachability equivalences for Figure 4 (`A`).
-/

public section

namespace Papers.arxiv_2401_11029

open Cslib

/-! ### Figure 3: Field-Sensitive C/C++ Alias (FSCA, `main.tex:321-349`) -/

section FSCA

/-- Terminals of the Field-Sensitive C/C++ Alias (FSCA) grammars (`main.tex:321-349`),
parameterized by a field-index type `ι`. -/
inductive FscaTerm (ι : Type)
  | a
  | aBar
  | d
  | dBar
  | f (i : ι)
  | fBar (i : ι)
deriving DecidableEq

/-- Nonterminals of the original FSCA CFG (`fig:cfg:fsca`, `main.tex:325-330`). -/
inductive FscaOrigNT
  | M
  | V
  | A
  | ABar
deriving DecidableEq

/-- Nonterminals of the Figure 3(b) FSCA grammar (`fig:wcnf:fsca`, `main.tex:337-344`). -/
inductive FscaWcnfNT (ι : Type)
  | M
  | DV
  | V
  | FV (i : ι)
  | A
  | ABar
  | term (t : FscaTerm ι)
deriving DecidableEq

/-- Rule set of the original FSCA CFG (`fig:cfg:fsca`). -/
def fscaOrigRules (ι : Type) [Fintype ι] [DecidableEq ι] :
    Finset (ContextFreeRule (FscaTerm ι) FscaOrigNT) :=
  ([ ⟨.M, [.terminal .dBar, .nonterminal .V, .terminal .d]⟩,
     ⟨.V, [.nonterminal .ABar, .nonterminal .V, .nonterminal .A]⟩,
     ⟨.V, [.nonterminal .M]⟩,
     ⟨.V, []⟩,
     ⟨.A, [.terminal .a, .nonterminal .M]⟩,
     ⟨.A, [.terminal .a]⟩,
     ⟨.A, []⟩,
     ⟨.ABar, [.nonterminal .M, .terminal .aBar]⟩,
     ⟨.ABar, [.terminal .aBar]⟩,
     ⟨.ABar, []⟩ ] :
      List (ContextFreeRule (FscaTerm ι) FscaOrigNT)).toFinset ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.V, [.terminal (.fBar i), .nonterminal .V, .terminal (.f i)]⟩)

/-- Original FSCA CFG (`fig:cfg:fsca`, `main.tex:325-330`). -/
abbrev fscaOrigGrammar (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContextFreeGrammar (FscaTerm ι) where
  NT := FscaOrigNT
  initial := .M
  rules := fscaOrigRules ι

/-- Characterization of rule membership in `fscaOrigGrammar ι`. -/
theorem mem_fscaOrigRules_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ContextFreeRule (FscaTerm ι) FscaOrigNT} :
    r ∈ (fscaOrigGrammar ι).rules ↔
      r = ⟨.M, [.terminal .dBar, .nonterminal .V, .terminal .d]⟩ ∨
      r = ⟨.V, [.nonterminal .ABar, .nonterminal .V, .nonterminal .A]⟩ ∨
      r = ⟨.V, [.nonterminal .M]⟩ ∨
      r = ⟨.V, []⟩ ∨
      r = ⟨.A, [.terminal .a, .nonterminal .M]⟩ ∨
      r = ⟨.A, [.terminal .a]⟩ ∨
      r = ⟨.A, []⟩ ∨
      r = ⟨.ABar, [.nonterminal .M, .terminal .aBar]⟩ ∨
      r = ⟨.ABar, [.terminal .aBar]⟩ ∨
      r = ⟨.ABar, []⟩ ∨
      (∃ i : ι, r = ⟨.V, [.terminal (.fBar i), .nonterminal .V, .terminal (.f i)]⟩) := by
  change r ∈ fscaOrigRules ι ↔ _
  unfold fscaOrigRules
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := r), or_assoc]

/-- Rule set of the Figure 3(b) FSCA grammar (`fig:wcnf:fsca`). -/
def fscaWcnfRules (ι : Type) [Fintype ι] [DecidableEq ι] :
    Finset (ContextFreeRule (FscaTerm ι) (FscaWcnfNT ι)) :=
  ([ ⟨.M, [.nonterminal .DV, .nonterminal (.term .d)]⟩,
     ⟨.DV, [.nonterminal (.term .dBar), .nonterminal .V]⟩,
     ⟨.V, [.nonterminal .ABar, .nonterminal .V]⟩,
     ⟨.V, [.nonterminal .V, .nonterminal .A]⟩,
     ⟨.V, [.nonterminal .M]⟩,
     ⟨.V, []⟩,
     ⟨.A, [.nonterminal (.term .a), .nonterminal .M]⟩,
     ⟨.A, [.terminal .a]⟩,
     ⟨.A, []⟩,
     ⟨.ABar, [.nonterminal .M, .nonterminal (.term .aBar)]⟩,
     ⟨.ABar, [.terminal .aBar]⟩,
     ⟨.ABar, []⟩,
     ⟨.term .a, [.terminal .a]⟩,
     ⟨.term .aBar, [.terminal .aBar]⟩,
     ⟨.term .d, [.terminal .d]⟩,
     ⟨.term .dBar, [.terminal .dBar]⟩ ] :
      List (ContextFreeRule (FscaTerm ι) (FscaWcnfNT ι))).toFinset ∪
  (Finset.univ.image fun i : ι ↦ ⟨.V, [.nonterminal (.FV i), .nonterminal (.term (.f i))]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.FV i, [.nonterminal (.term (.fBar i)), .nonterminal .V]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.f i), [.terminal (.f i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.fBar i), [.terminal (.fBar i)]⟩)

/-- Literal Figure 3(b) FSCA grammar (`fig:wcnf:fsca`, `main.tex:337-344`), retaining the unit
production `V → M` and pre-terminals for binary rules. -/
abbrev fscaWcnfGrammar (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContextFreeGrammar (FscaTerm ι) where
  NT := FscaWcnfNT ι
  initial := .M
  rules := fscaWcnfRules ι

/-- Characterization of rule membership in `fscaWcnfGrammar ι`. -/
theorem mem_fscaWcnfRules_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ContextFreeRule (FscaTerm ι) (FscaWcnfNT ι)} :
    r ∈ (fscaWcnfGrammar ι).rules ↔
      r = ⟨.M, [.nonterminal .DV, .nonterminal (.term .d)]⟩ ∨
      r = ⟨.DV, [.nonterminal (.term .dBar), .nonterminal .V]⟩ ∨
      r = ⟨.V, [.nonterminal .ABar, .nonterminal .V]⟩ ∨
      r = ⟨.V, [.nonterminal .V, .nonterminal .A]⟩ ∨
      r = ⟨.V, [.nonterminal .M]⟩ ∨
      r = ⟨.V, []⟩ ∨
      r = ⟨.A, [.nonterminal (.term .a), .nonterminal .M]⟩ ∨
      r = ⟨.A, [.terminal .a]⟩ ∨
      r = ⟨.A, []⟩ ∨
      r = ⟨.ABar, [.nonterminal .M, .nonterminal (.term .aBar)]⟩ ∨
      r = ⟨.ABar, [.terminal .aBar]⟩ ∨
      r = ⟨.ABar, []⟩ ∨
      r = ⟨.term .a, [.terminal .a]⟩ ∨
      r = ⟨.term .aBar, [.terminal .aBar]⟩ ∨
      r = ⟨.term .d, [.terminal .d]⟩ ∨
      r = ⟨.term .dBar, [.terminal .dBar]⟩ ∨
      (∃ i : ι, r = ⟨.V, [.nonterminal (.FV i), .nonterminal (.term (.f i))]⟩) ∨
      (∃ i : ι, r = ⟨.FV i, [.nonterminal (.term (.fBar i)), .nonterminal .V]⟩) ∨
      (∃ i : ι, r = ⟨.term (.f i), [.terminal (.f i)]⟩) ∨
      (∃ i : ι, r = ⟨.term (.fBar i), [.terminal (.fBar i)]⟩) := by
  change r ∈ fscaWcnfRules ι ↔ _
  unfold fscaWcnfRules
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := r), or_assoc]

/-- Rule set of the strict-WCNF FSCA grammar. -/
def fscaStrictWcnfRules (ι : Type) [Fintype ι] [DecidableEq ι] :
    Finset (ContextFreeRule (FscaTerm ι) (FscaWcnfNT ι)) :=
  ([ ⟨.M, [.nonterminal .DV, .nonterminal (.term .d)]⟩,
     ⟨.DV, [.nonterminal (.term .dBar), .nonterminal .V]⟩,
     ⟨.V, [.nonterminal .ABar, .nonterminal .V]⟩,
     ⟨.V, [.nonterminal .V, .nonterminal .A]⟩,
     ⟨.V, [.nonterminal .DV, .nonterminal (.term .d)]⟩,
     ⟨.V, []⟩,
     ⟨.A, [.nonterminal (.term .a), .nonterminal .M]⟩,
     ⟨.A, [.terminal .a]⟩,
     ⟨.A, []⟩,
     ⟨.ABar, [.nonterminal .M, .nonterminal (.term .aBar)]⟩,
     ⟨.ABar, [.terminal .aBar]⟩,
     ⟨.ABar, []⟩,
     ⟨.term .a, [.terminal .a]⟩,
     ⟨.term .aBar, [.terminal .aBar]⟩,
     ⟨.term .d, [.terminal .d]⟩,
     ⟨.term .dBar, [.terminal .dBar]⟩ ] :
      List (ContextFreeRule (FscaTerm ι) (FscaWcnfNT ι))).toFinset ∪
  (Finset.univ.image fun i : ι ↦ ⟨.V, [.nonterminal (.FV i), .nonterminal (.term (.f i))]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.FV i, [.nonterminal (.term (.fBar i)), .nonterminal .V]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.f i), [.terminal (.f i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.fBar i), [.terminal (.fBar i)]⟩)

/-- Strict-WCNF variant of Figure 3(b) replacing the unit rule `V → M` with `V → DV d`. -/
abbrev fscaStrictWcnfGrammar (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContextFreeGrammar (FscaTerm ι) where
  NT := FscaWcnfNT ι
  initial := .M
  rules := fscaStrictWcnfRules ι

/-- Characterization of rule membership in `fscaStrictWcnfGrammar ι`. -/
theorem mem_fscaStrictWcnfRules_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ContextFreeRule (FscaTerm ι) (FscaWcnfNT ι)} :
    r ∈ (fscaStrictWcnfGrammar ι).rules ↔
      r = ⟨.M, [.nonterminal .DV, .nonterminal (.term .d)]⟩ ∨
      r = ⟨.DV, [.nonterminal (.term .dBar), .nonterminal .V]⟩ ∨
      r = ⟨.V, [.nonterminal .ABar, .nonterminal .V]⟩ ∨
      r = ⟨.V, [.nonterminal .V, .nonterminal .A]⟩ ∨
      r = ⟨.V, [.nonterminal .DV, .nonterminal (.term .d)]⟩ ∨
      r = ⟨.V, []⟩ ∨
      r = ⟨.A, [.nonterminal (.term .a), .nonterminal .M]⟩ ∨
      r = ⟨.A, [.terminal .a]⟩ ∨
      r = ⟨.A, []⟩ ∨
      r = ⟨.ABar, [.nonterminal .M, .nonterminal (.term .aBar)]⟩ ∨
      r = ⟨.ABar, [.terminal .aBar]⟩ ∨
      r = ⟨.ABar, []⟩ ∨
      r = ⟨.term .a, [.terminal .a]⟩ ∨
      r = ⟨.term .aBar, [.terminal .aBar]⟩ ∨
      r = ⟨.term .d, [.terminal .d]⟩ ∨
      r = ⟨.term .dBar, [.terminal .dBar]⟩ ∨
      (∃ i : ι, r = ⟨.V, [.nonterminal (.FV i), .nonterminal (.term (.f i))]⟩) ∨
      (∃ i : ι, r = ⟨.FV i, [.nonterminal (.term (.fBar i)), .nonterminal .V]⟩) ∨
      (∃ i : ι, r = ⟨.term (.f i), [.terminal (.f i)]⟩) ∨
      (∃ i : ι, r = ⟨.term (.fBar i), [.terminal (.fBar i)]⟩) := by
  change r ∈ fscaStrictWcnfRules ι ↔ _
  unfold fscaStrictWcnfRules
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := r), or_assoc]

/-- `fscaStrictWcnfGrammar ι` literally satisfies Weak Chomsky Normal Form (Definition 1). -/
theorem fscaStrictWcnfGrammar_isWCNF (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsWCNF (fscaStrictWcnfGrammar ι) := by
  refine isWCNF_iff.mpr fun r hr ↦ ?_
  replace hr := mem_fscaStrictWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    first
    | exact isWCNFRule_nil _
    | exact isWCNFRule_terminal _ _
    | exact isWCNFRule_binary _ _ _

private abbrev FscaOrigToStrictProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : FscaOrigNT) (s : List (FscaTerm ι)) : Prop :=
  match X with
  | .M => s ∈ languageFrom (fscaStrictWcnfGrammar ι) .M
  | .V => s ∈ languageFrom (fscaStrictWcnfGrammar ι) .V
  | .A => s ∈ languageFrom (fscaStrictWcnfGrammar ι) .A
  | .ABar => s ∈ languageFrom (fscaStrictWcnfGrammar ι) .ABar

private theorem fscaOrig_to_strict {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : FscaOrigNT} {w : List (FscaTerm ι)}
    (hw : w ∈ languageFrom (fscaOrigGrammar ι) X) :
    FscaOrigToStrictProp ι X w := by
  have hterm : ∀ t : FscaTerm ι, [t] ∈ languageFrom (fscaStrictWcnfGrammar ι) (.term t) := by
    intro t
    cases t with
    | a => exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by simp))
    | aBar => exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by simp))
    | d => exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by simp))
    | dBar => exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by simp))
    | f i =>
      exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by
        simp))
    | fBar i =>
      exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by
        simp))
  have hM_to_V : ∀ u, u ∈ languageFrom (fscaStrictWcnfGrammar ι) .M →
      u ∈ languageFrom (fscaStrictWcnfGrammar ι) .V := by
    intro u hu
    rw [mem_languageFrom_iff, ContextFreeGrammar.derives_nonterminal_iff] at hu
    rcases hu with heq | ⟨r, hr, hM, hrest⟩
    · exfalso; cases u <;> simp at heq
    · have hr_eq : r = ⟨.M, [.nonterminal .DV, .nonterminal (.term .d)]⟩ := by
        replace hr := mem_fscaStrictWcnfRules_iff.mp hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
        all_goals first | rfl | cases hM
      subst hr_eq
      exact mem_languageFrom_iff.mpr <|
        ContextFreeGrammar.Produces.trans_derives
          (ContextFreeGrammar.produces_nonterminal_iff.mpr
            ⟨⟨.V, [.nonterminal .DV, .nonterminal (.term .d)]⟩,
              mem_fscaStrictWcnfRules_iff.mpr (by simp), rfl, rfl⟩)
          hrest
  refine languageFrom_induction (fscaOrigGrammar ι) (FscaOrigToStrictProp ι) ?_ hw
  intro r hr s hs
  replace hr := mem_fscaOrigRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩
  · rcases hs with ⟨r₁, rfl, v, r₂, rfl, hv, r₃, rfl, hr₃⟩
    subst hr₃
    have hdv : [.dBar] ++ v ∈ languageFrom (fscaStrictWcnfGrammar ι) .DV :=
      mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
        (mem_fscaStrictWcnfRules_iff.mpr (by simp)) (hterm .dBar) hv
    simpa [List.append_assoc] using
      mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
        (mem_fscaStrictWcnfRules_iff.mpr (by simp)) hdv (hterm .d)
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, u₃, r₃, rfl, h3, hr₃⟩
    subst hr₃
    have hva : u₂ ++ u₃ ∈ languageFrom (fscaStrictWcnfGrammar ι) .V :=
      mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
        (mem_fscaStrictWcnfRules_iff.mpr (by simp)) h2 h3
    simpa [List.append_assoc] using
      mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
        (mem_fscaStrictWcnfRules_iff.mpr (by simp)) h1 hva
  · rcases hs with ⟨u, r₁, rfl, hu, hr₁⟩
    subst hr₁; simpa using hM_to_V u hu
  · subst hs; exact mem_languageFrom_nil (mem_fscaStrictWcnfRules_iff.mpr (by simp))
  · rcases hs with ⟨r₁, rfl, m, r₂, rfl, hm, hr₂⟩
    subst hr₂
    simpa using mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
      (mem_fscaStrictWcnfRules_iff.mpr (by simp)) (hterm .a) hm
  · rcases hs with ⟨r₁, rfl, hr₁⟩; subst hr₁
    exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by simp))
  · subst hs; exact mem_languageFrom_nil (mem_fscaStrictWcnfRules_iff.mpr (by simp))
  · rcases hs with ⟨m, r₁, rfl, hm, r₂, rfl, hr₂⟩
    subst hr₂
    simpa using mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
      (mem_fscaStrictWcnfRules_iff.mpr (by simp)) hm (hterm .aBar)
  · rcases hs with ⟨r₁, rfl, hr₁⟩; subst hr₁
    exact mem_languageFrom_terminal (mem_fscaStrictWcnfRules_iff.mpr (by simp))
  · subst hs; exact mem_languageFrom_nil (mem_fscaStrictWcnfRules_iff.mpr (by simp))
  · rcases hs with ⟨r₁, rfl, v, r₂, rfl, hv, r₃, rfl, hr₃⟩
    subst hr₃
    have hfv : [.fBar i] ++ v ∈ languageFrom (fscaStrictWcnfGrammar ι) (.FV i) :=
      mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
        (mem_fscaStrictWcnfRules_iff.mpr (by simp))
        (hterm (.fBar i)) hv
    simpa [List.append_assoc] using
      mem_languageFrom_binary (g := fscaStrictWcnfGrammar ι)
        (mem_fscaStrictWcnfRules_iff.mpr (by simp))
        hfv (hterm (.f i))

private theorem rhsHolds_fscaStrict_to_wcnf {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : FscaWcnfNT ι → List (FscaTerm ι) → Prop)
    (rhs : List (Symbol (FscaTerm ι) (FscaWcnfNT ι))) (s : List (FscaTerm ι))
    (hs : RhsHolds (fscaStrictWcnfGrammar ι) P rhs s) :
    RhsHolds (fscaWcnfGrammar ι) P rhs s := by
  induction rhs generalizing s with
  | nil =>
    rw [rhsHolds_nil_iff] at hs ⊢
    exact hs
  | cons sym rhs ih =>
    cases sym with
    | terminal t =>
      rw [rhsHolds_terminal_iff] at hs ⊢
      rcases hs with ⟨v, hv, hrest⟩
      exact ⟨v, hv, ih v hrest⟩
    | nonterminal B =>
      rw [rhsHolds_nonterminal_iff] at hs ⊢
      rcases hs with ⟨u, v, huv, hu, hrest⟩
      exact ⟨u, v, huv, hu, ih v hrest⟩

private theorem fscaStrict_to_wcnf {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : FscaWcnfNT ι} {w : List (FscaTerm ι)}
    (hw : w ∈ languageFrom (fscaStrictWcnfGrammar ι) X) :
    w ∈ languageFrom (fscaWcnfGrammar ι) X := by
  refine languageFrom_induction (fscaStrictWcnfGrammar ι)
    (fun Y s ↦ s ∈ languageFrom (fscaWcnfGrammar ι) Y) ?_ hw
  intro r hr s hs
  have hs' : RhsHolds (fscaWcnfGrammar ι)
      (fun Y s ↦ s ∈ languageFrom (fscaWcnfGrammar ι) Y) r.output s :=
    rhsHolds_fscaStrict_to_wcnf _ r.output s hs
  by_cases hV : r = ⟨.V, [.nonterminal .DV, .nonterminal (.term .d)]⟩
  · subst hV
    have hm : s ∈ languageFrom (fscaWcnfGrammar ι) .M :=
      mem_languageFrom_of_rule (fscaWcnfGrammar ι)
        [.nonterminal .DV, .nonterminal (.term .d)]
        (mem_fscaWcnfRules_iff.mpr (by simp)) hs'
    exact mem_languageFrom_unary (g := fscaWcnfGrammar ι)
      (mem_fscaWcnfRules_iff.mpr (by simp)) hm
  · have hr' : r ∈ (fscaWcnfGrammar ι).rules := by
      replace hr := mem_fscaStrictWcnfRules_iff.mp hr
      apply mem_fscaWcnfRules_iff.mpr
      rcases hr with rfl | rfl | rfl | rfl | h5 | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp
      · simp
      · simp
      · simp
      · exact absurd h5 hV
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
    exact mem_languageFrom_of_rule (fscaWcnfGrammar ι) r.output hr' hs'

private abbrev FscaWcnfToOrigProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : FscaWcnfNT ι) (s : List (FscaTerm ι)) : Prop :=
  match X with
  | .M => s ∈ languageFrom (fscaOrigGrammar ι) .M
  | .DV => ∃ v, s = [.dBar] ++ v ∧ v ∈ languageFrom (fscaOrigGrammar ι) .V
  | .V => s ∈ languageFrom (fscaOrigGrammar ι) .V
  | .FV i => ∃ v, s = [.fBar i] ++ v ∧ v ∈ languageFrom (fscaOrigGrammar ι) .V
  | .A => s ∈ languageFrom (fscaOrigGrammar ι) .A
  | .ABar => s ∈ languageFrom (fscaOrigGrammar ι) .ABar
  | .term t => s = [t]

private theorem fscaWcnf_to_orig {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : FscaWcnfNT ι} {w : List (FscaTerm ι)}
    (hw : w ∈ languageFrom (fscaWcnfGrammar ι) X) :
    FscaWcnfToOrigProp ι X w := by
  have hA_eps : [] ∈ languageFrom (fscaOrigGrammar ι) .A :=
    mem_languageFrom_nil (mem_fscaOrigRules_iff.mpr (by simp))
  have hABar_eps : [] ∈ languageFrom (fscaOrigGrammar ι) .ABar :=
    mem_languageFrom_nil (mem_fscaOrigRules_iff.mpr (by simp))
  refine languageFrom_induction (fscaWcnfGrammar ι) (FscaWcnfToOrigProp ι) ?_ hw
  intro r hr s hs
  replace hr := mem_fscaWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases hs with ⟨u₁, r₁, rfl, ⟨v, rfl, hv⟩, u₂, r₂, rfl, rfl, hr₂⟩
    subst hr₂
    have res : .dBar :: (v ++ [.d]) ∈ languageFrom (fscaOrigGrammar ι) .M :=
      mem_languageFrom_of_rule (fscaOrigGrammar ι) [.terminal .dBar, .nonterminal .V, .terminal .d]
        (mem_fscaOrigRules_iff.mpr (by simp)) ⟨v ++ [.d], rfl, v, [.d], rfl, hv, [], rfl, rfl⟩
    simpa [List.append_assoc] using res
  · rcases hs with ⟨u₁, r₁, rfl, rfl, u₂, r₂, rfl, hv, hr₂⟩
    subst hr₂; exact ⟨u₂, by simp, hv⟩
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩
    subst hr₂
    exact mem_languageFrom_of_rule (fscaOrigGrammar ι)
      [.nonterminal .ABar, .nonterminal .V, .nonterminal .A]
      (mem_fscaOrigRules_iff.mpr (by simp))
      ⟨u₁, u₂, by simp, h1, u₂, [], by simp, h2, [], [], rfl, hA_eps, rfl⟩
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩
    subst hr₂
    exact mem_languageFrom_of_rule (fscaOrigGrammar ι)
      [.nonterminal .ABar, .nonterminal .V, .nonterminal .A]
      (mem_fscaOrigRules_iff.mpr (by simp))
      ⟨[], u₁ ++ u₂, by simp, hABar_eps, u₁, u₂, rfl, h1, u₂, [], by simp, h2, rfl⟩
  · rcases hs with ⟨m, r₁, rfl, hm, hr₁⟩
    subst hr₁
    simpa using mem_languageFrom_unary (g := fscaOrigGrammar ι)
      (mem_fscaOrigRules_iff.mpr (by simp)) hm
  · subst hs; exact mem_languageFrom_nil (mem_fscaOrigRules_iff.mpr (by simp))
  · rcases hs with ⟨u₁, r₁, rfl, rfl, m, r₂, rfl, hm, hr₂⟩
    subst hr₂
    exact mem_languageFrom_of_rule (fscaOrigGrammar ι) [.terminal .a, .nonterminal .M]
      (mem_fscaOrigRules_iff.mpr (by simp)) ⟨m, by simp, m, [], by simp, hm, rfl⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv
    exact mem_languageFrom_terminal (mem_fscaOrigRules_iff.mpr (by simp))
  · subst hs; exact mem_languageFrom_nil (mem_fscaOrigRules_iff.mpr (by simp))
  · rcases hs with ⟨m, r₁, rfl, hm, u₂, r₂, rfl, rfl, hr₂⟩
    subst hr₂
    exact mem_languageFrom_of_rule (fscaOrigGrammar ι) [.nonterminal .M, .terminal .aBar]
      (mem_fscaOrigRules_iff.mpr (by simp)) ⟨m, [.aBar], by simp, hm, [], rfl, rfl⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv
    exact mem_languageFrom_terminal (mem_fscaOrigRules_iff.mpr (by simp))
  · subst hs; exact mem_languageFrom_nil (mem_fscaOrigRules_iff.mpr (by simp))
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨u₁, r₁, rfl, ⟨v, rfl, hv⟩, u₂, r₂, rfl, rfl, hr₂⟩
    subst hr₂
    have res : .fBar i :: (v ++ [.f i]) ∈ languageFrom (fscaOrigGrammar ι) .V :=
      mem_languageFrom_of_rule (fscaOrigGrammar ι)
        [.terminal (.fBar i), .nonterminal .V, .terminal (.f i)]
        (mem_fscaOrigRules_iff.mpr (by simp))
        ⟨v ++ [.f i], rfl, v, [.f i], rfl, hv, [], rfl, rfl⟩
    simpa [List.append_assoc] using res
  · rcases hs with ⟨u₁, r₁, rfl, rfl, v, r₂, rfl, hv, hr₂⟩
    subst hr₂; exact ⟨v, by simp, hv⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl

/-- Figure 3 equivalence for `M` (`main.tex:321-349`): original, Figure 3(b), and strict-WCNF
FSCA grammars all generate the exact same language from `M`. -/
theorem fsca_language_M_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    languageFrom (fscaWcnfGrammar ι) .M = languageFrom (fscaOrigGrammar ι) .M ∧
    languageFrom (fscaStrictWcnfGrammar ι) .M = languageFrom (fscaOrigGrammar ι) .M := by
  refine ⟨?_, ?_⟩
  · ext w; exact ⟨fscaWcnf_to_orig, fun h ↦ fscaStrict_to_wcnf (fscaOrig_to_strict h)⟩
  · ext w; exact ⟨fun h ↦ fscaWcnf_to_orig (fscaStrict_to_wcnf h), fscaOrig_to_strict⟩

/-- Figure 3 equivalence for `V` (`main.tex:321-349`). -/
theorem fsca_language_V_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    languageFrom (fscaWcnfGrammar ι) .V = languageFrom (fscaOrigGrammar ι) .V ∧
    languageFrom (fscaStrictWcnfGrammar ι) .V = languageFrom (fscaOrigGrammar ι) .V := by
  refine ⟨?_, ?_⟩
  · ext w; exact ⟨fscaWcnf_to_orig, fun h ↦ fscaStrict_to_wcnf (fscaOrig_to_strict h)⟩
  · ext w; exact ⟨fun h ↦ fscaWcnf_to_orig (fscaStrict_to_wcnf h), fscaOrig_to_strict⟩

/-- Figure 3 equivalence for `A` (`main.tex:321-349`). -/
theorem fsca_language_A_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    languageFrom (fscaWcnfGrammar ι) .A = languageFrom (fscaOrigGrammar ι) .A ∧
    languageFrom (fscaStrictWcnfGrammar ι) .A = languageFrom (fscaOrigGrammar ι) .A := by
  refine ⟨?_, ?_⟩
  · ext w; exact ⟨fscaWcnf_to_orig, fun h ↦ fscaStrict_to_wcnf (fscaOrig_to_strict h)⟩
  · ext w; exact ⟨fun h ↦ fscaWcnf_to_orig (fscaStrict_to_wcnf h), fscaOrig_to_strict⟩

/-- Figure 3 equivalence for `ABar` (`main.tex:321-349`). -/
theorem fsca_language_ABar_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    languageFrom (fscaWcnfGrammar ι) .ABar = languageFrom (fscaOrigGrammar ι) .ABar ∧
    languageFrom (fscaStrictWcnfGrammar ι) .ABar = languageFrom (fscaOrigGrammar ι) .ABar := by
  refine ⟨?_, ?_⟩
  · ext w; exact ⟨fscaWcnf_to_orig, fun h ↦ fscaStrict_to_wcnf (fscaOrig_to_strict h)⟩
  · ext w; exact ⟨fun h ↦ fscaWcnf_to_orig (fscaStrict_to_wcnf h), fscaOrig_to_strict⟩

/-- Figure 3 CFL-reachability equivalence on any edge-labeled graph `G`. -/
theorem fsca_cflr_equiv {V : Type*} (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Cslib.LTS V (FscaTerm ι)) (i j : V) :
    .M ∈ cflReachable (fscaStrictWcnfGrammar ι) G i j ↔
      .M ∈ cflReachable (fscaOrigGrammar ι) G i j :=
  cflReachable_iff_of_languageFrom_eq (fsca_language_M_eq ι).2 G i j

end FSCA

/-! ### Figure 4: Context-Sensitive C/C++ Value-Flow (CSCVF, `main.tex:351-376`) -/

section CSCVF

/-- Terminals of the Context-Sensitive C/C++ Value-Flow (CSCVF) grammars (`main.tex:351-376`),
parameterized by a call-site index type `ι`. -/
inductive CscvfTerm (ι : Type)
  | a
  | call (i : ι)
  | ret (i : ι)
deriving DecidableEq

/-- Nonterminal of the original CSCVF CFG (`fig:cfg:cscvf`, `main.tex:355-360`). -/
inductive CscvfOrigNT
  | A
deriving DecidableEq

/-- Nonterminals of the WCNF CSCVF grammar (`fig:wcnf:cscvf`, `main.tex:367-371`). -/
inductive CscvfWcnfNT (ι : Type)
  | A
  | AH
  | AR (i : ι)
  | term (t : CscvfTerm ι)
deriving DecidableEq

/-- Rule set of the original CSCVF CFG (`fig:cfg:cscvf`). -/
def cscvfOrigRules (ι : Type) [Fintype ι] [DecidableEq ι] :
    Finset (ContextFreeRule (CscvfTerm ι) CscvfOrigNT) :=
  ([ ⟨.A, [.nonterminal .A, .nonterminal .A]⟩,
     ⟨.A, [.terminal .a]⟩,
     ⟨.A, []⟩ ] :
      List (ContextFreeRule (CscvfTerm ι) CscvfOrigNT)).toFinset ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.A, [.terminal (.call i), .nonterminal .A, .terminal (.ret i)]⟩)

/-- Original CSCVF CFG (`fig:cfg:cscvf`, `main.tex:355-360`). -/
abbrev cscvfOrigGrammar (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContextFreeGrammar (CscvfTerm ι) where
  NT := CscvfOrigNT
  initial := .A
  rules := cscvfOrigRules ι

/-- Characterization of rule membership in `cscvfOrigGrammar ι`. -/
theorem mem_cscvfOrigRules_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ContextFreeRule (CscvfTerm ι) CscvfOrigNT} :
    r ∈ (cscvfOrigGrammar ι).rules ↔
      r = ⟨.A, [.nonterminal .A, .nonterminal .A]⟩ ∨
      r = ⟨.A, [.terminal .a]⟩ ∨
      r = ⟨.A, []⟩ ∨
      (∃ i : ι, r = ⟨.A, [.terminal (.call i), .nonterminal .A, .terminal (.ret i)]⟩) := by
  change r ∈ cscvfOrigRules ι ↔ _
  unfold cscvfOrigRules
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := r), or_assoc]

/-- Rule set of the WCNF CSCVF grammar (`fig:wcnf:cscvf`). -/
def cscvfWcnfRules (ι : Type) [Fintype ι] [DecidableEq ι] :
    Finset (ContextFreeRule (CscvfTerm ι) (CscvfWcnfNT ι)) :=
  ([ ⟨.A, [.nonterminal .A, .nonterminal (.term .a)]⟩,
     ⟨.A, [.nonterminal .A, .nonterminal .AH]⟩,
     ⟨.A, []⟩,
     ⟨.term .a, [.terminal .a]⟩ ] :
      List (ContextFreeRule (CscvfTerm ι) (CscvfWcnfNT ι))).toFinset ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.AH, [.nonterminal (.term (.call i)), .nonterminal (.AR i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.AR i, [.nonterminal .A, .nonterminal (.term (.ret i))]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.call i), [.terminal (.call i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.ret i), [.terminal (.ret i)]⟩)

/-- WCNF CSCVF grammar (`fig:wcnf:cscvf`, `main.tex:367-371`). -/
abbrev cscvfWcnfGrammar (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContextFreeGrammar (CscvfTerm ι) where
  NT := CscvfWcnfNT ι
  initial := .A
  rules := cscvfWcnfRules ι

/-- Characterization of rule membership in `cscvfWcnfGrammar ι`. -/
theorem mem_cscvfWcnfRules_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ContextFreeRule (CscvfTerm ι) (CscvfWcnfNT ι)} :
    r ∈ (cscvfWcnfGrammar ι).rules ↔
      r = ⟨.A, [.nonterminal .A, .nonterminal (.term .a)]⟩ ∨
      r = ⟨.A, [.nonterminal .A, .nonterminal .AH]⟩ ∨
      r = ⟨.A, []⟩ ∨
      r = ⟨.term .a, [.terminal .a]⟩ ∨
      (∃ i : ι, r = ⟨.AH, [.nonterminal (.term (.call i)), .nonterminal (.AR i)]⟩) ∨
      (∃ i : ι, r = ⟨.AR i, [.nonterminal .A, .nonterminal (.term (.ret i))]⟩) ∨
      (∃ i : ι, r = ⟨.term (.call i), [.terminal (.call i)]⟩) ∨
      (∃ i : ι, r = ⟨.term (.ret i), [.terminal (.ret i)]⟩) := by
  change r ∈ cscvfWcnfRules ι ↔ _
  unfold cscvfWcnfRules
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := r), or_assoc]

/-- `cscvfWcnfGrammar ι` literally satisfies Weak Chomsky Normal Form (Definition 1). -/
theorem cscvfWcnfGrammar_isWCNF (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsWCNF (cscvfWcnfGrammar ι) := by
  refine isWCNF_iff.mpr fun r hr ↦ ?_
  replace hr := mem_cscvfWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    first
    | exact isWCNFRule_nil _
    | exact isWCNFRule_terminal _ _
    | exact isWCNFRule_binary _ _ _

private abbrev CscvfAAppendProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : CscvfWcnfNT ι) (s : List (CscvfTerm ι)) : Prop :=
  match X with
  | .A => ∀ u', u' ∈ languageFrom (cscvfWcnfGrammar ι) .A →
      u' ++ s ∈ languageFrom (cscvfWcnfGrammar ι) .A
  | _ => s ∈ languageFrom (cscvfWcnfGrammar ι) X

private theorem cscvfWcnf_A_append {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v : List (CscvfTerm ι)}
    (hu : u ∈ languageFrom (cscvfWcnfGrammar ι) .A)
    (hv : v ∈ languageFrom (cscvfWcnfGrammar ι) .A) :
    u ++ v ∈ languageFrom (cscvfWcnfGrammar ι) .A := by
  have hA_eps : [] ∈ languageFrom (cscvfWcnfGrammar ι) .A :=
    mem_languageFrom_nil (mem_cscvfWcnfRules_iff.mpr (by simp))
  have hmain : CscvfAAppendProp ι .A v := by
    refine languageFrom_induction (cscvfWcnfGrammar ι) (CscvfAAppendProp ι) ?_ hv
    intro r hr s hs
    replace hr := mem_cscvfWcnfRules_iff.mp hr
    rcases hr with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · intro u' hu'
      rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩
      subst hr₂
      simpa [List.append_assoc] using
        mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
          (mem_cscvfWcnfRules_iff.mpr (by simp)) (h1 u' hu') h2
    · intro u' hu'
      rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩
      subst hr₂
      simpa [List.append_assoc] using
        mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
          (mem_cscvfWcnfRules_iff.mpr (by simp)) (h1 u' hu') h2
    · intro u' hu'; subst hs; simpa using hu'
    · rcases hs with ⟨v, rfl, hv⟩; subst hv
      exact mem_languageFrom_terminal (mem_cscvfWcnfRules_iff.mpr (by simp))
    · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩; subst hr₂
      simpa using mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
        (mem_cscvfWcnfRules_iff.mpr (by simp)) h1 h2
    · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩
      subst hr₂
      have hA : u₁ ∈ languageFrom (cscvfWcnfGrammar ι) .A := by simpa using h1 [] hA_eps
      simpa using mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
        (mem_cscvfWcnfRules_iff.mpr (by simp)) hA h2
    · rcases hs with ⟨v, rfl, hv⟩; subst hv
      exact mem_languageFrom_terminal (mem_cscvfWcnfRules_iff.mpr (by simp))
    · rcases hs with ⟨v, rfl, hv⟩; subst hv
      exact mem_languageFrom_terminal (mem_cscvfWcnfRules_iff.mpr (by simp))
  exact hmain u hu

private theorem cscvfOrig_to_wcnf {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : CscvfOrigNT} {w : List (CscvfTerm ι)}
    (hw : w ∈ languageFrom (cscvfOrigGrammar ι) X) :
    w ∈ languageFrom (cscvfWcnfGrammar ι) .A := by
  have hA_eps : [] ∈ languageFrom (cscvfWcnfGrammar ι) .A :=
    mem_languageFrom_nil (mem_cscvfWcnfRules_iff.mpr (by simp))
  have ha : [.a] ∈ languageFrom (cscvfWcnfGrammar ι) (.term .a) :=
    mem_languageFrom_terminal (mem_cscvfWcnfRules_iff.mpr (by simp))
  refine languageFrom_induction (cscvfOrigGrammar ι)
    (fun _ s ↦ s ∈ languageFrom (cscvfWcnfGrammar ι) .A) ?_ hw
  intro r hr s hs
  replace hr := mem_cscvfOrigRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | ⟨i, rfl⟩
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩
    subst hr₂; simpa using cscvfWcnf_A_append h1 h2
  · rcases hs with ⟨v, rfl, hv⟩; subst hv
    simpa using mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
      (mem_cscvfWcnfRules_iff.mpr (by simp)) hA_eps ha
  · subst hs; exact hA_eps
  · rcases hs with ⟨r₁, rfl, a, r₂, rfl, hA, r₃, rfl, hr₃⟩
    subst hr₃
    have hcall : [.call i] ∈ languageFrom (cscvfWcnfGrammar ι) (.term (.call i)) :=
      mem_languageFrom_terminal (mem_cscvfWcnfRules_iff.mpr (by
        simp))
    have hret : [.ret i] ∈ languageFrom (cscvfWcnfGrammar ι) (.term (.ret i)) :=
      mem_languageFrom_terminal (mem_cscvfWcnfRules_iff.mpr (by
        simp))
    have har : a ++ [.ret i] ∈ languageFrom (cscvfWcnfGrammar ι) (.AR i) :=
      mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
        (mem_cscvfWcnfRules_iff.mpr (by simp)) hA hret
    have hah : [.call i] ++ (a ++ [.ret i]) ∈ languageFrom (cscvfWcnfGrammar ι) .AH :=
      mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
        (mem_cscvfWcnfRules_iff.mpr (by simp)) hcall har
    simpa [List.append_assoc] using
      mem_languageFrom_binary (g := cscvfWcnfGrammar ι)
        (mem_cscvfWcnfRules_iff.mpr (by simp)) hA_eps hah

private abbrev CscvfWcnfToOrigProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : CscvfWcnfNT ι) (s : List (CscvfTerm ι)) : Prop :=
  match X with
  | .A => s ∈ languageFrom (cscvfOrigGrammar ι) .A
  | .AH => s ∈ languageFrom (cscvfOrigGrammar ι) .A
  | .AR i => ∃ a, s = a ++ [.ret i] ∧ a ∈ languageFrom (cscvfOrigGrammar ι) .A
  | .term t => s = [t]

private theorem cscvfWcnf_to_orig {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : CscvfWcnfNT ι} {w : List (CscvfTerm ι)}
    (hw : w ∈ languageFrom (cscvfWcnfGrammar ι) X) :
    CscvfWcnfToOrigProp ι X w := by
  have hA_a : [.a] ∈ languageFrom (cscvfOrigGrammar ι) .A :=
    mem_languageFrom_terminal (mem_cscvfOrigRules_iff.mpr (by simp))
  refine languageFrom_induction (cscvfWcnfGrammar ι) (CscvfWcnfToOrigProp ι) ?_ hw
  intro r hr s hs
  replace hr := mem_cscvfWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, rfl, hr₂⟩
    subst hr₂
    simpa using mem_languageFrom_binary (g := cscvfOrigGrammar ι)
      (mem_cscvfOrigRules_iff.mpr (by simp)) h1 hA_a
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, hr₂⟩
    subst hr₂
    simpa using mem_languageFrom_binary (g := cscvfOrigGrammar ι)
      (mem_cscvfOrigRules_iff.mpr (by simp)) h1 h2
  · subst hs; exact mem_languageFrom_nil (mem_cscvfOrigRules_iff.mpr (by simp))
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨u₁, r₁, rfl, rfl, u₂, r₂, rfl, ⟨a, rfl, ha⟩, hr₂⟩
    subst hr₂
    have res : .call i :: (a ++ [.ret i]) ∈ languageFrom (cscvfOrigGrammar ι) .A :=
      mem_languageFrom_of_rule (cscvfOrigGrammar ι)
        [.terminal (.call i), .nonterminal .A, .terminal (.ret i)]
        (mem_cscvfOrigRules_iff.mpr (by simp))
        ⟨a ++ [.ret i], rfl, a, [.ret i], rfl, ha, [], rfl, rfl⟩
    simpa [List.append_assoc] using res
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, rfl, hr₂⟩
    subst hr₂; exact ⟨u₁, by simp, h1⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl

/-- Figure 4 equivalence (`main.tex:351-376`): the WCNF CSCVF grammar generates the exact same
language as the original CSCVF CFG. -/
theorem cscvf_language_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    (cscvfWcnfGrammar ι).language = (cscvfOrigGrammar ι).language := by
  rw [← languageFrom_initial, ← languageFrom_initial]
  ext w
  exact ⟨cscvfWcnf_to_orig, cscvfOrig_to_wcnf⟩

/-- Figure 4 CFL-reachability equivalence on any edge-labeled graph `G`. -/
theorem cscvf_cflr_equiv {V : Type*} (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Cslib.LTS V (CscvfTerm ι)) (i j : V) :
    .A ∈ cflReachable (cscvfWcnfGrammar ι) G i j ↔
      .A ∈ cflReachable (cscvfOrigGrammar ι) G i j := by
  have heq : languageFrom (cscvfWcnfGrammar ι) .A = languageFrom (cscvfOrigGrammar ι) .A := by
    have h := cscvf_language_eq ι
    rw [← languageFrom_initial, ← languageFrom_initial] at h
    exact h
  exact cflReachable_iff_of_languageFrom_eq heq G i j

end CSCVF

end Papers.arxiv_2401_11029
