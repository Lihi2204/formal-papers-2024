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
import Mathlib.Data.Finset.Image

/-!
# Optimization 5 Grammar Equivalences: FSJPT & FICA (Figures 1–2, `arXiv:2401.11029`)

This module formalizes Optimization 5 (`main.tex:120, 236`) and Appendix B Figures 1 and 2
(`main.tex:256-319`) of Ilia Muravev,
*Optimization of the Context-Free Language Reachability Matrix-Based Algorithm*
(`arXiv:2401.11029`).

## Main definitions

* `Papers.arxiv_2401_11029.FsjptTerm`, `fsjptOrigGrammar`, `fsjptWcnfGrammar`: Figure 1
  (`fig:cfg:fsjpt` and `fig:wcnf:fsjpt`, `main.tex:256-289`) for Field-Sensitive Java Points-To
  analysis, parameterized over an arbitrary finite field-index type `ι`.
* `Papers.arxiv_2401_11029.FicaTerm`, `ficaOrigGrammar`, `ficaWcnfGrammar`: Figure 2
  (`fig:cfg:fica` and `fig:wcnf:fica`, `main.tex:291-319`) for Field-Insensitive C/C++ Alias
  analysis.

## Main results

* `Papers.arxiv_2401_11029.fsjptWcnfGrammar_isWCNF`, `fsjpt_language_PT_eq`,
  `fsjpt_language_FT_eq`, `fsjpt_cflr_equiv`: exact WCNF, language, and CFL-reachability
  equivalences for Figure 1 (`PT` and `FT`).
* `Papers.arxiv_2401_11029.ficaWcnfGrammar_isWCNF`, `fica_language_M_eq`, `fica_cflr_equiv`,
  `ficaWcnf_no_value_alias_nonterminal`: exact WCNF, memory-alias language, and CFL-reachability
  equivalences for Figure 2 (`M`), plus Footnote 5 (`main.tex:120`) showing no nonterminal of
  `ficaWcnfGrammar` generates the value-alias language `V`.
-/

public section

namespace Papers.arxiv_2401_11029

open Cslib

/-! ### Figure 1: Field-Sensitive Java Points-To (FSJPT, `main.tex:256-289`) -/

section FSJPT

/-- Terminals of the Field-Sensitive Java Points-To (FSJPT) grammars (`main.tex:256-289`),
parameterized by a field-index type `ι`. -/
inductive FsjptTerm (ι : Type)
  | alloc
  | allocBar
  | assign
  | assignBar
  | load (i : ι)
  | loadBar (i : ι)
  | store (i : ι)
  | storeBar (i : ι)
deriving DecidableEq

/-- Nonterminals of the original FSJPT CFG (`fig:cfg:fsjpt`, `main.tex:260-268`). -/
inductive FsjptOrigNT
  | PT
  | PTH
  | FT
  | FTH
  | Al
deriving DecidableEq

/-- Nonterminals of the optimized FSJPT WCNF grammar (`fig:wcnf:fsjpt`, `main.tex:275-284`),
including pre-terminals `term t` lifting terminals into binary rules. -/
inductive FsjptWcnfNT (ι : Type)
  | PT
  | FT
  | LPFS (i : ι)
  | LP (i : ι)
  | FS (i : ι)
  | SPFL (i : ι)
  | SP (i : ι)
  | FL (i : ι)
  | term (t : FsjptTerm ι)
deriving DecidableEq

/-- Rule set of the original FSJPT CFG (`fig:cfg:fsjpt`). -/
def fsjptOrigRules (ι : Type) [Fintype ι] [DecidableEq ι] :
    Finset (ContextFreeRule (FsjptTerm ι) FsjptOrigNT) :=
  ([ ⟨.PT, [.nonterminal .PTH, .terminal .alloc]⟩,
     ⟨.PTH, []⟩,
     ⟨.PTH, [.terminal .assign, .nonterminal .PTH]⟩,
     ⟨.FT, [.terminal .allocBar, .nonterminal .FTH]⟩,
     ⟨.FTH, []⟩,
     ⟨.FTH, [.terminal .assignBar, .nonterminal .FTH]⟩,
     ⟨.Al, [.nonterminal .PT, .nonterminal .FT]⟩ ] :
      List (ContextFreeRule (FsjptTerm ι) FsjptOrigNT)).toFinset ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.PTH, [.terminal (.load i), .nonterminal .Al, .terminal (.store i), .nonterminal .PTH]⟩) ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.FTH, [.terminal (.storeBar i), .nonterminal .Al,
            .terminal (.loadBar i), .nonterminal .FTH]⟩)

/-- Original FSJPT CFG (`fig:cfg:fsjpt`, `main.tex:260-268`). -/
abbrev fsjptOrigGrammar (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContextFreeGrammar (FsjptTerm ι) where
  NT := FsjptOrigNT
  initial := .PT
  rules := fsjptOrigRules ι

/-- Characterization of rule membership in `fsjptOrigGrammar ι`. -/
theorem mem_fsjptOrigRules_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ContextFreeRule (FsjptTerm ι) FsjptOrigNT} :
    r ∈ (fsjptOrigGrammar ι).rules ↔
      r = ⟨.PT, [.nonterminal .PTH, .terminal .alloc]⟩ ∨
      r = ⟨.PTH, []⟩ ∨
      r = ⟨.PTH, [.terminal .assign, .nonterminal .PTH]⟩ ∨
      r = ⟨.FT, [.terminal .allocBar, .nonterminal .FTH]⟩ ∨
      r = ⟨.FTH, []⟩ ∨
      r = ⟨.FTH, [.terminal .assignBar, .nonterminal .FTH]⟩ ∨
      r = ⟨.Al, [.nonterminal .PT, .nonterminal .FT]⟩ ∨
      (∃ i : ι, r = ⟨.PTH, [.terminal (.load i), .nonterminal .Al,
                            .terminal (.store i), .nonterminal .PTH]⟩) ∨
      (∃ i : ι, r = ⟨.FTH, [.terminal (.storeBar i), .nonterminal .Al,
                            .terminal (.loadBar i), .nonterminal .FTH]⟩) := by
  change r ∈ fsjptOrigRules ι ↔ _
  unfold fsjptOrigRules
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := r), or_assoc]

/-- Rule set of the optimized FSJPT WCNF grammar (`fig:wcnf:fsjpt`). -/
def fsjptWcnfRules (ι : Type) [Fintype ι] [DecidableEq ι] :
    Finset (ContextFreeRule (FsjptTerm ι) (FsjptWcnfNT ι)) :=
  ([ ⟨.PT, [.terminal .alloc]⟩,
     ⟨.PT, [.nonterminal (.term .assign), .nonterminal .PT]⟩,
     ⟨.FT, [.terminal .allocBar]⟩,
     ⟨.FT, [.nonterminal .FT, .nonterminal (.term .assignBar)]⟩,
     ⟨.term .alloc, [.terminal .alloc]⟩,
     ⟨.term .allocBar, [.terminal .allocBar]⟩,
     ⟨.term .assign, [.terminal .assign]⟩,
     ⟨.term .assignBar, [.terminal .assignBar]⟩ ] :
      List (ContextFreeRule (FsjptTerm ι) (FsjptWcnfNT ι))).toFinset ∪
  (Finset.univ.image fun i : ι ↦ ⟨.PT, [.nonterminal (.LPFS i), .nonterminal .PT]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.FT, [.nonterminal .FT, .nonterminal (.SPFL i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.LPFS i, [.nonterminal (.LP i), .nonterminal (.FS i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.LP i, [.nonterminal (.term (.load i)), .nonterminal .PT]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.FS i, [.nonterminal .FT, .nonterminal (.term (.store i))]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.SPFL i, [.nonterminal (.SP i), .nonterminal (.FL i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.SP i, [.nonterminal (.term (.storeBar i)), .nonterminal .PT]⟩) ∪
  (Finset.univ.image fun i : ι ↦
    ⟨.FL i, [.nonterminal .FT, .nonterminal (.term (.loadBar i))]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.load i), [.terminal (.load i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.loadBar i), [.terminal (.loadBar i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.store i), [.terminal (.store i)]⟩) ∪
  (Finset.univ.image fun i : ι ↦ ⟨.term (.storeBar i), [.terminal (.storeBar i)]⟩)

/-- Optimized FSJPT WCNF grammar (`fig:wcnf:fsjpt`, `main.tex:275-284`, Optimization 5). -/
abbrev fsjptWcnfGrammar (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContextFreeGrammar (FsjptTerm ι) where
  NT := FsjptWcnfNT ι
  initial := .PT
  rules := fsjptWcnfRules ι

/-- Characterization of rule membership in `fsjptWcnfGrammar ι`. -/
theorem mem_fsjptWcnfRules_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ContextFreeRule (FsjptTerm ι) (FsjptWcnfNT ι)} :
    r ∈ (fsjptWcnfGrammar ι).rules ↔
      r = ⟨.PT, [.terminal .alloc]⟩ ∨
      r = ⟨.PT, [.nonterminal (.term .assign), .nonterminal .PT]⟩ ∨
      r = ⟨.FT, [.terminal .allocBar]⟩ ∨
      r = ⟨.FT, [.nonterminal .FT, .nonterminal (.term .assignBar)]⟩ ∨
      r = ⟨.term .alloc, [.terminal .alloc]⟩ ∨
      r = ⟨.term .allocBar, [.terminal .allocBar]⟩ ∨
      r = ⟨.term .assign, [.terminal .assign]⟩ ∨
      r = ⟨.term .assignBar, [.terminal .assignBar]⟩ ∨
      (∃ i : ι, r = ⟨.PT, [.nonterminal (.LPFS i), .nonterminal .PT]⟩) ∨
      (∃ i : ι, r = ⟨.FT, [.nonterminal .FT, .nonterminal (.SPFL i)]⟩) ∨
      (∃ i : ι, r = ⟨.LPFS i, [.nonterminal (.LP i), .nonterminal (.FS i)]⟩) ∨
      (∃ i : ι, r = ⟨.LP i, [.nonterminal (.term (.load i)), .nonterminal .PT]⟩) ∨
      (∃ i : ι, r = ⟨.FS i, [.nonterminal .FT, .nonterminal (.term (.store i))]⟩) ∨
      (∃ i : ι, r = ⟨.SPFL i, [.nonterminal (.SP i), .nonterminal (.FL i)]⟩) ∨
      (∃ i : ι, r = ⟨.SP i, [.nonterminal (.term (.storeBar i)), .nonterminal .PT]⟩) ∨
      (∃ i : ι, r = ⟨.FL i, [.nonterminal .FT, .nonterminal (.term (.loadBar i))]⟩) ∨
      (∃ i : ι, r = ⟨.term (.load i), [.terminal (.load i)]⟩) ∨
      (∃ i : ι, r = ⟨.term (.loadBar i), [.terminal (.loadBar i)]⟩) ∨
      (∃ i : ι, r = ⟨.term (.store i), [.terminal (.store i)]⟩) ∨
      (∃ i : ι, r = ⟨.term (.storeBar i), [.terminal (.storeBar i)]⟩) := by
  change r ∈ fsjptWcnfRules ι ↔ _
  unfold fsjptWcnfRules
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := r), or_assoc]

/-- `fsjptWcnfGrammar ι` literally satisfies Weak Chomsky Normal Form (Definition 1). -/
theorem fsjptWcnfGrammar_isWCNF (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsWCNF (fsjptWcnfGrammar ι) := by
  refine isWCNF_iff.mpr fun r hr ↦ ?_
  replace hr := mem_fsjptWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    first
    | exact isWCNFRule_terminal _ _
    | exact isWCNFRule_binary _ _ _

private abbrev FsjptPTHAppendProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : FsjptOrigNT) (s : List (FsjptTerm ι)) : Prop :=
  match X with
  | .PTH => ∀ v', v' ∈ languageFrom (fsjptOrigGrammar ι) .PTH →
      s ++ v' ∈ languageFrom (fsjptOrigGrammar ι) .PTH
  | _ => s ∈ languageFrom (fsjptOrigGrammar ι) X

private theorem fsjptOrig_PTH_append {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v : List (FsjptTerm ι)}
    (hu : u ∈ languageFrom (fsjptOrigGrammar ι) .PTH)
    (hv : v ∈ languageFrom (fsjptOrigGrammar ι) .PTH) :
    u ++ v ∈ languageFrom (fsjptOrigGrammar ι) .PTH := by
  have hPTH_eps : [] ∈ languageFrom (fsjptOrigGrammar ι) .PTH :=
    mem_languageFrom_nil (mem_fsjptOrigRules_iff.mpr (by simp))
  have hmain : FsjptPTHAppendProp ι .PTH u := by
    refine languageFrom_induction (fsjptOrigGrammar ι) (FsjptPTHAppendProp ι) ?_ hu
    intro r hr s hs
    replace hr := mem_fsjptOrigRules_iff.mp hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases hs with ⟨u₁, u₂, rfl, h1, v₂, rfl, h2⟩
      subst h2
      have hu₁ : u₁ ∈ languageFrom (fsjptOrigGrammar ι) .PTH := by simpa using h1 [] hPTH_eps
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.nonterminal .PTH, .terminal .alloc]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨u₁, [.alloc], rfl, hu₁, [], rfl, rfl⟩
    · intro v' hv'; subst hs; exact hv'
    · intro v' hv'
      rcases hs with ⟨t, rfl, a, b, rfl, ha, hb⟩
      subst hb
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .assign, .nonterminal .PTH]
        (mem_fsjptOrigRules_iff.mpr (by simp))
        ⟨a ++ v', by simp, a ++ v', [], by simp, ha v' hv', rfl⟩
    · rcases hs with ⟨v₁, rfl, u₁, u₂, rfl, h1, h2⟩
      subst h2
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .allocBar, .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨u₁, by simp, u₁, [], by simp, h1, rfl⟩
    · subst hs; exact mem_languageFrom_nil (mem_fsjptOrigRules_iff.mpr (by simp))
    · rcases hs with ⟨v₁, rfl, u₁, u₂, rfl, h1, h2⟩
      subst h2
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .assignBar, .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨u₁, by simp, u₁, [], by simp, h1, rfl⟩
    · rcases hs with ⟨u₁, u₂, rfl, h1, u₃, u₄, rfl, h2, h3⟩
      subst h3
      simpa using mem_languageFrom_binary (mem_fsjptOrigRules_iff.mpr (by simp)) h1 h2
    · intro v' hv'
      rcases hs with ⟨t₁, rfl, al, r₁, rfl, hal, t₂, rfl, pth, r₂, rfl, hpth, hr₂⟩
      subst hr₂
      refine mem_languageFrom_of_rule (fsjptOrigGrammar ι)
        [.terminal (.load i), .nonterminal .Al, .terminal (.store i), .nonterminal .PTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ?_
      exact ⟨al ++ .store i :: (pth ++ v'), by simp [List.append_assoc],
        al, .store i :: (pth ++ v'), rfl, hal,
        pth ++ v', rfl, pth ++ v', [], by simp, hpth v' hv', rfl⟩
    · rcases hs with ⟨t₁, rfl, al, r₁, rfl, hal, t₂, rfl, fth, r₂, rfl, hfth, hr₂⟩
      subst hr₂
      refine mem_languageFrom_of_rule (fsjptOrigGrammar ι)
        [.terminal (.storeBar i), .nonterminal .Al, .terminal (.loadBar i), .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ?_
      exact ⟨al ++ .loadBar i :: fth, by simp,
        al, .loadBar i :: fth, rfl, hal, fth, rfl, fth, [], by simp, hfth, rfl⟩
  exact hmain v hv

private abbrev FsjptFTHAppendProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : FsjptOrigNT) (s : List (FsjptTerm ι)) : Prop :=
  match X with
  | .FTH => ∀ v', v' ∈ languageFrom (fsjptOrigGrammar ι) .FTH →
      s ++ v' ∈ languageFrom (fsjptOrigGrammar ι) .FTH
  | _ => s ∈ languageFrom (fsjptOrigGrammar ι) X

private theorem fsjptOrig_FTH_append {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v : List (FsjptTerm ι)}
    (hu : u ∈ languageFrom (fsjptOrigGrammar ι) .FTH)
    (hv : v ∈ languageFrom (fsjptOrigGrammar ι) .FTH) :
    u ++ v ∈ languageFrom (fsjptOrigGrammar ι) .FTH := by
  have hFTH_eps : [] ∈ languageFrom (fsjptOrigGrammar ι) .FTH :=
    mem_languageFrom_nil (mem_fsjptOrigRules_iff.mpr (by simp))
  have hmain : FsjptFTHAppendProp ι .FTH u := by
    refine languageFrom_induction (fsjptOrigGrammar ι) (FsjptFTHAppendProp ι) ?_ hu
    intro r hr s hs
    replace hr := mem_fsjptOrigRules_iff.mp hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases hs with ⟨u₁, u₂, rfl, h1, v₂, rfl, h2⟩
      subst h2
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.nonterminal .PTH, .terminal .alloc]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨u₁, [.alloc], rfl, h1, [], rfl, rfl⟩
    · subst hs; exact mem_languageFrom_nil (mem_fsjptOrigRules_iff.mpr (by simp))
    · rcases hs with ⟨v₁, rfl, u₁, u₂, rfl, h1, h2⟩
      subst h2
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .assign, .nonterminal .PTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨u₁, by simp, u₁, [], by simp, h1, rfl⟩
    · rcases hs with ⟨v₁, rfl, u₁, u₂, rfl, h1, h2⟩
      subst h2
      have hu₁ : u₁ ∈ languageFrom (fsjptOrigGrammar ι) .FTH := by simpa using h1 [] hFTH_eps
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .allocBar, .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨u₁, by simp, u₁, [], by simp, hu₁, rfl⟩
    · intro v' hv'; subst hs; exact hv'
    · intro v' hv'
      rcases hs with ⟨t, rfl, a, b, rfl, ha, hb⟩
      subst hb
      exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .assignBar, .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp))
        ⟨a ++ v', by simp, a ++ v', [], by simp, ha v' hv', rfl⟩
    · rcases hs with ⟨u₁, u₂, rfl, h1, u₃, u₄, rfl, h2, h3⟩
      subst h3
      simpa using mem_languageFrom_binary (mem_fsjptOrigRules_iff.mpr (by simp)) h1 h2
    · rcases hs with ⟨t₁, rfl, al, r₁, rfl, hal, t₂, rfl, pth, r₂, rfl, hpth, hr₂⟩
      subst hr₂
      refine mem_languageFrom_of_rule (fsjptOrigGrammar ι)
        [.terminal (.load i), .nonterminal .Al, .terminal (.store i), .nonterminal .PTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ?_
      exact ⟨al ++ .store i :: pth, by simp,
        al, .store i :: pth, rfl, hal, pth, rfl, pth, [], by simp, hpth, rfl⟩
    · intro v' hv'
      rcases hs with ⟨t₁, rfl, al, r₁, rfl, hal, t₂, rfl, fth, r₂, rfl, hfth, hr₂⟩
      subst hr₂
      refine mem_languageFrom_of_rule (fsjptOrigGrammar ι)
        [.terminal (.storeBar i), .nonterminal .Al, .terminal (.loadBar i), .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ?_
      exact ⟨al ++ .loadBar i :: (fth ++ v'), by simp [List.append_assoc],
        al, .loadBar i :: (fth ++ v'), rfl, hal,
        fth ++ v', rfl, fth ++ v', [], by simp, hfth v' hv', rfl⟩
  exact hmain v hv

private abbrev FsjptOrigToWcnfProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : FsjptOrigNT) (s : List (FsjptTerm ι)) : Prop :=
  match X with
  | .PT => s ∈ languageFrom (fsjptWcnfGrammar ι) .PT
  | .PTH => ∀ u, u ∈ languageFrom (fsjptWcnfGrammar ι) .PT →
      s ++ u ∈ languageFrom (fsjptWcnfGrammar ι) .PT
  | .FT => s ∈ languageFrom (fsjptWcnfGrammar ι) .FT
  | .FTH => ∀ u, u ∈ languageFrom (fsjptWcnfGrammar ι) .FT →
      u ++ s ∈ languageFrom (fsjptWcnfGrammar ι) .FT
  | .Al => ∃ x y, s = x ++ y ∧
      x ∈ languageFrom (fsjptWcnfGrammar ι) .PT ∧
      y ∈ languageFrom (fsjptWcnfGrammar ι) .FT

private theorem fsjptOrig_to_wcnf {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : FsjptOrigNT} {w : List (FsjptTerm ι)}
    (hw : w ∈ languageFrom (fsjptOrigGrammar ι) X) :
    FsjptOrigToWcnfProp ι X w := by
  have hterm : ∀ t : FsjptTerm ι, [t] ∈ languageFrom (fsjptWcnfGrammar ι) (.term t) := by
    intro t
    cases t with
    | alloc => exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by simp))
    | allocBar => exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by simp))
    | assign => exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by simp))
    | assignBar => exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by simp))
    | load i =>
      exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by
        simp))
    | loadBar i =>
      exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by
        simp))
    | store i =>
      exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by
        simp))
    | storeBar i =>
      exact mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by
        simp))
  refine languageFrom_induction (fsjptOrigGrammar ι) (FsjptOrigToWcnfProp ι) ?_ hw
  intro r hr s hs
  replace hr := mem_fsjptOrigRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases hs with ⟨u₁, u₂, rfl, h1, v₂, rfl, h2⟩
    subst h2
    exact h1 [.alloc] (mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by simp)))
  · intro u hu; subst hs; exact hu
  · intro u hu
    rcases hs with ⟨v₁, rfl, a, b, rfl, ha, hb⟩
    subst hb
    simpa using mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
      (mem_fsjptWcnfRules_iff.mpr (by simp)) (hterm .assign) (ha u hu)
  · rcases hs with ⟨v₁, rfl, u₁, u₂, rfl, h1, h2⟩
    subst h2
    simpa using h1 [.allocBar] (mem_languageFrom_terminal (mem_fsjptWcnfRules_iff.mpr (by simp)))
  · intro u hu; subst hs; simpa using hu
  · intro u hu
    rcases hs with ⟨v₁, rfl, a, b, rfl, ha, hb⟩
    subst hb
    have hft : u ++ [.assignBar] ∈ languageFrom (fsjptWcnfGrammar ι) .FT :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι) (mem_fsjptWcnfRules_iff.mpr (by simp)) hu
        (hterm .assignBar)
    have h := ha (u ++ [.assignBar]) hft
    rw [List.append_assoc, List.singleton_append] at h
    simpa using h
  · rcases hs with ⟨u₁, u₂, rfl, h1, u₃, u₄, rfl, h2, h3⟩
    subst h3; exact ⟨u₁, u₃, by simp, h1, h2⟩
  · intro u hu
    rcases hs with ⟨t₁, rfl, al, r₁, rfl, ⟨x, y, rfl, hx, hy⟩, t₂, rfl, pth, r₂, rfl, hpth, hr₂⟩
    subst hr₂
    have hlp : [.load i] ++ x ∈ languageFrom (fsjptWcnfGrammar ι) (.LP i) :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp))
        (hterm (.load i)) hx
    have hfs : y ++ [.store i] ∈ languageFrom (fsjptWcnfGrammar ι) (.FS i) :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp))
        hy (hterm (.store i))
    have hlpfs : ([.load i] ++ x) ++ (y ++ [.store i]) ∈
        languageFrom (fsjptWcnfGrammar ι) (.LPFS i) :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp)) hlp hfs
    have hres : (([.load i] ++ x) ++ (y ++ [.store i])) ++ (pth ++ u) ∈
        languageFrom (fsjptWcnfGrammar ι) .PT :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp))
        hlpfs (hpth u hu)
    simpa [List.append_assoc] using hres
  · intro u hu
    rcases hs with ⟨t₁, rfl, al, r₁, rfl, ⟨x, y, rfl, hx, hy⟩, t₂, rfl, fth, r₂, rfl, hfth, hr₂⟩
    subst hr₂
    have hsp : [.storeBar i] ++ x ∈ languageFrom (fsjptWcnfGrammar ι) (.SP i) :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp))
        (hterm (.storeBar i)) hx
    have hfl : y ++ [.loadBar i] ∈ languageFrom (fsjptWcnfGrammar ι) (.FL i) :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp))
        hy (hterm (.loadBar i))
    have hspfl : ([.storeBar i] ++ x) ++ (y ++ [.loadBar i]) ∈
        languageFrom (fsjptWcnfGrammar ι) (.SPFL i) :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp)) hsp hfl
    have hft : u ++ (([.storeBar i] ++ x) ++ (y ++ [.loadBar i])) ∈
        languageFrom (fsjptWcnfGrammar ι) .FT :=
      mem_languageFrom_binary (g := fsjptWcnfGrammar ι)
        (mem_fsjptWcnfRules_iff.mpr (by simp)) hu hspfl
    simpa [List.append_assoc] using hfth _ hft

private abbrev FsjptWcnfToOrigProp (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : FsjptWcnfNT ι) (s : List (FsjptTerm ι)) : Prop :=
  match X with
  | .PT => ∃ p, s = p ++ [.alloc] ∧ p ∈ languageFrom (fsjptOrigGrammar ι) .PTH
  | .FT => ∃ f, s = [.allocBar] ++ f ∧ f ∈ languageFrom (fsjptOrigGrammar ι) .FTH
  | .LPFS _ => s ∈ languageFrom (fsjptOrigGrammar ι) .PTH
  | .LP i => ∃ x, s = [.load i] ++ x ∧ x ∈ languageFrom (fsjptOrigGrammar ι) .PT
  | .FS i => ∃ y, s = y ++ [.store i] ∧ y ∈ languageFrom (fsjptOrigGrammar ι) .FT
  | .SPFL _ => s ∈ languageFrom (fsjptOrigGrammar ι) .FTH
  | .SP i => ∃ x, s = [.storeBar i] ++ x ∧ x ∈ languageFrom (fsjptOrigGrammar ι) .PT
  | .FL i => ∃ y, s = y ++ [.loadBar i] ∧ y ∈ languageFrom (fsjptOrigGrammar ι) .FT
  | .term t => s = [t]

private theorem fsjptWcnf_to_orig {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : FsjptWcnfNT ι} {w : List (FsjptTerm ι)}
    (hw : w ∈ languageFrom (fsjptWcnfGrammar ι) X) :
    FsjptWcnfToOrigProp ι X w := by
  have hPTH_eps : [] ∈ languageFrom (fsjptOrigGrammar ι) .PTH :=
    mem_languageFrom_nil (mem_fsjptOrigRules_iff.mpr (by simp))
  have hFTH_eps : [] ∈ languageFrom (fsjptOrigGrammar ι) .FTH :=
    mem_languageFrom_nil (mem_fsjptOrigRules_iff.mpr (by simp))
  have hPT_of : ∀ p, p ∈ languageFrom (fsjptOrigGrammar ι) .PTH →
      p ++ [.alloc] ∈ languageFrom (fsjptOrigGrammar ι) .PT :=
    fun p hp ↦ mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.nonterminal .PTH, .terminal .alloc]
      (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨p, [.alloc], rfl, hp, [], rfl, rfl⟩
  have hFT_of : ∀ f, f ∈ languageFrom (fsjptOrigGrammar ι) .FTH →
      [.allocBar] ++ f ∈ languageFrom (fsjptOrigGrammar ι) .FT :=
    fun f hf ↦ mem_languageFrom_of_rule (fsjptOrigGrammar ι)
      [.terminal .allocBar, .nonterminal .FTH]
      (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨f, rfl, f, [], by simp, hf, rfl⟩
  refine languageFrom_induction (fsjptWcnfGrammar ι) (FsjptWcnfToOrigProp ι) ?_ hw
  intro r hr s hs
  replace hr := mem_fsjptWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; exact ⟨[], rfl, hPTH_eps⟩
  · rcases hs with ⟨u₁, u₂, rfl, rfl, u₃, u₄, rfl, ⟨p, rfl, hp⟩, h4⟩
    subst h4
    refine ⟨[.assign] ++ p, by simp, ?_⟩
    exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .assign, .nonterminal .PTH]
      (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨p, rfl, p, [], by simp, hp, rfl⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; exact ⟨[], rfl, hFTH_eps⟩
  · rcases hs with ⟨u₁, u₂, rfl, ⟨f, rfl, hf⟩, u₃, u₄, rfl, rfl, h4⟩
    subst h4
    have hab : [.assignBar] ∈ languageFrom (fsjptOrigGrammar ι) .FTH :=
      mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .assignBar, .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨[], rfl, [], [], rfl, hFTH_eps, rfl⟩
    exact ⟨f ++ [.assignBar], by simp, fsjptOrig_FTH_append hf hab⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨u₁, u₂, rfl, h1, u₃, u₄, rfl, ⟨p, rfl, hp⟩, h4⟩
    subst h4
    exact ⟨u₁ ++ p, by simp, fsjptOrig_PTH_append h1 hp⟩
  · rcases hs with ⟨u₁, u₂, rfl, ⟨f, rfl, hf⟩, u₃, u₄, rfl, h2, h4⟩
    subst h4
    exact ⟨f ++ u₃, by simp, fsjptOrig_FTH_append hf h2⟩
  · rcases hs with ⟨u₁, u₂, rfl, ⟨x, rfl, hx⟩, u₃, u₄, rfl, ⟨y, rfl, hy⟩, h4⟩
    subst h4
    have hal : x ++ y ∈ languageFrom (fsjptOrigGrammar ι) .Al :=
      mem_languageFrom_binary (g := fsjptOrigGrammar ι) (mem_fsjptOrigRules_iff.mpr (by simp)) hx hy
    have hres : .load i :: ((x ++ y) ++ .store i :: []) ∈ languageFrom (fsjptOrigGrammar ι) .PTH :=
      mem_languageFrom_of_rule (fsjptOrigGrammar ι)
        [.terminal (.load i), .nonterminal .Al, .terminal (.store i), .nonterminal .PTH]
        (mem_fsjptOrigRules_iff.mpr (by simp))
        ⟨(x ++ y) ++ .store i :: [], rfl, x ++ y, .store i :: [], rfl, hal,
         [], rfl, [], [], rfl, hPTH_eps, rfl⟩
    simpa [List.append_assoc] using hres
  · rcases hs with ⟨u₁, u₂, rfl, rfl, u₃, u₄, rfl, ⟨p, rfl, hp⟩, h4⟩
    subst h4; exact ⟨p ++ [.alloc], by simp, hPT_of p hp⟩
  · rcases hs with ⟨u₁, u₂, rfl, ⟨f, rfl, hf⟩, u₃, u₄, rfl, rfl, h4⟩
    subst h4; exact ⟨[.allocBar] ++ f, by simp, hFT_of f hf⟩
  · rcases hs with ⟨u₁, u₂, rfl, ⟨x, rfl, hx⟩, u₃, u₄, rfl, ⟨y, rfl, hy⟩, h4⟩
    subst h4
    have hal : x ++ y ∈ languageFrom (fsjptOrigGrammar ι) .Al :=
      mem_languageFrom_binary (g := fsjptOrigGrammar ι) (mem_fsjptOrigRules_iff.mpr (by simp)) hx hy
    have hres : .storeBar i :: ((x ++ y) ++ .loadBar i :: []) ∈
        languageFrom (fsjptOrigGrammar ι) .FTH :=
      mem_languageFrom_of_rule (fsjptOrigGrammar ι)
        [.terminal (.storeBar i), .nonterminal .Al, .terminal (.loadBar i), .nonterminal .FTH]
        (mem_fsjptOrigRules_iff.mpr (by simp))
        ⟨(x ++ y) ++ .loadBar i :: [], rfl, x ++ y, .loadBar i :: [], rfl, hal,
         [], rfl, [], [], rfl, hFTH_eps, rfl⟩
    simpa [List.append_assoc] using hres
  · rcases hs with ⟨u₁, u₂, rfl, rfl, u₃, u₄, rfl, ⟨p, rfl, hp⟩, h4⟩
    subst h4; exact ⟨p ++ [.alloc], by simp, hPT_of p hp⟩
  · rcases hs with ⟨u₁, u₂, rfl, ⟨f, rfl, hf⟩, u₃, u₄, rfl, rfl, h4⟩
    subst h4; exact ⟨[.allocBar] ++ f, by simp, hFT_of f hf⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl

/-- Figure 1 equivalence for `PT` (`main.tex:120, 256-289`): the optimized WCNF grammar generates
the exact same `PT` language as the original CFPQ Data FSJPT grammar. -/
theorem fsjpt_language_PT_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    languageFrom (fsjptWcnfGrammar ι) .PT = languageFrom (fsjptOrigGrammar ι) .PT := by
  ext w
  constructor
  · intro hw
    obtain ⟨p, rfl, hp⟩ := fsjptWcnf_to_orig hw
    exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.nonterminal .PTH, .terminal .alloc]
      (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨p, [.alloc], rfl, hp, [], rfl, rfl⟩
  · intro hw
    exact fsjptOrig_to_wcnf hw

/-- Figure 1 equivalence for `FT` (`main.tex:256-289`): the optimized WCNF grammar generates the
exact same `FT` language as the original CFPQ Data FSJPT grammar. -/
theorem fsjpt_language_FT_eq (ι : Type) [Fintype ι] [DecidableEq ι] :
    languageFrom (fsjptWcnfGrammar ι) .FT = languageFrom (fsjptOrigGrammar ι) .FT := by
  ext w
  constructor
  · intro hw
    obtain ⟨f, rfl, hf⟩ := fsjptWcnf_to_orig hw
    exact mem_languageFrom_of_rule (fsjptOrigGrammar ι) [.terminal .allocBar, .nonterminal .FTH]
      (mem_fsjptOrigRules_iff.mpr (by simp)) ⟨f, rfl, f, [], by simp, hf, rfl⟩
  · intro hw
    exact fsjptOrig_to_wcnf hw

/-- Figure 1 CFL-reachability equivalence on any edge-labeled graph `G`. -/
theorem fsjpt_cflr_equiv {V : Type*} (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Cslib.LTS V (FsjptTerm ι)) (i j : V) :
    .PT ∈ cflReachable (fsjptWcnfGrammar ι) G i j ↔
      .PT ∈ cflReachable (fsjptOrigGrammar ι) G i j :=
  cflReachable_iff_of_languageFrom_eq (fsjpt_language_PT_eq ι) G i j

end FSJPT

/-! ### Figure 2: Field-Insensitive C/C++ Alias (FICA, `main.tex:291-319`, Footnote 5) -/

section FICA

/-- Terminals of the Field-Insensitive C/C++ Alias (FICA) grammars (`main.tex:291-319`). -/
inductive FicaTerm
  | a
  | aBar
  | d
  | dBar
deriving DecidableEq

/-- Nonterminals of the original FICA CFG (`fig:cfg:fica`, `main.tex:295-301`). -/
inductive FicaOrigNT
  | M
  | V
  | V1
  | V2
  | V3
deriving DecidableEq

/-- Nonterminals of the optimized FICA WCNF grammar (`fig:wcnf:fica`, `main.tex:308-314`). -/
inductive FicaWcnfNT
  | M
  | N1
  | N2
  | N3
  | AM
  | term (t : FicaTerm)
deriving DecidableEq

/-- Rule list of the original FICA CFG (`fig:cfg:fica`). -/
def ficaOrigRuleList : List (ContextFreeRule FicaTerm FicaOrigNT) :=
  [ ⟨.M, [.terminal .dBar, .nonterminal .V, .terminal .d]⟩,
    ⟨.V, []⟩,
    ⟨.V, [.nonterminal .V1, .nonterminal .V2, .nonterminal .V3]⟩,
    ⟨.V1, []⟩,
    ⟨.V1, [.nonterminal .V2, .terminal .aBar, .nonterminal .V1]⟩,
    ⟨.V2, []⟩,
    ⟨.V2, [.nonterminal .M]⟩,
    ⟨.V3, []⟩,
    ⟨.V3, [.terminal .a, .nonterminal .V2, .nonterminal .V3]⟩ ]

/-- Original FICA CFG (`fig:cfg:fica`, `main.tex:295-301`). -/
abbrev ficaOrigGrammar : ContextFreeGrammar FicaTerm where
  NT := FicaOrigNT
  initial := .M
  rules := ficaOrigRuleList.toFinset

/-- Characterization of rule membership in `ficaOrigGrammar`. -/
theorem mem_ficaOrigRules_iff {r : ContextFreeRule FicaTerm FicaOrigNT} :
    r ∈ ficaOrigGrammar.rules ↔
      r = ⟨.M, [.terminal .dBar, .nonterminal .V, .terminal .d]⟩ ∨
      r = ⟨.V, []⟩ ∨
      r = ⟨.V, [.nonterminal .V1, .nonterminal .V2, .nonterminal .V3]⟩ ∨
      r = ⟨.V1, []⟩ ∨
      r = ⟨.V1, [.nonterminal .V2, .terminal .aBar, .nonterminal .V1]⟩ ∨
      r = ⟨.V2, []⟩ ∨
      r = ⟨.V2, [.nonterminal .M]⟩ ∨
      r = ⟨.V3, []⟩ ∨
      r = ⟨.V3, [.terminal .a, .nonterminal .V2, .nonterminal .V3]⟩ := by
  change r ∈ ficaOrigRuleList.toFinset ↔ _
  rw [List.mem_toFinset]
  simp only [ficaOrigRuleList, List.mem_cons, List.not_mem_nil, or_false]

/-- Rule list of the optimized FICA WCNF grammar (`fig:wcnf:fica`). -/
def ficaWcnfRuleList : List (ContextFreeRule FicaTerm FicaWcnfNT) :=
  [ ⟨.M, [.nonterminal .N1, .nonterminal .N3]⟩,
    ⟨.M, [.nonterminal .N2, .nonterminal .N3]⟩,
    ⟨.N1, [.terminal .dBar]⟩,
    ⟨.N1, [.nonterminal .N1, .nonterminal (.term .aBar)]⟩,
    ⟨.N1, [.nonterminal .N2, .nonterminal (.term .aBar)]⟩,
    ⟨.N2, [.nonterminal .N1, .nonterminal .M]⟩,
    ⟨.N3, [.terminal .d]⟩,
    ⟨.N3, [.nonterminal (.term .a), .nonterminal .N3]⟩,
    ⟨.N3, [.nonterminal .AM, .nonterminal .N3]⟩,
    ⟨.AM, [.nonterminal (.term .a), .nonterminal .M]⟩,
    ⟨.term .a, [.terminal .a]⟩,
    ⟨.term .aBar, [.terminal .aBar]⟩,
    ⟨.term .d, [.terminal .d]⟩,
    ⟨.term .dBar, [.terminal .dBar]⟩ ]

/-- Optimized FICA WCNF grammar (`fig:wcnf:fica`, `main.tex:308-314`, Optimization 5). -/
abbrev ficaWcnfGrammar : ContextFreeGrammar FicaTerm where
  NT := FicaWcnfNT
  initial := .M
  rules := ficaWcnfRuleList.toFinset

/-- Characterization of rule membership in `ficaWcnfGrammar`. -/
theorem mem_ficaWcnfRules_iff {r : ContextFreeRule FicaTerm FicaWcnfNT} :
    r ∈ ficaWcnfGrammar.rules ↔
      r = ⟨.M, [.nonterminal .N1, .nonterminal .N3]⟩ ∨
      r = ⟨.M, [.nonterminal .N2, .nonterminal .N3]⟩ ∨
      r = ⟨.N1, [.terminal .dBar]⟩ ∨
      r = ⟨.N1, [.nonterminal .N1, .nonterminal (.term .aBar)]⟩ ∨
      r = ⟨.N1, [.nonterminal .N2, .nonterminal (.term .aBar)]⟩ ∨
      r = ⟨.N2, [.nonterminal .N1, .nonterminal .M]⟩ ∨
      r = ⟨.N3, [.terminal .d]⟩ ∨
      r = ⟨.N3, [.nonterminal (.term .a), .nonterminal .N3]⟩ ∨
      r = ⟨.N3, [.nonterminal .AM, .nonterminal .N3]⟩ ∨
      r = ⟨.AM, [.nonterminal (.term .a), .nonterminal .M]⟩ ∨
      r = ⟨.term .a, [.terminal .a]⟩ ∨
      r = ⟨.term .aBar, [.terminal .aBar]⟩ ∨
      r = ⟨.term .d, [.terminal .d]⟩ ∨
      r = ⟨.term .dBar, [.terminal .dBar]⟩ := by
  change r ∈ ficaWcnfRuleList.toFinset ↔ _
  rw [List.mem_toFinset]
  simp only [ficaWcnfRuleList, List.mem_cons, List.not_mem_nil, or_false]

/-- `ficaWcnfGrammar` literally satisfies Weak Chomsky Normal Form (Definition 1). -/
theorem ficaWcnfGrammar_isWCNF : IsWCNF ficaWcnfGrammar := by
  refine isWCNF_iff.mpr fun r hr ↦ ?_
  replace hr := mem_ficaWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    first
    | exact isWCNFRule_terminal _ _
    | exact isWCNFRule_binary _ _ _

private abbrev FicaV1AppendProp (X : FicaOrigNT) (s : List FicaTerm) : Prop :=
  match X with
  | .V1 => ∀ v', v' ∈ languageFrom ficaOrigGrammar .V1 → s ++ v' ∈ languageFrom ficaOrigGrammar .V1
  | _ => s ∈ languageFrom ficaOrigGrammar X

private theorem ficaOrig_V1_append {u v : List FicaTerm}
    (hu : u ∈ languageFrom ficaOrigGrammar .V1)
    (hv : v ∈ languageFrom ficaOrigGrammar .V1) :
    u ++ v ∈ languageFrom ficaOrigGrammar .V1 := by
  have hV1_eps : [] ∈ languageFrom ficaOrigGrammar .V1 :=
    mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
  have hmain : FicaV1AppendProp .V1 u := by
    refine languageFrom_induction ficaOrigGrammar FicaV1AppendProp ?_ hu
    intro r hr s hs
    replace hr := mem_ficaOrigRules_iff.mp hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hs with ⟨t, rfl, v₁, r₁, rfl, hv₁, r₂, rfl, hr₂⟩
      subst hr₂
      exact mem_languageFrom_of_rule ficaOrigGrammar
        [.terminal .dBar, .nonterminal .V, .terminal .d]
        (mem_ficaOrigRules_iff.mpr (by simp)) ⟨v₁ ++ [.d], rfl, v₁, [.d], rfl, hv₁, [], rfl, rfl⟩
    · subst hs; exact mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
    · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, u₃, r₃, rfl, h3, hr₃⟩
      subst hr₃
      have hu₁ : u₁ ∈ languageFrom ficaOrigGrammar .V1 := by simpa using h1 [] hV1_eps
      exact mem_languageFrom_of_rule ficaOrigGrammar
        [.nonterminal .V1, .nonterminal .V2, .nonterminal .V3]
        (mem_ficaOrigRules_iff.mpr (by simp))
        ⟨u₁, u₂ ++ u₃, by simp, hu₁, u₂, u₃, by simp, h2, u₃, [], by simp, h3, rfl⟩
    · intro v' hv'; subst hs; exact hv'
    · intro v' hv'
      rcases hs with ⟨u₂, r₁, rfl, h2, r₂, rfl, u₁, r₃, rfl, h1, hr₃⟩
      subst hr₃
      exact mem_languageFrom_of_rule ficaOrigGrammar
        [.nonterminal .V2, .terminal .aBar, .nonterminal .V1]
        (mem_ficaOrigRules_iff.mpr (by simp))
        ⟨u₂, .aBar :: (u₁ ++ v'), by simp [List.append_assoc], h2,
         u₁ ++ v', rfl, u₁ ++ v', [], by simp, h1 v' hv', rfl⟩
    · subst hs; exact mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
    · rcases hs with ⟨u₁, u₂, rfl, h1, h2⟩
      subst h2
      simpa using mem_languageFrom_unary (g := ficaOrigGrammar)
        (mem_ficaOrigRules_iff.mpr (by simp)) h1
    · subst hs; exact mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
    · rcases hs with ⟨r₁, rfl, u₂, r₂, rfl, h2, u₃, r₃, rfl, h3, hr₃⟩
      subst hr₃
      exact mem_languageFrom_of_rule ficaOrigGrammar
        [.terminal .a, .nonterminal .V2, .nonterminal .V3]
        (mem_ficaOrigRules_iff.mpr (by simp))
        ⟨u₂ ++ u₃, by simp, u₂, u₃, by simp, h2, u₃, [], by simp, h3, rfl⟩
  exact hmain v hv

private abbrev FicaOrigToWcnfProp (X : FicaOrigNT) (s : List FicaTerm) : Prop :=
  match X with
  | .M => s ∈ languageFrom ficaWcnfGrammar .M
  | .V => [.dBar] ++ s ++ [.d] ∈ languageFrom ficaWcnfGrammar .M
  | .V1 => ∀ u, u ∈ languageFrom ficaWcnfGrammar .N1 → u ++ s ∈ languageFrom ficaWcnfGrammar .N1
  | .V2 => s = [] ∨ s ∈ languageFrom ficaWcnfGrammar .M
  | .V3 => ∀ v, v ∈ languageFrom ficaWcnfGrammar .N3 → s ++ v ∈ languageFrom ficaWcnfGrammar .N3

private theorem ficaOrig_to_wcnf {X : FicaOrigNT} {w : List FicaTerm}
    (hw : w ∈ languageFrom ficaOrigGrammar X) :
    FicaOrigToWcnfProp X w := by
  have ha : [.a] ∈ languageFrom ficaWcnfGrammar (.term .a) :=
    mem_languageFrom_terminal (mem_ficaWcnfRules_iff.mpr (by simp))
  have haBar : [.aBar] ∈ languageFrom ficaWcnfGrammar (.term .aBar) :=
    mem_languageFrom_terminal (mem_ficaWcnfRules_iff.mpr (by simp))
  have hdBar : [.dBar] ∈ languageFrom ficaWcnfGrammar .N1 :=
    mem_languageFrom_terminal (mem_ficaWcnfRules_iff.mpr (by simp))
  have hd : [.d] ∈ languageFrom ficaWcnfGrammar .N3 :=
    mem_languageFrom_terminal (mem_ficaWcnfRules_iff.mpr (by simp))
  refine languageFrom_induction ficaOrigGrammar FicaOrigToWcnfProp ?_ hw
  intro r hr s hs
  replace hr := mem_ficaOrigRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hs with ⟨r₁, rfl, v, r₂, rfl, hv, r₃, rfl, hr₃⟩
    subst hr₃; simpa [FicaOrigToWcnfProp, List.append_assoc] using hv
  · subst hs
    exact mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp))
      hdBar hd
  · rcases hs with ⟨u₁, r₁, rfl, h1, u₂, r₂, rfl, h2, u₃, r₃, rfl, h3, hr₃⟩
    subst hr₃
    have hn1 : [.dBar] ++ u₁ ∈ languageFrom ficaWcnfGrammar .N1 := h1 [.dBar] hdBar
    have hn3 : u₃ ++ [.d] ∈ languageFrom ficaWcnfGrammar .N3 := h3 [.d] hd
    rcases h2 with rfl | hm
    · simpa [FicaOrigToWcnfProp, List.append_assoc] using
        mem_languageFrom_binary (g := ficaWcnfGrammar) (A := .M)
          (mem_ficaWcnfRules_iff.mpr (by simp)) hn1 hn3
    · have hn2 : ([.dBar] ++ u₁) ++ u₂ ∈ languageFrom ficaWcnfGrammar .N2 :=
        mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp)) hn1 hm
      simpa [FicaOrigToWcnfProp, List.append_assoc] using
        mem_languageFrom_binary (g := ficaWcnfGrammar) (A := .M)
          (mem_ficaWcnfRules_iff.mpr (by simp)) hn2 hn3
  · intro u hu; subst hs; simpa using hu
  · intro u hu
    rcases hs with ⟨u₂, r₁, rfl, h2, r₂, rfl, u₁, r₃, rfl, h1, hr₃⟩
    subst hr₃
    rcases h2 with rfl | hm
    · have hu' : u ++ [.aBar] ∈ languageFrom ficaWcnfGrammar .N1 :=
        mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp))
          hu haBar
      have h := h1 (u ++ [.aBar]) hu'
      rw [List.append_assoc, List.singleton_append] at h
      simpa using h
    · have hn2 : u ++ u₂ ∈ languageFrom ficaWcnfGrammar .N2 :=
        mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp)) hu hm
      have hu' : (u ++ u₂) ++ [.aBar] ∈ languageFrom ficaWcnfGrammar .N1 :=
        mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp))
          hn2 haBar
      have h := h1 ((u ++ u₂) ++ [.aBar]) hu'
      rw [List.append_assoc, List.append_assoc, List.singleton_append] at h
      simpa using h
  · subst hs; exact Or.inl rfl
  · rcases hs with ⟨u₁, u₂, rfl, h1, h2⟩; subst h2; exact Or.inr (by simpa using h1)
  · intro v hv; subst hs; exact hv
  · intro v hv
    rcases hs with ⟨r₁, rfl, u₂, r₂, rfl, h2, u₃, r₃, rfl, h3, hr₃⟩
    subst hr₃
    have hv' : u₃ ++ v ∈ languageFrom ficaWcnfGrammar .N3 := h3 v hv
    rcases h2 with rfl | hm
    · simpa [List.append_assoc] using
        mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp)) ha hv'
    · have ham : [.a] ++ u₂ ∈ languageFrom ficaWcnfGrammar .AM :=
        mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp)) ha hm
      simpa [List.append_assoc] using
        mem_languageFrom_binary (g := ficaWcnfGrammar) (mem_ficaWcnfRules_iff.mpr (by simp)) ham hv'

private abbrev FicaWcnfToOrigProp (X : FicaWcnfNT) (s : List FicaTerm) : Prop :=
  match X with
  | .M => s ∈ languageFrom ficaOrigGrammar .M
  | .N1 => ∃ u, s = [.dBar] ++ u ∧ u ∈ languageFrom ficaOrigGrammar .V1
  | .N2 => ∃ u m, s = [.dBar] ++ u ++ m ∧
      u ∈ languageFrom ficaOrigGrammar .V1 ∧ m ∈ languageFrom ficaOrigGrammar .M
  | .N3 => ∃ v, s = v ++ [.d] ∧ v ∈ languageFrom ficaOrigGrammar .V3
  | .AM => ∃ m, s = [.a] ++ m ∧ m ∈ languageFrom ficaOrigGrammar .M
  | .term t => s = [t]

private theorem ficaWcnf_to_orig {X : FicaWcnfNT} {w : List FicaTerm}
    (hw : w ∈ languageFrom ficaWcnfGrammar X) :
    FicaWcnfToOrigProp X w := by
  have hV1_eps : [] ∈ languageFrom ficaOrigGrammar .V1 :=
    mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
  have hV2_eps : [] ∈ languageFrom ficaOrigGrammar .V2 :=
    mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
  have hV3_eps : [] ∈ languageFrom ficaOrigGrammar .V3 :=
    mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
  have hV2_M : ∀ m, m ∈ languageFrom ficaOrigGrammar .M →
      m ∈ languageFrom ficaOrigGrammar .V2 :=
    fun m hm ↦ mem_languageFrom_unary (g := ficaOrigGrammar)
      (mem_ficaOrigRules_iff.mpr (by simp)) hm
  have hM_of : ∀ u x v, u ∈ languageFrom ficaOrigGrammar .V1 →
      x ∈ languageFrom ficaOrigGrammar .V2 → v ∈ languageFrom ficaOrigGrammar .V3 →
      [.dBar] ++ u ++ x ++ v ++ [.d] ∈ languageFrom ficaOrigGrammar .M := by
    intro u x v hu hx hv
    have hV : u ++ x ++ v ∈ languageFrom ficaOrigGrammar .V :=
      mem_languageFrom_of_rule ficaOrigGrammar
        [.nonterminal .V1, .nonterminal .V2, .nonterminal .V3]
        (mem_ficaOrigRules_iff.mpr (by simp))
        ⟨u, x ++ v, by simp [List.append_assoc], hu, x, v, rfl, hx, v, [], by simp, hv, rfl⟩
    have hM : .dBar :: ((u ++ x ++ v) ++ [.d]) ∈ languageFrom ficaOrigGrammar .M :=
      mem_languageFrom_of_rule ficaOrigGrammar [.terminal .dBar, .nonterminal .V, .terminal .d]
        (mem_ficaOrigRules_iff.mpr (by simp))
        ⟨(u ++ x ++ v) ++ [.d], rfl, u ++ x ++ v, [.d], rfl, hV, [], rfl, rfl⟩
    simpa [List.append_assoc] using hM
  refine languageFrom_induction ficaWcnfGrammar FicaWcnfToOrigProp ?_ hw
  intro r hr s hs
  replace hr := mem_ficaWcnfRules_iff.mp hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · rcases hs with ⟨u₁, r₁, rfl, ⟨u, rfl, hu⟩, u₂, r₂, rfl, ⟨v, rfl, hv⟩, hr₂⟩
    subst hr₂; simpa [List.append_assoc] using hM_of u [] v hu hV2_eps hv
  · rcases hs with ⟨u₁, r₁, rfl, ⟨u, m, rfl, hu, hm⟩, u₂, r₂, rfl, ⟨v, rfl, hv⟩, hr₂⟩
    subst hr₂; simpa [List.append_assoc] using hM_of u m v hu (hV2_M m hm) hv
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; exact ⟨[], rfl, hV1_eps⟩
  · rcases hs with ⟨u₁, r₁, rfl, ⟨u, rfl, hu⟩, u₂, r₂, rfl, rfl, hr₂⟩
    subst hr₂
    have haB : [.aBar] ∈ languageFrom ficaOrigGrammar .V1 :=
      mem_languageFrom_of_rule ficaOrigGrammar
        [.nonterminal .V2, .terminal .aBar, .nonterminal .V1]
        (mem_ficaOrigRules_iff.mpr (by simp))
        ⟨[], [.aBar], rfl, hV2_eps, [], rfl, [], [], rfl, hV1_eps, rfl⟩
    exact ⟨u ++ [.aBar], by simp, ficaOrig_V1_append hu haB⟩
  · rcases hs with ⟨u₁, r₁, rfl, ⟨u, m, rfl, hu, hm⟩, u₂, r₂, rfl, rfl, hr₂⟩
    subst hr₂
    have hmaB : m ++ [.aBar] ∈ languageFrom ficaOrigGrammar .V1 :=
      mem_languageFrom_of_rule ficaOrigGrammar
        [.nonterminal .V2, .terminal .aBar, .nonterminal .V1]
        (mem_ficaOrigRules_iff.mpr (by simp))
        ⟨m, [.aBar], rfl, hV2_M m hm, [], rfl, [], [], rfl, hV1_eps, rfl⟩
    exact ⟨u ++ (m ++ [.aBar]), by simp, ficaOrig_V1_append hu hmaB⟩
  · rcases hs with ⟨u₁, r₁, rfl, ⟨u, rfl, hu⟩, u₂, r₂, rfl, hm, hr₂⟩
    subst hr₂; exact ⟨u, u₂, by simp, hu, hm⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; exact ⟨[], rfl, hV3_eps⟩
  · rcases hs with ⟨u₁, r₁, rfl, rfl, u₂, r₂, rfl, ⟨v, rfl, hv⟩, hr₂⟩
    subst hr₂
    refine ⟨[.a] ++ v, by simp, ?_⟩
    exact mem_languageFrom_of_rule ficaOrigGrammar
      [.terminal .a, .nonterminal .V2, .nonterminal .V3]
      (mem_ficaOrigRules_iff.mpr (by simp)) ⟨v, rfl, [], v, rfl, hV2_eps, v, [], by simp, hv, rfl⟩
  · rcases hs with ⟨u₁, r₁, rfl, ⟨m, rfl, hm⟩, u₂, r₂, rfl, ⟨v, rfl, hv⟩, hr₂⟩
    subst hr₂
    refine ⟨[.a] ++ m ++ v, by simp, ?_⟩
    exact mem_languageFrom_of_rule ficaOrigGrammar
      [.terminal .a, .nonterminal .V2, .nonterminal .V3]
      (mem_ficaOrigRules_iff.mpr (by simp))
      ⟨m ++ v, by simp, m, v, rfl, hV2_M m hm, v, [], by simp, hv, rfl⟩
  · rcases hs with ⟨u₁, r₁, rfl, rfl, u₂, r₂, rfl, hm, hr₂⟩
    subst hr₂; exact ⟨u₂, by simp, hm⟩
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl
  · rcases hs with ⟨v, rfl, hv⟩; subst hv; rfl

/-- Figure 2 equivalence for memory-alias `M` (`main.tex:120, 291-319`): the optimized FICA WCNF
grammar generates the exact same memory-alias language `M` as the original FICA CFG. -/
theorem fica_language_M_eq :
    languageFrom ficaWcnfGrammar .M = languageFrom ficaOrigGrammar .M := by
  ext w
  exact ⟨ficaWcnf_to_orig, ficaOrig_to_wcnf⟩

/-- Figure 2 CFL-reachability equivalence for memory-alias `M` on any edge-labeled graph `G`. -/
theorem fica_cflr_equiv {V : Type*} (G : Cslib.LTS V FicaTerm) (i j : V) :
    .M ∈ cflReachable ficaWcnfGrammar G i j ↔ .M ∈ cflReachable ficaOrigGrammar G i j :=
  cflReachable_iff_of_languageFrom_eq fica_language_M_eq G i j

/-- Footnote 5 (`main.tex:120`): the transformed FICA WCNF grammar (`fig:wcnf:fica`) cannot be used
for C/C++ value-alias analysis (`V`), because every nonterminal of `ficaWcnfGrammar` derives only
nonempty words whereas `ε ∈ L(V)`. -/
theorem ficaWcnf_no_value_alias_nonterminal :
    ∀ X : FicaWcnfNT, languageFrom ficaWcnfGrammar X ≠ languageFrom ficaOrigGrammar .V := by
  have hnonempty : ∀ (X : FicaWcnfNT) (w : List FicaTerm),
      w ∈ languageFrom ficaWcnfGrammar X → w ≠ [] := by
    intro X w hw
    refine languageFrom_induction ficaWcnfGrammar (fun _ s ↦ s ≠ []) ?_ hw
    intro r hr s hs
    replace hr := mem_ficaWcnfRules_iff.mp hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨v, rfl, hv⟩; subst hv; simp
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨v, rfl, hv⟩; subst hv; simp
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨u, r₁, rfl, hu, v, r₂, rfl, _, hr₂⟩; subst hr₂; simp [hu]
    · rcases hs with ⟨v, rfl, hv⟩; subst hv; simp
    · rcases hs with ⟨v, rfl, hv⟩; subst hv; simp
    · rcases hs with ⟨v, rfl, hv⟩; subst hv; simp
    · rcases hs with ⟨v, rfl, hv⟩; subst hv; simp
  intro X heq
  have hnil : ([] : List FicaTerm) ∈ languageFrom ficaOrigGrammar .V :=
    mem_languageFrom_nil (mem_ficaOrigRules_iff.mpr (by simp))
  rw [← heq] at hnil
  exact hnonempty X [] hnil rfl

end FICA

end Papers.arxiv_2401_11029
