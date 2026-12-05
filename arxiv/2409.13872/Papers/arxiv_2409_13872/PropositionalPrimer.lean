module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Liam Verter, Tomas Petricek, "Don't
   Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for
   Programming Language Theory", arXiv:2409.13872, https://arxiv.org/abs/2409.13872. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Cslib.Foundations.Logic.InferenceSystem.Defs

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas

/-!
# Propositional Natural Deduction Primer (Section 2.1)

Formalizes Section 2.1 ("A Primer on Notation", `main.tex:305–327`) of Verter and Petricek,
*Don't Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for
Programming Language Theory* (`arXiv:2409.13872`), directly on top of `Cslib`'s propositional
natural deduction calculus (`Cslib.Logic.PL.NaturalDeduction`).

## Main definitions

- `Papers.arxiv_2409_13872.impChain`: iterated implication `A₁ → ⋯ → Aₙ → B` for a finite
  list of premises.
- `Papers.arxiv_2409_13872.modusPonensDerivation`: explicit natural-deduction derivation of
  the turnstile schema `P → K, P ⊢ K` (`main.tex:313–317`) using `⇒-elim`.
- `Papers.arxiv_2409_13872.modusPonensImpDerivation`: explicit derivation of the implicational
  form `(P → K) → P → K` (`main.tex:325`).

## Main results

- `Papers.arxiv_2409_13872.modusPonens_derivable`: derivability of `P → K, P ⊢ K`.
- `Papers.arxiv_2409_13872.modusPonens_schema_instantiation`: parametric proposition-schema
  instantiation (`main.tex:313, 327`) via `Derivation.substAtom`.
- `Papers.arxiv_2409_13872.derivable_turnstile_iff_impChain`: turnstile vs. iterated
  implication deduction equivalence (`main.tex:325`).
- `Papers.arxiv_2409_13872.applyTheoremSchema`: single-step application of a turnstile theorem
  schema to derivations of its premises (`main.tex:325`).
-/

public section

namespace Papers.arxiv_2409_13872

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction
open scoped Cslib.Logic.InferenceSystem Cslib.Logic.PL.NaturalDeduction

section ImpChain

variable {Atom : Type*}

/-- Iterated implication `A₁ → A₂ → ⋯ → Aₙ → B` corresponding to a list of premises. -/
def impChain : List (Proposition Atom) → Proposition Atom → Proposition Atom
  | [], B => B
  | A :: ps, B => Proposition.imp A (impChain ps B)

@[simp]
theorem impChain_nil (B : Proposition Atom) : impChain [] B = B := by
  unfold impChain
  rfl

@[simp]
theorem impChain_cons (A : Proposition Atom) (ps : List (Proposition Atom))
    (B : Proposition Atom) :
    impChain (A :: ps) B = Proposition.imp A (impChain ps B) := by
  conv_lhs => unfold impChain

end ImpChain

section PropositionalPrimer

variable {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}

/-- Explicit natural-deduction derivation of `theorem schema modus-ponens` (`main.tex:313–317`):
from `p→k : P ⇒ K` and `p : P`, conclude `K` by `⇒-elim`. -/
def modusPonensDerivation (P K : Proposition Atom) :
    (ND T)⇓(({Proposition.imp P K, P} : Ctx Atom) ⊢ K) :=
  Derivation.impE (A := P)
    (Derivation.ass (by simp [HasImp.imp]))
    (Derivation.ass (by simp))

/-- Derivability of the `modus-ponens` theorem schema `P ⇒ K, P ⊢ K` (`main.tex:313–317`). -/
theorem modusPonens_derivable (P K : Proposition Atom) :
    InferenceSystem.DerivableIn (ND T) (({Proposition.imp P K, P} : Ctx Atom) ⊢ K) :=
  ⟨modusPonensDerivation P K⟩

omit [DecidableEq Atom] in
/-- Parametric proposition-schema instantiation of `modus-ponens` (`main.tex:313, 327`):
substituting arbitrary propositions for atoms `P` and `K` yields a derivation of the
instantiated sequent. -/
theorem modusPonens_schema_instantiation {Atom' : Type*} [DecidableEq Atom']
    (f : Atom → Proposition Atom') (p k : Atom) :
    InferenceSystem.DerivableIn (ND ((·.subst f) '' T))
      (({Proposition.imp (f p) (f k), f p} : Ctx Atom') ⊢ f k) := by
  classical
  have hbase :
      (ND T)⇓(({Proposition.imp (Proposition.atom p) (Proposition.atom k),
        Proposition.atom p} : Ctx Atom) ⊢ Proposition.atom k) :=
    modusPonensDerivation (Proposition.atom p) (Proposition.atom k)
  have hsub := Derivation.substAtom f hbase
  have hctx :
      Ctx.subst f
        ({Proposition.imp (Proposition.atom p) (Proposition.atom k),
          Proposition.atom p} : Ctx Atom) =
      ({Proposition.imp (f p) (f k), f p} : Ctx Atom') := by
    rw [show Ctx.subst f
        ({Proposition.imp (Proposition.atom p) (Proposition.atom k),
          Proposition.atom p} : Ctx Atom) =
      Finset.image (·.subst f)
        ({Proposition.imp (Proposition.atom p) (Proposition.atom k),
          Proposition.atom p} : Finset (Proposition Atom)) from rfl]
    rw [Finset.image_insert, Finset.image_singleton]
    rfl
  exact ⟨hctx ▸ hsub⟩

/-- Explicit natural-deduction derivation of the implicational form `(P ⇒ K) ⇒ P ⇒ K`
(`main.tex:325`). -/
def modusPonensImpDerivation (P K : Proposition Atom) :
    (ND₁ T)⇓(Proposition.imp (Proposition.imp P K) (Proposition.imp P K)) :=
  Derivation.impI ∅ <|
    Derivation.impI {Proposition.imp P K} <|
      Derivation.impE (A := P)
        (Derivation.ass (by simp [HasImp.imp]))
        (Derivation.ass (by simp))

/-- Derivability of the implicational form `(P ⇒ K) ⇒ P ⇒ K` (`main.tex:325`). -/
theorem modusPonensImp_derivable (P K : Proposition Atom) :
    InferenceSystem.DerivableIn (ND₁ T)
      (Proposition.imp (Proposition.imp P K) (Proposition.imp P K)) :=
  ⟨modusPonensImpDerivation P K⟩

/-- Convert a derivation of the iterated implication `Γ ⊢ A₁ → ⋯ → Aₙ → B` into a turnstile
derivation `(ps.toFinset ∪ Γ) ⊢ B` (`main.tex:325`). -/
def derivationOfImpChain {Γ : Ctx Atom} {B : Proposition Atom} :
    ∀ (ps : List (Proposition Atom)),
      (ND T)⇓(Γ ⊢ impChain ps B) → (ND T)⇓((ps.toFinset ∪ Γ) ⊢ B)
  | [], d => by
      simpa using d
  | A :: ps, d => by
      have h1 : (ND T)⇓((insert A Γ) ⊢ impChain ps B) :=
        Derivation.impE (d.weakenCtx (by intro x hx; exact Finset.mem_insert_of_mem hx))
          (Derivation.ass (Finset.mem_insert_self A Γ))
      have h2 : (ND T)⇓((ps.toFinset ∪ insert A Γ) ⊢ B) := derivationOfImpChain ps h1
      have heq : ps.toFinset ∪ insert A Γ = (A :: ps).toFinset ∪ Γ := by
        ext x
        simp [or_comm]
      exact heq ▸ h2

/-- Convert a turnstile derivation `(ps.toFinset ∪ Γ) ⊢ B` into a derivation of the iterated
implication `Γ ⊢ A₁ → ⋯ → Aₙ → B` (`main.tex:325`). -/
def impChainOfDerivation {B : Proposition Atom} :
    ∀ (ps : List (Proposition Atom)) {Γ : Ctx Atom},
      (ND T)⇓((ps.toFinset ∪ Γ) ⊢ B) → (ND T)⇓(Γ ⊢ impChain ps B)
  | [], _, d => by
      simpa using d
  | A :: ps, Γ, d => by
      have heq : (A :: ps).toFinset ∪ Γ = ps.toFinset ∪ insert A Γ := by
        ext x
        simp [or_comm]
      exact Derivation.impI Γ (impChainOfDerivation ps (heq ▸ d))

/-- Deduction equivalence between turnstile premise notation `A₁, …, Aₙ ⊢ B` and explicit
iterated implication `A₁ ⇒ ⋯ ⇒ Aₙ ⇒ B` in any ambient context `Γ` (`main.tex:325`). -/
theorem derivable_turnstile_iff_impChain (ps : List (Proposition Atom))
    (Γ : Ctx Atom) (B : Proposition Atom) :
    InferenceSystem.DerivableIn (ND T) ((ps.toFinset ∪ Γ) ⊢ B) ↔
      InferenceSystem.DerivableIn (ND T) (Γ ⊢ impChain ps B) :=
  ⟨fun ⟨d⟩ => ⟨impChainOfDerivation ps d⟩, fun ⟨d⟩ => ⟨derivationOfImpChain ps d⟩⟩

/-- Closed-context equivalence between a turnstile theorem schema `ps ⊢ B` and its explicit
implicational formulation `∅ ⊢ impChain ps B` (`main.tex:325`). -/
theorem derivable_turnstile_empty_iff_impChain (ps : List (Proposition Atom))
    (B : Proposition Atom) :
    InferenceSystem.DerivableIn (ND T) (ps.toFinset ⊢ B) ↔
      InferenceSystem.DerivableIn (ND₁ T) (impChain ps B) := by
  have h := derivable_turnstile_iff_impChain (T := T) ps ∅ B
  simpa [derivableIn_nd₁_iff_derivableIn_nd_empty] using h

/-- Single-step elimination for a turnstile theorem schema (`main.tex:325`): given a derivation
of `ps ⊢ B` and derivations of every premise `A ∈ ps` from `Δ`, conclude `Δ ⊢ B` directly. -/
theorem applyTheoremSchema {ps : List (Proposition Atom)} {Δ : Ctx Atom}
    {B : Proposition Atom}
    (hschema : InferenceSystem.DerivableIn (ND T) (ps.toFinset ⊢ B))
    (hprems : ∀ A ∈ ps, InferenceSystem.DerivableIn (ND T) (Δ ⊢ A)) :
    InferenceSystem.DerivableIn (ND T) (Δ ⊢ B) := by
  have hweak : InferenceSystem.DerivableIn (ND T) ((Δ ∪ ps.toFinset) ⊢ B) :=
    derivableIn_weaken_ctx hschema (Finset.subset_union_right)
  refine derivableIn_cut_away (Γ := Δ) (Γ' := ps.toFinset) ?_ hweak
  intro A hA
  exact hprems A (List.mem_toFinset.mp hA)

/-- Non-degenerate concrete instantiation of `modus-ponens` and turnstile-implication
equivalence on two distinct propositional atoms `0` and `1` in intuitionistic logic. -/
theorem propositionalPrimer_nonvacuity :
    let P : Proposition ℕ := Proposition.atom 0
    let K : Proposition ℕ := Proposition.atom 1
    P ≠ K ∧
    InferenceSystem.DerivableIn (ND (IPL ℕ)) (({Proposition.imp P K, P} : Ctx ℕ) ⊢ K) ∧
    InferenceSystem.DerivableIn (ND₁ (IPL ℕ)) (impChain [Proposition.imp P K, P] K) := by
  refine ⟨by decide, modusPonens_derivable _ _, ?_⟩
  exact modusPonensImp_derivable _ _

end PropositionalPrimer

end Papers.arxiv_2409_13872
