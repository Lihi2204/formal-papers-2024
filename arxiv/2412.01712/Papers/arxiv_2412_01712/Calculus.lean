module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Yaroslav Petrukhin,
   "Bisequent Calculi for Neutral Free Logic with Definite Descriptions", arXiv:2412.01712,
   https://arxiv.org/abs/2412.01712. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01712.Syntax
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Bisequent Calculi for Neutral Free Logic with Identity and Definite Descriptions

This module formalizes the bisequent calculi for strong Kleene (`K₃`) and weak Kleene
(`K₃^w`) neutral free logic with identity and definite descriptions from Section 3
(`main.tex:271-620`, Figures 1–5) of Indrzejczak and Petrukhin (`arXiv:2412.01712`), and
proves height-preserving substitution (Lemma 2) and height-preserving weakening (Figure 6,
top row).

## Main definitions

- `IsPredOrEq`, `IsAxiom`: the four axiomatic bisequent schemas (`main.tex:346-348, 459`).
- `DerivableH`: height-bounded derivability `⊢_n B` for the bisequent calculus (Figures 1–5).
- `Derivable`: unbounded derivability `⊢ B := ∃ n, DerivableH v n B`.

## Main results

- `mapParam_hp`, `substitution_hp`: **Lemma 2 (Substitution, `main.tex:616-620`)**,
  height-preserving parameter renaming and substitution `⊢_n B → ⊢_n B[b/c]`.
- `weaken_hp`, `weakenGamma_hp`, `weakenDelta_hp`, `weakenPi_hp`, `weakenSigma_hp`:
  height-preserving admissibility of all four weakening rules
  (Figure 6 top row, `main.tex:731-733, 774-780`).
-/

public section

namespace Papers.arxiv_2412_01712

/-- Predicate characterizing predicate applications and identities (the atoms eligible for
Axiom 4, `main.tex:347, 459, 647`). -/
@[expose]
def IsPredOrEq : Sentence → Prop
  | .pred _ _ _ => True
  | .eq _ _ => True
  | _ => False

/-- Oriented equality formula `t ≈ s` used in rule `(| ⇒ =)` (`main.tex:491`):
either `t = s` (`sym = false`) or `s = t` (`sym = true`). -/
@[expose]
def symEq (sym : Bool) (t s : ClosedTerm) : Sentence :=
  if sym then .eq s t else .eq t s

@[simp] theorem symEq_false (t s : ClosedTerm) : symEq false t s = .eq t s := rfl
@[simp] theorem symEq_true (t s : ClosedTerm) : symEq true t s = .eq s t := rfl

/-- Axiomatic bisequents (`main.tex:346-348, 459`):
1. `φ ∈ Γ ∩ Σ` for an atomic formula `φ`;
2. `φ ∈ Γ ∩ Δ` for an atomic formula `φ`;
3. `φ ∈ Π ∩ Σ` for an atomic formula `φ`;
4. `P(t₁,…,tₙ) ∈ Δ ∩ Π` with `E t₁, …, E tₙ ∈ Γ` for a predicate or identity atom
   (`main.tex:459, 647`). -/
@[expose]
def IsAxiom (B : Bisequent) : Prop :=
  (∃ φ, φ.IsAtomic ∧ φ ∈ B.gamma ∧ φ ∈ B.sigma) ∨
  (∃ φ, φ.IsAtomic ∧ φ ∈ B.gamma ∧ φ ∈ B.delta) ∨
  (∃ φ, φ.IsAtomic ∧ φ ∈ B.pi ∧ φ ∈ B.sigma) ∨
  (∃ φ, IsPredOrEq φ ∧ (∀ t ∈ φ.atomArgs, .existsE t ∈ B.gamma) ∧
    φ ∈ B.delta ∧ φ ∈ B.pi)

/-- Height-bounded derivability `⊢_n B` in the bisequent calculus for neutral free logic
(`v = .strong` for `K₃` and `v = .weak` for `K₃^w`), faithfully formalizing Figures 1–5
(`main.tex:274-551`). The height index `n` bounds the derivation height (`main.tex:618`). -/
inductive DerivableH (v : KleeneVariant) : ℕ → Bisequent → Prop
  -- Axiomatic bisequents (`main.tex:346-348`)
  | ax {n : ℕ} {B : Bisequent} : IsAxiom B → DerivableH v n B
  -- Figure 1: Negation rules (shared by K₃ and K₃^w)
  | negGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨.neg φ ::ₘ Γ, Δ, Λ, Θ⟩
  | negDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableH v n ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, .neg φ ::ₘ Δ, Λ, Θ⟩
  | negPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, .neg φ ::ₘ Λ, Θ⟩
  | negSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence} :
      DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, .neg φ ::ₘ Θ⟩
  -- Figure 1: Conjunction rules shared by K₃ and K₃^w
  | andGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableH v n ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨.and φ ψ ::ₘ Γ, Δ, Λ, Θ⟩
  | andDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v n ⟨Γ, ψ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, .and φ ψ ::ₘ Δ, Λ, Θ⟩
  -- Figure 1: Conjunction right-sequent rules (K₃ only)
  | andPiStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableH v n ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩
  | andSigmaStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableH v n ⟨Γ, Δ, Λ, ψ ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, .and φ ψ ::ₘ Θ⟩
  -- Figure 2: Conjunction right-sequent rules (K₃^w only)
  | andPiWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableH v n ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩ →
      DerivableH v n ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableH v n ⟨Γ, ψ ::ₘ Δ, ψ ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩
  | andSigmaWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩ →
      DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, ψ ::ₘ Θ⟩ →
      DerivableH v n ⟨ψ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, .and φ ψ ::ₘ Θ⟩
  -- Figure 1: Implication rules shared by K₃ and K₃^w
  | impSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, ψ ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, .imp φ ψ ::ₘ Θ⟩
  | impPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v n ⟨Γ, Δ, ψ ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, .imp φ ψ ::ₘ Λ, Θ⟩
  -- Figure 1: Implication left-sequent rules (K₃ only)
  | impDeltaStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableH v n ⟨Γ, ψ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, .imp φ ψ ::ₘ Δ, Λ, Θ⟩
  | impGammaStrong {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .strong →
      DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableH v n ⟨ψ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩
  -- Figure 2: Implication left-sequent rules (K₃^w only)
  | impDeltaWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableH v n ⟨Γ, ψ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableH v n ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ →
      DerivableH v n ⟨Γ, ψ ::ₘ Δ, ψ ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, .imp φ ψ ::ₘ Δ, Λ, Θ⟩
  | impGammaWeak {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence} :
      v = .weak →
      DerivableH v n ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩ →
      DerivableH v n ⟨ψ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩
  -- Figure 3: Universal quantifier rules (`main.tex:403-420`)
  | allDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {a : ℕ} :
      Bisequent.Fresh a ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v n ⟨.existsE (.param a) ::ₘ Γ, φ.openParam a ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩
  | allSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {a : ℕ} :
      Bisequent.Fresh a ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩ →
      DerivableH v n ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ, φ.openParam a ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩
  | allGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {b : ℕ} :
      .existsE (.param b) ∈ Γ →
      .all φ ∈ Γ →
      DerivableH v n ⟨φ.openParam b ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | allPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1} {b : ℕ} :
      .existsE (.param b) ∈ Γ →
      .all φ ∈ Λ →
      DerivableH v n ⟨Γ, Δ, φ.openParam b ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  -- Figure 3: Existence predicate rules (`main.tex:424-449`; `b = d` excluded)
  | existsGamma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} {t : ClosedTerm} :
      A.IsRegularAtom → A ∈ Γ → t ∈ A.atomArgs →
      DerivableH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | existsSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} {t : ClosedTerm} :
      A.IsRegularAtom → A ∈ Θ → t ∈ A.atomArgs →
      DerivableH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | existsPi {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} :
      A.IsRegularAtom → (∀ t ∈ A.atomArgs, .existsE t ∈ Γ) →
      DerivableH v n ⟨A ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, A ::ₘ Λ, Θ⟩
  | existsDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence} :
      A.IsRegularAtom → (∀ t ∈ A.atomArgs, .existsE t ∈ Γ) →
      DerivableH v n ⟨Γ, Δ, Λ, A ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, A ::ₘ Δ, Λ, Θ⟩
  | eTr1 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm} :
      DerivableH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, .existsE t ::ₘ Λ, Θ⟩
  | eTr2 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm} :
      DerivableH v n ⟨Γ, Δ, Λ, .existsE t ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, .existsE t ::ₘ Δ, Λ, Θ⟩
  -- Figure 4: Identity rules (`main.tex:468-492`)
  | idSubst {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Formula 1}
      {t s : ClosedTerm} {sym : Bool} :
      A.IsAtomicTemplate →
      DerivableH v n ⟨Γ, Δ, Λ, symEq sym t s ::ₘ Θ⟩ →
      DerivableH v n ⟨Γ, Δ, Λ, A.open₀ t ::ₘ Θ⟩ →
      DerivableH v n ⟨A.open₀ s ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | idRefl {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm} :
      .existsE t ∈ Γ →
      DerivableH v n ⟨.eq t t ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | eIota {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {a : ℕ} :
      .existsE (.iota φ) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, Δ, Λ, Θ⟩ →
      DerivableH v n ⟨.eq (.param a) (.iota φ) ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  -- Figure 5: Definite description rules (`main.tex:511-547`)
  | ddGamma1 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {c : ℕ} :
      .eq (.param c) (.iota φ) ∈ Γ →
      .existsE (.param c) ∈ Γ →
      DerivableH v n ⟨(φ.openParam c).toFormula ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | ddPi1 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {c : ℕ} :
      .eq (.param c) (.iota φ) ∈ Λ →
      .existsE (.param c) ∈ Γ →
      DerivableH v n ⟨Γ, Δ, (φ.openParam c).toFormula ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | ddGamma2 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {b c : ℕ} :
      .eq (.param c) (.iota φ) ∈ Γ →
      .existsE (.param b) ∈ Γ →
      .existsE (.param c) ∈ Γ →
      DerivableH v n ⟨Γ, Δ, Λ, (φ.openParam b).toFormula ::ₘ Θ⟩ →
      DerivableH v n ⟨.eq (.param b) (.param c) ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | ddPi2 {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {b c : ℕ} :
      .eq (.param c) (.iota φ) ∈ Λ →
      .existsE (.param b) ∈ Γ →
      .existsE (.param c) ∈ Γ →
      DerivableH v n ⟨Γ, (φ.openParam b).toFormula ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v n ⟨Γ, Δ, .eq (.param b) (.param c) ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, Θ⟩
  | ddSigma {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {a c : ℕ} :
      .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ →
      DerivableH v n ⟨Γ, Δ, Λ, (φ.openParam c).toFormula ::ₘ Θ⟩ →
      DerivableH v n ⟨.existsE (.param a) ::ₘ (φ.openParam a).toFormula ::ₘ Γ, Δ, Λ,
        .eq (.param a) (.param c) ::ₘ Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩
  | ddDelta {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1} {a c : ℕ} :
      .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v n ⟨Γ, (φ.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v n ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ Δ,
        (φ.openParam a).toFormula ::ₘ Λ, Θ⟩ →
      DerivableH v (n + 1) ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩

/-- Derivability `⊢ B` in the bisequent calculus (`∃ n, ⊢_n B`). -/
@[expose]
def Derivable (v : KleeneVariant) (B : Bisequent) : Prop :=
  ∃ n, DerivableH v n B

private theorem DerivableH.mono_succ {v : KleeneVariant} {n : ℕ} {B : Bisequent}
    (h : DerivableH v n B) : DerivableH v (n + 1) B := by
  induction h with
  | ax hax => exact .ax hax
  | negGamma _ ih => exact .negGamma ih
  | negDelta _ ih => exact .negDelta ih
  | negPi _ ih => exact .negPi ih
  | negSigma _ ih => exact .negSigma ih
  | andGamma _ ih => exact .andGamma ih
  | andDelta _ _ ih₁ ih₂ => exact .andDelta ih₁ ih₂
  | andPiStrong hv _ ih => exact .andPiStrong hv ih
  | andSigmaStrong hv _ _ ih₁ ih₂ => exact .andSigmaStrong hv ih₁ ih₂
  | andPiWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .andPiWeak hv ih₁ ih₂ ih₃
  | andSigmaWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .andSigmaWeak hv ih₁ ih₂ ih₃
  | impSigma _ ih => exact .impSigma ih
  | impPi _ _ ih₁ ih₂ => exact .impPi ih₁ ih₂
  | impDeltaStrong hv _ ih => exact .impDeltaStrong hv ih
  | impGammaStrong hv _ _ ih₁ ih₂ => exact .impGammaStrong hv ih₁ ih₂
  | impDeltaWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .impDeltaWeak hv ih₁ ih₂ ih₃
  | impGammaWeak hv _ _ _ ih₁ ih₂ ih₃ => exact .impGammaWeak hv ih₁ ih₂ ih₃
  | allDelta hf _ ih => exact .allDelta hf ih
  | allSigma hf _ ih => exact .allSigma hf ih
  | allGamma hE hA _ ih => exact .allGamma hE hA ih
  | allPi hE hA _ ih => exact .allPi hE hA ih
  | existsGamma hR hA ht _ ih => exact .existsGamma hR hA ht ih
  | existsSigma hR hA ht _ ih => exact .existsSigma hR hA ht ih
  | existsPi hR hE _ ih => exact .existsPi hR hE ih
  | existsDelta hR hE _ ih => exact .existsDelta hR hE ih
  | eTr1 _ ih => exact .eTr1 ih
  | eTr2 _ ih => exact .eTr2 ih
  | idSubst hA _ _ _ ih₁ ih₂ ih₃ => exact .idSubst hA ih₁ ih₂ ih₃
  | idRefl hE _ ih => exact .idRefl hE ih
  | eIota hE hf _ ih => exact .eIota hE hf ih
  | ddGamma1 hEq hEc _ ih => exact .ddGamma1 hEq hEc ih
  | ddPi1 hEq hEc _ ih => exact .ddPi1 hEq hEc ih
  | ddGamma2 hEq hEb hEc _ _ ih₁ ih₂ => exact .ddGamma2 hEq hEb hEc ih₁ ih₂
  | ddPi2 hEq hEb hEc _ _ ih₁ ih₂ => exact .ddPi2 hEq hEb hEc ih₁ ih₂
  | ddSigma hEc hf _ _ ih₁ ih₂ => exact .ddSigma hEc hf ih₁ ih₂
  | ddDelta hEc hf _ _ ih₁ ih₂ => exact .ddDelta hEc hf ih₁ ih₂

/-- Height monotonicity: if `⊢_n B` and `n ≤ m`, then `⊢_m B`. -/
theorem DerivableH.mono {v : KleeneVariant} {n m : ℕ} {B : Bisequent}
    (h : DerivableH v n B) (hnm : n ≤ m) : DerivableH v m B := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.mono_succ

/-- Zero-height derivability coincides with being an axiomatic bisequent. -/
theorem derivableH_zero_iff {v : KleeneVariant} {B : Bisequent} :
    DerivableH v 0 B ↔ IsAxiom B := by
  constructor
  · intro h; cases h with | ax hax => exact hax
  · exact DerivableH.ax

/-! ### Preservation of syntactic predicates under parameter maps -/

private theorem isAtomic_mapParam {n : ℕ} (f : ℕ → ℕ) {φ : Formula n} (h : φ.IsAtomic) :
    (φ.mapParam f).IsAtomic := by
  cases φ <;> simp at h ⊢

private theorem isPredOrEq_mapParam (f : ℕ → ℕ) {φ : Sentence} (h : IsPredOrEq φ) :
    IsPredOrEq (φ.mapParam f) := by
  cases φ <;> simp [IsPredOrEq] at h ⊢

private theorem isRegularAtom_mapParam (f : ℕ → ℕ) {φ : Sentence} (h : φ.IsRegularAtom) :
    (φ.mapParam f).IsRegularAtom := by
  cases φ with
  | pred _ _ _ => trivial
  | eq t₁ t₂ =>
      cases t₁ with
      | param a =>
          cases t₂ with
          | param b => trivial
          | bvar i => exact Fin.elim0 i
          | iota ψ => exact h
      | bvar i => exact Fin.elim0 i
      | iota ψ₁ =>
          cases t₂ with
          | param b => trivial
          | bvar i => exact Fin.elim0 i
          | iota ψ₂ => trivial
  | _ => exact h

private theorem atomArgs_mapParam (f : ℕ → ℕ) (φ : Sentence) :
    (φ.mapParam f).atomArgs = φ.atomArgs.map (Term.mapParam f) := by
  cases φ with
  | pred k p ts =>
      simp
      rfl
  | eq t₁ t₂ => rfl
  | _ => rfl

private theorem isAxiom_mapParam (f : ℕ → ℕ) {B : Bisequent} (h : IsAxiom B) :
    IsAxiom (B.mapParam f) := by
  rcases h with ⟨φ, hat, h1, h2⟩ | ⟨φ, hat, h1, h2⟩ | ⟨φ, hat, h1, h2⟩ |
      ⟨φ, hpe, hall, h1, h2⟩
  · exact Or.inl ⟨φ.mapParam f, isAtomic_mapParam f hat,
      Multiset.mem_map_of_mem _ h1, Multiset.mem_map_of_mem _ h2⟩
  · exact Or.inr (Or.inl ⟨φ.mapParam f, isAtomic_mapParam f hat,
      Multiset.mem_map_of_mem _ h1, Multiset.mem_map_of_mem _ h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨φ.mapParam f, isAtomic_mapParam f hat,
      Multiset.mem_map_of_mem _ h1, Multiset.mem_map_of_mem _ h2⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨φ.mapParam f, isPredOrEq_mapParam f hpe, ?_,
      Multiset.mem_map_of_mem _ h1, Multiset.mem_map_of_mem _ h2⟩))
    intro t ht
    rw [atomArgs_mapParam, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩
    exact Multiset.mem_map_of_mem (Formula.mapParam f) (hall s hs)

private theorem symEq_mapParam (f : ℕ → ℕ) (sym : Bool) (t s : ClosedTerm) :
    (symEq sym t s).mapParam f = symEq sym (t.mapParam f) (s.mapParam f) := by
  cases sym <;> rfl

/-- Helper: substituting `a ↦ a'` on a fresh variable `a` turns `φ.openParam a` into
`φ.openParam a'` and leaves the side contexts unchanged. -/
private theorem fresh_mapParam_fresh {a' : ℕ} {f : ℕ → ℕ} {B : Bisequent}
    (h : a' ∉ (B.mapParam f).params) : (B.mapParam f).Fresh a' :=
  Bisequent.fresh_iff_not_mem_params.mpr h

/-- **Lemma 2 (Substitution, `main.tex:616-620`)**, generalized to arbitrary parameter maps
`f : ℕ → ℕ` (height-preserving): if `⊢_n B`, then `⊢_n B.mapParam f`. -/
theorem mapParam_hp {v : KleeneVariant} :
    ∀ {n : ℕ} (f : ℕ → ℕ) {B : Bisequent},
      DerivableH v n B → DerivableH v n (B.mapParam f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro f B hB
      cases hB with
      | ax hax => exact .ax (isAxiom_mapParam f hax)
      | negGamma d =>
          simpa [Multiset.map_cons] using
            DerivableH.negGamma
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | negDelta d =>
          simpa [Multiset.map_cons] using
            DerivableH.negDelta
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | negPi d =>
          simpa [Multiset.map_cons] using
            DerivableH.negPi
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | negSigma d =>
          simpa [Multiset.map_cons] using
            DerivableH.negSigma
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | andGamma d =>
          simpa [Multiset.map_cons] using
            DerivableH.andGamma
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | andDelta d₁ d₂ =>
          simpa [Multiset.map_cons] using
            DerivableH.andDelta
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
      | andPiStrong hv d =>
          simpa [Multiset.map_cons] using
            DerivableH.andPiStrong hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | andSigmaStrong hv d₁ d₂ =>
          simpa [Multiset.map_cons] using
            DerivableH.andSigmaStrong hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
      | andPiWeak hv d₁ d₂ d₃ =>
          simpa [Multiset.map_cons] using
            DerivableH.andPiWeak hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₃)
      | andSigmaWeak hv d₁ d₂ d₃ =>
          simpa [Multiset.map_cons] using
            DerivableH.andSigmaWeak hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₃)
      | impSigma d =>
          simpa [Multiset.map_cons] using
            DerivableH.impSigma
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | impPi d₁ d₂ =>
          simpa [Multiset.map_cons] using
            DerivableH.impPi
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
      | impDeltaStrong hv d =>
          simpa [Multiset.map_cons] using
            DerivableH.impDeltaStrong hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d)
      | impGammaStrong hv d₁ d₂ =>
          simpa [Multiset.map_cons] using
            DerivableH.impGammaStrong hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
      | impDeltaWeak hv d₁ d₂ d₃ =>
          simpa [Multiset.map_cons] using
            DerivableH.impDeltaWeak hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₃)
      | impGammaWeak hv d₁ d₂ d₃ =>
          simpa [Multiset.map_cons] using
            DerivableH.impGammaWeak hv
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₁)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₂)
              (by simpa [Multiset.map_cons] using ih _ (by omega) f d₃)
      | @allDelta m Γ Δ Λ Θ φ a hfr d =>
          let B₀ : Bisequent := ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩
          obtain ⟨a', ha'⟩ := exists_fresh_param (B₀.mapParam f).params
          let g : ℕ → ℕ := fun x ↦ if x = a then a' else f x
          have hcongr : ∀ {S : Multiset Sentence}, (∀ ψ ∈ S, a ∉ ψ.params) →
              S.map (Formula.mapParam g) = S.map (Formula.mapParam f) := by
            intro S hS
            refine Multiset.map_congr rfl (fun ψ hψ ↦ Formula.mapParam_congr (fun x hx ↦ ?_))
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hS ψ hψ (hxa ▸ hx))
            · rfl
          have hφ : φ.mapParam g = φ.mapParam f := by
            refine Formula.mapParam_congr (fun x hx ↦ ?_)
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hfr.2.1 (.all φ) (Multiset.mem_cons_self _ _)
                (by subst hxa; simpa using hx))
            · rfl
          have hd' := ih m (by omega) g d
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_existsE,
            Term.mapParam_param, Formula.mapParam_openParam] at hd'
          have hga : g a = a' := by simp [g]
          rw [hga, hφ, hcongr hfr.1,
            hcongr (fun ψ hψ ↦ hfr.2.1 ψ (Multiset.mem_cons_of_mem hψ)),
            hcongr hfr.2.2.1, hcongr hfr.2.2.2] at hd'
          have hfr' := fresh_mapParam_fresh ha'
          simp only [B₀, Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_all] at hfr'
          simpa [Multiset.map_cons] using
            DerivableH.allDelta (a := a') hfr' hd'
      | @allSigma m Γ Δ Λ Θ φ a hfr d =>
          let B₀ : Bisequent := ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩
          obtain ⟨a', ha'⟩ := exists_fresh_param (B₀.mapParam f).params
          let g : ℕ → ℕ := fun x ↦ if x = a then a' else f x
          have hcongr : ∀ {S : Multiset Sentence}, (∀ ψ ∈ S, a ∉ ψ.params) →
              S.map (Formula.mapParam g) = S.map (Formula.mapParam f) := by
            intro S hS
            refine Multiset.map_congr rfl (fun ψ hψ ↦ Formula.mapParam_congr (fun x hx ↦ ?_))
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hS ψ hψ (hxa ▸ hx))
            · rfl
          have hφ : φ.mapParam g = φ.mapParam f := by
            refine Formula.mapParam_congr (fun x hx ↦ ?_)
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hfr.2.2.2 (.all φ) (Multiset.mem_cons_self _ _)
                (by subst hxa; simpa using hx))
            · rfl
          have hd' := ih m (by omega) g d
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_existsE,
            Term.mapParam_param, Formula.mapParam_openParam] at hd'
          have hga : g a = a' := by simp [g]
          rw [hga, hφ, hcongr hfr.1, hcongr hfr.2.1, hcongr hfr.2.2.1,
            hcongr (fun ψ hψ ↦ hfr.2.2.2 ψ (Multiset.mem_cons_of_mem hψ))] at hd'
          have hfr' := fresh_mapParam_fresh ha'
          simp only [B₀, Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_all] at hfr'
          simpa [Multiset.map_cons] using
            DerivableH.allSigma (a := a') hfr' hd'
      | @allGamma m Γ Δ Λ Θ φ b hEb hAll d =>
          have hd' := ih m (by omega) f d
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_openParam] at hd'
          exact .allGamma (b := f b)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEb)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hAll) hd'
      | @allPi m Γ Δ Λ Θ φ b hEb hAll d =>
          have hd' := ih m (by omega) f d
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_openParam] at hd'
          exact .allPi (b := f b)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEb)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hAll) hd'
      | @existsGamma m Γ Δ Λ Θ A t hR hA ht d =>
          have ht' : t.mapParam f ∈ (A.mapParam f).atomArgs := by
            rw [atomArgs_mapParam]; exact List.mem_map_of_mem ht
          exact .existsGamma (isRegularAtom_mapParam f hR)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hA) ht'
            (by simpa [Multiset.map_cons] using
              ih m (by omega) f d)
      | @existsSigma m Γ Δ Λ Θ A t hR hA ht d =>
          have ht' : t.mapParam f ∈ (A.mapParam f).atomArgs := by
            rw [atomArgs_mapParam]; exact List.mem_map_of_mem ht
          exact .existsSigma (isRegularAtom_mapParam f hR)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hA) ht'
            (by simpa [Multiset.map_cons] using
              ih m (by omega) f d)
      | @existsPi m Γ Δ Λ Θ A hR hE d =>
          have hE' : ∀ t ∈ (A.mapParam f).atomArgs,
              .existsE t ∈ Γ.map (Formula.mapParam f) := by
            intro t ht
            rw [atomArgs_mapParam, List.mem_map] at ht
            rcases ht with ⟨s, hs, rfl⟩
            exact Multiset.mem_map_of_mem (Formula.mapParam f) (hE s hs)
          simpa [Multiset.map_cons] using
            DerivableH.existsPi (isRegularAtom_mapParam f hR) hE'
              (by simpa [Multiset.map_cons] using ih m (by omega) f d)
      | @existsDelta m Γ Δ Λ Θ A hR hE d =>
          have hE' : ∀ t ∈ (A.mapParam f).atomArgs,
              .existsE t ∈ Γ.map (Formula.mapParam f) := by
            intro t ht
            rw [atomArgs_mapParam, List.mem_map] at ht
            rcases ht with ⟨s, hs, rfl⟩
            exact Multiset.mem_map_of_mem (Formula.mapParam f) (hE s hs)
          simpa [Multiset.map_cons] using
            DerivableH.existsDelta (isRegularAtom_mapParam f hR) hE'
              (by simpa [Multiset.map_cons] using ih m (by omega) f d)
      | eTr1 d =>
          simpa [Multiset.map_cons] using
            DerivableH.eTr1
              (by simpa [Multiset.map_cons] using
                ih _ (by omega) f d)
      | eTr2 d =>
          simpa [Multiset.map_cons] using
            DerivableH.eTr2
              (by simpa [Multiset.map_cons] using
                ih _ (by omega) f d)
      | @idSubst m Γ Δ Λ Θ A t s sym hA d₁ d₂ d₃ =>
          have hd₁ := ih m (by omega) f d₁
          have hd₂ := ih m (by omega) f d₂
          have hd₃ := ih m (by omega) f d₃
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, symEq_mapParam,
            Formula.mapParam_open₀] at hd₁ hd₂ hd₃
          exact .idSubst (A := A.mapParam f) (t := t.mapParam f) (s := s.mapParam f)
            (sym := sym) (isAtomic_mapParam f hA) hd₁ hd₂ hd₃
      | @idRefl m Γ Δ Λ Θ t hEt d =>
          exact .idRefl (t := t.mapParam f)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEt)
            (by simpa [Multiset.map_cons] using
              ih m (by omega) f d)
      | @eIota m Γ Δ Λ Θ φ a hEd hfr d =>
          let B₀ : Bisequent := ⟨Γ, Δ, Λ, Θ⟩
          obtain ⟨a', ha'⟩ := exists_fresh_param (B₀.mapParam f).params
          let g : ℕ → ℕ := fun x ↦ if x = a then a' else f x
          have hcongr : ∀ {S : Multiset Sentence}, (∀ ψ ∈ S, a ∉ ψ.params) →
              S.map (Formula.mapParam g) = S.map (Formula.mapParam f) := by
            intro S hS
            refine Multiset.map_congr rfl (fun ψ hψ ↦ Formula.mapParam_congr (fun x hx ↦ ?_))
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hS ψ hψ (hxa ▸ hx))
            · rfl
          have hφ : φ.mapParam g = φ.mapParam f := by
            refine BaseFormula.mapParam_congr (fun x hx ↦ ?_)
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hfr.1 (.existsE (.iota φ)) hEd (by subst hxa; simpa using hx))
            · rfl
          have hd' := ih m (by omega) g d
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_eq,
            Term.mapParam_param, Term.mapParam_iota] at hd'
          have hga : g a = a' := by simp [g]
          rw [hga, hφ, hcongr hfr.1, hcongr hfr.2.1, hcongr hfr.2.2.1, hcongr hfr.2.2.2] at hd'
          exact .eIota (φ := φ.mapParam f) (a := a')
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEd)
            (fresh_mapParam_fresh ha') hd'
      | @ddGamma1 m Γ Δ Λ Θ φ c hEq hEc d =>
          have hd' := ih m (by omega) f d
          simp only [Bisequent.mapParam_mk, Multiset.map_cons,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd'
          exact .ddGamma1 (φ := φ.mapParam f) (c := f c)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEq)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEc) hd'
      | @ddPi1 m Γ Δ Λ Θ φ c hEq hEc d =>
          have hd' := ih m (by omega) f d
          simp only [Bisequent.mapParam_mk, Multiset.map_cons,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd'
          exact .ddPi1 (φ := φ.mapParam f) (c := f c)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEq)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEc) hd'
      | @ddGamma2 m Γ Δ Λ Θ φ b c hEq hEb hEc d₁ d₂ =>
          have hd₁ := ih m (by omega) f d₁
          have hd₂ := ih m (by omega) f d₂
          simp only [Bisequent.mapParam_mk, Multiset.map_cons,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd₁
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_eq,
            Term.mapParam_param] at hd₂
          exact .ddGamma2 (φ := φ.mapParam f) (b := f b) (c := f c)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEq)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEb)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEc) hd₁ hd₂
      | @ddPi2 m Γ Δ Λ Θ φ b c hEq hEb hEc d₁ d₂ =>
          have hd₁ := ih m (by omega) f d₁
          have hd₂ := ih m (by omega) f d₂
          simp only [Bisequent.mapParam_mk, Multiset.map_cons,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd₁
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_eq,
            Term.mapParam_param] at hd₂
          exact .ddPi2 (φ := φ.mapParam f) (b := f b) (c := f c)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEq)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEb)
            (Multiset.mem_map_of_mem (Formula.mapParam f) hEc) hd₁ hd₂
      | @ddSigma m Γ Δ Λ Θ φ a c hEc hfr d₁ d₂ =>
          let B₀ : Bisequent := ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩
          obtain ⟨a', ha'⟩ := exists_fresh_param (B₀.mapParam f).params
          let g : ℕ → ℕ := fun x ↦ if x = a then a' else f x
          have hcongr : ∀ {S : Multiset Sentence}, (∀ ψ ∈ S, a ∉ ψ.params) →
              S.map (Formula.mapParam g) = S.map (Formula.mapParam f) := by
            intro S hS
            refine Multiset.map_congr rfl (fun ψ hψ ↦ Formula.mapParam_congr (fun x hx ↦ ?_))
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hS ψ hψ (hxa ▸ hx))
            · rfl
          have hac : c ≠ a := by
            intro hca
            exact hfr.2.2.2 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _)
              (by simp [hca])
          have hφ : φ.mapParam g = φ.mapParam f := by
            refine BaseFormula.mapParam_congr (fun x hx ↦ ?_)
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hfr.2.2.2 (.eq (.param c) (.iota φ))
                (Multiset.mem_cons_self _ _) (by subst hxa; simp [hx]))
            · rfl
          have hd₁ := ih m (by omega) f d₁
          have hd₂ := ih m (by omega) g d₂
          simp only [Bisequent.mapParam_mk, Multiset.map_cons,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd₁
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_existsE,
            Formula.mapParam_eq, Term.mapParam_param,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd₂
          have hga : g a = a' := by simp [g]
          have hgc : g c = f c := by simp [g, hac]
          rw [hga, hgc, hφ, hcongr hfr.1, hcongr hfr.2.1, hcongr hfr.2.2.1,
            hcongr (fun ψ hψ ↦ hfr.2.2.2 ψ (Multiset.mem_cons_of_mem hψ))] at hd₂
          have hfr' := fresh_mapParam_fresh ha'
          simp only [B₀, Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_eq,
            Term.mapParam_param, Term.mapParam_iota] at hfr'
          simpa [Multiset.map_cons] using
            DerivableH.ddSigma (φ := φ.mapParam f) (a := a') (c := f c)
              (Multiset.mem_map_of_mem (Formula.mapParam f) hEc) hfr' hd₁ hd₂
      | @ddDelta m Γ Δ Λ Θ φ a c hEc hfr d₁ d₂ =>
          let B₀ : Bisequent := ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩
          obtain ⟨a', ha'⟩ := exists_fresh_param (B₀.mapParam f).params
          let g : ℕ → ℕ := fun x ↦ if x = a then a' else f x
          have hcongr : ∀ {S : Multiset Sentence}, (∀ ψ ∈ S, a ∉ ψ.params) →
              S.map (Formula.mapParam g) = S.map (Formula.mapParam f) := by
            intro S hS
            refine Multiset.map_congr rfl (fun ψ hψ ↦ Formula.mapParam_congr (fun x hx ↦ ?_))
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hS ψ hψ (hxa ▸ hx))
            · rfl
          have hac : c ≠ a := by
            intro hca
            exact hfr.2.1 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _)
              (by simp [hca])
          have hφ : φ.mapParam g = φ.mapParam f := by
            refine BaseFormula.mapParam_congr (fun x hx ↦ ?_)
            simp only [g]
            split_ifs with hxa
            · exact False.elim (hfr.2.1 (.eq (.param c) (.iota φ))
                (Multiset.mem_cons_self _ _) (by subst hxa; simp [hx]))
            · rfl
          have hd₁ := ih m (by omega) f d₁
          have hd₂ := ih m (by omega) g d₂
          simp only [Bisequent.mapParam_mk, Multiset.map_cons,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd₁
          simp only [Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_existsE,
            Formula.mapParam_eq, Term.mapParam_param,
            BaseFormula.mapParam_toFormula, BaseFormula.mapParam_openParam] at hd₂
          have hga : g a = a' := by simp [g]
          have hgc : g c = f c := by simp [g, hac]
          rw [hga, hgc, hφ, hcongr hfr.1,
            hcongr (fun ψ hψ ↦ hfr.2.1 ψ (Multiset.mem_cons_of_mem hψ)),
            hcongr hfr.2.2.1, hcongr hfr.2.2.2] at hd₂
          have hfr' := fresh_mapParam_fresh ha'
          simp only [B₀, Bisequent.mapParam_mk, Multiset.map_cons, Formula.mapParam_eq,
            Term.mapParam_param, Term.mapParam_iota] at hfr'
          simpa [Multiset.map_cons] using
            DerivableH.ddDelta (φ := φ.mapParam f) (a := a') (c := f c)
              (Multiset.mem_map_of_mem (Formula.mapParam f) hEc) hfr' hd₁ hd₂

/-- **Lemma 2 (Substitution, `main.tex:616-620`)**: height-preserving admissibility of
parameter substitution `B[b/c]`. -/
theorem substitution_hp {v : KleeneVariant} {n : ℕ} {B : Bisequent} (b c : ℕ)
    (h : DerivableH v n B) : DerivableH v n (B.substParam b c) :=
  mapParam_hp (replaceParam b c) h

/-! ### Height-preserving Weakening (Figure 6 top row, `main.tex:731-733, 774-780`) -/

/-- Componentwise multiset weakening relation between bisequents. -/
@[expose]
def Bisequent.Sub (B₁ B₂ : Bisequent) : Prop :=
  B₁.gamma ≤ B₂.gamma ∧ B₁.delta ≤ B₂.delta ∧ B₁.pi ≤ B₂.pi ∧ B₁.sigma ≤ B₂.sigma

private theorem isAxiom_of_sub {B₁ B₂ : Bisequent} (hsub : B₁.Sub B₂) (hax : IsAxiom B₁) :
    IsAxiom B₂ := by
  rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
  rcases hax with ⟨φ, hat, h1, h2⟩ | ⟨φ, hat, h1, h2⟩ | ⟨φ, hat, h1, h2⟩ |
      ⟨φ, hpe, hall, h1, h2⟩
  · exact Or.inl ⟨φ, hat, Multiset.mem_of_le hΓ h1, Multiset.mem_of_le hΘ h2⟩
  · exact Or.inr (Or.inl ⟨φ, hat, Multiset.mem_of_le hΓ h1, Multiset.mem_of_le hΔ h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨φ, hat, Multiset.mem_of_le hΛ h1, Multiset.mem_of_le hΘ h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨φ, hpe, fun t ht ↦ Multiset.mem_of_le hΓ (hall t ht),
      Multiset.mem_of_le hΔ h1, Multiset.mem_of_le hΛ h2⟩))

/-- **Height-preserving general Weakening** (`main.tex:731-733`, Figure 6 top row):
if `⊢_n B₁` and `B₁ ≤ B₂` componentwise, then `⊢_n B₂`. -/
theorem weaken_hp {v : KleeneVariant} :
    ∀ {n : ℕ} {B₁ B₂ : Bisequent},
      DerivableH v n B₁ → B₁.Sub B₂ → DerivableH v n B₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B₁ B₂ hB hsub
      rcases B₂ with ⟨Γ', Δ', Λ', Θ'⟩
      cases hB with
      | ax hax => exact .ax (isAxiom_of_sub hsub hax)
      | @negGamma m Γ Δ Λ Θ φ d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Γ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΓ
            (Multiset.mem_cons_self _ _))
          exact .negGamma (ih m (by omega) d ⟨(Multiset.cons_le_cons_iff _).mp hΓ, hΔ, hΛ,
            Multiset.cons_le_cons φ hΘ⟩)
      | @negDelta m Γ Δ Λ Θ φ d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          exact .negDelta (ih m (by omega) d ⟨hΓ, (Multiset.cons_le_cons_iff _).mp hΔ,
            Multiset.cons_le_cons φ hΛ, hΘ⟩)
      | @negPi m Γ Δ Λ Θ φ d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Λ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΛ
            (Multiset.mem_cons_self _ _))
          exact .negPi (ih m (by omega) d ⟨hΓ, Multiset.cons_le_cons φ hΔ,
            (Multiset.cons_le_cons_iff _).mp hΛ, hΘ⟩)
      | @negSigma m Γ Δ Λ Θ φ d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Θ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΘ
            (Multiset.mem_cons_self _ _))
          exact .negSigma (ih m (by omega) d ⟨Multiset.cons_le_cons φ hΓ, hΔ, hΛ,
            (Multiset.cons_le_cons_iff _).mp hΘ⟩)
      | @andGamma m Γ Δ Λ Θ φ ψ d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Γ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΓ
            (Multiset.mem_cons_self _ _))
          exact .andGamma (ih m (by omega) d
            ⟨Multiset.cons_le_cons φ
              (Multiset.cons_le_cons ψ ((Multiset.cons_le_cons_iff _).mp hΓ)),
              hΔ, hΛ, hΘ⟩)
      | @andDelta m Γ Δ Λ Θ φ ψ d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          have hΔ' := (Multiset.cons_le_cons_iff _).mp hΔ
          exact .andDelta
            (ih m (by omega) d₁ ⟨hΓ, Multiset.cons_le_cons φ hΔ', hΛ, hΘ⟩)
            (ih m (by omega) d₂ ⟨hΓ, Multiset.cons_le_cons ψ hΔ', hΛ, hΘ⟩)
      | @andPiStrong m Γ Δ Λ Θ φ ψ hv d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Λ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΛ
            (Multiset.mem_cons_self _ _))
          exact .andPiStrong hv (ih m (by omega) d
            ⟨hΓ, hΔ,
              Multiset.cons_le_cons φ
                (Multiset.cons_le_cons ψ ((Multiset.cons_le_cons_iff _).mp hΛ)),
              hΘ⟩)
      | @andSigmaStrong m Γ Δ Λ Θ φ ψ hv d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Θ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΘ
            (Multiset.mem_cons_self _ _))
          have hΘ' := (Multiset.cons_le_cons_iff _).mp hΘ
          exact .andSigmaStrong hv
            (ih m (by omega) d₁ ⟨hΓ, hΔ, hΛ, Multiset.cons_le_cons φ hΘ'⟩)
            (ih m (by omega) d₂ ⟨hΓ, hΔ, hΛ, Multiset.cons_le_cons ψ hΘ'⟩)
      | @andPiWeak m Γ Δ Λ Θ φ ψ hv d₁ d₂ d₃ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Λ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΛ
            (Multiset.mem_cons_self _ _))
          have hΛ' := (Multiset.cons_le_cons_iff _).mp hΛ
          exact .andPiWeak hv
            (ih m (by omega) d₁ ⟨hΓ, hΔ, Multiset.cons_le_cons φ (Multiset.cons_le_cons ψ hΛ'), hΘ⟩)
            (ih m (by omega) d₂ ⟨hΓ, Multiset.cons_le_cons φ hΔ, Multiset.cons_le_cons φ hΛ', hΘ⟩)
            (ih m (by omega) d₃ ⟨hΓ, Multiset.cons_le_cons ψ hΔ, Multiset.cons_le_cons ψ hΛ', hΘ⟩)
      | @andSigmaWeak m Γ Δ Λ Θ φ ψ hv d₁ d₂ d₃ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Θ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΘ
            (Multiset.mem_cons_self _ _))
          have hΘ' := (Multiset.cons_le_cons_iff _).mp hΘ
          exact .andSigmaWeak hv
            (ih m (by omega) d₁ ⟨hΓ, hΔ, hΛ, Multiset.cons_le_cons φ (Multiset.cons_le_cons ψ hΘ')⟩)
            (ih m (by omega) d₂ ⟨Multiset.cons_le_cons φ hΓ, hΔ, hΛ, Multiset.cons_le_cons ψ hΘ'⟩)
            (ih m (by omega) d₃ ⟨Multiset.cons_le_cons ψ hΓ, hΔ, hΛ, Multiset.cons_le_cons φ hΘ'⟩)
      | @impSigma m Γ Δ Λ Θ φ ψ d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Θ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΘ
            (Multiset.mem_cons_self _ _))
          exact .impSigma (ih m (by omega) d ⟨Multiset.cons_le_cons φ hΓ, hΔ, hΛ,
            Multiset.cons_le_cons ψ ((Multiset.cons_le_cons_iff _).mp hΘ)⟩)
      | @impPi m Γ Δ Λ Θ φ ψ d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Λ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΛ
            (Multiset.mem_cons_self _ _))
          have hΛ' := (Multiset.cons_le_cons_iff _).mp hΛ
          exact .impPi
            (ih m (by omega) d₁ ⟨hΓ, Multiset.cons_le_cons φ hΔ, hΛ', hΘ⟩)
            (ih m (by omega) d₂ ⟨hΓ, hΔ, Multiset.cons_le_cons ψ hΛ', hΘ⟩)
      | @impDeltaStrong m Γ Δ Λ Θ φ ψ hv d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          exact .impDeltaStrong hv (ih m (by omega) d
            ⟨hΓ, Multiset.cons_le_cons ψ ((Multiset.cons_le_cons_iff _).mp hΔ),
              Multiset.cons_le_cons φ hΛ, hΘ⟩)
      | @impGammaStrong m Γ Δ Λ Θ φ ψ hv d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Γ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΓ
            (Multiset.mem_cons_self _ _))
          have hΓ' := (Multiset.cons_le_cons_iff _).mp hΓ
          exact .impGammaStrong hv
            (ih m (by omega) d₁ ⟨hΓ', hΔ, hΛ, Multiset.cons_le_cons φ hΘ⟩)
            (ih m (by omega) d₂ ⟨Multiset.cons_le_cons ψ hΓ', hΔ, hΛ, hΘ⟩)
      | @impDeltaWeak m Γ Δ Λ Θ φ ψ hv d₁ d₂ d₃ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          have hΔ' := (Multiset.cons_le_cons_iff _).mp hΔ
          exact .impDeltaWeak hv
            (ih m (by omega) d₁ ⟨hΓ, Multiset.cons_le_cons ψ hΔ', Multiset.cons_le_cons φ hΛ, hΘ⟩)
            (ih m (by omega) d₂ ⟨hΓ, Multiset.cons_le_cons φ hΔ', Multiset.cons_le_cons φ hΛ, hΘ⟩)
            (ih m (by omega) d₃ ⟨hΓ, Multiset.cons_le_cons ψ hΔ', Multiset.cons_le_cons ψ hΛ, hΘ⟩)
      | @impGammaWeak m Γ Δ Λ Θ φ ψ hv d₁ d₂ d₃ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Γ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΓ
            (Multiset.mem_cons_self _ _))
          have hΓ' := (Multiset.cons_le_cons_iff _).mp hΓ
          exact .impGammaWeak hv
            (ih m (by omega) d₁ ⟨Multiset.cons_le_cons φ (Multiset.cons_le_cons ψ hΓ'), hΔ, hΛ, hΘ⟩)
            (ih m (by omega) d₂ ⟨hΓ', hΔ, hΛ, Multiset.cons_le_cons φ (Multiset.cons_le_cons ψ hΘ)⟩)
            (ih m (by omega) d₃ ⟨Multiset.cons_le_cons ψ hΓ', hΔ, hΛ, Multiset.cons_le_cons φ hΘ⟩)
      | @allDelta m Γ Δ Λ Θ φ a hfr d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          have hΔ' := (Multiset.cons_le_cons_iff _).mp hΔ
          obtain ⟨a', ha'⟩ := exists_fresh_param (Bisequent.mk Γ' (.all φ ::ₘ Δ₂) Λ' Θ').params
          have d_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ Γ, φ.openParam a' ::ₘ Δ, Λ, Θ⟩ := by
            have ds := substitution_hp a a' d
            have hsubB : Bisequent.substParam a a' ⟨Γ, Δ, Λ, Θ⟩ = ⟨Γ, Δ, Λ, Θ⟩ :=
              Bisequent.substParam_of_fresh ⟨hfr.1,
                fun ψ hψ ↦ hfr.2.1 ψ (Multiset.mem_cons_of_mem hψ), hfr.2.2.1, hfr.2.2.2⟩
            have hφa : a ∉ φ.params := by
              simpa using hfr.2.1 (.all φ) (Multiset.mem_cons_self _ _)
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ Γ, φ.openParam a ::ₘ Δ, Λ, Θ⟩ =
                ⟨.existsE (.param a') ::ₘ Γ, φ.openParam a' ::ₘ Δ, Λ, Θ⟩ := by
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                congrArg Bisequent.gamma hsubB
              have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
                congrArg Bisequent.delta hsubB
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                congrArg Bisequent.pi hsubB
              have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
                congrArg Bisequent.sigma hsubB
              have hφs : Formula.mapParam (replaceParam a a') (φ.openParam a) =
                  φ.openParam a' := Formula.substParam_openParam_of_not_mem hφa
              simp [Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hφs]
            rwa [heq] at ds
          exact .allDelta (a := a') (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (ih m (by omega) d_ren ⟨Multiset.cons_le_cons _ hΓ, Multiset.cons_le_cons _ hΔ',
              hΛ, hΘ⟩)
      | @allSigma m Γ Δ Λ Θ φ a hfr d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Θ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΘ
            (Multiset.mem_cons_self _ _))
          have hΘ' := (Multiset.cons_le_cons_iff _).mp hΘ
          obtain ⟨a', ha'⟩ := exists_fresh_param (Bisequent.mk Γ' Δ' Λ' (.all φ ::ₘ Θ₂)).params
          have d_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ Γ, Δ, Λ, φ.openParam a' ::ₘ Θ⟩ := by
            have ds := substitution_hp a a' d
            have hsubB : Bisequent.substParam a a' ⟨Γ, Δ, Λ, Θ⟩ = ⟨Γ, Δ, Λ, Θ⟩ :=
              Bisequent.substParam_of_fresh ⟨hfr.1, hfr.2.1, hfr.2.2.1,
                fun ψ hψ ↦ hfr.2.2.2 ψ (Multiset.mem_cons_of_mem hψ)⟩
            have hφa : a ∉ φ.params := by
              simpa using hfr.2.2.2 (.all φ) (Multiset.mem_cons_self _ _)
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ, φ.openParam a ::ₘ Θ⟩ =
                ⟨.existsE (.param a') ::ₘ Γ, Δ, Λ, φ.openParam a' ::ₘ Θ⟩ := by
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                congrArg Bisequent.gamma hsubB
              have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
                congrArg Bisequent.delta hsubB
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                congrArg Bisequent.pi hsubB
              have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
                congrArg Bisequent.sigma hsubB
              have hφs : Formula.mapParam (replaceParam a a') (φ.openParam a) =
                  φ.openParam a' := Formula.substParam_openParam_of_not_mem hφa
              simp [Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hφs]
            rwa [heq] at ds
          exact .allSigma (a := a') (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (ih m (by omega) d_ren ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ,
              Multiset.cons_le_cons _ hΘ'⟩)
      | @allGamma m Γ Δ Λ Θ φ b hEb hAll d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .allGamma (Multiset.mem_of_le hΓ hEb) (Multiset.mem_of_le hΓ hAll)
            (ih m (by omega) d ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @allPi m Γ Δ Λ Θ φ b hEb hAll d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .allPi (Multiset.mem_of_le hΓ hEb) (Multiset.mem_of_le hΛ hAll)
            (ih m (by omega) d ⟨hΓ, hΔ, Multiset.cons_le_cons _ hΛ, hΘ⟩)
      | @existsGamma m Γ Δ Λ Θ A t hR hA ht d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .existsGamma hR (Multiset.mem_of_le hΓ hA) ht
            (ih m (by omega) d ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @existsSigma m Γ Δ Λ Θ A t hR hA ht d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .existsSigma hR (Multiset.mem_of_le hΘ hA) ht
            (ih m (by omega) d ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @existsPi m Γ Δ Λ Θ A hR hE d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Λ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΛ
            (Multiset.mem_cons_self _ _))
          exact .existsPi hR (fun t ht ↦ Multiset.mem_of_le hΓ (hE t ht))
            (ih m (by omega) d ⟨Multiset.cons_le_cons _ hΓ, hΔ,
              (Multiset.cons_le_cons_iff _).mp hΛ, hΘ⟩)
      | @existsDelta m Γ Δ Λ Θ A hR hE d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          exact .existsDelta hR (fun t ht ↦ Multiset.mem_of_le hΓ (hE t ht))
            (ih m (by omega) d ⟨hΓ, (Multiset.cons_le_cons_iff _).mp hΔ, hΛ,
              Multiset.cons_le_cons _ hΘ⟩)
      | @eTr1 m Γ Δ Λ Θ t d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Λ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΛ
            (Multiset.mem_cons_self _ _))
          exact .eTr1 (ih m (by omega) d ⟨Multiset.cons_le_cons _ hΓ, hΔ,
            (Multiset.cons_le_cons_iff _).mp hΛ, hΘ⟩)
      | @eTr2 m Γ Δ Λ Θ t d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          exact .eTr2 (ih m (by omega) d ⟨hΓ, (Multiset.cons_le_cons_iff _).mp hΔ, hΛ,
            Multiset.cons_le_cons _ hΘ⟩)
      | @idSubst m Γ Δ Λ Θ A t s sym hA d₁ d₂ d₃ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .idSubst hA
            (ih m (by omega) d₁ ⟨hΓ, hΔ, hΛ, Multiset.cons_le_cons _ hΘ⟩)
            (ih m (by omega) d₂ ⟨hΓ, hΔ, hΛ, Multiset.cons_le_cons _ hΘ⟩)
            (ih m (by omega) d₃ ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @idRefl m Γ Δ Λ Θ t hEt d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .idRefl (Multiset.mem_of_le hΓ hEt)
            (ih m (by omega) d ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @eIota m Γ Δ Λ Θ φ a hEd hfr d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨a', ha'⟩ := exists_fresh_param (Bisequent.mk Γ' Δ' Λ' Θ').params
          have d_ren : DerivableH v m ⟨.eq (.param a') (.iota φ) ::ₘ Γ, Δ, Λ, Θ⟩ := by
            have ds := substitution_hp a a' d
            have hsubB : Bisequent.substParam a a' ⟨Γ, Δ, Λ, Θ⟩ = ⟨Γ, Δ, Λ, Θ⟩ :=
              Bisequent.substParam_of_fresh hfr
            have hφa : a ∉ φ.params := by
              simpa using hfr.1 (.existsE (.iota φ)) hEd
            have hφs : φ.mapParam (replaceParam a a') = φ := by
              have h1 := Formula.substParam_of_not_mem (b := a) (c := a')
                (φ := Formula.existsE (n := 0) (.iota φ)) (by simpa using hφa)
              simpa [Formula.substParam_eq_mapParam] using h1
            have heq : Bisequent.substParam a a' ⟨.eq (.param a) (.iota φ) ::ₘ Γ, Δ, Λ, Θ⟩ =
                ⟨.eq (.param a') (.iota φ) ::ₘ Γ, Δ, Λ, Θ⟩ := by
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                congrArg Bisequent.gamma hsubB
              have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
                congrArg Bisequent.delta hsubB
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                congrArg Bisequent.pi hsubB
              have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
                congrArg Bisequent.sigma hsubB
              simp [Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hφs]
            rwa [heq] at ds
          exact .eIota (Multiset.mem_of_le hΓ hEd) (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (ih m (by omega) d_ren ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @ddGamma1 m Γ Δ Λ Θ φ c hEq hEc d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .ddGamma1 (Multiset.mem_of_le hΓ hEq) (Multiset.mem_of_le hΓ hEc)
            (ih m (by omega) d ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @ddPi1 m Γ Δ Λ Θ φ c hEq hEc d =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .ddPi1 (Multiset.mem_of_le hΛ hEq) (Multiset.mem_of_le hΓ hEc)
            (ih m (by omega) d ⟨hΓ, hΔ, Multiset.cons_le_cons _ hΛ, hΘ⟩)
      | @ddGamma2 m Γ Δ Λ Θ φ b c hEq hEb hEc d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .ddGamma2 (Multiset.mem_of_le hΓ hEq) (Multiset.mem_of_le hΓ hEb)
            (Multiset.mem_of_le hΓ hEc)
            (ih m (by omega) d₁ ⟨hΓ, hΔ, hΛ, Multiset.cons_le_cons _ hΘ⟩)
            (ih m (by omega) d₂ ⟨Multiset.cons_le_cons _ hΓ, hΔ, hΛ, hΘ⟩)
      | @ddPi2 m Γ Δ Λ Θ φ b c hEq hEb hEc d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          exact .ddPi2 (Multiset.mem_of_le hΛ hEq) (Multiset.mem_of_le hΓ hEb)
            (Multiset.mem_of_le hΓ hEc)
            (ih m (by omega) d₁ ⟨hΓ, Multiset.cons_le_cons _ hΔ, hΛ, hΘ⟩)
            (ih m (by omega) d₂ ⟨hΓ, hΔ, Multiset.cons_le_cons _ hΛ, hΘ⟩)
      | @ddSigma m Γ Δ Λ Θ φ a c hEc hfr d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Θ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΘ
            (Multiset.mem_cons_self _ _))
          have hΘ' := (Multiset.cons_le_cons_iff _).mp hΘ
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk Γ' Δ' Λ' (.eq (.param c) (.iota φ) ::ₘ Θ₂)).params
          have d₂_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ (φ.openParam a').toFormula ::ₘ Γ,
              Δ, Λ, .eq (.param a') (.param c) ::ₘ Θ⟩ := by
            have ds := substitution_hp a a' d₂
            have hsubB : Bisequent.substParam a a' ⟨Γ, Δ, Λ, Θ⟩ = ⟨Γ, Δ, Λ, Θ⟩ :=
              Bisequent.substParam_of_fresh ⟨hfr.1, hfr.2.1, hfr.2.2.1,
                fun ψ hψ ↦ hfr.2.2.2 ψ (Multiset.mem_cons_of_mem hψ)⟩
            have hφa : a ∉ φ.params := fun haφ ↦
              hfr.2.2.2 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [haφ])
            have hac : c ≠ a := fun hca ↦
              hfr.2.2.2 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [hca])
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ (φ.openParam a).toFormula ::ₘ Γ, Δ, Λ,
                  .eq (.param a) (.param c) ::ₘ Θ⟩ =
                ⟨.existsE (.param a') ::ₘ (φ.openParam a').toFormula ::ₘ Γ, Δ, Λ,
                  .eq (.param a') (.param c) ::ₘ Θ⟩ := by
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                congrArg Bisequent.gamma hsubB
              have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
                congrArg Bisequent.delta hsubB
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                congrArg Bisequent.pi hsubB
              have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
                congrArg Bisequent.sigma hsubB
              have hφs : Formula.mapParam (replaceParam a a') (φ.openParam a).toFormula =
                  (φ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hφa
              simp [Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hφs, hac]
            rwa [heq] at ds
          exact .ddSigma (a := a') (Multiset.mem_of_le hΓ hEc)
            (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (ih m (by omega) d₁ ⟨hΓ, hΔ, hΛ, Multiset.cons_le_cons _ hΘ'⟩)
            (ih m (by omega) d₂_ren ⟨Multiset.cons_le_cons _ (Multiset.cons_le_cons _ hΓ),
              hΔ, hΛ, Multiset.cons_le_cons _ hΘ'⟩)
      | @ddDelta m Γ Δ Λ Θ φ a c hEc hfr d₁ d₂ =>
          rcases hsub with ⟨hΓ, hΔ, hΛ, hΘ⟩
          obtain ⟨Δ₂, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_le hΔ
            (Multiset.mem_cons_self _ _))
          have hΔ' := (Multiset.cons_le_cons_iff _).mp hΔ
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk Γ' (.eq (.param c) (.iota φ) ::ₘ Δ₂) Λ' Θ').params
          have d₂_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ Γ,
              .eq (.param a') (.param c) ::ₘ Δ, (φ.openParam a').toFormula ::ₘ Λ, Θ⟩ := by
            have ds := substitution_hp a a' d₂
            have hsubB : Bisequent.substParam a a' ⟨Γ, Δ, Λ, Θ⟩ = ⟨Γ, Δ, Λ, Θ⟩ :=
              Bisequent.substParam_of_fresh ⟨hfr.1,
                fun ψ hψ ↦ hfr.2.1 ψ (Multiset.mem_cons_of_mem hψ), hfr.2.2.1, hfr.2.2.2⟩
            have hφa : a ∉ φ.params := fun haφ ↦
              hfr.2.1 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [haφ])
            have hac : c ≠ a := fun hca ↦
              hfr.2.1 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [hca])
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ Δ,
                  (φ.openParam a).toFormula ::ₘ Λ, Θ⟩ =
                ⟨.existsE (.param a') ::ₘ Γ, .eq (.param a') (.param c) ::ₘ Δ,
                  (φ.openParam a').toFormula ::ₘ Λ, Θ⟩ := by
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                congrArg Bisequent.gamma hsubB
              have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
                congrArg Bisequent.delta hsubB
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                congrArg Bisequent.pi hsubB
              have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
                congrArg Bisequent.sigma hsubB
              have hφs : Formula.mapParam (replaceParam a a') (φ.openParam a).toFormula =
                  (φ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hφa
              simp [Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hφs, hac]
            rwa [heq] at ds
          exact .ddDelta (a := a') (Multiset.mem_of_le hΓ hEc)
            (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (ih m (by omega) d₁ ⟨hΓ, Multiset.cons_le_cons _ hΔ', hΛ, hΘ⟩)
            (ih m (by omega) d₂_ren ⟨Multiset.cons_le_cons _ hΓ, Multiset.cons_le_cons _ hΔ',
              Multiset.cons_le_cons _ hΛ, hΘ⟩)

/-- Height-preserving left-left weakening `(W ⇒ |)` (Figure 6, `main.tex:774`). -/
theorem weakenGamma_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} (φ : Sentence)
    (h : DerivableH v n ⟨Γ, Δ, Λ, Θ⟩) : DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  weaken_hp h ⟨Multiset.le_cons_self _ _, le_rfl, le_rfl, le_rfl⟩

/-- Height-preserving left-right weakening `(⇒ W |)` (Figure 6, `main.tex:776`). -/
theorem weakenDelta_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} (φ : Sentence)
    (h : DerivableH v n ⟨Γ, Δ, Λ, Θ⟩) : DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ :=
  weaken_hp h ⟨le_rfl, Multiset.le_cons_self _ _, le_rfl, le_rfl⟩

/-- Height-preserving right-left weakening `(| W ⇒)` (Figure 6, `main.tex:779`). -/
theorem weakenPi_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} (φ : Sentence)
    (h : DerivableH v n ⟨Γ, Δ, Λ, Θ⟩) : DerivableH v n ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ :=
  weaken_hp h ⟨le_rfl, le_rfl, Multiset.le_cons_self _ _, le_rfl⟩

/-- Height-preserving right-right weakening `(| ⇒ W)` (Figure 6, `main.tex:780`). -/
theorem weakenSigma_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} (φ : Sentence)
    (h : DerivableH v n ⟨Γ, Δ, Λ, Θ⟩) : DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
  weaken_hp h ⟨le_rfl, le_rfl, le_rfl, Multiset.le_cons_self _ _⟩

/-- Unbounded weakening helper. -/
theorem Derivable.weaken {v : KleeneVariant} {B₁ B₂ : Bisequent}
    (h : Derivable v B₁) (hsub : B₁.Sub B₂) : Derivable v B₂ :=
  let ⟨n, hn⟩ := h; ⟨n, weaken_hp hn hsub⟩


end Papers.arxiv_2412_01712

end
