module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01414.Syntax

/-!
# Gentzen Sequent Calculi for Classical and Free Logics with Identity

Unified Gentzen-style sequent derivation trees (`TFODeriv`) with exact derivation height
(`TFODeriv.height`), parameterized by a rule specification (`CalcSpec`), covering the twelve
Section 2 calculi (`GC`, `GPC`, `GF`, `GPF`, `GNF`, `GPNF`, `GCI`, `GPCI`, `GFI`, `GPFI`,
`GNFI`, `GPNFI`) as well as the S-theory, T-theory, and NF extensions studied in Sections 3
and 4.

## Main declarations

- `CalcSpec`, `CalcSpec.withoutCut`, `CalcSpec.withAxioms`, `CalcSpec.Le`:
  modular sequent calculus rule configurations, cut-free restriction, and axiomatic extensions.
- `TFODeriv`, `TFODeriv.height`, `Proves`, `CutFreeProves`, `ProvesWithin`:
  inductive derivation trees, longest-branch node count `⊢_k`, and provability predicates.
- `GC`, `GPC`, `GF`, `GPF`, `GNF`, `GPNF`, `GCI`, `GPCI`, `GFI`, `GPFI`, `GNFI`, `GPNFI`:
  the twelve Section 2 sequent calculi for classical, positive free, and negative free logic
  with and without primitive identity.
- `weakL_height`, `weakR_height`, `substParam_height`:
  height-preserving weakening and height-preserving parameter substitution.
- `proves_refl_eq`, `proves_symm_eq`, `proves_trans_eq`, `leibniz_law`:
  reflexivity, symmetry, transitivity of identity, and full Leibniz's Law
  `t₁ = t₂, φ[x/t₁] ⇒ φ[x/t₂]` for arbitrary formulas `φ`.
- `existsTerm_imp_refl_eq`, `atom_imp_existsTerm`:
  negative free logic existence and strictness laws `Et ⇒ t = t` and `φ(t) ⇒ Et`.

## Source correspondence

- `main.tex` (`\section{Preliminaries}`, lines 109–288):
  `GC`, `GPC`, `GF`, `GPF`, `GNF`, `GPNF`, `GCI`, `GPCI`, `GFI`, `GPFI`, `GNFI`, `GPNFI`,
  `TFODeriv.height`, `ProvesWithin`, `leibniz_law`, `existsTerm_imp_refl_eq`,
  `atom_imp_existsTerm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section Calculi

variable {P : Type u} {ar : P → ℕ}

/-! ### Atomic Formula Predicates and Side-Condition Helpers -/

/-- Predicate holding when `φ` is an atomic formula (`P(t₁,...,tₙ)` or `t₁ = t₂`). -/
@[expose] def IsAtomic : TFOFormula P ar → Prop
  | .pred _ _ => True
  | .eq _ _ => True
  | _ => False

@[simp]
theorem isAtomic_pred (p : P) (args : Fin (ar p) → TFOTerm P ar) :
    IsAtomic (.pred p args) := trivial

@[simp]
theorem isAtomic_eq (t₁ t₂ : TFOTerm P ar) :
    IsAtomic (P := P) (ar := ar) (.eq t₁ t₂) := trivial

@[simp]
theorem isAtomic_substParam (b₁ b₂ : ℕ) (φ : TFOFormula P ar) :
    IsAtomic (substParamFormula b₁ b₂ φ) ↔ IsAtomic φ := by
  cases φ <;> simp [IsAtomic, substParamFormula]

/-- Predicate holding when `φ` is an atomic formula having `t` as a direct argument
(used in the negative free logic strictness rule `(Str)`). -/
@[expose] def IsAtomicWithArg (t : TFOTerm P ar) : TFOFormula P ar → Prop
  | .pred _ args => ∃ i, args i = t
  | .eq t₁ t₂ => t₁ = t ∨ t₂ = t
  | _ => False

theorem isAtomicWithArg_substParam {b₁ b₂ : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar}
    (h : IsAtomicWithArg t φ) :
    IsAtomicWithArg (substParamTerm b₁ b₂ t) (substParamFormula b₁ b₂ φ) := by
  cases φ with
  | pred p args =>
    rcases h with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  | eq t₁ t₂ =>
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ => exact False.elim h

/-- Predicate holding when a term is a parameter `param b`. -/
@[expose] def IsParamTerm : TFOTerm P ar → Prop
  | .param _ => True
  | _ => False

@[simp]
theorem isParamTerm_param (b : ℕ) :
    IsParamTerm (P := P) (ar := ar) (.param b) := trivial

@[simp]
theorem isParamTerm_substParam (b₁ b₂ : ℕ) (t : TFOTerm P ar) :
    IsParamTerm (substParamTerm b₁ b₂ t) ↔ IsParamTerm t := by
  cases t with
  | bvar _ => simp [IsParamTerm, substParamTerm]
  | param a =>
    simp only [substParamTerm]
    split_ifs <;> simp [IsParamTerm]
  | tfo _ _ => simp [IsParamTerm, substParamTerm]

/-- Side condition for `(1LL)` (line 532 of `main.tex`): at least one of `t₁, t₂` is a
parameter and `instBVarFormula x t₁ φ` is not an identity with both arguments complex. -/
@[expose] def IsOneLLAllowed (x : ℕ) (t₁ t₂ : TFOTerm P ar) (φ : TFOFormula P ar) : Prop :=
  IsAtomic φ ∧ (IsParamTerm t₁ ∨ IsParamTerm t₂) ∧
    ∀ s₁ s₂, instBVarFormula x t₁ φ = .eq s₁ s₂ → IsParamTerm s₁ ∨ IsParamTerm s₂

/-- Side condition for restricted `(2LL)` in `GSOneLLStrict` / `GS'OneLLStrict` (lines 532–540 of
`main.tex`): `φ` is atomic and fails `IsOneLLAllowed` (covering `b = t, t = t' ⇒ b = t'`,
`t = t', φ(t) ⇒ φ(t')`, and `t = t', t' = t'' ⇒ t = t''` where `t, t'` are complex terms). -/
@[expose] def IsTwoLLRestricted (x : ℕ) (t₁ t₂ : TFOTerm P ar) (φ : TFOFormula P ar) : Prop :=
  IsAtomic φ ∧ ¬ IsOneLLAllowed x t₁ t₂ φ

/-- Characterization of `IsTwoLLRestricted` as the explicit disjunction of the non-`(1LL)` cases
(`¬ IsParamTerm t₁ ∧ ¬ IsParamTerm t₂`, or `φ[x/t₁]` is an identity `s₁ = s₂` with both
arguments complex). -/
theorem isTwoLLRestricted_iff (x : ℕ) (t₁ t₂ : TFOTerm P ar) (φ : TFOFormula P ar) :
    IsTwoLLRestricted x t₁ t₂ φ ↔
      IsAtomic φ ∧
        ((¬ IsParamTerm t₁ ∧ ¬ IsParamTerm t₂) ∨
          (∃ s₁ s₂, instBVarFormula x t₁ φ = .eq s₁ s₂ ∧
            ¬ IsParamTerm s₁ ∧ ¬ IsParamTerm s₂)) := by
  simp only [IsTwoLLRestricted, IsOneLLAllowed]
  constructor
  · rintro ⟨ha, hnot⟩
    refine ⟨ha, ?_⟩
    by_cases hp : IsParamTerm t₁ ∨ IsParamTerm t₂
    · right
      by_contra hcon
      apply hnot
      refine ⟨ha, hp, fun s₁ s₂ heq ↦ ?_⟩
      by_contra hnotp
      exact hcon ⟨s₁, s₂, heq, fun h ↦ hnotp (Or.inl h), fun h ↦ hnotp (Or.inr h)⟩
    · left
      exact ⟨fun h ↦ hp (Or.inl h), fun h ↦ hp (Or.inr h)⟩
  · rintro ⟨ha, hcases⟩
    refine ⟨ha, fun ⟨_, hp, heq⟩ ↦ ?_⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨s₁, s₂, heq', h1, h2⟩
    · exact hp.elim h1 h2
    · exact (heq s₁ s₂ heq').elim h1 h2

/-- Side condition for `(3LL)` in `GSNF` (line 1014 of `main.tex`): `φ₁` and `φ₂` are
`t'' ∈ t` and `t'' ∈ t'`, or `t ∈ t''` and `t' ∈ t''`. -/
@[expose] def IsThreeLLPair (memPred : P) (_hmem : ar memPred = 2)
    (t t' : TFOTerm P ar) (φ₁ φ₂ : TFOFormula P ar) : Prop :=
  ∃ t'' : TFOTerm P ar,
    (φ₁ = .pred memPred (fun i ↦ if i.val = 0 then t'' else t) ∧
     φ₂ = .pred memPred (fun i ↦ if i.val = 0 then t'' else t')) ∨
    (φ₁ = .pred memPred (fun i ↦ if i.val = 0 then t else t'') ∧
     φ₂ = .pred memPred (fun i ↦ if i.val = 0 then t' else t''))

/-- Side condition for restricted `(3LL')` in `GTNF'` (line 1174 of `main.tex`): at least two
of `t, t', t''` are complex (`tfo`) terms. -/
@[expose] def AtLeastTwoComplex (t t' t'' : TFOTerm P ar) : Prop :=
  (¬ IsParamTerm t ∧ ¬ IsParamTerm t') ∨
  (¬ IsParamTerm t ∧ ¬ IsParamTerm t'') ∨
  (¬ IsParamTerm t' ∧ ¬ IsParamTerm t'')

/-- Definitional expansion of `AtLeastTwoComplex`. -/
theorem atLeastTwoComplex_def (t t' t'' : TFOTerm P ar) :
    AtLeastTwoComplex t t' t'' =
      ((¬ IsParamTerm t ∧ ¬ IsParamTerm t') ∨
       (¬ IsParamTerm t ∧ ¬ IsParamTerm t'') ∨
       (¬ IsParamTerm t' ∧ ¬ IsParamTerm t'')) := rfl

/-! ### Modular Sequent Calculus Specification (`CalcSpec`) -/

/-- Specification of active inference rules and axiomatic sequents for a Gentzen calculus. -/
structure CalcSpec (P : Type u) (ar : P → ℕ) where
  /-- Whether `(Cut)` is permitted. -/
  allowCut : Bool := true
  /-- Whether quantifier instantiation is restricted to parameters (`GPC`/`GPF`/`GPNF`). -/
  pureQuant : Bool := false
  /-- Whether positive free logic quantifier rules `(∀⇒)^F`, `(⇒∀)^F`, `(∃⇒)^F`, `(⇒∃)^F`
  are used in place of classical quantifier rules. -/
  freeLogic : Bool := false
  /-- Whether the negative free logic strictness rule `(Str)` is active. -/
  strictPred : Bool := false
  /-- Classical reflexivity rule `(Ref)`: `t = t, Γ ⇒ Δ / Γ ⇒ Δ`. -/
  hasRef : Bool := false
  /-- Parameter-restricted reflexivity rule `(Ref')`: `b = b, Γ ⇒ Δ / Γ ⇒ Δ`. -/
  hasRefPrime : Bool := false
  /-- Negative free reflexivity rule `(Ref)^N`: `t = t, Γ ⇒ Δ / Et, Γ ⇒ Δ`. -/
  hasRefN : Bool := false
  /-- Two-premise Leibniz rule `(2LL)` for atomic formulas. -/
  has2LL : Bool := false
  /-- Restricted two-premise Leibniz rule `(2LL)` for non-`(1LL)` cases. -/
  has2LLRestricted : Bool := false
  /-- One-premise Leibniz rule `(1LL)` of Negri and von Plato. -/
  has1LL : Bool := false
  /-- S-theory extensionality rule `(Ext)`. -/
  hasExt : Bool := false
  /-- S-theory alphabetic variance rule `(AV)`. -/
  hasAV : Bool := false
  /-- Combined S-theory rule `(ExtAV)`. -/
  hasExtAV : Bool := false
  /-- S-theory parameter witness rule `(a⇒)`. -/
  hasWitnessParam : Bool := false
  /-- Optional binary relation `R` for Tennant's T-theory rules in free logic (`NFFOLI`). -/
  freeTennantRel : Option (TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) := none
  /-- Optional binary relation `R` for Tennant's T-theory rules in classical logic (`CFOLI`). -/
  classicalTennantRel : Option (TFOTerm P ar → TFOTerm P ar → TFOFormula P ar) := none
  /-- Optional binary membership predicate for set-theoretic NF rules (`GSNF`, `GTNF`, `GTNF'`). -/
  nfSetData : Option (Σ' p : P, ar p = 2) := none
  /-- Stratification predicate used by NF comprehension/abstraction rules. -/
  isStratified : Set (TFOFormula P ar) := ∅
  /-- Quinean identity rules `(⇒=)` and `(=⇒)` of `GSNF`. -/
  hasQuineEq : Bool := false
  /-- S-approach NF abstraction rules `(Abs⇒)` and `(⇒Abs)` of `GSNF`. -/
  hasNFAbs : Bool := false
  /-- Three-premise Leibniz rule `(3LL)` of `GSNF`. -/
  has3LL : Bool := false
  /-- T-approach NF abstraction rules `(:⇒)` and `(⇒:)` of `GTNF` and `GTNF'`. -/
  hasNFTennant : Bool := false
  /-- Two-premise Leibniz rule `(2LL')` for `∈`-atoms in `GTNF`. -/
  has2LLPrime : Bool := false
  /-- Three-premise Leibniz rule `(3LL')` for `=`-atoms in `GTNF`. -/
  has3LLPrime : Bool := false
  /-- Modified `(2LL'')` of `GTNF'`. -/
  has2LLDoublePrime : Bool := false
  /-- Rule `(Tr)` of `GTNF'`. -/
  hasTr : Bool := false
  /-- Rule `(E)` of `GTNF'`. -/
  hasE : Bool := false
  /-- Complex-restricted `(3LL')` of `GTNF'`. -/
  has3LLPrimeRestricted : Bool := false
  /-- Additional axiomatic sequents admitted as initial leaves. -/
  extraAxioms : Set (Sequent P ar) := ∅

/-- Cut-free fragment of a calculus specification. -/
@[expose] def CalcSpec.withoutCut (spec : CalcSpec P ar) : CalcSpec P ar :=
  { spec with allowCut := false }

/-- Extension of a calculus specification with a set of axiomatic sequents. -/
@[expose]
def CalcSpec.withAxioms (spec : CalcSpec P ar) (ax : Set (Sequent P ar)) : CalcSpec P ar :=
  { spec with extraAxioms := spec.extraAxioms ∪ ax }

/-! ### Gentzen Sequent Derivation Trees (`TFODeriv`) -/

/-- Inductive Gentzen sequent derivation tree for a calculus specification `spec`. -/
inductive TFODeriv (spec : CalcSpec P ar) : Sequent P ar → Type u
  /-- Initial axiomatic sequent `(AX)`: `φ, Γ ⇒ Δ, φ`. -/
  | ax (φ : TFOFormula P ar) (Γ Δ : Multiset (TFOFormula P ar)) :
      TFODeriv spec ⟨φ ::ₘ Γ, φ ::ₘ Δ⟩
  /-- Extra axiomatic sequent leaf from `spec.extraAxioms`. -/
  | extraAx {s : Sequent P ar} (hs : s ∈ spec.extraAxioms) :
      TFODeriv spec s
  /-- Structural cut rule `(Cut)`. -/
  | cut (hcut : spec.allowCut = true) {φ : TFOFormula P ar}
      {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨φ ::ₘ Γ', Δ'⟩) :
      TFODeriv spec ⟨Γ + Γ', Δ + Δ'⟩
  /-- Left weakening `(W⇒)`. -/
  | weakL (φ : TFOFormula P ar) {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, Δ⟩) :
      TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩
  /-- Right weakening `(⇒W)`. -/
  | weakR (φ : TFOFormula P ar) {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩
  /-- Left contraction `(C⇒)`. -/
  | contrL (φ : TFOFormula P ar) {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩
  /-- Right contraction `(⇒C)`. -/
  | contrR (φ : TFOFormula P ar) {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, φ ::ₘ φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩
  /-- Left negation `(¬⇒)`. -/
  | negL {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨.neg φ ::ₘ Γ, Δ⟩
  /-- Right negation `(⇒¬)`. -/
  | negR {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, .neg φ ::ₘ Δ⟩
  /-- Left conjunction `(∧⇒)`. -/
  | andL {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.and φ ψ ::ₘ Γ, Δ⟩
  /-- Right conjunction `(⇒∧)`. -/
  | andR {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, ψ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .and φ ψ ::ₘ Δ⟩
  /-- Left disjunction `(∨⇒)`. -/
  | orL {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩)
      (d₂ : TFODeriv spec ⟨ψ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.or φ ψ ::ₘ Γ, Δ⟩
  /-- Right disjunction `(⇒∨)`. -/
  | orR {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .or φ ψ ::ₘ Δ⟩
  /-- Left implication `(→⇒)`. -/
  | impL {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨ψ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.imp φ ψ ::ₘ Γ, Δ⟩
  /-- Right implication `(⇒→)`. -/
  | impR {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .imp φ ψ ::ₘ Δ⟩
  /-- Left biconditional `(↔⇒)`. -/
  | iffL {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.iff φ ψ ::ₘ Γ, Δ⟩
  /-- Right biconditional `(⇒↔)`. -/
  | iffR {φ ψ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨ψ ::ₘ Γ, φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .iff φ ψ ::ₘ Δ⟩
  /-- Classical left universal `(∀⇒)`. -/
  | allL (hclass : spec.freeLogic = false) (x : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (hpure : spec.pureQuant = true → IsParamTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.all x φ ::ₘ Γ, Δ⟩
  /-- Classical right universal `(⇒∀)` with fresh eigenvariable `a`. -/
  | allR (hclass : spec.freeLogic = false) (x a : ℕ)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ)
      (d : TFODeriv spec ⟨Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .all x φ ::ₘ Δ⟩
  /-- Classical left existential `(∃⇒)` with fresh eigenvariable `a`. -/
  | exL (hclass : spec.freeLogic = false) (x a : ℕ)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ)
      (d : TFODeriv spec ⟨instBVarFormula x (.param a) φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.ex x φ ::ₘ Γ, Δ⟩
  /-- Classical right existential `(⇒∃)`. -/
  | exR (hclass : spec.freeLogic = false) (x : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (hpure : spec.pureQuant = true → IsParamTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .ex x φ ::ₘ Δ⟩
  /-- Positive free left universal `(∀⇒)^F`. -/
  | allLF (hfree : spec.freeLogic = true) (x : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (hpure : spec.pureQuant = true → IsParamTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨existsTerm t ::ₘ .all x φ ::ₘ Γ, Δ⟩
  /-- Positive free right universal `(⇒∀)^F` with fresh eigenvariable `a`. -/
  | allRF (hfree : spec.freeLogic = true) (x a : ℕ)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ)
      (d : TFODeriv spec ⟨existsTerm (.param a) ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .all x φ ::ₘ Δ⟩
  /-- Positive free left existential `(∃⇒)^F` with fresh eigenvariable `a`. -/
  | exLF (hfree : spec.freeLogic = true) (x a : ℕ)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ)
      (d : TFODeriv spec ⟨existsTerm (.param a) ::ₘ instBVarFormula x (.param a) φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.ex x φ ::ₘ Γ, Δ⟩
  /-- Positive free right existential `(⇒∃)^F`. -/
  | exRF (hfree : spec.freeLogic = true) (x : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (hpure : spec.pureQuant = true → IsParamTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨existsTerm t ::ₘ Γ, .ex x φ ::ₘ Δ⟩
  /-- Negative free strictness rule `(Str)` for atomic formulas `φ(t)`. -/
  | strict (hstr : spec.strictPred = true) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (hatom : IsAtomicWithArg t φ)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨existsTerm t ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩
  /-- Classical reflexivity rule `(Ref)`: `t = t, Γ ⇒ Δ / Γ ⇒ Δ`. -/
  | ref (href : spec.hasRef = true) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨.eq t t ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, Δ⟩
  /-- Parameter reflexivity rule `(Ref')`: `b = b, Γ ⇒ Δ / Γ ⇒ Δ`. -/
  | refPrime (href : spec.hasRefPrime = true) (b : ℕ)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨.eq (.param b) (.param b) ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, Δ⟩
  /-- Negative free reflexivity rule `(Ref)^N`: `t = t, Γ ⇒ Δ / Et, Γ ⇒ Δ`. -/
  | refN (href : spec.hasRefN = true) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨.eq t t ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨existsTerm t ::ₘ Γ, Δ⟩
  /-- Two-premise atomic Leibniz rule `(2LL)`. -/
  | twoLL (h2ll : spec.has2LL = true) (x : ℕ) (t₁ t₂ : TFOTerm P ar)
      (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
      {φ : TFOFormula P ar} (hatom : IsAtomic φ)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, instBVarFormula x t₁ φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, instBVarFormula x t₂ φ ::ₘ Δ⟩
  /-- Restricted two-premise Leibniz rule `(2LL)` for non-`(1LL)` cases (`main.tex`,
  lines 532–540). -/
  | twoLLRestricted (h2llr : spec.has2LLRestricted = true) (x : ℕ) (t₁ t₂ : TFOTerm P ar)
      (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
      {φ : TFOFormula P ar} (hcond : IsTwoLLRestricted x t₁ t₂ φ)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq t₁ t₂ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, instBVarFormula x t₁ φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, instBVarFormula x t₂ φ ::ₘ Δ⟩
  /-- One-premise Leibniz rule `(1LL)` of Negri and von Plato. -/
  | oneLL (h1ll : spec.has1LL = true) (x : ℕ) (t₁ t₂ : TFOTerm P ar)
      (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
      {φ : TFOFormula P ar} (hcond : IsOneLLAllowed x t₁ t₂ φ)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨instBVarFormula x t₂ φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t₁ t₂ ::ₘ instBVarFormula x t₁ φ ::ₘ Γ, Δ⟩
  /-- S-theory extensionality rule `(Ext)`. -/
  | ext (hext : spec.hasExt = true) (x a : ℕ)
      {φ ψ : TFOFormula P ar}
      (htφ : LocallyClosedTerm (.tfo x φ)) (htψ : LocallyClosedTerm (.tfo x ψ))
      {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
      (d₁ : TFODeriv spec ⟨instBVarFormula x (.param a) φ ::ₘ Γ,
        instBVarFormula x (.param a) ψ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨instBVarFormula x (.param a) ψ ::ₘ Γ,
        instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .eq (.tfo x φ) (.tfo x ψ) ::ₘ Δ⟩
  /-- S-theory alphabetic variance rule `(AV)`. -/
  | av (hav : spec.hasAV = true) (x y : ℕ) {φ₁ φ₂ : TFOFormula P ar}
      (ht₁ : LocallyClosedTerm (.tfo x φ₁)) (ht₂ : LocallyClosedTerm (.tfo y φ₂))
      (halpha : IsAlphaVariant x φ₁ y φ₂)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨.eq (.tfo x φ₁) (.tfo y φ₂) ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, Δ⟩
  /-- Combined S-theory rule `(ExtAV)`. -/
  | extAV (hextav : spec.hasExtAV = true) (x y a b : ℕ)
      {φ ψ : TFOFormula P ar}
      (ht₁ : LocallyClosedTerm (.tfo x φ)) (ht₂ : LocallyClosedTerm (.tfo y ψ))
      {Γ Δ : Multiset (TFOFormula P ar)}
      (hab : a ≠ b)
      (hfresha : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
      (hfreshb : b ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsFormula ψ)
      (d₁ : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula x (.param a) φ ::ₘ Γ,
        instBVarFormula y (.param b) ψ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ instBVarFormula y (.param b) ψ ::ₘ Γ,
        instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .eq (.tfo x φ) (.tfo y ψ) ::ₘ Δ⟩
  /-- S-theory parameter witness rule `(a⇒)`. -/
  | witnessParam (hwit : spec.hasWitnessParam = true) (a x : ℕ)
      {φ : TFOFormula P ar} (ht : LocallyClosedTerm (.tfo x φ))
      {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ)
      (d : TFODeriv spec ⟨.eq (.param a) (.tfo x φ) ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, Δ⟩
  /-- Tennant right introduction `(⇒τ)^F` in negative free logic. -/
  | tennantFreeR {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.freeTennantRel = some R) (x a : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t)
      (d₁ : TFODeriv spec ⟨Γ, existsTerm t ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨existsTerm (.param a) ::ₘ instBVarFormula x (.param a) φ ::ₘ Γ,
        R (.param a) t ::ₘ Δ⟩)
      (d₃ : TFODeriv spec ⟨R (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩
  /-- Tennant right elimination `(⇒τE1)` in negative free logic. -/
  | tennantFreeE1 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.freeTennantRel = some R) (x b : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, existsTerm (.param b) ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
      (d₃ : TFODeriv spec ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, R (.param b) t ::ₘ Δ⟩
  /-- Tennant right elimination `(⇒τE2)` in negative free logic. -/
  | tennantFreeE2 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.freeTennantRel = some R) (x : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, existsTerm t ::ₘ Δ⟩
  /-- Tennant right elimination `(⇒τE3)` in negative free logic. -/
  | tennantFreeE3 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.freeTennantRel = some R) (x b : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, R (.param b) t ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩
  /-- Tennant left rule `(τ⇒1)` in negative free logic. -/
  | tennantFreeL1 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.freeTennantRel = some R) (x b : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, existsTerm (.param b) ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
      (d₃ : TFODeriv spec ⟨R (.param b) t ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  /-- Tennant left rule `(τ⇒2)` in negative free logic. -/
  | tennantFreeL2 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.freeTennantRel = some R) (x : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨existsTerm t ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  /-- Tennant left rule `(τ⇒3)` in negative free logic. -/
  | tennantFreeL3 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.freeTennantRel = some R) (x b : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, R (.param b) t ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  /-- Classical Tennant right rule `(⇒τ)`. -/
  | tennantClassR {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.classicalTennantRel = some R) (x a : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t)
      (d₁ : TFODeriv spec ⟨instBVarFormula x (.param a) φ ::ₘ Γ, R (.param a) t ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨R (.param a) t ::ₘ Γ, instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩
  /-- Classical Tennant first left rule `(τ⇒)_1`. -/
  | tennantClassL1 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.classicalTennantRel = some R) (x b : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨R (.param b) t ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  /-- Classical Tennant second left rule `(τ⇒)_2`. -/
  | tennantClassL2 {R : TFOTerm P ar → TFOTerm P ar → TFOFormula P ar}
      (hrel : spec.classicalTennantRel = some R) (x b : ℕ) (t : TFOTerm P ar)
      (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, R (.param b) t ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  /-- Quinean right identity rule `(⇒=)` in `GSNF`. -/
  | quineEqR {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (hq : spec.hasQuineEq = true)
      (a : ℕ) (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
      {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsTerm t ∪ paramsTerm t')
      (d₁ : TFODeriv spec ⟨.pred memPred (fun i ↦ if i.val = 0 then .param a else t) ::ₘ Γ,
        .pred memPred (fun i ↦ if i.val = 0 then .param a else t') ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.pred memPred (fun i ↦ if i.val = 0 then .param a else t') ::ₘ Γ,
        .pred memPred (fun i ↦ if i.val = 0 then .param a else t) ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .eq t t' ::ₘ Δ⟩
  /-- Quinean left identity rule `(=⇒)` in `GSNF`. -/
  | quineEqL {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (hq : spec.hasQuineEq = true)
      (b : ℕ) (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ,
        .pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ
        .pred memPred (fun i ↦ if i.val = 0 then .param b else t') ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨
        .pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ
        .pred memPred (fun i ↦ if i.val = 0 then .param b else t') ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t t' ::ₘ Γ, Δ⟩
  /-- Left stratified set-abstraction rule `(Abs⇒)` in `GSNF`. -/
  | nfAbsL {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (habs : spec.hasNFAbs = true)
      (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (hstrat : φ ∈ spec.isStratified)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨instBVarFormula x t φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.pred memPred (fun i ↦ if i.val = 0 then t else .tfo x φ) ::ₘ Γ, Δ⟩
  /-- Right stratified set-abstraction rule `(⇒Abs)` in `GSNF`. -/
  | nfAbsR {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (habs : spec.hasNFAbs = true)
      (x : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (hstrat : φ ∈ spec.isStratified)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d : TFODeriv spec ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .pred memPred (fun i ↦ if i.val = 0 then t else .tfo x φ) ::ₘ Δ⟩
  /-- Three-premise Leibniz rule `(3LL)` in `GSNF`. -/
  | threeLL {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (h3 : spec.has3LL = true)
      (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
      {φ₁ φ₂ : TFOFormula P ar} (hpair : IsThreeLLPair memPred hmem t t' φ₁ φ₂)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq t t' ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, φ₁ ::ₘ Δ⟩)
      (d₃ : TFODeriv spec ⟨φ₂ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, Δ⟩
  /-- T-approach NF right abstraction rule `(⇒:)`. -/
  | nfTennantR {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (htn : spec.hasNFTennant = true)
      (x a : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : φ ∈ spec.isStratified)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (hfresh : a ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ paramsTerm t)
      (d₁ : TFODeriv spec ⟨instBVarFormula x (.param a) φ ::ₘ Γ,
        .pred memPred (fun i ↦ if i.val = 0 then .param a else t) ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.pred memPred (fun i ↦ if i.val = 0 then .param a else t) ::ₘ Γ,
        instBVarFormula x (.param a) φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, .eq t (.tfo x φ) ::ₘ Δ⟩
  /-- T-approach NF first left abstraction rule `(:⇒)_1`. -/
  | nfTennantL1 {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (htn : spec.hasNFTennant = true)
      (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : φ ∈ spec.isStratified)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, instBVarFormula x (.param b) φ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  /-- T-approach NF second left abstraction rule `(:⇒)_2`. -/
  | nfTennantL2 {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (htn : spec.hasNFTennant = true)
      (x b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : φ ∈ spec.isStratified)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨instBVarFormula x (.param b) φ ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq t (.tfo x φ) ::ₘ Γ, Δ⟩
  /-- Two-premise Leibniz rule `(2LL')` for `∈`-atoms in `GTNF`. -/
  | twoLLPrime {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (h2 : spec.has2LLPrime = true)
      (x : ℕ) (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
      (args : Fin (ar memPred) → TFOTerm P ar)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq t t' ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, instBVarFormula x t (.pred memPred args) ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, instBVarFormula x t' (.pred memPred args) ::ₘ Δ⟩
  /-- Three-premise Leibniz rule `(3LL')` for `=`-atoms in `GTNF`. -/
  | threeLLPrime (h3 : spec.has3LLPrime = true)
      (t t' t'' : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') (ht'' : LocallyClosedTerm t'')
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq t t' ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, .eq t t'' ::ₘ Δ⟩)
      (d₃ : TFODeriv spec ⟨.eq t' t'' ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, Δ⟩
  /-- Modified two-premise Leibniz rule `(2LL'')` in `GTNF'`. -/
  | twoLLDoublePrime {memPred : P} {hmem : ar memPred = 2}
      (hnf : spec.nfSetData = some ⟨memPred, hmem⟩) (h2 : spec.has2LLDoublePrime = true)
      (x : ℕ) (t t' : TFOTerm P ar) (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
      {φ : TFOFormula P ar}
      (hφ : (∃ args, φ = .pred memPred args) ∨
        (∃ b c, instBVarFormula x t' φ = .eq (.param b) (.param c)))
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq t t' ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, instBVarFormula x t φ ::ₘ Δ⟩) :
      TFODeriv spec ⟨Γ, instBVarFormula x t' φ ::ₘ Δ⟩
  /-- Rule `(Tr)` in `GTNF'`: `Γ ⇒ Δ, a = t` and `t = b, Γ ⇒ Δ` give `a = b, Γ ⇒ Δ`. -/
  | trRule (htr : spec.hasTr = true) (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq (.param a) t ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.eq t (.param b) ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩
  /-- Rule `(E)` in `GTNF'`: `Γ ⇒ Δ, a = t` and `b = t, Γ ⇒ Δ` give `a = b, Γ ⇒ Δ`. -/
  | eRule (he : spec.hasE = true) (a b : ℕ) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq (.param a) t ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.eq (.param b) t ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨.eq (.param a) (.param b) ::ₘ Γ, Δ⟩
  /-- Complex-restricted `(3LL')` in `GTNF'` (at least two of `t, t', t''` complex). -/
  | threeLLPrimeRestricted (h3 : spec.has3LLPrimeRestricted = true)
      (t t' t'' : TFOTerm P ar)
      (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t') (ht'' : LocallyClosedTerm t'')
      (hcomp : AtLeastTwoComplex t t' t'')
      {Γ Δ : Multiset (TFOFormula P ar)}
      (d₁ : TFODeriv spec ⟨Γ, .eq t t' ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨Γ, .eq t t'' ::ₘ Δ⟩)
      (d₃ : TFODeriv spec ⟨.eq t' t'' ::ₘ Γ, Δ⟩) :
      TFODeriv spec ⟨Γ, Δ⟩

/-- Derivation height defined as the maximum number of nodes along any branch (line 284). -/
@[expose] def TFODeriv.height {spec : CalcSpec P ar} {s : Sequent P ar} : TFODeriv spec s → ℕ
  | .ax _ _ _ => 1
  | .extraAx _ => 1
  | .cut _ d₁ d₂ => max d₁.height d₂.height + 1
  | .weakL _ d => d.height + 1
  | .weakR _ d => d.height + 1
  | .contrL _ d => d.height + 1
  | .contrR _ d => d.height + 1
  | .negL d => d.height + 1
  | .negR d => d.height + 1
  | .andL d => d.height + 1
  | .andR d₁ d₂ => max d₁.height d₂.height + 1
  | .orL d₁ d₂ => max d₁.height d₂.height + 1
  | .orR d => d.height + 1
  | .impL d₁ d₂ => max d₁.height d₂.height + 1
  | .impR d => d.height + 1
  | .iffL d₁ d₂ => max d₁.height d₂.height + 1
  | .iffR d₁ d₂ => max d₁.height d₂.height + 1
  | .allL _ _ _ _ _ d => d.height + 1
  | .allR _ _ _ _ d => d.height + 1
  | .exL _ _ _ _ d => d.height + 1
  | .exR _ _ _ _ _ d => d.height + 1
  | .allLF _ _ _ _ _ d => d.height + 1
  | .allRF _ _ _ _ d => d.height + 1
  | .exLF _ _ _ _ d => d.height + 1
  | .exRF _ _ _ _ _ d => d.height + 1
  | .strict _ _ _ _ d => d.height + 1
  | .ref _ _ _ d => d.height + 1
  | .refPrime _ _ d => d.height + 1
  | .refN _ _ _ d => d.height + 1
  | .twoLL _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .twoLLRestricted _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .oneLL _ _ _ _ _ _ _ d => d.height + 1
  | .ext _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .av _ _ _ _ _ _ d => d.height + 1
  | .extAV _ _ _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .witnessParam _ _ _ _ _ d => d.height + 1
  | .tennantFreeR _ _ _ _ _ _ d₁ d₂ d₃ => max d₁.height (max d₂.height d₃.height) + 1
  | .tennantFreeE1 _ _ _ _ _ d₁ d₂ d₃ => max d₁.height (max d₂.height d₃.height) + 1
  | .tennantFreeE2 _ _ _ _ d => d.height + 1
  | .tennantFreeE3 _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .tennantFreeL1 _ _ _ _ _ d₁ d₂ d₃ => max d₁.height (max d₂.height d₃.height) + 1
  | .tennantFreeL2 _ _ _ _ d => d.height + 1
  | .tennantFreeL3 _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .tennantClassR _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .tennantClassL1 _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .tennantClassL2 _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .quineEqR _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .quineEqL _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .nfAbsL _ _ _ _ _ _ d => d.height + 1
  | .nfAbsR _ _ _ _ _ _ d => d.height + 1
  | .threeLL _ _ _ _ _ _ _ d₁ d₂ d₃ => max d₁.height (max d₂.height d₃.height) + 1
  | .nfTennantR _ _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .nfTennantL1 _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .nfTennantL2 _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .twoLLPrime _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .threeLLPrime _ _ _ _ _ _ _ d₁ d₂ d₃ => max d₁.height (max d₂.height d₃.height) + 1
  | .twoLLDoublePrime _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .trRule _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .eRule _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .threeLLPrimeRestricted _ _ _ _ _ _ _ _ d₁ d₂ d₃ => max d₁.height (max d₂.height d₃.height) + 1

/-- Transport a derivation along an equality of antecedent multisets. -/
@[expose] def TFODeriv.castAnt {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)}
    (h : Γ₁ = Γ₂) (d : TFODeriv spec ⟨Γ₁, Δ⟩) : TFODeriv spec ⟨Γ₂, Δ⟩ :=
  h ▸ d

/-- Transport a derivation along an equality of succedent multisets. -/
@[expose] def TFODeriv.castSuc {spec : CalcSpec P ar} {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (h : Δ₁ = Δ₂) (d : TFODeriv spec ⟨Γ, Δ₁⟩) : TFODeriv spec ⟨Γ, Δ₂⟩ :=
  h ▸ d

@[simp]
theorem TFODeriv.height_castAnt {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)}
    (h : Γ₁ = Γ₂) (d : TFODeriv spec ⟨Γ₁, Δ⟩) : (d.castAnt h).height = d.height := by
  subst h; rfl

@[simp]
theorem TFODeriv.height_castSuc {spec : CalcSpec P ar} {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (h : Δ₁ = Δ₂) (d : TFODeriv spec ⟨Γ, Δ₁⟩) : (d.castSuc h).height = d.height := by
  subst h; rfl

/-- Provability of a sequent `s` in calculus `spec` (`⊢ Γ ⇒ Δ`). -/
@[expose] def Proves (spec : CalcSpec P ar) (s : Sequent P ar) : Prop :=
  Nonempty (TFODeriv spec s)

/-- Cut-free provability of a sequent `s` in calculus `spec`. -/
@[expose] def CutFreeProves (spec : CalcSpec P ar) (s : Sequent P ar) : Prop :=
  Proves spec.withoutCut s

/-- Height-bounded provability `⊢_k Γ ⇒ Δ` (line 284 of `main.tex`). -/
@[expose] def ProvesWithin (spec : CalcSpec P ar) (k : ℕ) (s : Sequent P ar) : Prop :=
  ∃ d : TFODeriv spec s, d.height ≤ k

theorem provesWithin_mono {spec : CalcSpec P ar} {k₁ k₂ : ℕ} {s : Sequent P ar}
    (hk : k₁ ≤ k₂) (h : ProvesWithin spec k₁ s) : ProvesWithin spec k₂ s :=
  let ⟨d, hd⟩ := h; ⟨d, le_trans hd hk⟩

theorem provesWithin_proves {spec : CalcSpec P ar} {k : ℕ} {s : Sequent P ar}
    (h : ProvesWithin spec k s) : Proves spec s :=
  let ⟨d, _⟩ := h; ⟨d⟩

/-! ### The Twelve Section 2 Sequent Calculi -/

/-- Basic Gentzen sequent calculus `GC` for classical first-order logic without identity. -/
@[expose] def GC : CalcSpec P ar := {}

/-- Pure variant `GPC` of `GC` restricting quantifier instantiation to parameters. -/
@[expose] def GPC : CalcSpec P ar := { pureQuant := true }

/-- Gentzen sequent calculus `GF` for positive free first-order logic without identity. -/
@[expose] def GF : CalcSpec P ar := { freeLogic := true }

/-- Pure variant `GPF` of `GF`. -/
@[expose] def GPF : CalcSpec P ar := { pureQuant := true, freeLogic := true }

/-- Gentzen sequent calculus `GNF` for negative free first-order logic (`GF + (Str)`). -/
@[expose] def GNF : CalcSpec P ar := { freeLogic := true, strictPred := true }

/-- Pure variant `GPNF` of `GNF` (`GPF + (Str)`). -/
@[expose] def GPNF : CalcSpec P ar := { pureQuant := true, freeLogic := true, strictPred := true }

/-- Classical first-order logic with primitive identity `GCI` (`GC + {(Ref), (2LL)}`). -/
@[expose] def GCI : CalcSpec P ar := { hasRef := true, has2LL := true }

/-- Pure classical first-order logic with identity `GPCI` (`GPC + {(Ref), (2LL)}`). -/
@[expose] def GPCI : CalcSpec P ar := { pureQuant := true, hasRef := true, has2LL := true }

/-- Positive free logic with identity `GFI` (`GF + {(Ref), (2LL)}`). -/
@[expose] def GFI : CalcSpec P ar := { freeLogic := true, hasRef := true, has2LL := true }

/-- Pure positive free logic with identity `GPFI` (`GPF + {(Ref), (2LL)}`). -/
@[expose] def GPFI : CalcSpec P ar :=
  { pureQuant := true, freeLogic := true, hasRef := true, has2LL := true }

/-- Negative free logic with identity `GNFI` (`GNF + {(Ref)^N, (2LL)}`). -/
@[expose] def GNFI : CalcSpec P ar :=
  { freeLogic := true, strictPred := true, hasRefN := true, has2LL := true }

/-- Pure negative free logic with identity `GPNFI` (`GPNF + {(Ref)^N, (2LL)}`). -/
@[expose] def GPNFI : CalcSpec P ar :=
  { pureQuant := true, freeLogic := true, strictPred := true, hasRefN := true, has2LL := true }

/-! ### Structural Admissibility and Height-Preserving Parameter Substitution -/

mutual
  theorem freeBVarsTerm_substParamTerm (b₁ b₂ : ℕ) (t : TFOTerm P ar) :
      freeBVarsTerm (substParamTerm b₁ b₂ t) = freeBVarsTerm t := by
    cases t with
    | bvar _ => rfl
    | param a =>
      simp only [substParamTerm]
      split_ifs <;> rfl
    | tfo x φ =>
      simp only [substParamTerm, freeBVarsTerm, freeBVarsFormula_substParamFormula]

  theorem freeBVarsFormula_substParamFormula (b₁ b₂ : ℕ) (φ : TFOFormula P ar) :
      freeBVarsFormula (substParamFormula b₁ b₂ φ) = freeBVarsFormula φ := by
    cases φ with
    | pred _ args =>
      simp only [substParamFormula, freeBVarsFormula]
      congr 1
      funext i
      exact freeBVarsTerm_substParamTerm b₁ b₂ (args i)
    | eq t₁ t₂ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsTerm_substParamTerm]
    | neg φ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsFormula_substParamFormula]
    | and φ ψ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsFormula_substParamFormula]
    | or φ ψ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsFormula_substParamFormula]
    | imp φ ψ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsFormula_substParamFormula]
    | iff φ ψ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsFormula_substParamFormula]
    | all x φ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsFormula_substParamFormula]
    | ex x φ =>
      simp [substParamFormula, freeBVarsFormula, freeBVarsFormula_substParamFormula]
end

@[simp]
theorem locallyClosedTerm_substParam (b₁ b₂ : ℕ) (t : TFOTerm P ar) :
    LocallyClosedTerm (substParamTerm b₁ b₂ t) ↔ LocallyClosedTerm t := by
  simp [locallyClosedTerm_def, freeBVarsTerm_substParamTerm]

@[simp]
theorem existsTerm_substParam (b₁ b₂ : ℕ) (t : TFOTerm P ar) :
    existsTerm (substParamTerm b₁ b₂ t) = substParamFormula b₁ b₂ (existsTerm t) := by
  simp [existsTerm_def, freeBVarsTerm_substParamTerm, substParamFormula, substParamTerm]

theorem isOneLLAllowed_substParam {b₁ b₂ x : ℕ} {t₁ t₂ : TFOTerm P ar} {φ : TFOFormula P ar}
    (h : IsOneLLAllowed x t₁ t₂ φ) :
    IsOneLLAllowed x (substParamTerm b₁ b₂ t₁) (substParamTerm b₁ b₂ t₂)
      (substParamFormula b₁ b₂ φ) := by
  rcases h with ⟨hatom, hparam, heq⟩
  refine ⟨(isAtomic_substParam b₁ b₂ φ).mpr hatom, ?_, ?_⟩
  · rcases hparam with h₁ | h₂
    · exact Or.inl ((isParamTerm_substParam b₁ b₂ t₁).mpr h₁)
    · exact Or.inr ((isParamTerm_substParam b₁ b₂ t₂).mpr h₂)
  · intro s₁ s₂ hsub
    rw [← substParamFormula_instBVarFormula] at hsub
    cases hinst : instBVarFormula x t₁ φ with
    | pred _ _ | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ =>
      rw [hinst] at hsub
      simp [substParamFormula] at hsub
    | eq u₁ u₂ =>
      rw [hinst] at hsub
      simp only [substParamFormula, TFOFormula.eq.injEq] at hsub
      rcases heq u₁ u₂ hinst with hu₁ | hu₂
      · left
        rw [← hsub.1]
        exact (isParamTerm_substParam b₁ b₂ u₁).mpr hu₁
      · right
        rw [← hsub.2]
        exact (isParamTerm_substParam b₁ b₂ u₂).mpr hu₂

theorem isOneLLAllowed_substParam_iff (b₁ b₂ x : ℕ) (t₁ t₂ : TFOTerm P ar)
    (φ : TFOFormula P ar) :
    IsOneLLAllowed x (substParamTerm b₁ b₂ t₁) (substParamTerm b₁ b₂ t₂)
      (substParamFormula b₁ b₂ φ) ↔ IsOneLLAllowed x t₁ t₂ φ := by
  refine ⟨?_, isOneLLAllowed_substParam⟩
  rintro ⟨hatom, hparam, heq⟩
  refine ⟨(isAtomic_substParam b₁ b₂ φ).mp hatom, ?_, ?_⟩
  · rcases hparam with h₁ | h₂
    · exact Or.inl ((isParamTerm_substParam b₁ b₂ t₁).mp h₁)
    · exact Or.inr ((isParamTerm_substParam b₁ b₂ t₂).mp h₂)
  · intro s₁ s₂ hinst
    have hsub := congrArg (substParamFormula b₁ b₂) hinst
    rw [substParamFormula_instBVarFormula] at hsub
    rcases heq _ _ hsub with hs₁ | hs₂
    · exact Or.inl ((isParamTerm_substParam b₁ b₂ s₁).mp hs₁)
    · exact Or.inr ((isParamTerm_substParam b₁ b₂ s₂).mp hs₂)

theorem isTwoLLRestricted_substParam {b₁ b₂ x : ℕ} {t₁ t₂ : TFOTerm P ar} {φ : TFOFormula P ar}
    (h : IsTwoLLRestricted x t₁ t₂ φ) :
    IsTwoLLRestricted x (substParamTerm b₁ b₂ t₁) (substParamTerm b₁ b₂ t₂)
      (substParamFormula b₁ b₂ φ) :=
  ⟨(isAtomic_substParam b₁ b₂ φ).mpr h.1,
    fun h1ll ↦ h.2 ((isOneLLAllowed_substParam_iff b₁ b₂ x t₁ t₂ φ).mp h1ll)⟩

theorem isAlphaVariant_substParam {b₁ b₂ x y : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (h : IsAlphaVariant x φ₁ y φ₂) :
    IsAlphaVariant x (substParamFormula b₁ b₂ φ₁) y (substParamFormula b₁ b₂ φ₂) := by
  intro a ha₁ ha₂
  let c := freshParam (paramsFormula φ₁ ∪ paramsFormula φ₂ ∪ {b₁, b₂, a})
  have hc : c ∉ paramsFormula φ₁ ∪ paramsFormula φ₂ ∪ {b₁, b₂, a} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rcases hc with ⟨⟨hc₁, hc₂⟩, hcb₁, hcb₂, _⟩
  have hstep := congrArg (substParamFormula b₁ b₂) (h c hc₁ hc₂)
  rw [substParamFormula_instBVarFormula, substParamFormula_instBVarFormula] at hstep
  have hpc : substParamTerm (P := P) (ar := ar) b₁ b₂ (.param c) = .param c := by
    simp [substParamTerm, hcb₁]
  rw [hpc] at hstep
  have hstep₂ := congrArg (substParamFormula c a) hstep
  rw [substParamFormula_instBVar_fresh
      (not_mem_paramsFormula_substParamFormula hc₁ hcb₂),
    substParamFormula_instBVar_fresh
      (not_mem_paramsFormula_substParamFormula hc₂ hcb₂)] at hstep₂
  exact hstep₂

/-- Height-preserving left weakening (`⊢_k Γ ⇒ Δ` implies `⊢_{k+1} φ, Γ ⇒ Δ`). -/
theorem weakL_succ {spec : CalcSpec P ar} {k : ℕ} (φ : TFOFormula P ar)
    {Γ Δ : Multiset (TFOFormula P ar)} (h : ProvesWithin spec k ⟨Γ, Δ⟩) :
    ProvesWithin spec (k + 1) ⟨φ ::ₘ Γ, Δ⟩ := by
  rcases h with ⟨d, hd⟩
  exact ⟨.weakL φ d, Nat.succ_le_succ hd⟩

/-- Height-preserving right weakening (`⊢_k Γ ⇒ Δ` implies `⊢_{k+1} Γ ⇒ φ, Δ`). -/
theorem weakR_succ {spec : CalcSpec P ar} {k : ℕ} (φ : TFOFormula P ar)
    {Γ Δ : Multiset (TFOFormula P ar)} (h : ProvesWithin spec k ⟨Γ, Δ⟩) :
    ProvesWithin spec (k + 1) ⟨Γ, φ ::ₘ Δ⟩ := by
  rcases h with ⟨d, hd⟩
  exact ⟨.weakR φ d, Nat.succ_le_succ hd⟩

mutual
  theorem paramsTerm_instBVarTerm_subset (x : ℕ) (t s : TFOTerm P ar) :
      paramsTerm (instBVarTerm x t s) ⊆ paramsTerm s ∪ paramsTerm t := by
    cases s with
    | bvar y =>
      simp only [instBVarTerm, paramsTerm]
      split_ifs <;> simp [paramsTerm]
    | param a => simp [instBVarTerm, paramsTerm]
    | tfo y φ =>
      simp only [instBVarTerm, paramsTerm]
      split_ifs
      · exact Finset.subset_union_left
      · exact paramsFormula_instBVarFormula_subset x t φ

  theorem paramsFormula_instBVarFormula_subset (x : ℕ) (t : TFOTerm P ar)
      (φ : TFOFormula P ar) :
      paramsFormula (instBVarFormula x t φ) ⊆ paramsFormula φ ∪ paramsTerm t := by
    cases φ with
    | pred p args =>
      intro z hz
      simp only [instBVarFormula, paramsFormula, mem_finUnion_iff] at hz
      rcases hz with ⟨i, hi⟩
      have hi' := paramsTerm_instBVarTerm_subset x t (args i) hi
      simp only [paramsFormula, Finset.mem_union, mem_finUnion_iff] at hi' ⊢
      rcases hi' with harg | ht
      · exact Or.inl ⟨i, harg⟩
      · exact Or.inr ht
    | eq s₁ s₂ =>
      intro z hz
      simp only [instBVarFormula, paramsFormula, Finset.mem_union] at hz
      rcases hz with h₁ | h₂
      · have h₁' := paramsTerm_instBVarTerm_subset x t s₁ h₁
        simp only [paramsFormula, Finset.mem_union] at h₁' ⊢; tauto
      · have h₂' := paramsTerm_instBVarTerm_subset x t s₂ h₂
        simp only [paramsFormula, Finset.mem_union] at h₂' ⊢; tauto
    | neg φ =>
      simp only [instBVarFormula, paramsFormula]
      exact paramsFormula_instBVarFormula_subset x t φ
    | and φ ψ =>
      intro z hz
      simp only [instBVarFormula, paramsFormula, Finset.mem_union] at hz
      have h₁ := paramsFormula_instBVarFormula_subset x t φ
      have h₂ := paramsFormula_instBVarFormula_subset x t ψ
      simp only [paramsFormula, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | or φ ψ =>
      intro z hz
      simp only [instBVarFormula, paramsFormula, Finset.mem_union] at hz
      have h₁ := paramsFormula_instBVarFormula_subset x t φ
      have h₂ := paramsFormula_instBVarFormula_subset x t ψ
      simp only [paramsFormula, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | imp φ ψ =>
      intro z hz
      simp only [instBVarFormula, paramsFormula, Finset.mem_union] at hz
      have h₁ := paramsFormula_instBVarFormula_subset x t φ
      have h₂ := paramsFormula_instBVarFormula_subset x t ψ
      simp only [paramsFormula, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | iff φ ψ =>
      intro z hz
      simp only [instBVarFormula, paramsFormula, Finset.mem_union] at hz
      have h₁ := paramsFormula_instBVarFormula_subset x t φ
      have h₂ := paramsFormula_instBVarFormula_subset x t ψ
      simp only [paramsFormula, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | all y φ =>
      simp only [instBVarFormula, paramsFormula]
      split_ifs
      · exact Finset.subset_union_left
      · exact paramsFormula_instBVarFormula_subset x t φ
    | ex y φ =>
      simp only [instBVarFormula, paramsFormula]
      split_ifs
      · exact Finset.subset_union_left
      · exact paramsFormula_instBVarFormula_subset x t φ
end

/-! ### Identity Laws, Full Leibniz's Law, and Free Logic Strictness -/

/-- Reflexivity of identity `⇒ t = t` is provable in `GCI` (and any calculus with `(Ref)`). -/
theorem proves_refl_eq {spec : CalcSpec P ar} (href : spec.hasRef = true)
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    Proves spec ⟨0, {.eq t t}⟩ :=
  ⟨.ref href t ht (.ax (.eq t t) 0 0)⟩

/-- Symmetry of identity `t₁ = t₂ ⇒ t₂ = t₁` is provable whenever `(2LL)` holds together with
either `(Ref)` or negative-free `(Ref)^N + (Str)`. -/
theorem proves_symm_eq_of_ref_or_refN {spec : CalcSpec P ar}
    (href : spec.hasRef = true ∨ (spec.hasRefN = true ∧ spec.strictPred = true))
    (h2ll : spec.has2LL = true)
    (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂) :
    Proves spec ⟨{.eq t₁ t₂}, {.eq t₂ t₁}⟩ := by
  let x := freshParam (freeBVarsTerm t₁)
  have hx : x ∉ freeBVarsTerm t₁ := freshParam_not_mem _
  have h1 : instBVarFormula x t₁ (.eq (.bvar x) t₁) = .eq t₁ t₁ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem (hx := hx)]
  have h2 : instBVarFormula x t₂ (.eq (.bvar x) t₁) = .eq t₂ t₁ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem (hx := hx)]
  have hrefl : Proves spec ⟨{.eq t₁ t₂}, .eq t₁ t₁ ::ₘ 0⟩ := by
    rcases href with hr | ⟨hrN, hstr⟩
    · exact ⟨.weakL (.eq t₁ t₂) (.ref hr t₁ ht₁ (.ax (.eq t₁ t₁) 0 0))⟩
    · have hat : IsAtomicWithArg t₁ (.eq t₁ t₂) := Or.inl rfl
      exact ⟨TFODeriv.contrL (.eq t₁ t₂) (TFODeriv.strict hstr t₁ ht₁ hat
        (TFODeriv.refN hrN t₁ ht₁ (TFODeriv.ax (.eq t₁ t₁) {.eq t₁ t₂} 0)))⟩
  rcases hrefl with ⟨d₂⟩
  have d₁ : TFODeriv spec ⟨{.eq t₁ t₂}, .eq t₁ t₂ ::ₘ 0⟩ := .ax (.eq t₁ t₂) 0 0
  rw [← h1] at d₂
  have d₃ := TFODeriv.twoLL h2ll x t₁ t₂ ht₁ ht₂ (isAtomic_eq _ _) d₁ d₂
  rw [h2] at d₃
  exact ⟨d₃⟩

/-- Symmetry of identity `t₁ = t₂ ⇒ t₂ = t₁` is provable whenever `(Ref)` and `(2LL)` hold. -/
theorem proves_symm_eq {spec : CalcSpec P ar}
    (href : spec.hasRef = true) (h2ll : spec.has2LL = true)
    (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂) :
    Proves spec ⟨{.eq t₁ t₂}, {.eq t₂ t₁}⟩ :=
  proves_symm_eq_of_ref_or_refN (Or.inl href) h2ll t₁ t₂ ht₁ ht₂

/-- Transitivity of identity `t₁ = t₂, t₂ = t₃ ⇒ t₁ = t₃` whenever `(2LL)` holds. -/
theorem proves_trans_eq {spec : CalcSpec P ar} (h2ll : spec.has2LL = true)
    (t₁ t₂ t₃ : TFOTerm P ar)
    (ht₂ : LocallyClosedTerm t₂) (ht₃ : LocallyClosedTerm t₃) :
    Proves spec ⟨{.eq t₁ t₂, .eq t₂ t₃}, {.eq t₁ t₃}⟩ := by
  let x := freshParam (freeBVarsTerm t₁)
  have hx : x ∉ freeBVarsTerm t₁ := freshParam_not_mem _
  have h1 : instBVarFormula x t₂ (.eq t₁ (.bvar x)) = .eq t₁ t₂ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem (hx := hx)]
  have h2 : instBVarFormula x t₃ (.eq t₁ (.bvar x)) = .eq t₁ t₃ := by
    simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem (hx := hx)]
  have d₁ : TFODeriv spec ⟨{.eq t₁ t₂, .eq t₂ t₃}, .eq t₂ t₃ ::ₘ 0⟩ := by
    rw [Multiset.pair_comm]
    exact .ax (.eq t₂ t₃) {.eq t₁ t₂} 0
  have d₂ : TFODeriv spec
      ⟨{.eq t₁ t₂, .eq t₂ t₃}, instBVarFormula x t₂ (.eq t₁ (.bvar x)) ::ₘ 0⟩ := by
    rw [h1]
    exact .ax (.eq t₁ t₂) {.eq t₂ t₃} 0
  have d₃ := TFODeriv.twoLL h2ll x t₂ t₃ ht₂ ht₃ (isAtomic_eq _ _) d₁ d₂
  rw [h2] at d₃
  exact ⟨d₃⟩

private theorem mset_perm_ab {α : Type*} (a b : α) :
    a ::ₘ ({b} : Multiset α) = b ::ₘ ({a} : Multiset α) := by
  simp only [← Multiset.singleton_add]; ac_rfl

private theorem mset_perm_ab_c {α : Type*} (a b c : α) :
    a ::ₘ ({b, c} : Multiset α) = c ::ₘ ({b, a} : Multiset α) := by
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private def castAntAC {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ₁, Δ⟩)
    (h : Γ₁ = Γ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) :
    TFODeriv spec ⟨Γ₂, Δ⟩ :=
  TFODeriv.castAnt h d

private def castSucAC {spec : CalcSpec P ar} {Γ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ, Δ₁⟩)
    (h : Δ₁ = Δ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) :
    TFODeriv spec ⟨Γ, Δ₂⟩ :=
  TFODeriv.castSuc h d

/-- Bidirectional full Leibniz's Law for arbitrary formulas `φ` (line 287 & Lemma 1.1),
proved cut-free by induction on `degreeFormula φ`. -/
theorem leibniz_law_both {spec : CalcSpec P ar}
    (href : spec.hasRef = true ∨ (spec.hasRefN = true ∧ spec.strictPred = true))
    (h2ll : spec.has2LL = true)
    (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    (φ : TFOFormula P ar) :
    Proves spec ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ ∧
      Proves spec ⟨{.eq t₁ t₂, instBVarFormula x t₂ φ}, {instBVarFormula x t₁ φ}⟩ := by
  suffices ∀ (n : ℕ) (φ : TFOFormula P ar), degreeFormula φ ≤ n →
      Proves spec ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ ∧
        Proves spec ⟨{.eq t₁ t₂, instBVarFormula x t₂ φ}, {instBVarFormula x t₁ φ}⟩ from
    this (degreeFormula φ) φ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro φ hdeg
    have atomCase (hatom : IsAtomic φ) :
        Proves spec ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ := by
      have d₁ : TFODeriv spec ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, .eq t₁ t₂ ::ₘ 0⟩ :=
        .ax (.eq t₁ t₂) {instBVarFormula x t₁ φ} 0
      have d₂ : TFODeriv spec ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ},
          instBVarFormula x t₁ φ ::ₘ 0⟩ := by
        rw [Multiset.pair_comm]
        exact .ax (instBVarFormula x t₁ φ) {.eq t₁ t₂} 0
      exact ⟨.twoLL h2ll x t₁ t₂ ht₁ ht₂ hatom d₁ d₂⟩
    have atomCaseRev (hatom : IsAtomic φ) :
        Proves spec ⟨{.eq t₁ t₂, instBVarFormula x t₂ φ}, {instBVarFormula x t₁ φ}⟩ := by
      rcases proves_symm_eq_of_ref_or_refN href h2ll t₁ t₂ ht₁ ht₂ with ⟨dsymm⟩
      have d₁ : TFODeriv spec ⟨{.eq t₁ t₂, instBVarFormula x t₂ φ}, .eq t₂ t₁ ::ₘ 0⟩ := by
        rw [Multiset.pair_comm]
        exact .weakL (instBVarFormula x t₂ φ) dsymm
      have d₂ : TFODeriv spec ⟨{.eq t₁ t₂, instBVarFormula x t₂ φ},
          instBVarFormula x t₂ φ ::ₘ 0⟩ := by
        rw [Multiset.pair_comm]
        exact .ax (instBVarFormula x t₂ φ) {.eq t₁ t₂} 0
      exact ⟨.twoLL h2ll x t₂ t₁ ht₂ ht₁ hatom d₁ d₂⟩
    cases φ with
    | pred p args => exact ⟨atomCase (isAtomic_pred p args), atomCaseRev (isAtomic_pred p args)⟩
    | eq s₁ s₂ => exact ⟨atomCase (isAtomic_eq s₁ s₂), atomCaseRev (isAtomic_eq s₁ s₂)⟩
    | neg ψ =>
      simp only [degreeFormula_neg] at hdeg
      rcases ih (degreeFormula ψ) (by omega) ψ le_rfl with ⟨⟨d₁₂⟩, ⟨d₂₁⟩⟩
      constructor
      · refine ⟨.negR ?_⟩
        rw [mset_perm_ab_c]
        exact .negL d₂₁
      · refine ⟨.negR ?_⟩
        rw [mset_perm_ab_c]
        exact .negL d₁₂
    | and ψ₁ ψ₂ =>
      simp only [degreeFormula_and] at hdeg
      rcases ih (degreeFormula ψ₁) (by omega) ψ₁ le_rfl with ⟨⟨d₁₂a⟩, ⟨d₂₁a⟩⟩
      rcases ih (degreeFormula ψ₂) (by omega) ψ₂ le_rfl with ⟨⟨d₁₂b⟩, ⟨d₂₁b⟩⟩
      constructor
      · refine ⟨TFODeriv.castAnt (Multiset.pair_comm _ _) ?_⟩
        exact .andL (.andR
          (castAntAC (.weakL (instBVarFormula x t₁ ψ₂) d₁₂a))
          (castAntAC (.weakL (instBVarFormula x t₁ ψ₁) d₁₂b)))
      · refine ⟨TFODeriv.castAnt (Multiset.pair_comm _ _) ?_⟩
        exact .andL (.andR
          (castAntAC (.weakL (instBVarFormula x t₂ ψ₂) d₂₁a))
          (castAntAC (.weakL (instBVarFormula x t₂ ψ₁) d₂₁b)))
    | or ψ₁ ψ₂ =>
      simp only [degreeFormula_or] at hdeg
      rcases ih (degreeFormula ψ₁) (by omega) ψ₁ le_rfl with ⟨⟨d₁₂a⟩, ⟨d₂₁a⟩⟩
      rcases ih (degreeFormula ψ₂) (by omega) ψ₂ le_rfl with ⟨⟨d₁₂b⟩, ⟨d₂₁b⟩⟩
      constructor
      · refine ⟨.orR ?_⟩
        rw [Multiset.pair_comm (TFOFormula.eq t₁ t₂)]
        refine .orL ?_ ?_
        · rw [mset_perm_ab, Multiset.cons_swap]
          exact .weakR (instBVarFormula x t₂ ψ₂) d₁₂a
        · rw [mset_perm_ab]
          exact .weakR (instBVarFormula x t₂ ψ₁) d₁₂b
      · refine ⟨.orR ?_⟩
        rw [Multiset.pair_comm (TFOFormula.eq t₁ t₂)]
        refine .orL ?_ ?_
        · rw [mset_perm_ab, Multiset.cons_swap]
          exact .weakR (instBVarFormula x t₁ ψ₂) d₂₁a
        · rw [mset_perm_ab]
          exact .weakR (instBVarFormula x t₁ ψ₁) d₂₁b
    | imp ψ₁ ψ₂ =>
      simp only [degreeFormula_imp] at hdeg
      rcases ih (degreeFormula ψ₁) (by omega) ψ₁ le_rfl with ⟨⟨d₁₂a⟩, ⟨d₂₁a⟩⟩
      rcases ih (degreeFormula ψ₂) (by omega) ψ₂ le_rfl with ⟨⟨d₁₂b⟩, ⟨d₂₁b⟩⟩
      constructor
      · refine ⟨.impR ?_⟩
        rw [mset_perm_ab_c]
        refine .impL ?_ ?_
        · rw [Multiset.cons_swap]
          exact .weakR (instBVarFormula x t₂ ψ₂) d₂₁a
        · rw [mset_perm_ab_c]
          exact .weakL (instBVarFormula x t₂ ψ₁) d₁₂b
      · refine ⟨.impR ?_⟩
        rw [mset_perm_ab_c]
        refine .impL ?_ ?_
        · rw [Multiset.cons_swap]
          exact .weakR (instBVarFormula x t₁ ψ₂) d₁₂a
        · rw [mset_perm_ab_c]
          exact .weakL (instBVarFormula x t₁ ψ₁) d₂₁b
    | iff ψ₁ ψ₂ =>
      simp only [degreeFormula_iff] at hdeg
      rcases ih (degreeFormula ψ₁) (by omega) ψ₁ le_rfl with ⟨⟨d₁₂a⟩, ⟨d₂₁a⟩⟩
      rcases ih (degreeFormula ψ₂) (by omega) ψ₂ le_rfl with ⟨⟨d₁₂b⟩, ⟨d₂₁b⟩⟩
      constructor
      · refine ⟨.iffR ?_ ?_⟩
        · rw [mset_perm_ab_c]
          exact .iffL
            (castSucAC (.weakR (instBVarFormula x t₂ ψ₂) (.weakR (instBVarFormula x t₁ ψ₂) d₂₁a)))
            (castAntAC (.weakL (instBVarFormula x t₂ ψ₁) (.weakL (instBVarFormula x t₁ ψ₁) d₁₂b)))
        · rw [mset_perm_ab_c]
          exact .iffL
            (castSucAC (.weakR (instBVarFormula x t₂ ψ₁) (.weakR (instBVarFormula x t₁ ψ₁) d₂₁b)))
            (castAntAC (.weakL (instBVarFormula x t₂ ψ₂) (.weakL (instBVarFormula x t₁ ψ₂) d₁₂a)))
      · refine ⟨.iffR ?_ ?_⟩
        · rw [mset_perm_ab_c]
          exact .iffL
            (castSucAC (.weakR (instBVarFormula x t₁ ψ₂) (.weakR (instBVarFormula x t₂ ψ₂) d₁₂a)))
            (castAntAC (.weakL (instBVarFormula x t₁ ψ₁) (.weakL (instBVarFormula x t₂ ψ₁) d₂₁b)))
        · rw [mset_perm_ab_c]
          exact .iffL
            (castSucAC (.weakR (instBVarFormula x t₁ ψ₁) (.weakR (instBVarFormula x t₂ ψ₁) d₁₂b)))
            (castAntAC (.weakL (instBVarFormula x t₁ ψ₂) (.weakL (instBVarFormula x t₂ ψ₂) d₂₁a)))
    | all y ψ =>
      by_cases hyx : y = x
      · subst hyx
        simp only [instBVarFormula, ↓reduceIte]
        exact ⟨⟨.weakL (.eq t₁ t₂) (.ax (.all y ψ) 0 0)⟩,
          ⟨.weakL (.eq t₁ t₂) (.ax (.all y ψ) 0 0)⟩⟩
      · simp only [degreeFormula_all] at hdeg
        let a := freshParam (paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ)
        have ha : a ∉ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ := freshParam_not_mem _
        simp only [Finset.mem_union, not_or] at ha
        rcases ha with ⟨⟨hat₁, hat₂⟩, haψ⟩
        rcases ih _ (by rw [degreeFormula_instBVar_param]; omega)
          (instBVarFormula y (.param a) ψ) le_rfl with ⟨⟨d₁₂⟩, ⟨d₂₁⟩⟩
        have hcomm₁ : instBVarFormula x t₁ (instBVarFormula y (.param a) ψ) =
            instBVarFormula y (.param a) (instBVarFormula x t₁ ψ) :=
          (instBVarFormula_comm hyx (locallyClosedTerm_param a) ht₁ ψ).symm
        have hcomm₂ : instBVarFormula x t₂ (instBVarFormula y (.param a) ψ) =
            instBVarFormula y (.param a) (instBVarFormula x t₂ ψ) :=
          (instBVarFormula_comm hyx (locallyClosedTerm_param a) ht₂ ψ).symm
        have hfresh₁ : a ∉ paramsMultiset ({.eq t₁ t₂, .all y (instBVarFormula x t₁ ψ)} :
            Multiset (TFOFormula P ar)) ∪ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x t₂ ψ) := by
          simp only [Finset.mem_union, mem_paramsMultiset_iff, Multiset.insert_eq_cons,
            Multiset.mem_cons, Multiset.mem_singleton, Multiset.notMem_zero, false_and,
            exists_false, not_false_eq_true, and_true, not_or, not_exists, not_and]
          refine ⟨?_, ?_⟩
          · rintro φ (rfl | rfl) h
            · simp [paramsFormula, hat₁, hat₂] at h
            · simp only [paramsFormula] at h
              have := paramsFormula_instBVarFormula_subset x t₁ ψ h
              simp [haψ, hat₁] at this
          · intro h
            have := paramsFormula_instBVarFormula_subset x t₂ ψ h
            simp [haψ, hat₂] at this
        have hfresh₂ : a ∉ paramsMultiset ({.eq t₁ t₂, .all y (instBVarFormula x t₂ ψ)} :
            Multiset (TFOFormula P ar)) ∪ paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x t₁ ψ) := by
          simp only [Finset.mem_union, mem_paramsMultiset_iff, Multiset.insert_eq_cons,
            Multiset.mem_cons, Multiset.mem_singleton, Multiset.notMem_zero, false_and,
            exists_false, not_false_eq_true, and_true, not_or, not_exists, not_and]
          refine ⟨?_, ?_⟩
          · rintro φ (rfl | rfl) h
            · simp [paramsFormula, hat₁, hat₂] at h
            · simp only [paramsFormula] at h
              have := paramsFormula_instBVarFormula_subset x t₂ ψ h
              simp [haψ, hat₂] at this
          · intro h
            have := paramsFormula_instBVarFormula_subset x t₁ ψ h
            simp [haψ, hat₁] at this
        cases hfree : spec.freeLogic
        · constructor
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            refine ⟨.allR hfree y a hfresh₁ ?_⟩
            rw [Multiset.pair_comm]
            refine .allL hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, ← hcomm₁, ← hcomm₂]
            exact d₁₂
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            refine ⟨.allR hfree y a hfresh₂ ?_⟩
            rw [Multiset.pair_comm]
            refine .allL hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, ← hcomm₂, ← hcomm₁]
            exact d₂₁
        · constructor
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            refine ⟨.allRF hfree y a hfresh₁ ?_⟩
            rw [Multiset.pair_comm (TFOFormula.eq t₁ t₂)]
            refine .allLF hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, ← hcomm₁, ← hcomm₂]
            exact d₁₂
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            refine ⟨.allRF hfree y a hfresh₂ ?_⟩
            rw [Multiset.pair_comm (TFOFormula.eq t₁ t₂)]
            refine .allLF hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, ← hcomm₂, ← hcomm₁]
            exact d₂₁
    | ex y ψ =>
      by_cases hyx : y = x
      · subst hyx
        simp only [instBVarFormula, ↓reduceIte]
        exact ⟨⟨.weakL (.eq t₁ t₂) (.ax (.ex y ψ) 0 0)⟩,
          ⟨.weakL (.eq t₁ t₂) (.ax (.ex y ψ) 0 0)⟩⟩
      · simp only [degreeFormula_ex] at hdeg
        let a := freshParam (paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ)
        have ha : a ∉ paramsTerm t₁ ∪ paramsTerm t₂ ∪ paramsFormula ψ := freshParam_not_mem _
        simp only [Finset.mem_union, not_or] at ha
        rcases ha with ⟨⟨hat₁, hat₂⟩, haψ⟩
        rcases ih _ (by rw [degreeFormula_instBVar_param]; omega)
          (instBVarFormula y (.param a) ψ) le_rfl with ⟨⟨d₁₂⟩, ⟨d₂₁⟩⟩
        have hcomm₁ : instBVarFormula x t₁ (instBVarFormula y (.param a) ψ) =
            instBVarFormula y (.param a) (instBVarFormula x t₁ ψ) :=
          (instBVarFormula_comm hyx (locallyClosedTerm_param a) ht₁ ψ).symm
        have hcomm₂ : instBVarFormula x t₂ (instBVarFormula y (.param a) ψ) =
            instBVarFormula y (.param a) (instBVarFormula x t₂ ψ) :=
          (instBVarFormula_comm hyx (locallyClosedTerm_param a) ht₂ ψ).symm
        have hfresh₁ : a ∉ paramsMultiset ({.eq t₁ t₂} : Multiset (TFOFormula P ar)) ∪
            paramsMultiset ({.ex y (instBVarFormula x t₂ ψ)} : Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x t₁ ψ) := by
          simp only [Finset.mem_union, mem_paramsMultiset_iff, Multiset.mem_singleton, not_or,
            not_exists, not_and]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rintro φ rfl h
            simp [paramsFormula, hat₁, hat₂] at h
          · rintro φ rfl h
            simp only [paramsFormula] at h
            have := paramsFormula_instBVarFormula_subset x t₂ ψ h
            simp [haψ, hat₂] at this
          · intro h
            have := paramsFormula_instBVarFormula_subset x t₁ ψ h
            simp [haψ, hat₁] at this
        have hfresh₂ : a ∉ paramsMultiset ({.eq t₁ t₂} : Multiset (TFOFormula P ar)) ∪
            paramsMultiset ({.ex y (instBVarFormula x t₁ ψ)} : Multiset (TFOFormula P ar)) ∪
            paramsFormula (instBVarFormula x t₂ ψ) := by
          simp only [Finset.mem_union, mem_paramsMultiset_iff, Multiset.mem_singleton, not_or,
            not_exists, not_and]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rintro φ rfl h
            simp [paramsFormula, hat₁, hat₂] at h
          · rintro φ rfl h
            simp only [paramsFormula] at h
            have := paramsFormula_instBVarFormula_subset x t₁ ψ h
            simp [haψ, hat₁] at this
          · intro h
            have := paramsFormula_instBVarFormula_subset x t₂ ψ h
            simp [haψ, hat₂] at this
        cases hfree : spec.freeLogic
        · constructor
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            rw [Multiset.pair_comm]
            refine ⟨.exL hfree y a hfresh₁ ?_⟩
            refine .exR hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, ← hcomm₁, ← hcomm₂]
            exact d₁₂
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            rw [Multiset.pair_comm]
            refine ⟨.exL hfree y a hfresh₂ ?_⟩
            refine .exR hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, ← hcomm₂, ← hcomm₁]
            exact d₂₁
        · constructor
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            rw [Multiset.pair_comm]
            refine ⟨.exLF hfree y a hfresh₁ ?_⟩
            rw [mset_perm_ab (instBVarFormula y (.param a) (instBVarFormula x t₁ ψ))]
            refine .exRF hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, mset_perm_ab, ← hcomm₁, ← hcomm₂]
            exact d₁₂
          · simp only [instBVarFormula, hyx, ↓reduceIte]
            rw [Multiset.pair_comm]
            refine ⟨.exLF hfree y a hfresh₂ ?_⟩
            rw [mset_perm_ab (instBVarFormula y (.param a) (instBVarFormula x t₂ ψ))]
            refine .exRF hfree y (.param a) (locallyClosedTerm_param a)
              (fun _ ↦ isParamTerm_param a) ?_
            rw [mset_perm_ab, mset_perm_ab, ← hcomm₂, ← hcomm₁]
            exact d₂₁

/-- Full Leibniz's Law `t₁ = t₂, φ[x/t₁] ⇒ φ[x/t₂]` for arbitrary formulas `φ` (line 287). -/
theorem leibniz_law {spec : CalcSpec P ar}
    (href : spec.hasRef = true ∨ (spec.hasRefN = true ∧ spec.strictPred = true))
    (h2ll : spec.has2LL = true)
    (x : ℕ) (t₁ t₂ : TFOTerm P ar) (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂)
    (φ : TFOFormula P ar) :
    Proves spec ⟨{.eq t₁ t₂, instBVarFormula x t₁ φ}, {instBVarFormula x t₂ φ}⟩ :=
  (leibniz_law_both href h2ll x t₁ t₂ ht₁ ht₂ φ).1

/-- Negative free logic existence-to-reflexivity law `Et ⇒ t = t` in `GNFI` / `GPNFI` (line 239). -/
theorem existsTerm_imp_refl_eq {spec : CalcSpec P ar}
    (hrefN : spec.hasRefN = true) (t : TFOTerm P ar) (ht : LocallyClosedTerm t) :
    Proves spec ⟨{existsTerm t}, {.eq t t}⟩ :=
  ⟨.refN hrefN t ht (.ax (.eq t t) 0 0)⟩

/-- Negative free logic strictness law `φ(t) ⇒ Et` for atomic `φ(t)` in `GNF` / `GPNF`
(line 241). -/
theorem atom_imp_existsTerm {spec : CalcSpec P ar}
    (hstr : spec.strictPred = true) (t : TFOTerm P ar) (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} (hatom : IsAtomicWithArg t φ) :
    Proves spec ⟨{φ}, {existsTerm t}⟩ :=
  ⟨.strict hstr t ht hatom (.ax (existsTerm t) 0 0)⟩

end Calculi

end Papers.arxiv_2412_01414
