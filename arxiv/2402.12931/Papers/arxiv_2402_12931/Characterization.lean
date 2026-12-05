module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof A. Krawczyk, "Epstein Semantics:
   Characterization, Interpolation, Undefinability, and (In)Completeness", arXiv:2402.12931
   (v2), https://arxiv.org/abs/2402.12931v2 (DOI: https://doi.org/10.1093/logcom/exae027).
   Original paper copyright (c) 2024 Krzysztof A. Krawczyk, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12931.Defs

import Mathlib.Topology.Compactness.Compact

/-!
# Extended Classical Language and the van Benthem Characterization Analogon

This module formalizes the extended classical propositional language $\mathsf{FOR}^\ast$ associated
with generalised Epstein semantics, its classical satisfaction and consequence relations on Epstein
models, the standard translation $St : \mathrm{FOR} \to \mathsf{FOR}^\ast$, semantic
$\mathsf{S}$-set invariance, and the van Benthem characterization analogon showing that generalised
Epstein logic is up to $\mathsf{CPL}$-equivalence the $\mathsf{S}$-set invariant fragment of
extended $\mathsf{CPL}$:

- `ExtAtom`: extended atomic letters $\mathsf{At} = \Phi \cup \Phi^{\mathcal{R}}$, consisting of
  standard propositional letters $p_n$ (`ExtAtom.prop`) and relational pair letters
  $p_{\langle \varphi, \psi \rangle}$ (`ExtAtom.relPair`), with canonical equivalence
  $\mathsf{At} \simeq \mathbb{N} \oplus (\mathrm{FOR} \times \mathrm{FOR})$ (`ExtAtom.equivSum`)
  and countability $|\mathsf{At}| = \aleph_0$ (`mk_extAtom`).
- `ExtFormula`: classical propositional formulas $\mathsf{FOR}^\ast$ generated from `ExtAtom` via
  $\neg, \land, \lor, \to, \leftrightarrow$, with countability $|\mathsf{FOR}^\ast| = \aleph_0$
  (`mk_extFormula`) and Boolean valuation evaluation (`ExtFormula.evalBool`).
- `EpsteinModel.SatisfiesCPL`, `EpsteinModel.SatisfiesCPLSet`, `EpsteinModel.equivExtValuation`,
  `ExtFormula.ValidCPL`, `ExtFormula.EntailsCPL`: extended $\mathsf{CPL}$ semantics on Epstein
  models, the canonical bijection $\mathsf{M} \simeq (\mathsf{At} \to \mathrm{Bool})$, and
  propositional compactness (`ExtFormula.satisfiableCPL_iff_forall_finset`,
  `ExtFormula.entailsCPL_iff_exists_finset`).
- `EpsteinFormula.stdTrans`, `EpsteinModel.satisfiesCPL_stdTrans`: the standard translation
  $St : \mathrm{FOR} \to \mathsf{FOR}^\ast$ and its semantic adequacy
  $\mathfrak{M} \models_{\mathsf{CPL}} St(\varphi) \iff \mathfrak{M} \vDash \varphi$.
- `ExtFormula.IsSSetInvariant`, `ExtFormula.exists_stdTrans_equiv_iff_isSSetInvariant`:
  $\mathsf{S}$-set invariance of extended formulas and the characterization theorem stating that
  $A \in \mathsf{FOR}^\ast$ is $\mathsf{CPL}$-equivalent to $St(\varphi)$ for some
  $\varphi \in \mathrm{FOR}$ if and only if $A$ is $\mathsf{S}$-set invariant, together with
  positive and negative benchmark witnesses (`ExtFormula.isSSetInvariant_stdTrans`,
  `ExtFormula.not_isSSetInvariant_atom_relPair_verum_falsum`,
  `ExtFormula.not_exists_stdTrans_equiv_atom_relPair_verum_falsum`).

## Main declarations

- `ExtAtom`, `ExtAtom.equivSum`, `mk_extAtom`: extended atomic letters
  $\mathsf{At} = \Phi \cup \Phi^{\mathcal{R}}$ and $|\mathsf{At}| = \aleph_0$.
- `ExtFormula`, `mk_extFormula`, `ExtFormula.evalBool`: extended classical formulas
  $\mathsf{FOR}^\ast$, countability $|\mathsf{FOR}^\ast| = \aleph_0$, and Boolean truth-table
  evaluation on $\mathsf{At} \to \mathrm{Bool}$.
- `EpsteinModel.SatisfiesCPL`, `EpsteinModel.SatisfiesCPLSet`, `EpsteinModel.equivExtValuation`:
  extended $\mathsf{CPL}$ satisfaction on Epstein models and the bijection between Epstein models
  and Boolean valuations on `ExtAtom`.
- `ExtFormula.ValidCPL`, `ExtFormula.EntailsCPL`, `ExtFormula.satisfiableCPL_iff_forall_finset`,
  `ExtFormula.entailsCPL_iff_exists_finset`: extended $\mathsf{CPL}$ validity, semantic entailment,
  and compactness via Tychonoff compactness of $\mathsf{At} \to \mathrm{Bool}$.
- `EpsteinFormula.stdTrans`, `EpsteinModel.satisfiesCPL_stdTrans`: standard translation
  $St : \mathrm{FOR} \to \mathsf{FOR}^\ast$ and adequacy on Epstein models.
- `ExtFormula.IsSSetInvariant`, `ExtFormula.isSSetInvariant_iff_forall_modelEquiv`,
  `ExtFormula.exists_stdTrans_equiv_iff_isSSetInvariant`,
  `ExtFormula.isSSetInvariant_stdTrans`,
  `ExtFormula.not_isSSetInvariant_atom_relPair_verum_falsum`,
  `ExtFormula.not_exists_stdTrans_equiv_atom_relPair_verum_falsum`: $\mathsf{S}$-set invariance,
  the van Benthem characterization analogon, and separating benchmark examples.

## Source correspondence

- `Epstein_semantics_krawczyk.tex` (Section 4, lines 150--152):
  `ExtAtom`, `ExtAtom.equivSum`, `mk_extAtom`, `ExtFormula`, `mk_extFormula`,
  `ExtFormula.evalBool`, `EpsteinModel.SatisfiesCPL`, `EpsteinModel.SatisfiesCPLSet`,
  `EpsteinModel.equivExtValuation`, `ExtFormula.ValidCPL`, `ExtFormula.EntailsCPL`,
  `ExtFormula.satisfiableCPL_iff_forall_finset`, `ExtFormula.entailsCPL_iff_exists_finset`.
- `Epstein_semantics_krawczyk.tex` (Section 4, lines 152--161):
  `EpsteinFormula.stdTrans`, `EpsteinModel.satisfiesCPL_stdTrans`.
- `Epstein_semantics_krawczyk.tex`
  (Section 4, Definition 4.1, lines 162--164):
  `ExtFormula.IsSSetInvariant`, `ExtFormula.isSSetInvariant_iff_forall_modelEquiv`.
- `Epstein_semantics_krawczyk.tex`
  (Section 4, Theorem 4.2, lines 166--172):
  `ExtFormula.exists_stdTrans_equiv_iff_isSSetInvariant`,
  `ExtFormula.isSSetInvariant_stdTrans`,
  `ExtFormula.not_isSSetInvariant_atom_relPair_verum_falsum`,
  `ExtFormula.not_exists_stdTrans_equiv_atom_relPair_verum_falsum`.

-/

@[expose] public section

namespace Papers.arxiv_2402_12931

/-! ### Extended atomic letters $\mathsf{At}$ and extended classical formulas $\mathsf{FOR}^\ast$ -/

/-- Extended atomic letters $\mathsf{At} = \Phi \cup \Phi^{\mathcal{R}}$ of the classical target
language for the standard translation, consisting of ordinary propositional variables $p_n \in \Phi$
and relational pair atoms $p_{\langle \varphi, \psi \rangle} \in \Phi^{\mathcal{R}}$. -/
inductive ExtAtom : Type
  /-- Propositional variable letter $p_n \in \Phi$ for $n \in \mathbb{N}$. -/
  | prop : ℕ → ExtAtom
  /-- Relational pair letter $p_{\langle \varphi, \psi \rangle} \in \Phi^{\mathcal{R}}$ encoding
  membership $\langle \varphi, \psi \rangle \in \mathfrak{R}$. -/
  | relPair : EpsteinFormula → EpsteinFormula → ExtAtom
  deriving DecidableEq, Repr

/-- Default extended atomic letter $p_0$. -/
instance instInhabitedExtAtom : Inhabited ExtAtom := ⟨.prop 0⟩

namespace ExtAtom

/-- Canonical bijection $\mathsf{At} \simeq \mathbb{N} \oplus (\mathrm{FOR} \times \mathrm{FOR})$
identifying `prop n` with `Sum.inl n` and `relPair φ ψ` with `Sum.inr (φ, ψ)`. -/
def equivSum : ExtAtom ≃ ℕ ⊕ (EpsteinFormula × EpsteinFormula) where
  toFun
    | .prop n => .inl n
    | .relPair φ ψ => .inr (φ, ψ)
  invFun
    | .inl n => .prop n
    | .inr p => .relPair p.1 p.2
  left_inv a := by cases a <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

/-- Structural match expansion of `ExtAtom.equivSum`. -/
theorem equivSum_def (a : ExtAtom) :
    equivSum a = match a with | .prop n => .inl n | .relPair φ ψ => .inr (φ, ψ) := by
  cases a <;> rfl

@[simp, grind =]
theorem equivSum_prop (n : ℕ) : equivSum (.prop n) = .inl n := rfl

@[simp, grind =]
theorem equivSum_relPair (φ ψ : EpsteinFormula) : equivSum (.relPair φ ψ) = .inr (φ, ψ) := rfl

@[simp, grind =]
theorem equivSum_symm_inl (n : ℕ) : equivSum.symm (.inl n) = .prop n := rfl

@[simp, grind =]
theorem equivSum_symm_inr (p : EpsteinFormula × EpsteinFormula) :
    equivSum.symm (.inr p) = .relPair p.1 p.2 := rfl

end ExtAtom

/-- `ExtAtom` is infinite via the injective propositional-letter constructor `ExtAtom.prop`. -/
instance instInfiniteExtAtom : Infinite ExtAtom :=
  Infinite.of_injective ExtAtom.prop fun _ _ h ↦ by injection h

/-- `ExtAtom` is countable via the bijection `ExtAtom.equivSum` with
`ℕ ⊕ (EpsteinFormula × EpsteinFormula)`. -/
instance instCountableExtAtom : Countable ExtAtom :=
  ExtAtom.equivSum.injective.countable

/-- The extended set of atomic letters $\mathsf{At}$ has cardinality $\aleph_0$. -/
theorem mk_extAtom : Cardinal.mk ExtAtom = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 ExtAtom

/-- Formulas $\mathsf{FOR}^\ast$ of classical propositional logic generated from the extended atomic
letters `ExtAtom` via the classical connectives $\neg, \land, \lor, \to, \leftrightarrow$. -/
inductive ExtFormula : Type
  /-- Atomic formula built from an extended letter $a \in \mathsf{At}$. -/
  | atom : ExtAtom → ExtFormula
  /-- Classical negation $\neg A$. -/
  | neg : ExtFormula → ExtFormula
  /-- Classical conjunction $A \land B$. -/
  | and : ExtFormula → ExtFormula → ExtFormula
  /-- Classical disjunction $A \lor B$. -/
  | or : ExtFormula → ExtFormula → ExtFormula
  /-- Classical material implication $A \to B$. -/
  | imp : ExtFormula → ExtFormula → ExtFormula
  /-- Classical biconditional $A \leftrightarrow B$. -/
  | iff : ExtFormula → ExtFormula → ExtFormula
  deriving DecidableEq, Repr

/-- Default extended classical formula $p_0$. -/
instance instInhabitedExtFormula : Inhabited ExtFormula := ⟨.atom (.prop 0)⟩

/-- `ExtFormula` is infinite via propositional variable atoms. -/
instance instInfiniteExtFormula : Infinite ExtFormula :=
  Infinite.of_injective (fun n ↦ ExtFormula.atom (.prop n)) fun _ _ h ↦ by
    injection h with ha
    injection ha

private def encodeExtFormula : ExtFormula → List (ℕ ⊕ ExtAtom)
  | .atom a => [.inr a]
  | .neg A => .inl 0 :: encodeExtFormula A
  | .and A B => .inl 1 :: .inl (encodeExtFormula A).length ::
      (encodeExtFormula A ++ encodeExtFormula B)
  | .or A B => .inl 2 :: .inl (encodeExtFormula A).length ::
      (encodeExtFormula A ++ encodeExtFormula B)
  | .imp A B => .inl 3 :: .inl (encodeExtFormula A).length ::
      (encodeExtFormula A ++ encodeExtFormula B)
  | .iff A B => .inl 4 :: .inl (encodeExtFormula A).length ::
      (encodeExtFormula A ++ encodeExtFormula B)

private lemma encodeExtFormula_bin_inj {A₁ B₁ A₂ B₂ : ExtFormula}
    (ihA : ∀ {C}, encodeExtFormula A₁ = encodeExtFormula C → A₁ = C)
    (ihB : ∀ {C}, encodeExtFormula B₁ = encodeExtFormula C → B₁ = C)
    (htail :
      Sum.inl (encodeExtFormula A₁).length :: (encodeExtFormula A₁ ++ encodeExtFormula B₁) =
        Sum.inl (encodeExtFormula A₂).length :: (encodeExtFormula A₂ ++ encodeExtFormula B₂)) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  injection htail with hlen happ
  injection hlen with hlen'
  obtain ⟨h₁, h₂⟩ := List.append_inj happ hlen'
  exact ⟨ihA h₁, ihB h₂⟩

private lemma encodeExtFormula_injective : Function.Injective encodeExtFormula := by
  intro A
  induction A with
  | atom a =>
    intro C h
    cases C <;> injection h with htag htail <;> injection htag
    exact congrArg ExtFormula.atom ‹_›
  | neg A ih =>
    intro C h
    cases C <;> injection h with htag htail <;> injection htag <;> try omega
    exact congrArg ExtFormula.neg (ih htail)
  | and A B ihA ihB =>
    intro C h
    cases C <;> injection h with htag htail <;> injection htag <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeExtFormula_bin_inj (@ihA) (@ihB) htail
    rfl
  | or A B ihA ihB =>
    intro C h
    cases C <;> injection h with htag htail <;> injection htag <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeExtFormula_bin_inj (@ihA) (@ihB) htail
    rfl
  | imp A B ihA ihB =>
    intro C h
    cases C <;> injection h with htag htail <;> injection htag <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeExtFormula_bin_inj (@ihA) (@ihB) htail
    rfl
  | iff A B ihA ihB =>
    intro C h
    cases C <;> injection h with htag htail <;> injection htag <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeExtFormula_bin_inj (@ihA) (@ihB) htail
    rfl

/-- `ExtFormula` is countable via explicit prefix-length tree encoding into `List (ℕ ⊕ ExtAtom)`. -/
instance instCountableExtFormula : Countable ExtFormula :=
  encodeExtFormula_injective.countable

/-- The extended classical language $\mathsf{FOR}^\ast$ has cardinality $\aleph_0$. -/
theorem mk_extFormula : Cardinal.mk ExtFormula = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 ExtFormula

/-! ### Boolean valuation evaluation on $\mathsf{FOR}^\ast$ -/

namespace ExtFormula

/-- Truth-table extension of a Boolean valuation $w : \mathsf{At} \to \mathrm{Bool}$ to all
extended classical formulas $A \in \mathsf{FOR}^\ast$. -/
def evalBool (w : ExtAtom → Bool) : ExtFormula → Bool
  | .atom a => w a
  | .neg A => !(evalBool w A)
  | .and A B => evalBool w A && evalBool w B
  | .or A B => evalBool w A || evalBool w B
  | .imp A B => !(evalBool w A) || evalBool w B
  | .iff A B => evalBool w A == evalBool w B

/-- Structural match expansion of `ExtFormula.evalBool`. -/
theorem evalBool_def (w : ExtAtom → Bool) (A : ExtFormula) :
    A.evalBool w = match A with
      | .atom a => w a
      | .neg B => !(B.evalBool w)
      | .and B C => B.evalBool w && C.evalBool w
      | .or B C => B.evalBool w || C.evalBool w
      | .imp B C => !(B.evalBool w) || C.evalBool w
      | .iff B C => B.evalBool w == C.evalBool w := by
  cases A <;> rfl

@[simp, grind =]
theorem evalBool_atom (w : ExtAtom → Bool) (a : ExtAtom) : (atom a).evalBool w = w a := rfl

@[simp, grind =]
theorem evalBool_neg (w : ExtAtom → Bool) (A : ExtFormula) :
    (neg A).evalBool w = !(A.evalBool w) := rfl

@[simp, grind =]
theorem evalBool_and (w : ExtAtom → Bool) (A B : ExtFormula) :
    (and A B).evalBool w = (A.evalBool w && B.evalBool w) := rfl

@[simp, grind =]
theorem evalBool_or (w : ExtAtom → Bool) (A B : ExtFormula) :
    (or A B).evalBool w = (A.evalBool w || B.evalBool w) := rfl

@[simp, grind =]
theorem evalBool_imp (w : ExtAtom → Bool) (A B : ExtFormula) :
    (imp A B).evalBool w = (!(A.evalBool w) || B.evalBool w) := rfl

@[simp, grind =]
theorem evalBool_iff (w : ExtAtom → Bool) (A B : ExtFormula) :
    (iff A B).evalBool w = (A.evalBool w == B.evalBool w) := rfl

end ExtFormula

/-! ### Extended $\mathsf{CPL}$ semantics on Epstein models -/

namespace EpsteinModel

/-- Classical satisfaction $\mathfrak{M} \models_{\mathsf{CPL}} A$ of an extended formula
$A \in \mathsf{FOR}^\ast$ in a generalised Epstein model $\mathfrak{M} = \langle v, \mathfrak{R}
\rangle$, interpreting $p_n$ by $v(p_n) = 1$ and $p_{\langle \varphi, \psi \rangle}$ by
$\langle \varphi, \psi \rangle \in \mathfrak{R}$. -/
def SatisfiesCPL (M : EpsteinModel) : ExtFormula → Prop
  | .atom (.prop n) => M.val n = true
  | .atom (.relPair φ ψ) => (φ, ψ) ∈ M.rel
  | .neg A => ¬ M.SatisfiesCPL A
  | .and A B => M.SatisfiesCPL A ∧ M.SatisfiesCPL B
  | .or A B => M.SatisfiesCPL A ∨ M.SatisfiesCPL B
  | .imp A B => M.SatisfiesCPL A → M.SatisfiesCPL B
  | .iff A B => M.SatisfiesCPL A ↔ M.SatisfiesCPL B

/-- Structural match expansion of `EpsteinModel.SatisfiesCPL`. -/
theorem satisfiesCPL_def (M : EpsteinModel) (A : ExtFormula) :
    M.SatisfiesCPL A = match A with
      | .atom (.prop n) => M.val n = true
      | .atom (.relPair φ ψ) => (φ, ψ) ∈ M.rel
      | .neg B => ¬ M.SatisfiesCPL B
      | .and B C => M.SatisfiesCPL B ∧ M.SatisfiesCPL C
      | .or B C => M.SatisfiesCPL B ∨ M.SatisfiesCPL C
      | .imp B C => M.SatisfiesCPL B → M.SatisfiesCPL C
      | .iff B C => M.SatisfiesCPL B ↔ M.SatisfiesCPL C := by
  rcases A with ⟨n | ⟨φ, ψ⟩⟩ | _ | _ | _ | _ | _ <;> rfl

@[simp, grind =]
theorem satisfiesCPL_atom_prop (M : EpsteinModel) (n : ℕ) :
    M.SatisfiesCPL (.atom (.prop n)) ↔ M.val n = true := Iff.rfl

@[simp, grind =]
theorem satisfiesCPL_atom_relPair (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.SatisfiesCPL (.atom (.relPair φ ψ)) ↔ (φ, ψ) ∈ M.rel := Iff.rfl

@[simp, grind =]
theorem satisfiesCPL_neg (M : EpsteinModel) (A : ExtFormula) :
    M.SatisfiesCPL (.neg A) ↔ ¬ M.SatisfiesCPL A := Iff.rfl

@[simp, grind =]
theorem satisfiesCPL_and (M : EpsteinModel) (A B : ExtFormula) :
    M.SatisfiesCPL (.and A B) ↔ M.SatisfiesCPL A ∧ M.SatisfiesCPL B := Iff.rfl

@[simp, grind =]
theorem satisfiesCPL_or (M : EpsteinModel) (A B : ExtFormula) :
    M.SatisfiesCPL (.or A B) ↔ M.SatisfiesCPL A ∨ M.SatisfiesCPL B := Iff.rfl

@[simp, grind =]
theorem satisfiesCPL_imp (M : EpsteinModel) (A B : ExtFormula) :
    M.SatisfiesCPL (.imp A B) ↔ (M.SatisfiesCPL A → M.SatisfiesCPL B) := Iff.rfl

@[simp, grind =]
theorem satisfiesCPL_iff (M : EpsteinModel) (A B : ExtFormula) :
    M.SatisfiesCPL (.iff A B) ↔ (M.SatisfiesCPL A ↔ M.SatisfiesCPL B) := Iff.rfl

/-- Classical set satisfaction $\mathfrak{M} \models_{\mathsf{CPL}} \Gamma$: every extended formula
$A \in \Gamma$ holds in $\mathfrak{M}$. -/
def SatisfiesCPLSet (M : EpsteinModel) (Γ : Set ExtFormula) : Prop :=
  ∀ A ∈ Γ, M.SatisfiesCPL A

/-- Definitional expansion of `EpsteinModel.SatisfiesCPLSet`. -/
theorem satisfiesCPLSet_def (M : EpsteinModel) (Γ : Set ExtFormula) :
    M.SatisfiesCPLSet Γ = (∀ A ∈ Γ, M.SatisfiesCPL A) := rfl

@[grind =]
theorem satisfiesCPLSet_iff {M : EpsteinModel} {Γ : Set ExtFormula} :
    M.SatisfiesCPLSet Γ ↔ ∀ A ∈ Γ, M.SatisfiesCPL A := Iff.rfl

@[simp]
theorem satisfiesCPLSet_empty (M : EpsteinModel) : M.SatisfiesCPLSet ∅ :=
  fun _ h ↦ False.elim h

@[simp, grind =]
theorem satisfiesCPLSet_singleton (M : EpsteinModel) (A : ExtFormula) :
    M.SatisfiesCPLSet {A} ↔ M.SatisfiesCPL A := by simp [satisfiesCPLSet_iff]

@[simp, grind =]
theorem satisfiesCPLSet_insert (M : EpsteinModel) (A : ExtFormula) (Γ : Set ExtFormula) :
    M.SatisfiesCPLSet (insert A Γ) ↔ M.SatisfiesCPL A ∧ M.SatisfiesCPLSet Γ := by
  simp [satisfiesCPLSet_iff]

@[simp, grind =]
theorem satisfiesCPLSet_union (M : EpsteinModel) (Γ₁ Γ₂ : Set ExtFormula) :
    M.SatisfiesCPLSet (Γ₁ ∪ Γ₂) ↔ M.SatisfiesCPLSet Γ₁ ∧ M.SatisfiesCPLSet Γ₂ := by
  simp [satisfiesCPLSet_iff, or_imp, forall_and]

/-- Anti-monotonicity of `EpsteinModel.SatisfiesCPLSet` in the extended formula set $\Gamma$. -/
theorem satisfiesCPLSet_mono {M : EpsteinModel} {Γ₁ Γ₂ : Set ExtFormula} (h : Γ₁ ⊆ Γ₂)
    (hM : M.SatisfiesCPLSet Γ₂) : M.SatisfiesCPLSet Γ₁ :=
  fun A hA ↦ hM A (h hA)

/-- Canonical bijection $\mathsf{M} \simeq (\mathsf{At} \to \mathrm{Bool})$ associating to each
Epstein model $\mathfrak{M} = \langle v, \mathfrak{R} \rangle$ the extended Boolean valuation
$V^{\mathfrak{M}}$ sending $p_n \mapsto v(p_n)$ and $p_{\langle \varphi, \psi \rangle} \mapsto
\mathrm{decide}(\langle \varphi, \psi \rangle \in \mathfrak{R})$. -/
noncomputable def equivExtValuation : EpsteinModel ≃ (ExtAtom → Bool) where
  toFun M
    | .prop n => M.val n
    | .relPair φ ψ => @decide ((φ, ψ) ∈ M.rel) (Classical.propDecidable _)
  invFun w :=
    { val := fun n ↦ w (.prop n)
      rel := {p | w (.relPair p.1 p.2) = true} }
  left_inv M :=
    EpsteinModel.ext rfl
      (Set.ext fun ⟨φ, ψ⟩ ↦ @decide_eq_true_iff ((φ, ψ) ∈ M.rel) (Classical.propDecidable _))
  right_inv w :=
    funext fun a ↦ by
      cases a with
      | prop n => rfl
      | relPair φ ψ => exact Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _))

@[simp, grind =]
theorem equivExtValuation_apply_prop (M : EpsteinModel) (n : ℕ) :
    M.equivExtValuation (.prop n) = M.val n := rfl

@[simp, grind =]
theorem equivExtValuation_apply_relPair (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.equivExtValuation (.relPair φ ψ) = true ↔ (φ, ψ) ∈ M.rel :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp, grind =]
theorem equivExtValuation_symm_val (w : ExtAtom → Bool) (n : ℕ) :
    (equivExtValuation.symm w).val n = w (.prop n) := rfl

@[simp, grind =]
theorem mem_equivExtValuation_symm_rel_iff (w : ExtAtom → Bool) (φ ψ : EpsteinFormula) :
    (φ, ψ) ∈ (equivExtValuation.symm w).rel ↔ w (.relPair φ ψ) = true := Iff.rfl

/-- The Epstein model reconstructed from $w : \mathsf{At} \to \mathrm{Bool}$ satisfies $A$ in
extended $\mathsf{CPL}$ if and only if `A.evalBool w = true`. -/
theorem satisfiesCPL_equivExtValuation_symm_iff (w : ExtAtom → Bool) (A : ExtFormula) :
    (equivExtValuation.symm w).SatisfiesCPL A ↔ A.evalBool w = true := by
  induction A with
  | atom a => cases a <;> rfl
  | neg B ih => simp [ih]
  | and B C ihB ihC | or B C ihB ihC => simp [ihB, ihC]
  | imp B C ihB ihC | iff B C ihB ihC =>
    simp only [satisfiesCPL_imp, satisfiesCPL_iff, ExtFormula.evalBool_imp, ExtFormula.evalBool_iff,
      ihB, ihC]
    cases B.evalBool w <;> cases C.evalBool w <;> simp

/-- An Epstein model $\mathfrak{M}$ satisfies $A \in \mathsf{FOR}^\ast$ in extended $\mathsf{CPL}$
if and only if its associated Boolean valuation $V^{\mathfrak{M}}$ evaluates $A$ to `true`. -/
theorem satisfiesCPL_iff_evalBool_equivExtValuation (M : EpsteinModel) (A : ExtFormula) :
    M.SatisfiesCPL A ↔ A.evalBool M.equivExtValuation = true := by
  conv_lhs => rw [← equivExtValuation.symm_apply_apply M]
  exact satisfiesCPL_equivExtValuation_symm_iff M.equivExtValuation A

end EpsteinModel

/-! ### Extended $\mathsf{CPL}$ validity, consequence, and compactness -/

namespace ExtFormula

/-- Classical validity $\models_{\mathsf{CPL}} A$ of an extended formula $A \in \mathsf{FOR}^\ast$
across all generalised Epstein models. -/
def ValidCPL (A : ExtFormula) : Prop :=
  ∀ M : EpsteinModel, M.SatisfiesCPL A

/-- Definitional expansion of `ExtFormula.ValidCPL`. -/
theorem validCPL_def (A : ExtFormula) :
    A.ValidCPL = ∀ M : EpsteinModel, M.SatisfiesCPL A := rfl

@[simp, grind =]
theorem validCPL_iff {A : ExtFormula} :
    A.ValidCPL ↔ ∀ M : EpsteinModel, M.SatisfiesCPL A := Iff.rfl

/-- Classical semantic entailment $\Gamma \models_{\mathsf{CPL}} A$ over generalised Epstein models:
every Epstein model satisfying $\Gamma$ in extended $\mathsf{CPL}$ also satisfies $A$. -/
def EntailsCPL (Γ : Set ExtFormula) (A : ExtFormula) : Prop :=
  ∀ M : EpsteinModel, M.SatisfiesCPLSet Γ → M.SatisfiesCPL A

/-- Definitional expansion of `ExtFormula.EntailsCPL`. -/
theorem entailsCPL_def (Γ : Set ExtFormula) (A : ExtFormula) :
    EntailsCPL Γ A = (∀ M : EpsteinModel, M.SatisfiesCPLSet Γ → M.SatisfiesCPL A) := rfl

@[grind =]
theorem entailsCPL_iff {Γ : Set ExtFormula} {A : ExtFormula} :
    EntailsCPL Γ A ↔ ∀ M : EpsteinModel, M.SatisfiesCPLSet Γ → M.SatisfiesCPL A := Iff.rfl

@[simp]
theorem entailsCPL_empty_iff {A : ExtFormula} : EntailsCPL ∅ A ↔ A.ValidCPL := by
  simp [entailsCPL_iff]

@[simp]
theorem entailsCPL_singleton_iff {A B : ExtFormula} :
    EntailsCPL {A} B ↔ ∀ M : EpsteinModel, M.SatisfiesCPL A → M.SatisfiesCPL B := by
  simp [entailsCPL_iff]

/-- Monotonicity of `ExtFormula.EntailsCPL` in the premise set $\Gamma$. -/
theorem entailsCPL_mono {Γ₁ Γ₂ : Set ExtFormula} {A : ExtFormula} (h : Γ₁ ⊆ Γ₂)
    (hEnt : EntailsCPL Γ₁ A) : EntailsCPL Γ₂ A :=
  fun M hM ↦ hEnt M (M.satisfiesCPLSet_mono h hM)

private lemma continuous_evalBool (A : ExtFormula) :
    Continuous fun w : ExtAtom → Bool ↦ A.evalBool w := by
  induction A with
  | atom a => exact continuous_apply a
  | neg B ih => exact continuous_of_discreteTopology.comp ih
  | and B C ihB ihC =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
      (ihB.prodMk ihC)
  | or B C ihB ihC =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 || p.2)).comp
      (ihB.prodMk ihC)
  | imp B C ihB ihC =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ !p.1 || p.2)).comp
      (ihB.prodMk ihC)
  | iff B C ihB ihC =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 == p.2)).comp
      (ihB.prodMk ihC)

/-- **Satisfiability compactness of extended $\mathsf{CPL}$**: a set $\Gamma \subseteq
\mathsf{FOR}^\ast$ is satisfied in some Epstein model if and only if every finite subset
$\Delta \subseteq \Gamma$ is satisfied in some Epstein model. -/
theorem satisfiableCPL_iff_forall_finset {Γ : Set ExtFormula} :
    (∃ M : EpsteinModel, M.SatisfiesCPLSet Γ) ↔
      ∀ Δ : Finset ExtFormula, (↑Δ : Set ExtFormula) ⊆ Γ →
        ∃ M : EpsteinModel, M.SatisfiesCPLSet (↑Δ) := by
  refine ⟨fun ⟨M, hM⟩ Δ hΔ ↦ ⟨M, M.satisfiesCPLSet_mono hΔ hM⟩, fun hfin ↦ ?_⟩
  classical
  let F : Γ → Set (ExtAtom → Bool) := fun B ↦ (fun w ↦ B.1.evalBool w) ⁻¹' {true}
  have hclosed : ∀ B : Γ, IsClosed (F B) :=
    fun B ↦ (isClosed_discrete ({true} : Set Bool)).preimage (continuous_evalBool B.1)
  have hfip : ∀ s : Finset Γ, (⋂ B ∈ s, F B).Nonempty := by
    intro s
    have hsub : (↑(s.image Subtype.val) : Set ExtFormula) ⊆ Γ := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨B, -, rfl⟩
      exact B.2
    obtain ⟨M, hM⟩ := hfin (s.image Subtype.val) hsub
    refine ⟨M.equivExtValuation, Set.mem_iInter₂.mpr fun B hBs ↦ ?_⟩
    exact (M.satisfiesCPL_iff_evalBool_equivExtValuation B.1).mp
      (hM B.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hBs)))
  obtain ⟨w, hw⟩ := CompactSpace.iInter_nonempty hclosed hfip
  refine ⟨EpsteinModel.equivExtValuation.symm w, fun A hA ↦ ?_⟩
  exact (EpsteinModel.satisfiesCPL_equivExtValuation_symm_iff w A).mpr
    (Set.mem_iInter.mp hw ⟨A, hA⟩)

/-- **Entailment compactness of extended $\mathsf{CPL}$**: $\Gamma \models_{\mathsf{CPL}} A$ holds
if and only if $\Delta \models_{\mathsf{CPL}} A$ holds for some finite subset
$\Delta \subseteq \Gamma$. -/
theorem entailsCPL_iff_exists_finset {Γ : Set ExtFormula} {A : ExtFormula} :
    EntailsCPL Γ A ↔ ∃ Δ : Finset ExtFormula, (↑Δ : Set ExtFormula) ⊆ Γ ∧ EntailsCPL (↑Δ) A := by
  refine ⟨fun hEnt ↦ ?_, fun ⟨Δ, hΔ, hEnt⟩ ↦ entailsCPL_mono hΔ hEnt⟩
  have hUnsat : ¬ ∃ M : EpsteinModel, M.SatisfiesCPLSet (insert (.neg A) Γ) := by
    rintro ⟨M, hM⟩
    rw [EpsteinModel.satisfiesCPLSet_insert, EpsteinModel.satisfiesCPL_neg] at hM
    exact hM.1 (hEnt M hM.2)
  have hNotAll := mt satisfiableCPL_iff_forall_finset.mpr hUnsat
  push Not at hNotAll
  obtain ⟨Δ₀, hΔ₀, hNoM⟩ := hNotAll
  refine ⟨Δ₀.erase (.neg A), fun B hB ↦ ?_, fun M hM ↦ Classical.byContradiction fun hnotA ↦ ?_⟩
  · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hB)
    exact (Set.mem_insert_iff.mp (hΔ₀ (Finset.mem_coe.mpr hmem))).resolve_left hne
  · refine hNoM M fun B hB ↦ ?_
    by_cases hBA : B = .neg A
    · exact hBA ▸ hnotA
    · exact hM B (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hBA, Finset.mem_coe.mp hB⟩))

end ExtFormula

/-! ### Standard translation $St : \mathrm{FOR} \to \mathsf{FOR}^\ast$ and adequacy -/

namespace EpsteinFormula

/-- Standard translation $St : \mathrm{FOR} \to \mathsf{FOR}^\ast$ embedding propositional Epstein
formulas into the extended classical language by translating $\varphi \looparrowright \psi$ as
$(St(\varphi) \to St(\psi)) \land p_{\langle \varphi, \psi \rangle}$ and $\varphi \vartriangle \psi$
as $(St(\varphi) \land St(\psi)) \land p_{\langle \varphi, \psi \rangle}$. -/
def stdTrans : EpsteinFormula → ExtFormula
  | .var n => .atom (.prop n)
  | .neg φ => .neg φ.stdTrans
  | .or φ ψ => .or φ.stdTrans ψ.stdTrans
  | .and φ ψ => .and φ.stdTrans ψ.stdTrans
  | .imp φ ψ => .imp φ.stdTrans ψ.stdTrans
  | .iff φ ψ => .iff φ.stdTrans ψ.stdTrans
  | .epsteinAnd φ ψ => .and (.and φ.stdTrans ψ.stdTrans) (.atom (.relPair φ ψ))
  | .epsteinImp φ ψ => .and (.imp φ.stdTrans ψ.stdTrans) (.atom (.relPair φ ψ))

/-- Structural match expansion of `EpsteinFormula.stdTrans`. -/
theorem stdTrans_def (φ : EpsteinFormula) :
    φ.stdTrans = match φ with
      | .var n => .atom (.prop n)
      | .neg ψ => .neg ψ.stdTrans
      | .or ψ χ => .or ψ.stdTrans χ.stdTrans
      | .and ψ χ => .and ψ.stdTrans χ.stdTrans
      | .imp ψ χ => .imp ψ.stdTrans χ.stdTrans
      | .iff ψ χ => .iff ψ.stdTrans χ.stdTrans
      | .epsteinAnd ψ χ => .and (.and ψ.stdTrans χ.stdTrans) (.atom (.relPair ψ χ))
      | .epsteinImp ψ χ => .and (.imp ψ.stdTrans χ.stdTrans) (.atom (.relPair ψ χ)) := by
  cases φ <;> rfl

@[simp, grind =]
theorem stdTrans_var (n : ℕ) : (var n).stdTrans = .atom (.prop n) := rfl

@[simp, grind =]
theorem stdTrans_neg (φ : EpsteinFormula) : φ.neg.stdTrans = .neg φ.stdTrans := rfl

@[simp, grind =]
theorem stdTrans_or (φ ψ : EpsteinFormula) : (φ.or ψ).stdTrans = .or φ.stdTrans ψ.stdTrans := rfl

@[simp, grind =]
theorem stdTrans_and (φ ψ : EpsteinFormula) :
    (φ.and ψ).stdTrans = .and φ.stdTrans ψ.stdTrans := rfl

@[simp, grind =]
theorem stdTrans_imp (φ ψ : EpsteinFormula) :
    (φ.imp ψ).stdTrans = .imp φ.stdTrans ψ.stdTrans := rfl

@[simp, grind =]
theorem stdTrans_iff (φ ψ : EpsteinFormula) :
    (φ.iff ψ).stdTrans = .iff φ.stdTrans ψ.stdTrans := rfl

@[simp, grind =]
theorem stdTrans_epsteinAnd (φ ψ : EpsteinFormula) :
    (φ.epsteinAnd ψ).stdTrans = .and (.and φ.stdTrans ψ.stdTrans) (.atom (.relPair φ ψ)) := rfl

@[simp, grind =]
theorem stdTrans_epsteinImp (φ ψ : EpsteinFormula) :
    (φ.epsteinImp ψ).stdTrans = .and (.imp φ.stdTrans ψ.stdTrans) (.atom (.relPair φ ψ)) := rfl

end EpsteinFormula

namespace EpsteinModel

/-- **Adequacy of the standard translation**: for every generalised Epstein model $\mathfrak{M}$ and
Epstein formula $\varphi$, $\mathfrak{M} \models_{\mathsf{CPL}} St(\varphi)$ holds if and only if
$\mathfrak{M} \vDash \varphi$. -/
@[simp, grind =]
theorem satisfiesCPL_stdTrans (M : EpsteinModel) (φ : EpsteinFormula) :
    M.SatisfiesCPL φ.stdTrans ↔ M.Satisfies φ := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | iff _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | epsteinAnd _ _ ih₁ ih₂ => simp [ih₁, ih₂, and_assoc]
  | epsteinImp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end EpsteinModel

/-! ### $\mathsf{S}$-set invariance and the van Benthem characterization analogon -/

namespace ExtFormula

/-- Semantic $\mathsf{S}$-set invariance of an extended formula $A \in \mathsf{FOR}^\ast$: for all
Epstein models $\mathfrak{M}, \mathfrak{N}$, if $\mathfrak{M} \models_{\mathsf{CPL}} A$ and
$\mathfrak{N} \in \mathsf{S}^{\mathfrak{M}}$, then $\mathfrak{N} \models_{\mathsf{CPL}} A$. -/
def IsSSetInvariant (A : ExtFormula) : Prop :=
  ∀ M N : EpsteinModel, M.SatisfiesCPL A → N ∈ M.sSet → N.SatisfiesCPL A

/-- Definitional expansion of `ExtFormula.IsSSetInvariant`. -/
theorem isSSetInvariant_def (A : ExtFormula) :
    A.IsSSetInvariant =
      (∀ M N : EpsteinModel, M.SatisfiesCPL A → N ∈ M.sSet → N.SatisfiesCPL A) := rfl

@[grind =]
theorem isSSetInvariant_iff {A : ExtFormula} :
    A.IsSSetInvariant ↔
      ∀ M N : EpsteinModel, M.SatisfiesCPL A → N ∈ M.sSet → N.SatisfiesCPL A := Iff.rfl

/-- An extended formula $A \in \mathsf{FOR}^\ast$ is $\mathsf{S}$-set invariant if and only if
theoretically equivalent Epstein models assign the same truth value to $A$. -/
theorem isSSetInvariant_iff_forall_modelEquiv {A : ExtFormula} :
    A.IsSSetInvariant ↔
      ∀ M N : EpsteinModel, M.ModelEquiv N → (M.SatisfiesCPL A ↔ N.SatisfiesCPL A) := by
  refine ⟨fun h M N hMN ↦ ⟨fun hMA ↦ ?_, fun hNA ↦ ?_⟩, fun h M N hMA hN ↦ ?_⟩
  · exact h M N hMA ((EpsteinModel.mem_sSet_iff_modelEquiv M N).mpr hMN.symm)
  · exact h N M hNA ((EpsteinModel.mem_sSet_iff_modelEquiv N M).mpr hMN)
  · exact (h M N ((EpsteinModel.mem_sSet_iff_modelEquiv M N).mp hN).symm).mp hMA

/-- Every standard translation $St(\varphi)$ of an Epstein formula $\varphi \in \mathrm{FOR}$ is
$\mathsf{S}$-set invariant. -/
theorem isSSetInvariant_stdTrans (φ : EpsteinFormula) : φ.stdTrans.IsSSetInvariant := by
  intro M N hM hN
  rw [EpsteinModel.satisfiesCPL_stdTrans] at hM ⊢
  exact (((EpsteinModel.mem_sSet_iff_modelEquiv M N).mp hN).satisfies_iff φ).mpr hM

/-- Every propositional letter atom $p_n \in \Phi$ is $\mathsf{S}$-set invariant. -/
theorem isSSetInvariant_atom_prop (n : ℕ) : (atom (.prop n)).IsSSetInvariant :=
  isSSetInvariant_stdTrans (.var n)

private def listConjEpstein : List EpsteinFormula → EpsteinFormula
  | [] => .verum
  | φ :: l => .and φ (listConjEpstein l)

private lemma satisfies_listConjEpstein (M : EpsteinModel) (l : List EpsteinFormula) :
    M.Satisfies (listConjEpstein l) ↔ ∀ φ ∈ l, M.Satisfies φ := by
  induction l with
  | nil => simp [listConjEpstein]
  | cons φ l ih => simp [listConjEpstein, ih]

private lemma entailsCPL_stdTrans_conseq_self {A : ExtFormula} (hInv : A.IsSSetInvariant) :
    EntailsCPL {B : ExtFormula | ∃ φ : EpsteinFormula, B = φ.stdTrans ∧ EntailsCPL {A} B} A := by
  intro M hMRC
  let T : Set ExtFormula := EpsteinFormula.stdTrans '' M.theory
  have hSat : ∃ N : EpsteinModel, N.SatisfiesCPLSet (insert A T) := by
    refine satisfiableCPL_iff_forall_finset.mpr fun Δ hΔ ↦ Classical.byContradiction fun hUnsat ↦ ?_
    classical
    let Δ' : Finset ExtFormula := Δ.erase A
    have hΔ' : ∀ B : Δ', ∃ ψ ∈ M.theory, ψ.stdTrans = B.1 := by
      rintro ⟨B, hB⟩
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hB
      have hBT : B ∈ T := (Set.mem_insert_iff.mp (hΔ (Finset.mem_coe.mpr hmem))).resolve_left hne
      exact hBT
    let f : Δ' → EpsteinFormula := fun B ↦ Classical.choose (hΔ' B)
    have hf_mem : ∀ B : Δ', f B ∈ M.theory := fun B ↦ (Classical.choose_spec (hΔ' B)).1
    have hf_eq : ∀ B : Δ', (f B).stdTrans = B.1 := fun B ↦ (Classical.choose_spec (hΔ' B)).2
    let l : List EpsteinFormula := Δ'.attach.toList.map f
    let θ : EpsteinFormula := listConjEpstein l
    have hMθ : M.Satisfies θ := by
      rw [satisfies_listConjEpstein]
      rintro ψ hψ
      rcases List.mem_map.mp hψ with ⟨B, -, rfl⟩
      exact EpsteinModel.mem_theory_iff.mp (hf_mem B)
    have hEntNeg : EntailsCPL {A} θ.neg.stdTrans := by
      rw [entailsCPL_singleton_iff]
      intro N hNA
      rw [EpsteinModel.satisfiesCPL_stdTrans, EpsteinModel.satisfies_neg]
      intro hNθ
      rw [satisfies_listConjEpstein] at hNθ
      refine hUnsat ⟨N, fun B hB ↦ ?_⟩
      by_cases hBA : B = A
      · exact hBA ▸ hNA
      · have hB' : B ∈ Δ' := Finset.mem_erase.mpr ⟨hBA, Finset.mem_coe.mp hB⟩
        have hmem_l : f ⟨B, hB'⟩ ∈ l :=
          List.mem_map.mpr ⟨⟨B, hB'⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        have hB_eq : (f ⟨B, hB'⟩).stdTrans = B := hf_eq ⟨B, hB'⟩
        rw [← hB_eq, EpsteinModel.satisfiesCPL_stdTrans]
        exact hNθ _ hmem_l
    have hMNeg : M.SatisfiesCPL θ.neg.stdTrans := hMRC _ ⟨θ.neg, rfl, hEntNeg⟩
    rw [EpsteinModel.satisfiesCPL_stdTrans, EpsteinModel.satisfies_neg] at hMNeg
    exact hMNeg hMθ
  obtain ⟨N, hN⟩ := hSat
  rw [EpsteinModel.satisfiesCPLSet_insert] at hN
  obtain ⟨hNA, hNT⟩ := hN
  have hMN : M ∈ N.sSet := by
    rw [EpsteinModel.mem_sSet_iff_modelEquiv, EpsteinModel.modelEquiv_iff_forall]
    intro ψ
    refine ⟨fun hMψ ↦ ?_, fun hNψ ↦ Classical.byContradiction fun hnotMψ ↦ ?_⟩
    · exact (N.satisfiesCPL_stdTrans ψ).mp
        (hNT ψ.stdTrans ⟨ψ, EpsteinModel.mem_theory_iff.mpr hMψ, rfl⟩)
    · have hMneg : ψ.neg ∈ M.theory :=
        EpsteinModel.mem_theory_iff.mpr ((M.satisfies_neg ψ).mpr hnotMψ)
      have hNneg : N.Satisfies ψ.neg :=
        (N.satisfiesCPL_stdTrans ψ.neg).mp (hNT ψ.neg.stdTrans ⟨ψ.neg, hMneg, rfl⟩)
      exact ((N.satisfies_neg ψ).mp hNneg) hNψ
  exact hInv N M hNA hMN

/-- **Van Benthem characterization analogon for generalised Epstein semantics**: an extended
classical formula $A \in \mathsf{FOR}^\ast$ is $\mathsf{CPL}$-equivalent to the standard translation
$St(\varphi)$ of some Epstein formula $\varphi \in \mathrm{FOR}$ if and only if $A$ is
$\mathsf{S}$-set invariant. -/
theorem exists_stdTrans_equiv_iff_isSSetInvariant (A : ExtFormula) :
    (∃ φ : EpsteinFormula, ValidCPL (.iff A φ.stdTrans)) ↔ A.IsSSetInvariant := by
  constructor
  · rintro ⟨φ, hφ⟩ M N hMA hN
    have hMiff := validCPL_iff.mp hφ M
    have hNiff := validCPL_iff.mp hφ N
    rw [EpsteinModel.satisfiesCPL_iff] at hMiff hNiff
    exact hNiff.mpr (isSSetInvariant_stdTrans φ M N (hMiff.mp hMA) hN)
  · intro hInv
    obtain ⟨Δ, hΔ, hEntA⟩ :=
      entailsCPL_iff_exists_finset.mp (entailsCPL_stdTrans_conseq_self hInv)
    have hchoose : ∀ B : Δ, ∃ ψ : EpsteinFormula, B.1 = ψ.stdTrans ∧ EntailsCPL {A} B.1 :=
      fun B ↦ hΔ B.2
    let g : Δ → EpsteinFormula := fun B ↦ Classical.choose (hchoose B)
    have hg_eq : ∀ B : Δ, B.1 = (g B).stdTrans := fun B ↦ (Classical.choose_spec (hchoose B)).1
    have hg_ent : ∀ B : Δ, EntailsCPL {A} B.1 := fun B ↦ (Classical.choose_spec (hchoose B)).2
    let l : List EpsteinFormula := Δ.attach.toList.map g
    refine ⟨listConjEpstein l, validCPL_iff.mpr fun M ↦ ?_⟩
    rw [EpsteinModel.satisfiesCPL_iff, EpsteinModel.satisfiesCPL_stdTrans,
      satisfies_listConjEpstein]
    refine ⟨fun hMA ψ hψ ↦ ?_, fun hMl ↦ hEntA M fun B hB ↦ ?_⟩
    · rcases List.mem_map.mp hψ with ⟨B, -, rfl⟩
      have hMB : M.SatisfiesCPL B.1 := entailsCPL_singleton_iff.mp (hg_ent B) M hMA
      rwa [hg_eq B, EpsteinModel.satisfiesCPL_stdTrans] at hMB
    · let B' : Δ := ⟨B, hB⟩
      have hmem : g B' ∈ l :=
        List.mem_map.mpr ⟨B', Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hMg : M.SatisfiesCPL (g B').stdTrans :=
        (M.satisfiesCPL_stdTrans (g B')).mpr (hMl (g B') hmem)
      rwa [← hg_eq B'] at hMg

/-- The relational pair atom $p_{\langle \top, \bot \rangle} \in \mathsf{FOR}^\ast$ is not
$\mathsf{S}$-set invariant, because $\langle \top, \bot \rangle \in \Omega^{\mathfrak{M}}$ holds in
every Epstein model $\mathfrak{M}$ and can therefore be freely removed from $\mathfrak{R}$ within
$\mathsf{S}^{\mathfrak{M}}$. -/
theorem not_isSSetInvariant_atom_relPair_verum_falsum :
    ¬ (atom (.relPair .verum .falsum)).IsSSetInvariant := by
  intro hInv
  let M : EpsteinModel := ⟨fun _ ↦ false, {(.verum, .falsum)}⟩
  let N : EpsteinModel := ⟨fun _ ↦ false, ∅⟩
  have hMA : M.SatisfiesCPL (atom (.relPair .verum .falsum)) := Set.mem_singleton _
  have hN : N ∈ M.sSet := by
    rw [EpsteinModel.mem_sSet_iff]
    refine ⟨rfl, ?_, Set.empty_subset _⟩
    rintro p ⟨hpM, hpnotω⟩
    rw [Set.mem_singleton_iff.mp hpM] at hpnotω
    exact hpnotω (EpsteinModel.mem_omegaSet_iff.mpr ⟨M.satisfies_verum, M.not_satisfies_falsum⟩)
  have hNA := hInv M N hMA hN
  rw [EpsteinModel.satisfiesCPL_atom_relPair] at hNA
  exact Set.notMem_empty _ hNA

/-- No Epstein formula $\varphi \in \mathrm{FOR}$ has standard translation $\mathsf{CPL}$-equivalent
to the relational pair atom $p_{\langle \top, \bot \rangle}$. -/
theorem not_exists_stdTrans_equiv_atom_relPair_verum_falsum :
    ¬ ∃ φ : EpsteinFormula, ValidCPL (.iff (atom (.relPair .verum .falsum)) φ.stdTrans) := by
  rw [exists_stdTrans_equiv_iff_isSSetInvariant]
  exact not_isSSetInvariant_atom_relPair_verum_falsum

end ExtFormula

end Papers.arxiv_2402_12931
