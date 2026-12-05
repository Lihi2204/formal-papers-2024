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

public import Mathlib.Basic.Rel
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Generalised Epstein Semantics, Substitutions, and Semantic $\mathsf{S}$-Sets

This module formalizes the foundational syntax, generalised Epstein semantics, substitution
endomorphisms, consequence relations, and model-theoretic $\mathsf{S}$-set equivalence classes
for propositional Epstein logic:

- `EpsteinFormula`: propositional formulas over $\Phi = \{p_0, p_1, \dots\}$ built from classical
  connectives ($\neg, \lor, \land, \to, \leftrightarrow$) and Epstein connectives
  ($\vartriangle, \looparrowright$), with $\top := p_0 \lor \neg p_0$ and $\bot := \neg \top$ as
  syntactic abbreviations (`EpsteinFormula.verum`, `EpsteinFormula.falsum`), variable sets
  (`EpsteinFormula.vars`), subformula sets (`EpsteinFormula.subformulas`), and right-implication
  nesting depth (`EpsteinFormula.rightImpDepth`).
- `EpsteinSubst`: endomorphisms of the formula algebra `EpsteinFormula`, uniquely determined by
  their values on propositional letters (`EpsteinSubst.ofVar`).
- `EpsteinModel`: ordered pairs $\mathfrak{M} = \langle v, \mathfrak{R} \rangle$ consisting of a
  Boolean valuation $v : \mathbb{N} \to \mathrm{Bool}$ and a binary relation
  $\mathfrak{R} \subseteq \mathrm{FOR}^2$ (`SetRel EpsteinFormula EpsteinFormula`), together with
  satisfaction (`EpsteinModel.Satisfies`), substitution pullbacks (`EpsteinModel.pullback`), and
  semantic consequence / relation validity relations (`EpsteinModel.SatisfiesSet`,
  `EpsteinModel.ModelClassEntails`, `EpsteinModel.Entails`, `EpsteinModel.RelValid`,
  `EpsteinModel.RelValidSet`, `EpsteinModel.RelClassValid`, `EpsteinModel.RelEntails`).
- Theoretical equivalence $\mathfrak{M} \approx \mathfrak{N}$ (`EpsteinModel.ModelEquiv`), the
  $\Omega$-set $\Omega^{\mathfrak{M}}$ (`EpsteinModel.omegaSet`), the semantic $\mathsf{S}$-set
  $\mathsf{S}^{\mathfrak{M}}$ (`EpsteinModel.sSet`), the identity
  $\mathsf{S}^{\mathfrak{M}} = |\mathfrak{M}|_{\approx}$ (`EpsteinModel.sSet_eq_equivClass`), and
  the continuum cardinality $|\mathsf{S}^{\mathfrak{M}}| = 2^{\aleph_0}$
  (`EpsteinModel.mk_sSet`, `EpsteinModel.not_countable_sSet`).

## Main declarations

- `EpsteinFormula`, `mk_epsteinFormula`, `mk_prod_epsteinFormula`: formula syntax and countability
  $|\mathrm{FOR}| = |\mathrm{FOR}^2| = \aleph_0$.
- `EpsteinFormula.verum`, `EpsteinFormula.falsum`, `EpsteinFormula.verumAt`,
  `EpsteinFormula.falsumAt`, `EpsteinFormula.vars`, `EpsteinFormula.vars_nonempty`,
  `EpsteinFormula.subformulas`, `EpsteinFormula.rightImpDepth`, `EpsteinFormula.subst`:
  0-ary-free tautology/contradiction abbreviations, occurring variables, subformulas,
  right-implication depth, and recursive variable substitution.
- `EpsteinSubst`, `EpsteinSubst.ofVar`, `EpsteinSubst.id`, `EpsteinSubst.comp`,
  `EpsteinSubst.const`, `EpsteinSubst.single`: formula-algebra endomorphisms and their canonical
  bijection with variable assignments $\mathbb{N} \to \mathrm{FOR}$.
- `EpsteinModel`, `EpsteinModel.Satisfies`, `EpsteinModel.pullback`, `EpsteinModel.SatisfiesSet`,
  `EpsteinModel.ModelClassEntails`, `EpsteinModel.Entails`, `EpsteinModel.RelValid`,
  `EpsteinModel.RelValidSet`, `EpsteinModel.RelClassValid`, `EpsteinModel.RelEntails`:
  generalised Epstein models, truth conditions, substitution pullbacks, and consequence relations.
- `EpsteinModel.theory`, `EpsteinModel.ModelEquiv`, `EpsteinModel.equivClass`,
  `EpsteinModel.omegaSet`, `EpsteinModel.sSet`, `EpsteinModel.mem_sSet_iff_modelEquiv`,
  `EpsteinModel.sSet_eq_equivClass`, `EpsteinModel.sSetEquivSetOmegaSet`,
  `EpsteinModel.mk_omegaSet`, `EpsteinModel.mk_sSet`, `EpsteinModel.mk_equivClass`,
  `EpsteinModel.not_countable_sSet`, `EpsteinModel.not_countable_equivClass`:
  theoretical equivalence, $\Omega$-sets, $\mathsf{S}$-sets, and continuum cardinality of
  equivalence classes.

## Source correspondence

- `Epstein_semantics_krawczyk.tex` (Section 2, lines 100--115):
  `EpsteinFormula`, `EpsteinFormula.verum`, `EpsteinFormula.falsum`, `EpsteinSubst`,
  `EpsteinSubst.ofVar`, `EpsteinModel`, `EpsteinModel.Satisfies`, `EpsteinModel.SatisfiesSet`,
  `EpsteinModel.ModelClassEntails`, `EpsteinModel.Entails`, `EpsteinModel.RelValid`,
  `EpsteinModel.RelValidSet`, `EpsteinModel.RelClassValid`, `EpsteinModel.RelEntails`,
  `EpsteinModel.relValid_singleton_self_var_zero`, `EpsteinModel.not_relValid_singleton_var_one`,
  `EpsteinModel.not_relValid_var`, `EpsteinModel.not_relValid_neg_var`,
  `EpsteinModel.satisfies_or_satisfies_neg`.
- `Epstein_semantics_krawczyk.tex`
  (Definition 3.1, `\label{df model equivalence}`):
  `EpsteinModel.theory`, `EpsteinModel.ModelEquiv`, `EpsteinModel.equivClass`.
- `Epstein_semantics_krawczyk.tex`
  (Section 3, line 134, and Lemma 3.2, `\label{f: S fact}`):
  `EpsteinModel.omegaSet`, `EpsteinModel.sSet`, `EpsteinModel.mem_sSet_iff_modelEquiv`,
  `EpsteinModel.mem_sSet_iff_modelEquiv'`, `EpsteinModel.sSet_eq_equivClass`.
- `Epstein_semantics_krawczyk.tex`
  (Theorem 3.3, `\label{t: cardinality of an S set}`, and line 147 corollary):
  `EpsteinModel.sSetEquivSetOmegaSet`, `EpsteinModel.mk_omegaSet`, `EpsteinModel.mk_sSet`,
  `EpsteinModel.mk_equivClass`, `EpsteinModel.not_countable_sSet`,
  `EpsteinModel.not_countable_equivClass`.

-/

@[expose] public section

namespace Papers.arxiv_2402_12931

/-! ### Formula syntax and countability -/

/-- Formulas of generalised propositional Epstein logic over propositional variables
$\Phi = \{p_0, p_1, \dots\}$, built from classical connectives
($\neg, \lor, \land, \to, \leftrightarrow$) and the Epstein connectives $\vartriangle$
(`epsteinAnd`) and $\looparrowright$ (`epsteinImp`). -/
inductive EpsteinFormula : Type
  /-- Propositional variable $p_n$ for $n \in \mathbb{N}$. -/
  | var : ℕ → EpsteinFormula
  /-- Classical negation $\neg \varphi$. -/
  | neg : EpsteinFormula → EpsteinFormula
  /-- Classical disjunction $\varphi \lor \psi$. -/
  | or : EpsteinFormula → EpsteinFormula → EpsteinFormula
  /-- Classical conjunction $\varphi \land \psi$. -/
  | and : EpsteinFormula → EpsteinFormula → EpsteinFormula
  /-- Classical material implication $\varphi \to \psi$. -/
  | imp : EpsteinFormula → EpsteinFormula → EpsteinFormula
  /-- Classical biconditional $\varphi \leftrightarrow \psi$. -/
  | iff : EpsteinFormula → EpsteinFormula → EpsteinFormula
  /-- Epstein relatedness conjunction $\varphi \vartriangle \psi$. -/
  | epsteinAnd : EpsteinFormula → EpsteinFormula → EpsteinFormula
  /-- Epstein relatedness implication $\varphi \looparrowright \psi$. -/
  | epsteinImp : EpsteinFormula → EpsteinFormula → EpsteinFormula
  deriving DecidableEq, Repr

/-- Default formula $p_0$. -/
instance instInhabitedEpsteinFormula : Inhabited EpsteinFormula := ⟨.var 0⟩

/-- `EpsteinFormula` is infinite via the injective propositional-variable constructor `var`. -/
instance instInfiniteEpsteinFormula : Infinite EpsteinFormula :=
  Infinite.of_injective EpsteinFormula.var fun _ _ h ↦ by injection h

private def encodeEpsteinFormula : EpsteinFormula → List ℕ
  | .var n => [0, n]
  | .neg φ => 1 :: encodeEpsteinFormula φ
  | .or φ ψ => 2 :: (encodeEpsteinFormula φ).length ::
      (encodeEpsteinFormula φ ++ encodeEpsteinFormula ψ)
  | .and φ ψ => 3 :: (encodeEpsteinFormula φ).length ::
      (encodeEpsteinFormula φ ++ encodeEpsteinFormula ψ)
  | .imp φ ψ => 4 :: (encodeEpsteinFormula φ).length ::
      (encodeEpsteinFormula φ ++ encodeEpsteinFormula ψ)
  | .iff φ ψ => 5 :: (encodeEpsteinFormula φ).length ::
      (encodeEpsteinFormula φ ++ encodeEpsteinFormula ψ)
  | .epsteinAnd φ ψ => 6 :: (encodeEpsteinFormula φ).length ::
      (encodeEpsteinFormula φ ++ encodeEpsteinFormula ψ)
  | .epsteinImp φ ψ => 7 :: (encodeEpsteinFormula φ).length ::
      (encodeEpsteinFormula φ ++ encodeEpsteinFormula ψ)

private lemma encodeEpsteinFormula_bin_inj {φ₁ ψ₁ φ₂ ψ₂ : EpsteinFormula}
    (ihφ : ∀ {χ}, encodeEpsteinFormula φ₁ = encodeEpsteinFormula χ → φ₁ = χ)
    (ihψ : ∀ {χ}, encodeEpsteinFormula ψ₁ = encodeEpsteinFormula χ → ψ₁ = χ)
    (htail :
      (encodeEpsteinFormula φ₁).length :: (encodeEpsteinFormula φ₁ ++ encodeEpsteinFormula ψ₁) =
        (encodeEpsteinFormula φ₂).length :: (encodeEpsteinFormula φ₂ ++ encodeEpsteinFormula ψ₂)) :
    φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  injection htail with hlen happ
  obtain ⟨h₁, h₂⟩ := List.append_inj happ hlen
  exact ⟨ihφ h₁, ihψ h₂⟩

private lemma encodeEpsteinFormula_injective : Function.Injective encodeEpsteinFormula := by
  intro φ
  induction φ with
  | var n =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    injection htail with hnm
    exact congrArg EpsteinFormula.var hnm
  | neg φ ih =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    exact congrArg EpsteinFormula.neg (ih htail)
  | or φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeEpsteinFormula_bin_inj (@ihφ) (@ihψ) htail
    rfl
  | and φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeEpsteinFormula_bin_inj (@ihφ) (@ihψ) htail
    rfl
  | imp φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeEpsteinFormula_bin_inj (@ihφ) (@ihψ) htail
    rfl
  | iff φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeEpsteinFormula_bin_inj (@ihφ) (@ihψ) htail
    rfl
  | epsteinAnd φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeEpsteinFormula_bin_inj (@ihφ) (@ihψ) htail
    rfl
  | epsteinImp φ ψ ihφ ihψ =>
    intro χ h
    cases χ <;> injection h with htag htail <;> try omega
    obtain ⟨rfl, rfl⟩ := encodeEpsteinFormula_bin_inj (@ihφ) (@ihψ) htail
    rfl

/-- `EpsteinFormula` is countable via explicit prefix-length tree encoding into `List ℕ`. -/
instance instCountableEpsteinFormula : Countable EpsteinFormula :=
  encodeEpsteinFormula_injective.countable

/-- The set of Epstein formulas has cardinality $\aleph_0$. -/
theorem mk_epsteinFormula : Cardinal.mk EpsteinFormula = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 EpsteinFormula

/-- The Cartesian square `EpsteinFormula × EpsteinFormula` of formula pairs has cardinality
$\aleph_0$. -/
theorem mk_prod_epsteinFormula :
    Cardinal.mk (EpsteinFormula × EpsteinFormula) = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 (EpsteinFormula × EpsteinFormula)

namespace EpsteinFormula

/-! ### Abbreviations, occurring variables, subformulas, and syntactic depth -/

/-- Tautology abbreviation $\top := p_0 \lor \neg p_0$ in the 0-ary-free Epstein language. -/
def verum : EpsteinFormula := .or (.var 0) (.neg (.var 0))

/-- Definitional expansion of `EpsteinFormula.verum`. -/
theorem verum_def : verum = .or (.var 0) (.neg (.var 0)) := rfl

/-- Contradiction abbreviation $\bot := \neg (p_0 \lor \neg p_0)$ in the 0-ary-free Epstein
language. -/
def falsum : EpsteinFormula := .neg verum

/-- Definitional expansion of `EpsteinFormula.falsum`. -/
theorem falsum_def : falsum = .neg verum := rfl

/-- Variable-indexed tautology $p_n \lor \neg p_n$ built solely from $p_n$. -/
def verumAt (n : ℕ) : EpsteinFormula := .or (.var n) (.neg (.var n))

/-- Definitional expansion of `EpsteinFormula.verumAt`. -/
theorem verumAt_def (n : ℕ) : verumAt n = .or (.var n) (.neg (.var n)) := rfl

/-- Variable-indexed contradiction $\neg (p_n \lor \neg p_n)$ built solely from $p_n$. -/
def falsumAt (n : ℕ) : EpsteinFormula := .neg (verumAt n)

/-- Definitional expansion of `EpsteinFormula.falsumAt`. -/
theorem falsumAt_def (n : ℕ) : falsumAt n = .neg (verumAt n) := rfl

@[simp] theorem verumAt_zero : verumAt 0 = verum := rfl
@[simp] theorem falsumAt_zero : falsumAt 0 = falsum := rfl

/-- `EpsteinFormula.verumAt` is injective in the variable index $n$. -/
theorem verumAt_injective : Function.Injective verumAt := by
  intro m n h
  simp only [verumAt_def, or.injEq, var.injEq] at h
  exact h.1

/-- `EpsteinFormula.falsumAt` is injective in the variable index $n$. -/
theorem falsumAt_injective : Function.Injective falsumAt :=
  fun _ _ h ↦ verumAt_injective (EpsteinFormula.neg.inj h)

/-- Finite set $\mathrm{Var}(\varphi)$ of propositional variable indices occurring in $\varphi$. -/
def vars : EpsteinFormula → Finset ℕ
  | .var n => {n}
  | .neg φ => φ.vars
  | .or φ ψ => φ.vars ∪ ψ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .imp φ ψ => φ.vars ∪ ψ.vars
  | .iff φ ψ => φ.vars ∪ ψ.vars
  | .epsteinAnd φ ψ => φ.vars ∪ ψ.vars
  | .epsteinImp φ ψ => φ.vars ∪ ψ.vars

/-- Structural match expansion of `EpsteinFormula.vars`. -/
theorem vars_def (φ : EpsteinFormula) :
    φ.vars = match φ with
      | .var n => {n} | .neg ψ => ψ.vars
      | .or ψ χ | .and ψ χ | .imp ψ χ | .iff ψ χ | .epsteinAnd ψ χ | .epsteinImp ψ χ =>
          ψ.vars ∪ χ.vars := by
  cases φ <;> rfl

@[simp, grind =] theorem vars_var (n : ℕ) : (var n).vars = {n} := rfl
@[simp, grind =] theorem vars_neg (φ : EpsteinFormula) : φ.neg.vars = φ.vars := rfl
@[simp, grind =] theorem vars_or (φ ψ : EpsteinFormula) : (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] theorem vars_and (φ ψ : EpsteinFormula) : (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] theorem vars_imp (φ ψ : EpsteinFormula) : (φ.imp ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] theorem vars_iff (φ ψ : EpsteinFormula) : (φ.iff ψ).vars = φ.vars ∪ ψ.vars := rfl

@[simp, grind =]
theorem vars_epsteinAnd (φ ψ : EpsteinFormula) : (φ.epsteinAnd ψ).vars = φ.vars ∪ ψ.vars := rfl

@[simp, grind =]
theorem vars_epsteinImp (φ ψ : EpsteinFormula) : (φ.epsteinImp ψ).vars = φ.vars ∪ ψ.vars := rfl

@[simp, grind =] theorem vars_verum : verum.vars = {0} := by simp [verum_def]
@[simp, grind =] theorem vars_falsum : falsum.vars = {0} := by simp [falsum_def]
@[simp, grind =] theorem vars_verumAt (n : ℕ) : (verumAt n).vars = {n} := by simp [verumAt_def]
@[simp, grind =] theorem vars_falsumAt (n : ℕ) : (falsumAt n).vars = {n} := by simp [falsumAt_def]

/-- Every Epstein formula contains at least one propositional variable because the language has no
primitive 0-ary connectives. -/
theorem vars_nonempty (φ : EpsteinFormula) : φ.vars.Nonempty := by
  induction φ with
  | var n => exact Finset.singleton_nonempty n
  | neg _ ih => exact ih
  | or _ _ ih _ | and _ _ ih _ | imp _ _ ih _ | iff _ _ ih _
  | epsteinAnd _ _ ih _ | epsteinImp _ _ ih _ => exact ih.mono Finset.subset_union_left

/-- Finite set $\mathrm{sub}(\varphi)$ of all subformulas of $\varphi$ (including $\varphi$
itself). -/
def subformulas : EpsteinFormula → Finset EpsteinFormula
  | .var n => {.var n}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .or φ ψ => insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .imp φ ψ => insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .iff φ ψ => insert (.iff φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .epsteinAnd φ ψ => insert (.epsteinAnd φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .epsteinImp φ ψ => insert (.epsteinImp φ ψ) (φ.subformulas ∪ ψ.subformulas)

/-- Structural match expansion of `EpsteinFormula.subformulas`. -/
theorem subformulas_def (φ : EpsteinFormula) :
    φ.subformulas = match φ with
      | .var n => {.var n}
      | .neg ψ => insert (.neg ψ) ψ.subformulas
      | .or ψ χ => insert (.or ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | .and ψ χ => insert (.and ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | .imp ψ χ => insert (.imp ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | .iff ψ χ => insert (.iff ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | .epsteinAnd ψ χ => insert (.epsteinAnd ψ χ) (ψ.subformulas ∪ χ.subformulas)
      | .epsteinImp ψ χ => insert (.epsteinImp ψ χ) (ψ.subformulas ∪ χ.subformulas) := by
  cases φ <;> rfl

@[simp, grind =] theorem subformulas_var (n : ℕ) : (var n).subformulas = {var n} := rfl

@[simp, grind =]
theorem subformulas_neg (φ : EpsteinFormula) :
    φ.neg.subformulas = insert φ.neg φ.subformulas := rfl

@[simp, grind =]
theorem subformulas_or (φ ψ : EpsteinFormula) :
    (φ.or ψ).subformulas = insert (φ.or ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp, grind =]
theorem subformulas_and (φ ψ : EpsteinFormula) :
    (φ.and ψ).subformulas = insert (φ.and ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp, grind =]
theorem subformulas_imp (φ ψ : EpsteinFormula) :
    (φ.imp ψ).subformulas = insert (φ.imp ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp, grind =]
theorem subformulas_iff (φ ψ : EpsteinFormula) :
    (φ.iff ψ).subformulas = insert (φ.iff ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp, grind =]
theorem subformulas_epsteinAnd (φ ψ : EpsteinFormula) :
    (φ.epsteinAnd ψ).subformulas = insert (φ.epsteinAnd ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp, grind =]
theorem subformulas_epsteinImp (φ ψ : EpsteinFormula) :
    (φ.epsteinImp ψ).subformulas = insert (φ.epsteinImp ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

/-- Every formula belongs to its own subformula set. -/
@[simp]
theorem self_mem_subformulas (φ : EpsteinFormula) : φ ∈ φ.subformulas := by
  cases φ <;> simp

private lemma mem_subformulas_bin {χ ψ top θ₁ θ₂ : EpsteinFormula}
    (htop : top.subformulas = insert top (θ₁.subformulas ∪ θ₂.subformulas))
    (ih₁ : ψ ∈ θ₁.subformulas → χ ∈ θ₁.subformulas)
    (ih₂ : ψ ∈ θ₂.subformulas → χ ∈ θ₂.subformulas)
    (h₁ : χ ∈ ψ.subformulas) (h₂ : ψ ∈ top.subformulas) :
    χ ∈ top.subformulas := by
  rw [htop] at h₂ ⊢
  rcases Finset.mem_insert.mp h₂ with rfl | h₂
  · rwa [← htop]
  · exact Finset.mem_insert_of_mem ((Finset.mem_union.mp h₂).elim
      (fun h ↦ Finset.mem_union_left _ (ih₁ h))
      (fun h ↦ Finset.mem_union_right _ (ih₂ h)))

/-- Subformula membership is transitive. -/
theorem mem_subformulas_trans {χ ψ φ : EpsteinFormula} (h₁ : χ ∈ ψ.subformulas)
    (h₂ : ψ ∈ φ.subformulas) : χ ∈ φ.subformulas := by
  induction φ with
  | var n =>
    simp only [subformulas_var, Finset.mem_singleton] at h₂
    rwa [← h₂]
  | neg θ ih =>
    simp only [subformulas_neg, Finset.mem_insert] at h₂ ⊢
    rcases h₂ with rfl | h₂
    · simpa using h₁
    · exact Or.inr (ih h₂)
  | or θ₁ θ₂ ih₁ ih₂ => exact mem_subformulas_bin rfl ih₁ ih₂ h₁ h₂
  | and θ₁ θ₂ ih₁ ih₂ => exact mem_subformulas_bin rfl ih₁ ih₂ h₁ h₂
  | imp θ₁ θ₂ ih₁ ih₂ => exact mem_subformulas_bin rfl ih₁ ih₂ h₁ h₂
  | iff θ₁ θ₂ ih₁ ih₂ => exact mem_subformulas_bin rfl ih₁ ih₂ h₁ h₂
  | epsteinAnd θ₁ θ₂ ih₁ ih₂ => exact mem_subformulas_bin rfl ih₁ ih₂ h₁ h₂
  | epsteinImp θ₁ θ₂ ih₁ ih₂ => exact mem_subformulas_bin rfl ih₁ ih₂ h₁ h₂

private lemma vars_subset_bin {ψ top θ₁ θ₂ : EpsteinFormula}
    (hsub : top.subformulas = insert top (θ₁.subformulas ∪ θ₂.subformulas))
    (hvars : top.vars = θ₁.vars ∪ θ₂.vars)
    (ih₁ : ψ ∈ θ₁.subformulas → ψ.vars ⊆ θ₁.vars)
    (ih₂ : ψ ∈ θ₂.subformulas → ψ.vars ⊆ θ₂.vars)
    (h : ψ ∈ top.subformulas) : ψ.vars ⊆ top.vars := by
  rw [hsub] at h
  rcases Finset.mem_insert.mp h with rfl | h
  · exact Finset.Subset.rfl
  · rw [hvars]
    exact (Finset.mem_union.mp h).elim
      (fun h₁ ↦ (ih₁ h₁).trans Finset.subset_union_left)
      (fun h₂ ↦ (ih₂ h₂).trans Finset.subset_union_right)

/-- Every variable occurring in a subformula of $\varphi$ also occurs in $\varphi$. -/
theorem vars_subset_of_mem_subformulas {ψ φ : EpsteinFormula} (h : ψ ∈ φ.subformulas) :
    ψ.vars ⊆ φ.vars := by
  induction φ with
  | var n =>
    simp only [subformulas_var, Finset.mem_singleton] at h
    rw [h]
  | neg θ ih =>
    simp only [subformulas_neg, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact ih h
  | or θ₁ θ₂ ih₁ ih₂ => exact vars_subset_bin rfl rfl ih₁ ih₂ h
  | and θ₁ θ₂ ih₁ ih₂ => exact vars_subset_bin rfl rfl ih₁ ih₂ h
  | imp θ₁ θ₂ ih₁ ih₂ => exact vars_subset_bin rfl rfl ih₁ ih₂ h
  | iff θ₁ θ₂ ih₁ ih₂ => exact vars_subset_bin rfl rfl ih₁ ih₂ h
  | epsteinAnd θ₁ θ₂ ih₁ ih₂ => exact vars_subset_bin rfl rfl ih₁ ih₂ h
  | epsteinImp θ₁ θ₂ ih₁ ih₂ => exact vars_subset_bin rfl rfl ih₁ ih₂ h

/-- Right-nested material implication depth of a formula, counting outer right-associated $\to$
connectives. -/
def rightImpDepth : EpsteinFormula → ℕ
  | .imp _ ψ => ψ.rightImpDepth + 1
  | _ => 0

/-- Structural match expansion of `EpsteinFormula.rightImpDepth`. -/
theorem rightImpDepth_def (φ : EpsteinFormula) :
    φ.rightImpDepth = match φ with | .imp _ ψ => ψ.rightImpDepth + 1 | _ => 0 := by
  cases φ <;> rfl

@[simp, grind =]
theorem rightImpDepth_imp (φ ψ : EpsteinFormula) :
    (φ.imp ψ).rightImpDepth = ψ.rightImpDepth + 1 := rfl

@[simp, grind =] theorem rightImpDepth_var (n : ℕ) : (var n).rightImpDepth = 0 := rfl
@[simp, grind =] theorem rightImpDepth_neg (φ : EpsteinFormula) : φ.neg.rightImpDepth = 0 := rfl

@[simp, grind =]
theorem rightImpDepth_or (φ ψ : EpsteinFormula) : (φ.or ψ).rightImpDepth = 0 := rfl

@[simp, grind =]
theorem rightImpDepth_and (φ ψ : EpsteinFormula) : (φ.and ψ).rightImpDepth = 0 := rfl

@[simp, grind =]
theorem rightImpDepth_iff (φ ψ : EpsteinFormula) : (φ.iff ψ).rightImpDepth = 0 := rfl

@[simp, grind =]
theorem rightImpDepth_epsteinAnd (φ ψ : EpsteinFormula) :
    (φ.epsteinAnd ψ).rightImpDepth = 0 := rfl

@[simp, grind =]
theorem rightImpDepth_epsteinImp (φ ψ : EpsteinFormula) :
    (φ.epsteinImp ψ).rightImpDepth = 0 := rfl

@[simp] theorem rightImpDepth_verum : verum.rightImpDepth = 0 := rfl
@[simp] theorem rightImpDepth_falsum : falsum.rightImpDepth = 0 := rfl
@[simp] theorem rightImpDepth_verumAt (n : ℕ) : (verumAt n).rightImpDepth = 0 := rfl
@[simp] theorem rightImpDepth_falsumAt (n : ℕ) : (falsumAt n).rightImpDepth = 0 := rfl

/-- Recursive extension of a variable assignment $f : \mathbb{N} \to \mathrm{FOR}$ to all Epstein
formulas. -/
def subst (f : ℕ → EpsteinFormula) : EpsteinFormula → EpsteinFormula
  | .var n => f n
  | .neg φ => .neg (φ.subst f)
  | .or φ ψ => .or (φ.subst f) (ψ.subst f)
  | .and φ ψ => .and (φ.subst f) (ψ.subst f)
  | .imp φ ψ => .imp (φ.subst f) (ψ.subst f)
  | .iff φ ψ => .iff (φ.subst f) (ψ.subst f)
  | .epsteinAnd φ ψ => .epsteinAnd (φ.subst f) (ψ.subst f)
  | .epsteinImp φ ψ => .epsteinImp (φ.subst f) (ψ.subst f)

/-- Structural match expansion of `EpsteinFormula.subst`. -/
theorem subst_def (f : ℕ → EpsteinFormula) (φ : EpsteinFormula) :
    φ.subst f = match φ with
      | .var n => f n | .neg ψ => .neg (ψ.subst f)
      | .or ψ χ => .or (ψ.subst f) (χ.subst f) | .and ψ χ => .and (ψ.subst f) (χ.subst f)
      | .imp ψ χ => .imp (ψ.subst f) (χ.subst f) | .iff ψ χ => .iff (ψ.subst f) (χ.subst f)
      | .epsteinAnd ψ χ => .epsteinAnd (ψ.subst f) (χ.subst f)
      | .epsteinImp ψ χ => .epsteinImp (ψ.subst f) (χ.subst f) := by
  cases φ <;> rfl

@[simp, grind =] theorem subst_var (f : ℕ → EpsteinFormula) (n : ℕ) : (var n).subst f = f n := rfl

@[simp, grind =]
theorem subst_neg (f : ℕ → EpsteinFormula) (φ : EpsteinFormula) :
    φ.neg.subst f = (φ.subst f).neg := rfl

@[simp, grind =]
theorem subst_or (f : ℕ → EpsteinFormula) (φ ψ : EpsteinFormula) :
    (φ.or ψ).subst f = (φ.subst f).or (ψ.subst f) := rfl

@[simp, grind =]
theorem subst_and (f : ℕ → EpsteinFormula) (φ ψ : EpsteinFormula) :
    (φ.and ψ).subst f = (φ.subst f).and (ψ.subst f) := rfl

@[simp, grind =]
theorem subst_imp (f : ℕ → EpsteinFormula) (φ ψ : EpsteinFormula) :
    (φ.imp ψ).subst f = (φ.subst f).imp (ψ.subst f) := rfl

@[simp, grind =]
theorem subst_iff (f : ℕ → EpsteinFormula) (φ ψ : EpsteinFormula) :
    (φ.iff ψ).subst f = (φ.subst f).iff (ψ.subst f) := rfl

@[simp, grind =]
theorem subst_epsteinAnd (f : ℕ → EpsteinFormula) (φ ψ : EpsteinFormula) :
    (φ.epsteinAnd ψ).subst f = (φ.subst f).epsteinAnd (ψ.subst f) := rfl

@[simp, grind =]
theorem subst_epsteinImp (f : ℕ → EpsteinFormula) (φ ψ : EpsteinFormula) :
    (φ.epsteinImp ψ).subst f = (φ.subst f).epsteinImp (ψ.subst f) := rfl

@[simp]
theorem subst_var_id (φ : EpsteinFormula) : φ.subst var = φ := by
  induction φ <;> simp [*]

/-- Composition law for recursive variable substitutions. -/
theorem subst_comp (f g : ℕ → EpsteinFormula) (φ : EpsteinFormula) :
    (φ.subst f).subst g = φ.subst (fun n ↦ (f n).subst g) := by
  induction φ <;> simp [*]

end EpsteinFormula

/-! ### Formula-algebra substitutions (`EpsteinSubst`) -/

/-- A substitution $\sigma \in \mathsf{Subst}$ is an endomorphism of the absolutely free formula
algebra `EpsteinFormula`, preserving negation and all six binary connectives. -/
structure EpsteinSubst where
  /-- Underlying function $\sigma : \mathrm{FOR} \to \mathrm{FOR}$. -/
  toFun : EpsteinFormula → EpsteinFormula
  /-- Preservation of negation $\neg$. -/
  map_neg' : ∀ φ, toFun (.neg φ) = .neg (toFun φ)
  /-- Preservation of disjunction $\lor$. -/
  map_or' : ∀ φ ψ, toFun (.or φ ψ) = .or (toFun φ) (toFun ψ)
  /-- Preservation of conjunction $\land$. -/
  map_and' : ∀ φ ψ, toFun (.and φ ψ) = .and (toFun φ) (toFun ψ)
  /-- Preservation of material implication $\to$. -/
  map_imp' : ∀ φ ψ, toFun (.imp φ ψ) = .imp (toFun φ) (toFun ψ)
  /-- Preservation of biconditional $\leftrightarrow$. -/
  map_iff' : ∀ φ ψ, toFun (.iff φ ψ) = .iff (toFun φ) (toFun ψ)
  /-- Preservation of Epstein conjunction $\vartriangle$. -/
  map_epsteinAnd' : ∀ φ ψ, toFun (.epsteinAnd φ ψ) = .epsteinAnd (toFun φ) (toFun ψ)
  /-- Preservation of Epstein implication $\looparrowright$. -/
  map_epsteinImp' : ∀ φ ψ, toFun (.epsteinImp φ ψ) = .epsteinImp (toFun φ) (toFun ψ)

namespace EpsteinSubst

/-- Coercion of an `EpsteinSubst` to a function `EpsteinFormula → EpsteinFormula`. -/
instance instFunLike : FunLike EpsteinSubst EpsteinFormula EpsteinFormula where
  coe := EpsteinSubst.toFun
  coe_injective σ τ h := by cases σ; cases τ; congr

/-- Extensionality for substitutions by pointwise equality on formulas. -/
@[ext]
theorem ext {σ τ : EpsteinSubst} (h : ∀ φ, σ φ = τ φ) : σ = τ :=
  DFunLike.ext σ τ h

@[simp] theorem toFun_eq_coe (σ : EpsteinSubst) : σ.toFun = ⇑σ := rfl

@[simp]
theorem coe_mk (f : EpsteinFormula → EpsteinFormula) (hneg hor hand himp hiff heAnd heImp) :
    ⇑(⟨f, hneg, hor, hand, himp, hiff, heAnd, heImp⟩ : EpsteinSubst) = f := rfl

@[simp, grind =]
theorem map_neg (σ : EpsteinSubst) (φ : EpsteinFormula) : σ (.neg φ) = .neg (σ φ) := σ.map_neg' φ

@[simp, grind =]
theorem map_or (σ : EpsteinSubst) (φ ψ : EpsteinFormula) : σ (.or φ ψ) = .or (σ φ) (σ ψ) :=
  σ.map_or' φ ψ

@[simp, grind =]
theorem map_and (σ : EpsteinSubst) (φ ψ : EpsteinFormula) : σ (.and φ ψ) = .and (σ φ) (σ ψ) :=
  σ.map_and' φ ψ

@[simp, grind =]
theorem map_imp (σ : EpsteinSubst) (φ ψ : EpsteinFormula) : σ (.imp φ ψ) = .imp (σ φ) (σ ψ) :=
  σ.map_imp' φ ψ

@[simp, grind =]
theorem map_iff (σ : EpsteinSubst) (φ ψ : EpsteinFormula) : σ (.iff φ ψ) = .iff (σ φ) (σ ψ) :=
  σ.map_iff' φ ψ

@[simp, grind =]
theorem map_epsteinAnd (σ : EpsteinSubst) (φ ψ : EpsteinFormula) :
    σ (.epsteinAnd φ ψ) = .epsteinAnd (σ φ) (σ ψ) := σ.map_epsteinAnd' φ ψ

@[simp, grind =]
theorem map_epsteinImp (σ : EpsteinSubst) (φ ψ : EpsteinFormula) :
    σ (.epsteinImp φ ψ) = .epsteinImp (σ φ) (σ ψ) := σ.map_epsteinImp' φ ψ

@[simp, grind =]
theorem map_verum (σ : EpsteinSubst) : σ .verum = .or (σ (.var 0)) (.neg (σ (.var 0))) := by
  simp [EpsteinFormula.verum_def]

@[simp, grind =]
theorem map_falsum (σ : EpsteinSubst) :
    σ .falsum = .neg (.or (σ (.var 0)) (.neg (σ (.var 0)))) := by
  simp [EpsteinFormula.falsum_def]

@[simp, grind =]
theorem map_verumAt (σ : EpsteinSubst) (n : ℕ) :
    σ (.verumAt n) = .or (σ (.var n)) (.neg (σ (.var n))) := by
  simp [EpsteinFormula.verumAt_def]

@[simp, grind =]
theorem map_falsumAt (σ : EpsteinSubst) (n : ℕ) :
    σ (.falsumAt n) = .neg (.or (σ (.var n)) (.neg (σ (.var n)))) := by
  simp [EpsteinFormula.falsumAt_def]

/-- Applying a substitution never decreases right-implication depth. -/
theorem rightImpDepth_apply_ge (σ : EpsteinSubst) (φ : EpsteinFormula) :
    φ.rightImpDepth ≤ (σ φ).rightImpDepth := by
  induction φ with
  | imp _ ψ _ ihψ =>
    simp only [map_imp, EpsteinFormula.rightImpDepth_imp]
    exact Nat.add_le_add_right ihψ 1
  | _ => simp

/-- Canonical bijection between variable assignments $\Phi \to \mathrm{FOR}$ and substitutions
$\mathsf{Subst}$, witnessing that `EpsteinFormula` is freely generated by propositional
variables. -/
def ofVar : (ℕ → EpsteinFormula) ≃ EpsteinSubst where
  toFun f :=
    { toFun := fun φ ↦ φ.subst f
      map_neg' := EpsteinFormula.subst_neg f
      map_or' := EpsteinFormula.subst_or f
      map_and' := EpsteinFormula.subst_and f
      map_imp' := EpsteinFormula.subst_imp f
      map_iff' := EpsteinFormula.subst_iff f
      map_epsteinAnd' := EpsteinFormula.subst_epsteinAnd f
      map_epsteinImp' := EpsteinFormula.subst_epsteinImp f }
  invFun σ n := σ (.var n)
  left_inv _ := funext fun _ ↦ rfl
  right_inv σ := by
    ext φ
    induction φ <;> simp [*]

/-- `EpsteinSubst.ofVar f` evaluates on any formula $\varphi$ as `φ.subst f`. -/
theorem ofVar_apply (f : ℕ → EpsteinFormula) (φ : EpsteinFormula) : ofVar f φ = φ.subst f := rfl

@[simp, grind =]
theorem ofVar_apply_var (f : ℕ → EpsteinFormula) (n : ℕ) : ofVar f (.var n) = f n := rfl

@[simp, grind =]
theorem ofVar_symm_apply (σ : EpsteinSubst) (n : ℕ) : ofVar.symm σ n = σ (.var n) := rfl

/-- Two substitutions are equal if and only if they agree on every propositional variable. -/
theorem eq_iff_forall_var {σ τ : EpsteinSubst} : σ = τ ↔ ∀ n, σ (.var n) = τ (.var n) :=
  ⟨fun h n ↦ congrArg (fun ρ : EpsteinSubst ↦ ρ (.var n)) h,
    fun h ↦ ofVar.symm.injective (funext h)⟩

/-- Two substitutions that agree on all variables occurring in $\varphi$ take the same value on
$\varphi$. -/
theorem apply_eq_of_eqOn_vars {σ τ : EpsteinSubst} {φ : EpsteinFormula}
    (h : ∀ n ∈ φ.vars, σ (.var n) = τ (.var n)) : σ φ = τ φ := by
  induction φ with
  | var n => exact h n (Finset.mem_singleton_self n)
  | neg _ ih => simp [ih h]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | iff _ _ ih₁ ih₂
  | epsteinAnd _ _ ih₁ ih₂ | epsteinImp _ _ ih₁ ih₂ =>
    simp [ih₁ fun n hn ↦ h n ( by simp [hn] ), ih₂ fun n hn ↦ h n ( by simp [hn] )]

/-- Identity substitution fixing every Epstein formula. -/
def id : EpsteinSubst where
  toFun φ := φ
  map_neg' _ := rfl
  map_or' _ _ := rfl
  map_and' _ _ := rfl
  map_imp' _ _ := rfl
  map_iff' _ _ := rfl
  map_epsteinAnd' _ _ := rfl
  map_epsteinImp' _ _ := rfl

/-- Definitional expansion of `EpsteinSubst.id`. -/
theorem id_def :
    EpsteinSubst.id = ⟨fun φ ↦ φ, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem id_apply (φ : EpsteinFormula) : EpsteinSubst.id φ = φ := rfl

/-- Default substitution `EpsteinSubst.id`. -/
instance instInhabited : Inhabited EpsteinSubst := ⟨.id⟩

/-- Composition $\tau \circ \sigma$ of two substitutions, evaluated as $(\tau \circ \sigma)(\varphi)
= \tau(\sigma(\varphi))$. -/
def comp (τ σ : EpsteinSubst) : EpsteinSubst where
  toFun φ := τ (σ φ)
  map_neg' φ := by simp
  map_or' φ ψ := by simp
  map_and' φ ψ := by simp
  map_imp' φ ψ := by simp
  map_iff' φ ψ := by simp
  map_epsteinAnd' φ ψ := by simp
  map_epsteinImp' φ ψ := by simp

/-- Definitional characterization of `EpsteinSubst.comp` on underlying functions. -/
theorem comp_def (τ σ : EpsteinSubst) : ⇑(τ.comp σ) = ⇑τ ∘ ⇑σ := rfl

@[simp, grind =]
theorem comp_apply (τ σ : EpsteinSubst) (φ : EpsteinFormula) : (τ.comp σ) φ = τ (σ φ) := rfl

@[simp] theorem comp_id (σ : EpsteinSubst) : σ.comp .id = σ := by ext; rfl
@[simp] theorem id_comp (σ : EpsteinSubst) : EpsteinSubst.id.comp σ = σ := by ext; rfl

/-- Associativity of substitution composition. -/
theorem comp_assoc (ρ τ σ : EpsteinSubst) : (ρ.comp τ).comp σ = ρ.comp (τ.comp σ) := by ext; rfl

/-- Constant-variable substitution mapping every propositional letter $p_n$ to a fixed formula
$\psi$. -/
def const (ψ : EpsteinFormula) : EpsteinSubst := ofVar fun _ ↦ ψ

/-- Definitional expansion of `EpsteinSubst.const`. -/
theorem const_def (ψ : EpsteinFormula) : const ψ = ofVar fun _ ↦ ψ := rfl

@[simp, grind =]
theorem const_apply_var (ψ : EpsteinFormula) (n : ℕ) : const ψ (.var n) = ψ := rfl

/-- Single-variable substitution replacing $p_n$ by $\psi$ and fixing $p_m$ for all $m \ne n$. -/
def single (n : ℕ) (ψ : EpsteinFormula) : EpsteinSubst :=
  ofVar fun m ↦ if m = n then ψ else .var m

/-- Definitional expansion of `EpsteinSubst.single`. -/
theorem single_def (n : ℕ) (ψ : EpsteinFormula) :
    single n ψ = ofVar fun m ↦ if m = n then ψ else .var m := rfl

@[simp, grind =]
theorem single_apply_var (n m : ℕ) (ψ : EpsteinFormula) :
    single n ψ (.var m) = if m = n then ψ else .var m := rfl

/-- `EpsteinSubst.single n ψ` maps $p_n$ to $\psi$. -/
theorem single_apply_var_self (n : ℕ) (ψ : EpsteinFormula) : single n ψ (.var n) = ψ := by simp

/-- `EpsteinSubst.single n ψ` fixes $p_m$ whenever $m \ne n$. -/
theorem single_apply_var_of_ne {n m : ℕ} (h : m ≠ n) (ψ : EpsteinFormula) :
    single n ψ (.var m) = .var m := by simp [h]

/-- `EpsteinSubst.single n ψ` fixes any formula in which $p_n$ does not occur. -/
theorem single_apply_of_notMem_vars {n : ℕ} {φ : EpsteinFormula} (h : n ∉ φ.vars)
    (ψ : EpsteinFormula) : single n ψ φ = φ := by
  refine (apply_eq_of_eqOn_vars fun m hm ↦ ?_).trans (id_apply φ)
  have hne : m ≠ n := fun hmn ↦ h (hmn ▸ hm)
  simp [hne]

/-- A variable $p_m$ occurs in $\sigma(\varphi)$ if and only if $p_m$ occurs in $\sigma(p_n)$ for
some variable $p_n$ occurring in $\varphi$. -/
theorem mem_vars_apply_iff (σ : EpsteinSubst) (φ : EpsteinFormula) (m : ℕ) :
    m ∈ (σ φ).vars ↔ ∃ n ∈ φ.vars, m ∈ (σ (.var n)).vars := by
  induction φ with
  | var n => simp
  | neg _ ih => simpa using ih
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | iff _ _ ih₁ ih₂
  | epsteinAnd _ _ ih₁ ih₂ | epsteinImp _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂, or_and_right, exists_or]

end EpsteinSubst

/-! ### Generalised Epstein models, satisfaction, and consequence -/

/-- A generalised Epstein model $\mathfrak{M} = \langle v, \mathfrak{R} \rangle$ consists of a
Boolean valuation $v : \mathbb{N} \to \mathrm{Bool}$ of propositional variables and an arbitrary
binary relation $\mathfrak{R} \subseteq \mathrm{FOR}^2$ on formulas. -/
@[ext]
structure EpsteinModel where
  /-- Standard Boolean valuation $v : \Phi \to \{0, 1\}$ on propositional variables. -/
  val : ℕ → Bool
  /-- Binary relatedness relation $\mathfrak{R} \subseteq \mathrm{FOR} \times \mathrm{FOR}$. -/
  rel : SetRel EpsteinFormula EpsteinFormula

namespace EpsteinModel

/-- Default Epstein model with the all-false valuation and empty relation. -/
instance instInhabited : Inhabited EpsteinModel := ⟨⟨fun _ ↦ false, ∅⟩⟩

/-- Truth of an Epstein formula $\varphi$ in a generalised Epstein model $\mathfrak{M}$
($\mathfrak{M} \vDash \varphi$). -/
def Satisfies (M : EpsteinModel) : EpsteinFormula → Prop
  | .var n => M.val n = true
  | .neg φ => ¬ M.Satisfies φ
  | .or φ ψ => M.Satisfies φ ∨ M.Satisfies ψ
  | .and φ ψ => M.Satisfies φ ∧ M.Satisfies ψ
  | .imp φ ψ => M.Satisfies φ → M.Satisfies ψ
  | .iff φ ψ => M.Satisfies φ ↔ M.Satisfies ψ
  | .epsteinAnd φ ψ => M.Satisfies φ ∧ M.Satisfies ψ ∧ (φ, ψ) ∈ M.rel
  | .epsteinImp φ ψ => (M.Satisfies φ → M.Satisfies ψ) ∧ (φ, ψ) ∈ M.rel

/-- Structural match expansion of `EpsteinModel.Satisfies`. -/
theorem satisfies_def (M : EpsteinModel) (φ : EpsteinFormula) :
    M.Satisfies φ = match φ with
      | .var n => M.val n = true | .neg ψ => ¬ M.Satisfies ψ
      | .or ψ χ => M.Satisfies ψ ∨ M.Satisfies χ | .and ψ χ => M.Satisfies ψ ∧ M.Satisfies χ
      | .imp ψ χ => M.Satisfies ψ → M.Satisfies χ | .iff ψ χ => M.Satisfies ψ ↔ M.Satisfies χ
      | .epsteinAnd ψ χ => M.Satisfies ψ ∧ M.Satisfies χ ∧ (ψ, χ) ∈ M.rel
      | .epsteinImp ψ χ => (M.Satisfies ψ → M.Satisfies χ) ∧ (ψ, χ) ∈ M.rel := by
  cases φ <;> rfl

@[simp, grind =]
theorem satisfies_var (M : EpsteinModel) (n : ℕ) : M.Satisfies (.var n) ↔ M.val n = true := Iff.rfl

@[simp, grind =]
theorem satisfies_neg (M : EpsteinModel) (φ : EpsteinFormula) :
    M.Satisfies (.neg φ) ↔ ¬ M.Satisfies φ := Iff.rfl

@[simp, grind =]
theorem satisfies_or (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.Satisfies (.or φ ψ) ↔ M.Satisfies φ ∨ M.Satisfies ψ := Iff.rfl

@[simp, grind =]
theorem satisfies_and (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.Satisfies (.and φ ψ) ↔ M.Satisfies φ ∧ M.Satisfies ψ := Iff.rfl

@[simp, grind =]
theorem satisfies_imp (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.Satisfies (.imp φ ψ) ↔ (M.Satisfies φ → M.Satisfies ψ) := Iff.rfl

@[simp, grind =]
theorem satisfies_iff (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.Satisfies (.iff φ ψ) ↔ (M.Satisfies φ ↔ M.Satisfies ψ) := Iff.rfl

@[simp, grind =]
theorem satisfies_epsteinAnd (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.Satisfies (.epsteinAnd φ ψ) ↔ M.Satisfies φ ∧ M.Satisfies ψ ∧ (φ, ψ) ∈ M.rel := Iff.rfl

@[simp, grind =]
theorem satisfies_epsteinImp (M : EpsteinModel) (φ ψ : EpsteinFormula) :
    M.Satisfies (.epsteinImp φ ψ) ↔ (M.Satisfies φ → M.Satisfies ψ) ∧ (φ, ψ) ∈ M.rel := Iff.rfl

/-- Every Epstein model satisfies $\top := p_0 \lor \neg p_0$. -/
@[simp]
theorem satisfies_verum (M : EpsteinModel) : M.Satisfies .verum := by
  rw [EpsteinFormula.verum_def, satisfies_or, satisfies_neg]
  exact Classical.em _

/-- No Epstein model satisfies $\bot := \neg \top$. -/
@[simp]
theorem not_satisfies_falsum (M : EpsteinModel) : ¬ M.Satisfies .falsum := by
  simp [EpsteinFormula.falsum_def]

/-- Every Epstein model satisfies $p_n \lor \neg p_n$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem satisfies_verumAt (M : EpsteinModel) (n : ℕ) : M.Satisfies (.verumAt n) := by
  rw [EpsteinFormula.verumAt_def, satisfies_or, satisfies_neg]
  exact Classical.em _

/-- No Epstein model satisfies $\neg(p_n \lor \neg p_n)$ for any $n \in \mathbb{N}$. -/
@[simp]
theorem not_satisfies_falsumAt (M : EpsteinModel) (n : ℕ) : ¬ M.Satisfies (.falsumAt n) := by
  simp [EpsteinFormula.falsumAt_def]

/-- Completeness of a single model's theory: for every formula $\varphi$, either
$\mathfrak{M} \vDash \varphi$ or $\mathfrak{M} \vDash \neg \varphi$. -/
theorem satisfies_or_satisfies_neg (M : EpsteinModel) (φ : EpsteinFormula) :
    M.Satisfies φ ∨ M.Satisfies (.neg φ) :=
  Classical.em (M.Satisfies φ)

/-- Coincidence lemma for Epstein satisfaction: truth of $\varphi$ depends only on the valuation on
$\mathrm{Var}(\varphi)$ and relation membership on pairs $(\chi, \psi)$ occurring as Epstein
subformulas $\chi \vartriangle \psi$ or $\chi \looparrowright \psi$ of $\varphi$. -/
theorem satisfies_congr {M N : EpsteinModel} {φ : EpsteinFormula}
    (hval : ∀ n ∈ φ.vars, M.val n = N.val n)
    (hrel : ∀ χ ψ,
      .epsteinAnd χ ψ ∈ φ.subformulas ∨ .epsteinImp χ ψ ∈ φ.subformulas →
        ((χ, ψ) ∈ M.rel ↔ (χ, ψ) ∈ N.rel)) :
    M.Satisfies φ ↔ N.Satisfies φ := by
  induction φ with
  | var n => simp [hval n (Finset.mem_singleton_self n)]
  | neg ψ ih =>
    refine not_congr (ih hval fun χ θ hsub ↦ hrel χ θ ?_)
    have hmem : ψ ∈ ψ.neg.subformulas := Finset.mem_insert_of_mem ψ.self_mem_subformulas
    exact hsub.imp (fun h ↦ EpsteinFormula.mem_subformulas_trans h hmem)
      (fun h ↦ EpsteinFormula.mem_subformulas_trans h hmem)
  | or ψ₁ ψ₂ ih₁ ih₂ | and ψ₁ ψ₂ ih₁ ih₂ | imp ψ₁ ψ₂ ih₁ ih₂ | iff ψ₁ ψ₂ ih₁ ih₂ =>
    have h₁ := ih₁ (fun n hn ↦ hval n (by simp [hn])) fun χ θ hsub ↦
      hrel χ θ (hsub.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    have h₂ := ih₂ (fun n hn ↦ hval n (by simp [hn])) fun χ θ hsub ↦
      hrel χ θ (hsub.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    simp [h₁, h₂]
  | epsteinAnd ψ₁ ψ₂ ih₁ ih₂ =>
    have h₁ := ih₁ (fun n hn ↦ hval n (by simp [hn])) fun χ θ hsub ↦
      hrel χ θ (hsub.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    have h₂ := ih₂ (fun n hn ↦ hval n (by simp [hn])) fun χ θ hsub ↦
      hrel χ θ (hsub.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    simp [h₁, h₂, hrel ψ₁ ψ₂ (Or.inl (EpsteinFormula.self_mem_subformulas _))]
  | epsteinImp ψ₁ ψ₂ ih₁ ih₂ =>
    have h₁ := ih₁ (fun n hn ↦ hval n (by simp [hn])) fun χ θ hsub ↦
      hrel χ θ (hsub.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    have h₂ := ih₂ (fun n hn ↦ hval n (by simp [hn])) fun χ θ hsub ↦
      hrel χ θ (hsub.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    simp [h₁, h₂, hrel ψ₁ ψ₂ (Or.inr (EpsteinFormula.self_mem_subformulas _))]

/-- Coincidence lemma restricted to pairs of subformulas in $\mathrm{sub}(\varphi)$. -/
theorem satisfies_congr_subformulas {M N : EpsteinModel} {φ : EpsteinFormula}
    (hval : ∀ n ∈ φ.vars, M.val n = N.val n)
    (hrel : ∀ χ ∈ φ.subformulas, ∀ ψ ∈ φ.subformulas, (χ, ψ) ∈ M.rel ↔ (χ, ψ) ∈ N.rel) :
    M.Satisfies φ ↔ N.Satisfies φ := by
  refine satisfies_congr hval fun χ ψ hsub ↦ ?_
  rcases hsub with h | h
  · exact hrel χ (EpsteinFormula.mem_subformulas_trans (by simp) h)
      ψ (EpsteinFormula.mem_subformulas_trans (by simp) h)
  · exact hrel χ (EpsteinFormula.mem_subformulas_trans (by simp) h)
      ψ (EpsteinFormula.mem_subformulas_trans (by simp) h)

/-- Pullback of an Epstein model $\mathfrak{M}$ along a substitution $\sigma \in \mathsf{Subst}$,
satisfying $\sigma^*(\mathfrak{M}) \vDash \varphi \iff \mathfrak{M} \vDash \sigma(\varphi)$ for all
formulas $\varphi$. -/
noncomputable def pullback (M : EpsteinModel) (σ : EpsteinSubst) : EpsteinModel where
  val n := @decide (M.Satisfies (σ (.var n))) (Classical.propDecidable _)
  rel := {p | (σ p.1, σ p.2) ∈ M.rel}

/-- Definitional expansion of `EpsteinModel.pullback`. -/
theorem pullback_def (M : EpsteinModel) (σ : EpsteinSubst) :
    M.pullback σ =
      ⟨fun n ↦ @decide (M.Satisfies (σ (.var n))) (Classical.propDecidable _),
        {p | (σ p.1, σ p.2) ∈ M.rel}⟩ := rfl

@[simp, grind =]
theorem pullback_val (M : EpsteinModel) (σ : EpsteinSubst) (n : ℕ) :
    (M.pullback σ).val n = true ↔ M.Satisfies (σ (.var n)) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp, grind =]
theorem mem_pullback_rel_iff (M : EpsteinModel) (σ : EpsteinSubst) (φ ψ : EpsteinFormula) :
    (φ, ψ) ∈ (M.pullback σ).rel ↔ (σ φ, σ ψ) ∈ M.rel := Iff.rfl

/-- Substitution lemma for generalised Epstein models: the pullback model `M.pullback σ` satisfies
$\varphi$ if and only if $\mathfrak{M}$ satisfies $\sigma(\varphi)$. -/
@[simp, grind =]
theorem satisfies_pullback (M : EpsteinModel) (σ : EpsteinSubst) (φ : EpsteinFormula) :
    (M.pullback σ).Satisfies φ ↔ M.Satisfies (σ φ) := by
  induction φ <;> simp [*]

@[simp]
theorem pullback_id (M : EpsteinModel) : M.pullback .id = M :=
  EpsteinModel.ext (funext fun _ ↦ Bool.eq_iff_iff.mpr (by simp)) rfl

/-- Functoriality of model pullback with respect to substitution composition. -/
theorem pullback_comp (M : EpsteinModel) (τ σ : EpsteinSubst) :
    M.pullback (τ.comp σ) = (M.pullback τ).pullback σ :=
  EpsteinModel.ext (funext fun _ ↦ Bool.eq_iff_iff.mpr (by simp)) rfl

/-! ### Semantic consequence and relation validity -/

/-- Set satisfaction $\mathfrak{M} \vDash \Gamma$: every formula $\varphi \in \Gamma$ holds in
$\mathfrak{M}$. -/
def SatisfiesSet (M : EpsteinModel) (Γ : Set EpsteinFormula) : Prop :=
  ∀ φ ∈ Γ, M.Satisfies φ

/-- Definitional expansion of `EpsteinModel.SatisfiesSet`. -/
theorem satisfiesSet_def (M : EpsteinModel) (Γ : Set EpsteinFormula) :
    M.SatisfiesSet Γ = (∀ φ ∈ Γ, M.Satisfies φ) := rfl

@[grind =]
theorem satisfiesSet_iff {M : EpsteinModel} {Γ : Set EpsteinFormula} :
    M.SatisfiesSet Γ ↔ ∀ φ ∈ Γ, M.Satisfies φ := Iff.rfl

@[simp]
theorem satisfiesSet_empty (M : EpsteinModel) : M.SatisfiesSet ∅ := fun _ h ↦ False.elim h

@[simp, grind =]
theorem satisfiesSet_singleton (M : EpsteinModel) (φ : EpsteinFormula) :
    M.SatisfiesSet {φ} ↔ M.Satisfies φ := by simp [satisfiesSet_iff]

@[simp, grind =]
theorem satisfiesSet_insert (M : EpsteinModel) (φ : EpsteinFormula) (Γ : Set EpsteinFormula) :
    M.SatisfiesSet (insert φ Γ) ↔ M.Satisfies φ ∧ M.SatisfiesSet Γ := by simp [satisfiesSet_iff]

@[simp, grind =]
theorem satisfiesSet_union (M : EpsteinModel) (Γ₁ Γ₂ : Set EpsteinFormula) :
    M.SatisfiesSet (Γ₁ ∪ Γ₂) ↔ M.SatisfiesSet Γ₁ ∧ M.SatisfiesSet Γ₂ := by
  simp [satisfiesSet_iff, or_imp, forall_and]

@[simp, grind =]
theorem satisfiesSet_iUnion {ι : Sort*} (M : EpsteinModel) (f : ι → Set EpsteinFormula) :
    M.SatisfiesSet (⋃ i, f i) ↔ ∀ i, M.SatisfiesSet (f i) := by
  simp only [satisfiesSet_iff, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h i φ hφ ↦ h φ i hφ, fun h φ i hφ ↦ h i φ hφ⟩

/-- Anti-monotonicity of `EpsteinModel.SatisfiesSet` in the formula set $\Gamma$. -/
theorem satisfiesSet_mono {M : EpsteinModel} {Γ₁ Γ₂ : Set EpsteinFormula} (h : Γ₁ ⊆ Γ₂)
    (hM : M.SatisfiesSet Γ₂) : M.SatisfiesSet Γ₁ :=
  fun φ hφ ↦ hM φ (h hφ)

@[simp]
theorem satisfiesSet_pullback (M : EpsteinModel) (σ : EpsteinSubst) (Γ : Set EpsteinFormula) :
    (M.pullback σ).SatisfiesSet Γ ↔ M.SatisfiesSet (σ '' Γ) := by simp [satisfiesSet_iff]

/-- Validity of a formula $\varphi$ across a class of Epstein models $\mathsf{K} \subseteq
\mathsf{M}$ ($\mathsf{K} \vDash \varphi$). -/
def ModelClassEntails (K : Set EpsteinModel) (φ : EpsteinFormula) : Prop :=
  ∀ M ∈ K, M.Satisfies φ

/-- Definitional expansion of `EpsteinModel.ModelClassEntails`. -/
theorem modelClassEntails_def (K : Set EpsteinModel) (φ : EpsteinFormula) :
    ModelClassEntails K φ = (∀ M ∈ K, M.Satisfies φ) := rfl

@[simp, grind =]
theorem modelClassEntails_iff {K : Set EpsteinModel} {φ : EpsteinFormula} :
    ModelClassEntails K φ ↔ ∀ M ∈ K, M.Satisfies φ := Iff.rfl

/-- Semantic consequence $\Gamma \vDash \varphi$ over all generalised Epstein models: every model
satisfying $\Gamma$ also satisfies $\varphi$. -/
def Entails (Γ : Set EpsteinFormula) (φ : EpsteinFormula) : Prop :=
  ∀ M : EpsteinModel, M.SatisfiesSet Γ → M.Satisfies φ

/-- Definitional expansion of `EpsteinModel.Entails`. -/
theorem entails_def (Γ : Set EpsteinFormula) (φ : EpsteinFormula) :
    Entails Γ φ = (∀ M : EpsteinModel, M.SatisfiesSet Γ → M.Satisfies φ) := rfl

@[simp, grind =]
theorem entails_iff {Γ : Set EpsteinFormula} {φ : EpsteinFormula} :
    Entails Γ φ ↔ ∀ M : EpsteinModel, M.SatisfiesSet Γ → M.Satisfies φ := Iff.rfl

/-- Consequence from the empty premise set $\emptyset \vDash \varphi$ holds iff $\varphi$ holds in
every Epstein model. -/
theorem entails_empty_iff {φ : EpsteinFormula} :
    Entails ∅ φ ↔ ∀ M : EpsteinModel, M.Satisfies φ := by simp

/-- Structural substitution invariance of semantic consequence over all Epstein models: if
$\Gamma \vDash \varphi$, then $\sigma[\Gamma] \vDash \sigma(\varphi)$. -/
theorem entails_subst {Γ : Set EpsteinFormula} {φ : EpsteinFormula} (h : Entails Γ φ)
    (σ : EpsteinSubst) : Entails (σ '' Γ) (σ φ) :=
  fun M hM ↦ (satisfies_pullback M σ φ).mp
    (h (M.pullback σ) ((satisfiesSet_pullback M σ Γ).mpr hM))

/-- Validity of a formula $\varphi$ on a single Epstein relation $\mathfrak{R}$
($\mathfrak{R} \vDash \varphi$): $\langle v, \mathfrak{R} \rangle \vDash \varphi$ holds for every
Boolean valuation $v$. -/
def RelValid (R : SetRel EpsteinFormula EpsteinFormula) (φ : EpsteinFormula) : Prop :=
  ∀ v : ℕ → Bool, (⟨v, R⟩ : EpsteinModel).Satisfies φ

/-- Definitional expansion of `EpsteinModel.RelValid`. -/
theorem relValid_def (R : SetRel EpsteinFormula EpsteinFormula) (φ : EpsteinFormula) :
    RelValid R φ = (∀ v : ℕ → Bool, (⟨v, R⟩ : EpsteinModel).Satisfies φ) := rfl

@[simp, grind =]
theorem relValid_iff {R : SetRel EpsteinFormula EpsteinFormula} {φ : EpsteinFormula} :
    RelValid R φ ↔ ∀ v : ℕ → Bool, (⟨v, R⟩ : EpsteinModel).Satisfies φ := Iff.rfl

/-- A formula $\varphi$ is valid on $\mathfrak{R}$ if and only if it holds in every Epstein model
whose underlying relation is $\mathfrak{R}$. -/
theorem relValid_iff_forall_model {R : SetRel EpsteinFormula EpsteinFormula} {φ : EpsteinFormula} :
    RelValid R φ ↔ ∀ M : EpsteinModel, M.rel = R → M.Satisfies φ :=
  ⟨fun h ⟨v, _⟩ ↦ by rintro rfl; exact h v, fun h v ↦ h ⟨v, R⟩ rfl⟩

/-- Validity of a formula set $\Gamma$ on a single Epstein relation $\mathfrak{R}$
($\mathfrak{R} \vDash \Gamma$). -/
def RelValidSet (R : SetRel EpsteinFormula EpsteinFormula) (Γ : Set EpsteinFormula) : Prop :=
  ∀ φ ∈ Γ, RelValid R φ

/-- Definitional expansion of `EpsteinModel.RelValidSet`. -/
theorem relValidSet_def (R : SetRel EpsteinFormula EpsteinFormula) (Γ : Set EpsteinFormula) :
    RelValidSet R Γ = (∀ φ ∈ Γ, RelValid R φ) := rfl

@[grind =]
theorem relValidSet_iff {R : SetRel EpsteinFormula EpsteinFormula} {Γ : Set EpsteinFormula} :
    RelValidSet R Γ ↔ ∀ φ ∈ Γ, RelValid R φ := Iff.rfl

@[simp]
theorem relValidSet_empty (R : SetRel EpsteinFormula EpsteinFormula) : RelValidSet R ∅ :=
  fun _ h ↦ False.elim h

@[simp, grind =]
theorem relValidSet_singleton (R : SetRel EpsteinFormula EpsteinFormula) (φ : EpsteinFormula) :
    RelValidSet R {φ} ↔ RelValid R φ := by simp [relValidSet_iff]

@[simp, grind =]
theorem relValidSet_insert (R : SetRel EpsteinFormula EpsteinFormula) (φ : EpsteinFormula)
    (Γ : Set EpsteinFormula) :
    RelValidSet R (insert φ Γ) ↔ RelValid R φ ∧ RelValidSet R Γ := by simp [relValidSet_iff]

@[simp, grind =]
theorem relValidSet_union (R : SetRel EpsteinFormula EpsteinFormula)
    (Γ₁ Γ₂ : Set EpsteinFormula) :
    RelValidSet R (Γ₁ ∪ Γ₂) ↔ RelValidSet R Γ₁ ∧ RelValidSet R Γ₂ := by
  simp [relValidSet_iff, or_imp, forall_and]

/-- Validity of a formula $\varphi$ across a class of Epstein relations
$\mathsf{R} \subseteq \mathcal{P}(\mathrm{FOR}^2)$ ($\mathsf{R} \vDash \varphi$). -/
def RelClassValid (ℛ : Set (SetRel EpsteinFormula EpsteinFormula)) (φ : EpsteinFormula) : Prop :=
  ∀ R ∈ ℛ, RelValid R φ

/-- Definitional expansion of `EpsteinModel.RelClassValid`. -/
theorem relClassValid_def (ℛ : Set (SetRel EpsteinFormula EpsteinFormula)) (φ : EpsteinFormula) :
    RelClassValid ℛ φ = (∀ R ∈ ℛ, RelValid R φ) := rfl

@[grind =]
theorem relClassValid_iff {ℛ : Set (SetRel EpsteinFormula EpsteinFormula)} {φ : EpsteinFormula} :
    RelClassValid ℛ φ ↔ ∀ R ∈ ℛ, RelValid R φ := Iff.rfl

@[simp]
theorem relClassValid_empty (φ : EpsteinFormula) : RelClassValid ∅ φ :=
  fun _ h ↦ False.elim h

@[simp, grind =]
theorem relClassValid_singleton (R : SetRel EpsteinFormula EpsteinFormula) (φ : EpsteinFormula) :
    RelClassValid {R} φ ↔ RelValid R φ := by simp [relClassValid_iff]

@[simp, grind =]
theorem relClassValid_union (ℛ₁ ℛ₂ : Set (SetRel EpsteinFormula EpsteinFormula))
    (φ : EpsteinFormula) :
    RelClassValid (ℛ₁ ∪ ℛ₂) φ ↔ RelClassValid ℛ₁ φ ∧ RelClassValid ℛ₂ φ := by
  simp [relClassValid_iff, or_imp, forall_and]

@[simp, grind =]
theorem relClassValid_univ (φ : EpsteinFormula) :
    RelClassValid Set.univ φ ↔ ∀ M : EpsteinModel, M.Satisfies φ :=
  ⟨fun h M ↦ h M.rel trivial M.val, fun h R _ v ↦ h ⟨v, R⟩⟩

/-- Semantic consequence $\Gamma \vDash_{\mathsf{R}} \varphi$ relative to a class of Epstein
relations $\mathsf{R} \subseteq \mathcal{P}(\mathrm{FOR}^2)$. -/
def RelEntails (ℛ : Set (SetRel EpsteinFormula EpsteinFormula)) (Γ : Set EpsteinFormula)
    (φ : EpsteinFormula) : Prop :=
  ∀ M : EpsteinModel, M.rel ∈ ℛ → M.SatisfiesSet Γ → M.Satisfies φ

/-- Definitional expansion of `EpsteinModel.RelEntails`. -/
theorem relEntails_def (ℛ : Set (SetRel EpsteinFormula EpsteinFormula)) (Γ : Set EpsteinFormula)
    (φ : EpsteinFormula) :
    RelEntails ℛ Γ φ = (∀ M : EpsteinModel, M.rel ∈ ℛ → M.SatisfiesSet Γ → M.Satisfies φ) := rfl

@[grind =]
theorem relEntails_iff {ℛ : Set (SetRel EpsteinFormula EpsteinFormula)} {Γ : Set EpsteinFormula}
    {φ : EpsteinFormula} :
    RelEntails ℛ Γ φ ↔ ∀ M : EpsteinModel, M.rel ∈ ℛ → M.SatisfiesSet Γ → M.Satisfies φ := Iff.rfl

@[simp, grind =]
theorem relEntails_univ (Γ : Set EpsteinFormula) (φ : EpsteinFormula) :
    RelEntails Set.univ Γ φ ↔ Entails Γ φ := by simp [relEntails_iff]

@[simp, grind =]
theorem relEntails_empty_premises (ℛ : Set (SetRel EpsteinFormula EpsteinFormula))
    (φ : EpsteinFormula) :
    RelEntails ℛ ∅ φ ↔ RelClassValid ℛ φ :=
  ⟨fun h R hR v ↦ h ⟨v, R⟩ hR (satisfiesSet_empty _), fun h M hM _ ↦ h M.rel hM M.val⟩

/-! ### Benchmark non-closure and incompleteness witnesses for single relations -/

/-- The singleton relation $\{\langle p_0, p_0 \rangle\}$ validates $p_0 \looparrowright p_0$. -/
theorem relValid_singleton_self_var_zero :
    RelValid {(.var 0, .var 0)} (.epsteinImp (.var 0) (.var 0)) := by
  intro v; simp

/-- The singleton relation $\{\langle p_0, p_0 \rangle\}$ refutes $p_1 \looparrowright p_1$,
witnessing that the theory of an Epstein relation need not be closed under uniform substitution. -/
theorem not_relValid_singleton_var_one :
    ¬ RelValid {(.var 0, .var 0)} (.epsteinImp (.var 1) (.var 1)) := by
  intro h
  have h0 := h fun _ ↦ false
  simp at h0

/-- No Epstein relation $\mathfrak{R}$ validates a propositional letter $p_n$. -/
theorem not_relValid_var (R : SetRel EpsteinFormula EpsteinFormula) (n : ℕ) :
    ¬ RelValid R (.var n) := by
  intro h
  have h0 := h fun _ ↦ false
  simp at h0

/-- No Epstein relation $\mathfrak{R}$ validates a negated propositional letter $\neg p_n$,
witnessing that single-relation theories are never negation-complete. -/
theorem not_relValid_neg_var (R : SetRel EpsteinFormula EpsteinFormula) (n : ℕ) :
    ¬ RelValid R (.neg (.var n)) := by
  intro h
  have h1 := h fun _ ↦ true
  simp at h1

/-! ### Theoretical equivalence, $\Omega$-sets, and semantic $\mathsf{S}$-sets -/

/-- Theory $\mathsf{Th}(\mathfrak{M}) = \{\varphi \in \mathrm{FOR} : \mathfrak{M} \vDash \varphi\}$
of a generalised Epstein model $\mathfrak{M}$. -/
def theory (M : EpsteinModel) : Set EpsteinFormula := {φ | M.Satisfies φ}

/-- Definitional expansion of `EpsteinModel.theory`. -/
theorem theory_def (M : EpsteinModel) : M.theory = {φ | M.Satisfies φ} := rfl

@[simp, grind =]
theorem mem_theory_iff {M : EpsteinModel} {φ : EpsteinFormula} :
    φ ∈ M.theory ↔ M.Satisfies φ := Iff.rfl

@[simp]
theorem satisfiesSet_theory (M : EpsteinModel) : M.SatisfiesSet M.theory := fun _ h ↦ h

/-- A model satisfies $\Gamma$ if and only if $\Gamma \subseteq \mathsf{Th}(\mathfrak{M})$. -/
theorem satisfiesSet_iff_subset_theory {M : EpsteinModel} {Γ : Set EpsteinFormula} :
    M.SatisfiesSet Γ ↔ Γ ⊆ M.theory := Iff.rfl

/-- Theoretical equivalence $\mathfrak{M} \approx \mathfrak{N}$ of two generalised Epstein models,
defined by equality of their theories $\mathsf{Th}(\mathfrak{M}) = \mathsf{Th}(\mathfrak{N})$. -/
def ModelEquiv (M N : EpsteinModel) : Prop := M.theory = N.theory

/-- Definitional expansion of `EpsteinModel.ModelEquiv`. -/
theorem modelEquiv_def (M N : EpsteinModel) : M.ModelEquiv N = (M.theory = N.theory) := rfl

/-- Two models are theoretically equivalent if and only if they satisfy the exact same Epstein
formulas. -/
@[grind =]
theorem modelEquiv_iff_forall {M N : EpsteinModel} :
    M.ModelEquiv N ↔ ∀ φ, M.Satisfies φ ↔ N.Satisfies φ := Set.ext_iff

/-- Pointwise satisfaction equivalence extracted from `EpsteinModel.ModelEquiv`. -/
theorem ModelEquiv.satisfies_iff {M N : EpsteinModel} (h : M.ModelEquiv N) (φ : EpsteinFormula) :
    M.Satisfies φ ↔ N.Satisfies φ :=
  modelEquiv_iff_forall.mp h φ

/-- Reflexivity of theoretical equivalence $\approx$. -/
@[refl] theorem modelEquiv_refl (M : EpsteinModel) : M.ModelEquiv M := rfl

/-- Symmetry of theoretical equivalence $\approx$. -/
@[symm] theorem modelEquiv_symm {M N : EpsteinModel} (h : M.ModelEquiv N) : N.ModelEquiv M := h.symm

/-- Transitivity of theoretical equivalence $\approx$. -/
@[trans]
theorem modelEquiv_trans {L M N : EpsteinModel} (h₁ : L.ModelEquiv M) (h₂ : M.ModelEquiv N) :
    L.ModelEquiv N := h₁.trans h₂

/-- Commutativity of theoretical equivalence $\approx$. -/
theorem modelEquiv_comm {M N : EpsteinModel} : M.ModelEquiv N ↔ N.ModelEquiv M := eq_comm

/-- Equivalence class $|\mathfrak{M}|_{\approx} = \{\mathfrak{N} \in \mathsf{M} : \mathfrak{M}
\approx \mathfrak{N}\}$ of a generalised Epstein model $\mathfrak{M}$. -/
def equivClass (M : EpsteinModel) : Set EpsteinModel := {N | M.ModelEquiv N}

/-- Definitional expansion of `EpsteinModel.equivClass`. -/
theorem equivClass_def (M : EpsteinModel) : M.equivClass = {N | M.ModelEquiv N} := rfl

@[simp, grind =]
theorem mem_equivClass_iff {M N : EpsteinModel} : N ∈ M.equivClass ↔ M.ModelEquiv N := Iff.rfl

/-- Every model belongs to its own theoretical equivalence class. -/
theorem self_mem_equivClass (M : EpsteinModel) : M ∈ M.equivClass := modelEquiv_refl M

/-- The $\Omega$-set $\Omega^{\mathfrak{M}} = \{\langle \varphi, \psi \rangle : \mathfrak{M}
\nvDash \varphi \to \psi\}$ of formula pairs whose material implication fails in $\mathfrak{M}$. -/
def omegaSet (M : EpsteinModel) : SetRel EpsteinFormula EpsteinFormula :=
  {p | ¬ M.Satisfies (.imp p.1 p.2)}

/-- Definitional expansion of `EpsteinModel.omegaSet`. -/
theorem omegaSet_def (M : EpsteinModel) :
    M.omegaSet = {p | ¬ M.Satisfies (.imp p.1 p.2)} := rfl

/-- A pair $p = (\varphi, \psi)$ belongs to $\Omega^{\mathfrak{M}}$ if and only if
$\mathfrak{M} \vDash \varphi$ and $\mathfrak{M} \nvDash \psi$. -/
@[simp, grind =]
theorem mem_omegaSet_iff {M : EpsteinModel} {p : EpsteinFormula × EpsteinFormula} :
    p ∈ M.omegaSet ↔ M.Satisfies p.1 ∧ ¬ M.Satisfies p.2 := by
  simp [omegaSet_def, Classical.not_imp]

/-- The semantic $\mathsf{S}$-set $\mathsf{S}^{\mathfrak{M}} = \{\langle v', \mathfrak{R}' \rangle :
v' = v \text{ and } \mathfrak{R} \setminus \Omega^{\mathfrak{M}} \subseteq \mathfrak{R}' \subseteq
\mathfrak{R} \cup \Omega^{\mathfrak{M}}\}$ of a generalised Epstein model $\mathfrak{M}$. -/
def sSet (M : EpsteinModel) : Set EpsteinModel :=
  {N | N.val = M.val ∧ M.rel \ M.omegaSet ⊆ N.rel ∧ N.rel ⊆ M.rel ∪ M.omegaSet}

/-- Definitional expansion of `EpsteinModel.sSet`. -/
theorem sSet_def (M : EpsteinModel) :
    M.sSet = {N | N.val = M.val ∧ M.rel \ M.omegaSet ⊆ N.rel ∧ N.rel ⊆ M.rel ∪ M.omegaSet} := rfl

@[simp, grind =]
theorem mem_sSet_iff {M N : EpsteinModel} :
    N ∈ M.sSet ↔ N.val = M.val ∧ M.rel \ M.omegaSet ⊆ N.rel ∧ N.rel ⊆ M.rel ∪ M.omegaSet := Iff.rfl

/-- Every model belongs to its own semantic $\mathsf{S}$-set. -/
theorem self_mem_sSet (M : EpsteinModel) : M ∈ M.sSet :=
  ⟨rfl, Set.sdiff_subset, Set.subset_union_left⟩

private lemma mem_rel_iff_of_sSet_of_notMem_omegaSet {M N : EpsteinModel} (hN : N ∈ M.sSet)
    {p : EpsteinFormula × EpsteinFormula} (hp : p ∉ M.omegaSet) :
    p ∈ N.rel ↔ p ∈ M.rel :=
  ⟨fun h ↦ (hN.2.2 h).resolve_right hp, fun h ↦ hN.2.1 ⟨h, hp⟩⟩

/-- Characterization of semantic $\mathsf{S}$-sets: $\mathfrak{N} \in \mathsf{S}^{\mathfrak{M}}$ if
and only if $\mathfrak{N} \approx \mathfrak{M}$. -/
theorem mem_sSet_iff_modelEquiv (M N : EpsteinModel) : N ∈ M.sSet ↔ N.ModelEquiv M := by
  constructor
  · intro hN
    rw [modelEquiv_iff_forall]
    intro φ
    induction φ with
    | var n => simp [hN.1]
    | neg _ ih => simp [ih]
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | iff _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | epsteinAnd ψ χ ih₁ ih₂ =>
      simp only [satisfies_epsteinAnd, ih₁, ih₂]
      refine and_congr_right fun _ ↦ and_congr_right fun hχ ↦ ?_
      exact mem_rel_iff_of_sSet_of_notMem_omegaSet hN (by simp [hχ])
    | epsteinImp ψ χ ih₁ ih₂ =>
      simp only [satisfies_epsteinImp, ih₁, ih₂]
      refine and_congr_right fun himp ↦ ?_
      exact mem_rel_iff_of_sSet_of_notMem_omegaSet hN (by simpa [Classical.not_imp] using himp)
  · intro heq
    have hsat := modelEquiv_iff_forall.mp heq
    refine ⟨funext fun n ↦ Bool.eq_iff_iff.mpr (by simpa using hsat (.var n)), ?_, ?_⟩
    · rintro ⟨φ, ψ⟩ ⟨hM, hnot⟩
      have himp : M.Satisfies φ → M.Satisfies ψ :=
        fun hφ ↦ Classical.byContradiction fun hψ ↦ hnot (mem_omegaSet_iff.mpr ⟨hφ, hψ⟩)
      exact ((hsat (.epsteinImp φ ψ)).mpr ⟨himp, hM⟩).2
    · rintro ⟨φ, ψ⟩ hNrel
      by_cases hω : (φ, ψ) ∈ M.omegaSet
      · exact Or.inr hω
      · have himpM : M.Satisfies φ → M.Satisfies ψ :=
          fun hφ ↦ Classical.byContradiction fun hψ ↦ hω (mem_omegaSet_iff.mpr ⟨hφ, hψ⟩)
        have himpN : N.Satisfies φ → N.Satisfies ψ :=
          fun hφ ↦ (hsat ψ).mpr (himpM ((hsat φ).mp hφ))
        exact Or.inl ((hsat (.epsteinImp φ ψ)).mp ⟨himpN, hNrel⟩).2

/-- Symmetric form of `EpsteinModel.mem_sSet_iff_modelEquiv`: $\mathfrak{N} \in
\mathsf{S}^{\mathfrak{M}}$ if and only if $\mathfrak{M} \approx \mathfrak{N}$. -/
theorem mem_sSet_iff_modelEquiv' (M N : EpsteinModel) : N ∈ M.sSet ↔ M.ModelEquiv N :=
  (mem_sSet_iff_modelEquiv M N).trans modelEquiv_comm

/-- The semantic $\mathsf{S}$-set of any Epstein model $\mathfrak{M}$ coincides with its theoretical
equivalence class $|\mathfrak{M}|_{\approx}$. -/
theorem sSet_eq_equivClass (M : EpsteinModel) : M.sSet = M.equivClass :=
  Set.ext (mem_sSet_iff_modelEquiv' M)

/-! ### Cardinality of $\Omega^{\mathfrak{M}}$ and $\mathsf{S}^{\mathfrak{M}}$ -/

/-- For every Epstein model $\mathfrak{M}$, its $\Omega$-set $\Omega^{\mathfrak{M}}$ is infinite,
witnessed by the pairwise distinct pairs $\langle p_n \lor \neg p_n, \bot \rangle$. -/
instance instInfiniteOmegaSet (M : EpsteinModel) : Infinite M.omegaSet :=
  Infinite.of_injective
    (fun n : ℕ ↦ ⟨(.verumAt n, .falsum), by simp⟩)
    fun _ _ h ↦ EpsteinFormula.verumAt_injective (congrArg (fun x : M.omegaSet ↦ x.1.1) h)

/-- For every Epstein model $\mathfrak{M}$, $\Omega^{\mathfrak{M}}$ is countably infinite
($|\Omega^{\mathfrak{M}}| = \aleph_0$). -/
theorem mk_omegaSet (M : EpsteinModel) : Cardinal.mk M.omegaSet = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 M.omegaSet

/-- Canonical bijection $\mathcal{P}(\Omega^{\mathfrak{M}}) \simeq \mathsf{S}^{\mathfrak{M}}$
sending $X \subseteq \Omega^{\mathfrak{M}}$ to $\langle v, (\mathfrak{R} \setminus
\Omega^{\mathfrak{M}}) \cup X \rangle$. -/
def sSetEquivSetOmegaSet (M : EpsteinModel) : Set M.omegaSet ≃ M.sSet where
  toFun X :=
    ⟨⟨M.val, (M.rel \ M.omegaSet) ∪ Subtype.val '' X⟩, rfl, Set.subset_union_left, by
      rintro p (hp | ⟨q, -, rfl⟩)
      · exact Or.inl hp.1
      · exact Or.inr q.2⟩
  invFun N := {q : M.omegaSet | q.1 ∈ N.1.rel}
  left_inv X := by
    ext ⟨p, hp⟩
    refine ⟨?_, fun hX ↦ Or.inr ⟨⟨p, hp⟩, hX, rfl⟩⟩
    rintro (⟨-, hnot⟩ | ⟨q, hq, hqp⟩)
    · exact False.elim (hnot hp)
    · exact Subtype.ext hqp ▸ hq
  right_inv := by
    rintro ⟨N, hval, h₁, h₂⟩
    apply Subtype.ext
    refine EpsteinModel.ext hval.symm (Set.ext fun p ↦ ⟨?_, ?_⟩)
    · rintro (hp | ⟨q, hq, rfl⟩)
      · exact h₁ hp
      · exact hq
    · intro hpN
      by_cases hp : p ∈ M.omegaSet
      · exact Or.inr ⟨⟨p, hp⟩, hpN, rfl⟩
      · exact Or.inl ⟨(h₂ hpN).resolve_right hp, hp⟩

@[simp]
theorem sSetEquivSetOmegaSet_apply_val (M : EpsteinModel) (X : Set M.omegaSet) :
    (M.sSetEquivSetOmegaSet X).1.val = M.val := rfl

@[simp]
theorem sSetEquivSetOmegaSet_apply_rel (M : EpsteinModel) (X : Set M.omegaSet) :
    (M.sSetEquivSetOmegaSet X).1.rel = (M.rel \ M.omegaSet) ∪ Subtype.val '' X := rfl

@[simp]
theorem mem_sSetEquivSetOmegaSet_symm_iff (M : EpsteinModel) (N : M.sSet) (q : M.omegaSet) :
    q ∈ M.sSetEquivSetOmegaSet.symm N ↔ q.1 ∈ N.1.rel := Iff.rfl

/-- For every generalised Epstein model $\mathfrak{M}$, the cardinality of
$\mathsf{S}^{\mathfrak{M}}$ is that of the continuum $2^{\aleph_0}$. -/
@[simp]
theorem mk_sSet (M : EpsteinModel) : Cardinal.mk M.sSet = Cardinal.continuum := by
  rw [← Cardinal.mk_congr (sSetEquivSetOmegaSet M), Cardinal.mk_set, mk_omegaSet,
    Cardinal.two_power_aleph0]

/-- Every generalised Epstein model has $2^{\aleph_0}$ theoretically equivalent models. -/
@[simp]
theorem mk_equivClass (M : EpsteinModel) : Cardinal.mk M.equivClass = Cardinal.continuum := by
  rw [← sSet_eq_equivClass, mk_sSet]

/-- For every generalised Epstein model $\mathfrak{M}$, its semantic $\mathsf{S}$-set
$\mathsf{S}^{\mathfrak{M}}$ is uncountable. -/
theorem not_countable_sSet (M : EpsteinModel) : ¬ M.sSet.Countable := by
  intro h
  have hle : Cardinal.mk M.sSet ≤ Cardinal.aleph0 := @Cardinal.mk_le_aleph0 M.sSet h.to_subtype
  rw [mk_sSet] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-- Every generalised Epstein model has uncountably many theoretically equivalent models. -/
theorem not_countable_equivClass (M : EpsteinModel) : ¬ M.equivClass.Countable := by
  rw [← sSet_eq_equivClass]
  exact not_countable_sSet M

end EpsteinModel

end Papers.arxiv_2402_12931
