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

public import Papers.arxiv_2402_12931.Hilbert

/-!
# Undefinability, Inexpressibility, and Completeness of $\mathsf{F}S$, $\mathsf{F}N$, $\mathsf{F}SN$

This module formalizes the undefinability, relation-inexpressibility, and Hilbert-style strong
completeness results for symmetric Epstein relations and predecessor-negation-eliminating Epstein
relations:

- Symmetry (`SetRel.IsSymm`) and predecessor-negation elimination (`IsPredNegElim`), together with
  the relation classes $\mathcal{R}^s$ (`symmRelClass`), $\mathcal{R}^n$ (`predNegRelClass`), and
  $\mathcal{R}^{sn} = \mathcal{R}^s \cap \mathcal{R}^n$ (`symmPredNegRelClass`), the corresponding
  model classes $\mathcal{M}^s$ (`symmModelClass`) and $\mathcal{M}^n$ (`predNegModelClass`), and a
  nontrivial finite witness `nontrivialSymmPredNegRel` belonging to $\mathcal{R}^{sn}$ that is
  neither $\emptyset$ nor $\mathrm{FOR}^2$.
- Formula-set definability of classes of Epstein relations (`DefinesRelClass`,
  `IsDefinableRelClass`) and classes of Epstein models (`DefinesModelClass`,
  `IsDefinableModelClass`), and the undefinability of $\mathcal{R}^s$, $\mathcal{R}^n$,
  $\mathcal{R}^s \cap \mathcal{R}^n$, $\mathcal{M}^s$, $\mathcal{M}^n$, and
  $\mathcal{M}^s \cap \mathcal{M}^n$ via semantic $\mathsf{S}$-set perturbations with universal
  $\Omega$-pairs $\langle \top, \bot \rangle$ and $\langle \neg \bot, \bot \rangle$.
- Inexpressibility of Epstein relations in $\mathrm{FOR}$: both the disproof of the literal
  pointwise quantifier order (`ExpressesRelationsPointwise`, `expressesRelationsPointwise`,
  `not_not_expressesRelationsPointwise`) and the proof of the intended uniform statement
  (`ExpressesRelations`, `not_exists_formula_expresses_verum_falsum`, `not_expressesRelations`).
- Axiomatic extensions $\mathsf{F}S$ (`epsteinFS`, `logicFS`), $\mathsf{F}N$ (`epsteinFN`,
  `logicFN`), and $\mathsf{F}SN$ (`epsteinFSN`, `logicFSN`), their weak and strong soundness and
  strong completeness with respect to $\mathcal{R}^s$, $\mathcal{R}^n$, and $\mathcal{R}^{sn}$, and
  the strict separation $\mathcal{F}(\{s\} \cup N) \subsetneq \mathsf{F}SN$
  (`axiomSymmPredNeg_notMem_epsteinExt_symm_union_n`, `epsteinExt_symm_union_n_ne_epsteinFSN`).

## Main declarations

- `IsPredNegElim`, `symmRelClass`, `predNegRelClass`, `symmPredNegRelClass`, `symmModelClass`,
  `predNegModelClass`, `nontrivialSymmPredNegRel`,
  `nontrivialSymmPredNegRel_mem_symmPredNegRelClass`, `exists_nontrivial_mem_symmPredNegRelClass`:
  condition $(n)$, relation/model classes, and a nontrivial finite member of $\mathcal{R}^{sn}$.
- `DefinesRelClass`, `IsDefinableRelClass`, `DefinesModelClass`, `IsDefinableModelClass`,
  `not_isDefinableRelClass_symmRelClass`, `not_isDefinableRelClass_predNegRelClass`,
  `not_isDefinableRelClass_symm_and_predNeg`, `not_isDefinableModelClass_symmModelClass`,
  `not_isDefinableModelClass_predNegModelClass`, `not_isDefinableModelClass_symm_inter_predNeg`,
  `not_isDefinableRelClass_symm_inter_predNeg`, `not_isDefinableRelClass_symmPredNegRelClass`:
  definability predicates and undefinability of $\mathcal{R}^s$, $\mathcal{R}^n$,
  $\mathcal{R}^{sn}$, $\mathcal{M}^s$, $\mathcal{M}^n$, and $\mathcal{M}^s \cap \mathcal{M}^n$.
- `ExpressesRelationsPointwise`, `expressesRelationsPointwise`,
  `not_not_expressesRelationsPointwise`, `ExpressesRelations`,
  `not_exists_formula_expresses_verum_falsum`, `not_expressesRelations`: pointwise vs. uniform
  relation expressibility in $\mathrm{FOR}$.
- `axiomSymm`, `epsteinFS`, `logicFS`, `relClassValid_symmRelClass_of_mem_epsteinFS`,
  `relEntails_symmRelClass_of_derivable`, `derivable_axiomSymm_of_relEntails_symmRelClass`,
  `derivable_axiomSymm_iff_relEntails_symmRelClass`,
  `mem_epsteinFS_iff_relClassValid_symmRelClass`: soundness and strong completeness of
  $\mathsf{F}S$ with respect to $\mathcal{R}^s$.
- `axiomPredNeg1`, `axiomPredNeg2`, `axiomsN`, `epsteinFN`, `logicFN`,
  `relClassValid_predNegRelClass_of_mem_epsteinFN`, `relEntails_predNegRelClass_of_derivable`,
  `derivable_axiomsN_of_relEntails_predNegRelClass`,
  `derivable_axiomsN_iff_relEntails_predNegRelClass`,
  `mem_epsteinFN_iff_relClassValid_predNegRelClass`: soundness and strong completeness of
  $\mathsf{F}N$ with respect to $\mathcal{R}^n$.
- `axiomSymmPredNeg`, `axiomPredNegSymm`, `axiomsSN`, `epsteinFSN`, `logicFSN`,
  `relClassValid_symmPredNegRelClass_of_mem_epsteinFSN`,
  `relEntails_symmPredNegRelClass_of_derivable`,
  `derivable_axiomsSN_of_relEntails_symmPredNegRelClass`,
  `derivable_axiomsSN_iff_relEntails_symmPredNegRelClass`,
  `mem_epsteinFSN_iff_relClassValid_symmPredNegRelClass`,
  `axiomSymmPredNeg_notMem_epsteinExt_symm_union_n`,
  `epsteinExt_symm_union_n_ssubset_epsteinFSN`, `epsteinExt_symm_union_n_ne_epsteinFSN`:
  soundness, strong completeness, and non-additivity of $\mathsf{F}SN$ for $\mathcal{R}^{sn}$.

## Source correspondence

- `Epstein_semantics_krawczyk.tex`
  (Section 6, lines 258--263, 282, 291, 452):
  `SetRel.IsSymm`, `IsPredNegElim`, `symmRelClass`, `predNegRelClass`, `symmPredNegRelClass`,
  `symmModelClass`, `predNegModelClass`.
- `Epstein_semantics_krawczyk.tex`
  (Definition 6.1, lines 268--270):
  `DefinesRelClass`, `IsDefinableRelClass`, `DefinesModelClass`, `IsDefinableModelClass`.
- `Epstein_semantics_krawczyk.tex`
  (Proposition 6.2, `\label{f: relation undefinability}`, lines 282--288):
  `not_isDefinableRelClass_symmRelClass`, `not_isDefinableRelClass_predNegRelClass`,
  `not_isDefinableRelClass_symm_and_predNeg`.
- `Epstein_semantics_krawczyk.tex`
  (Corollary 6.3, `\label{f: model undefinability}`, lines 291--296):
  `not_isDefinableModelClass_symmModelClass`, `not_isDefinableModelClass_predNegModelClass`,
  `not_isDefinableModelClass_symm_and_predNeg`.
- `Epstein_semantics_krawczyk.tex`
  (Proposition 6.4, lines 298--305):
  `not_isDefinableModelClass_symm_inter_predNeg`, `not_isDefinableRelClass_symm_inter_predNeg`,
  `not_isDefinableRelClass_symmPredNegRelClass`.
- `Epstein_semantics_krawczyk.tex`
  (Proposition 6.12, `\label{p: r inexpressibility}`, lines 406--416):
  `ExpressesRelationsPointwise`, `expressesRelationsPointwise`,
  `not_not_expressesRelationsPointwise`, `ExpressesRelations`,
  `not_exists_formula_expresses_verum_falsum`, `not_expressesRelations`.
- `Epstein_semantics_krawczyk.tex`
  (Section 6.3, Theorems 6.13--6.14, lines 419--432):
  `axiomSymm`, `epsteinFS`, `logicFS`, `relClassValid_symmRelClass_of_mem_epsteinFS`,
  `relEntails_symmRelClass_of_derivable`, `derivable_axiomSymm_of_relEntails_symmRelClass`,
  `derivable_axiomSymm_iff_relEntails_symmRelClass`,
  `mem_epsteinFS_iff_relClassValid_symmRelClass`.
- `Epstein_semantics_krawczyk.tex`
  (Section 6.4, Theorems 6.15--6.16, lines 433--450):
  `axiomPredNeg1`, `axiomPredNeg2`, `axiomsN`, `epsteinFN`, `logicFN`,
  `relClassValid_predNegRelClass_of_mem_epsteinFN`, `relEntails_predNegRelClass_of_derivable`,
  `derivable_axiomsN_of_relEntails_predNegRelClass`,
  `derivable_axiomsN_iff_relEntails_predNegRelClass`,
  `mem_epsteinFN_iff_relClassValid_predNegRelClass`.
- `Epstein_semantics_krawczyk.tex`
  (Section 6.5, Theorems 6.17--6.18, lines 451--473, and Section 8, line 610):
  `axiomSymmPredNeg`, `axiomPredNegSymm`, `axiomsSN`, `epsteinFSN`, `logicFSN`,
  `relClassValid_symmPredNegRelClass_of_mem_epsteinFSN`,
  `relEntails_symmPredNegRelClass_of_derivable`,
  `derivable_axiomsSN_of_relEntails_symmPredNegRelClass`,
  `derivable_axiomsSN_iff_relEntails_symmPredNegRelClass`,
  `mem_epsteinFSN_iff_relClassValid_symmPredNegRelClass`,
  `axiomSymmPredNeg_notMem_epsteinExt_symm_union_n`,
  `epsteinExt_symm_union_n_ssubset_epsteinFSN`, `epsteinExt_symm_union_n_ne_epsteinFSN`.

## Formalization notes

- **Proposition 6.12 quantifier-order clarification (line 408 vs. line 415; see
  `README.md#formalization-notes`)**:
  Line 408 defines "$\mathrm{FOR}$ expresses Epstein relations" with the quantifier order
  $\forall \mathfrak{R} \subseteq \mathrm{FOR}^2\,\forall \varphi, \psi \in \mathrm{FOR}\,
  \exists \chi \in \mathrm{FOR}\; (\langle \varphi, \psi \rangle \in \mathfrak{R} \iff
  \mathfrak{R} \vDash \chi)$, allowing $\chi$ to depend on $\mathfrak{R}$. Under this literal order
  (`ExpressesRelationsPointwise`), the statement is trivially true by choosing $\chi = \top$ when
  $\langle \varphi, \psi \rangle \in \mathfrak{R}$ and $\chi = \bot$ otherwise
  (`expressesRelationsPointwise`,
  `not_not_expressesRelationsPointwise`). Both the motivation from Klonowski's uniform formula
  $\varphi \mathcal{R} \psi$ on line 406 and the proof on line 415 ("Assume that there is
  $\chi \in \mathrm{FOR}$ such that for any $\mathfrak{R} \subseteq \mathrm{FOR}^2$,
  $\mathfrak{R} \vDash \chi$ iff $\langle \top, \bot \rangle \in \mathfrak{R}$") require $\chi$ to
  depend only on $(\varphi, \psi)$ uniformly across all $\mathfrak{R}$. We formalize this intended
  uniform property as `ExpressesRelations` and prove both the concrete witness refutation
  `not_exists_formula_expresses_verum_falsum` and the uniform theorem `not_expressesRelations`.
- **Minor connective typo in the proof of Theorem 6.16 (line 449)**:
  In the second case of the proof that $\mathfrak{R} = \mathfrak{R}^{\Sigma^+}_{\mathsf{min}} \cup
  N$ satisfies $(n)$, line 449 writes "If the second disjunct is true, then
  $\neg \neg \alpha \to \beta \in \Sigma^+$", whereas membership $\langle \neg \alpha, \beta \rangle
  \in N$ means $\neg \neg \alpha \looparrowright \beta \in \Sigma^+$ (which is what the very next
  sentences invoke with axioms $(n1)$ and $(n2)$). Our proof of
  `derivable_axiomsN_of_relEntails_predNegRelClass` uses $\neg \neg \alpha \looparrowright \beta \in
  \Sigma^+$.
-/

@[expose] public section

namespace Papers.arxiv_2402_12931

/-! ### Symmetry, predecessor-negation elimination, and relation/model classes -/

/-- Predecessor-negation elimination condition $(n)$ on an Epstein relation
$\mathfrak{R} \subseteq \mathrm{FOR}^2$: for all formulas $\varphi, \psi$, if
$\langle \neg \varphi, \psi \rangle \in \mathfrak{R}$, then
$\langle \varphi, \psi \rangle \in \mathfrak{R}$. -/
def IsPredNegElim (R : SetRel EpsteinFormula EpsteinFormula) : Prop :=
  ∀ φ ψ : EpsteinFormula, (.neg φ, ψ) ∈ R → (φ, ψ) ∈ R

/-- Definitional expansion of `IsPredNegElim`. -/
theorem isPredNegElim_def (R : SetRel EpsteinFormula EpsteinFormula) :
    IsPredNegElim R = ∀ φ ψ : EpsteinFormula, (.neg φ, ψ) ∈ R → (φ, ψ) ∈ R := rfl

@[grind =] theorem isPredNegElim_iff {R : SetRel EpsteinFormula EpsteinFormula} :
    IsPredNegElim R ↔ ∀ φ ψ : EpsteinFormula, (.neg φ, ψ) ∈ R → (φ, ψ) ∈ R := Iff.rfl

/-- The empty Epstein relation satisfies predecessor-negation elimination. -/
@[simp] theorem isPredNegElim_empty : IsPredNegElim ∅ := fun _ _ h ↦ False.elim h

/-- The universal Epstein relation $\mathrm{FOR}^2$ satisfies predecessor-negation elimination. -/
@[simp] theorem isPredNegElim_univ : IsPredNegElim Set.univ := fun _ _ _ ↦ trivial

/-- Class $\mathcal{R}^s$ of all symmetric Epstein relations. -/
def symmRelClass : Set (SetRel EpsteinFormula EpsteinFormula) := {R | R.IsSymm}

/-- Definitional expansion of `symmRelClass`. -/
theorem symmRelClass_def :
    symmRelClass = {R : SetRel EpsteinFormula EpsteinFormula | R.IsSymm} := rfl

@[simp, grind =] theorem mem_symmRelClass_iff {R : SetRel EpsteinFormula EpsteinFormula} :
    R ∈ symmRelClass ↔ R.IsSymm := Iff.rfl

/-- Class $\mathcal{R}^n$ of all Epstein relations satisfying predecessor-negation elimination. -/
def predNegRelClass : Set (SetRel EpsteinFormula EpsteinFormula) := {R | IsPredNegElim R}

/-- Definitional expansion of `predNegRelClass`. -/
theorem predNegRelClass_def :
    predNegRelClass = {R : SetRel EpsteinFormula EpsteinFormula | IsPredNegElim R} := rfl

@[simp, grind =] theorem mem_predNegRelClass_iff {R : SetRel EpsteinFormula EpsteinFormula} :
    R ∈ predNegRelClass ↔ IsPredNegElim R := Iff.rfl

/-- Class $\mathcal{R}^{sn} = \mathcal{R}^s \cap \mathcal{R}^n$ of all symmetric Epstein relations
satisfying predecessor-negation elimination. -/
def symmPredNegRelClass : Set (SetRel EpsteinFormula EpsteinFormula) :=
  symmRelClass ∩ predNegRelClass

/-- Definitional expansion of `symmPredNegRelClass`. -/
theorem symmPredNegRelClass_def : symmPredNegRelClass = symmRelClass ∩ predNegRelClass := rfl

@[simp, grind =] theorem mem_symmPredNegRelClass_iff {R : SetRel EpsteinFormula EpsteinFormula} :
    R ∈ symmPredNegRelClass ↔ R.IsSymm ∧ IsPredNegElim R := Iff.rfl

/-- Class $\mathcal{M}^s$ of all generalised Epstein models whose relation is symmetric. -/
def symmModelClass : Set EpsteinModel := {M | M.rel.IsSymm}

/-- Definitional expansion of `symmModelClass`. -/
theorem symmModelClass_def : symmModelClass = {M : EpsteinModel | M.rel.IsSymm} := rfl

@[simp, grind =] theorem mem_symmModelClass_iff {M : EpsteinModel} :
    M ∈ symmModelClass ↔ M.rel.IsSymm := Iff.rfl

/-- Class $\mathcal{M}^n$ of all generalised Epstein models whose relation satisfies
predecessor-negation elimination. -/
def predNegModelClass : Set EpsteinModel := {M | IsPredNegElim M.rel}

/-- Definitional expansion of `predNegModelClass`. -/
theorem predNegModelClass_def : predNegModelClass = {M : EpsteinModel | IsPredNegElim M.rel} := rfl

@[simp, grind =] theorem mem_predNegModelClass_iff {M : EpsteinModel} :
    M ∈ predNegModelClass ↔ IsPredNegElim M.rel := Iff.rfl

/-- Concrete four-element Epstein relation closing $\{\langle \neg p_0, p_1 \rangle\}$ under
symmetry and predecessor-negation elimination. -/
def nontrivialSymmPredNegRel : SetRel EpsteinFormula EpsteinFormula :=
  {(.neg (.var 0), .var 1), (.var 1, .neg (.var 0)), (.var 0, .var 1), (.var 1, .var 0)}

/-- Definitional expansion of `nontrivialSymmPredNegRel`. -/
theorem nontrivialSymmPredNegRel_def :
    nontrivialSymmPredNegRel =
      {(.neg (.var 0), .var 1), (.var 1, .neg (.var 0)), (.var 0, .var 1), (.var 1, .var 0)} := rfl

/-- `nontrivialSymmPredNegRel` belongs to $\mathcal{R}^{sn}$. -/
theorem nontrivialSymmPredNegRel_mem_symmPredNegRelClass :
    nontrivialSymmPredNegRel ∈ symmPredNegRelClass := by
  rw [mem_symmPredNegRelClass_iff, nontrivialSymmPredNegRel_def]
  refine ⟨⟨fun φ ψ h ↦ ?_⟩, fun φ ψ h ↦ ?_⟩
  · rcases h with h | h | h | h <;> simp_all
  · rcases h with h | h | h | h
    · injection h with h₁ h₂; injection h₁ with h₀; subst h₀ h₂; simp
    · injection h with h₁ _; cases h₁
    · injection h with h₁ _; cases h₁
    · injection h with h₁ _; cases h₁

/-- `nontrivialSymmPredNegRel` is nonempty. -/
theorem nontrivialSymmPredNegRel_ne_empty : nontrivialSymmPredNegRel ≠ ∅ := by
  intro h
  have hmem : (EpsteinFormula.var 0, EpsteinFormula.var 1) ∈ nontrivialSymmPredNegRel := by
    simp [nontrivialSymmPredNegRel_def]
  rw [h] at hmem
  exact hmem

/-- `nontrivialSymmPredNegRel` is a proper subset of $\mathrm{FOR}^2$. -/
theorem nontrivialSymmPredNegRel_ne_univ : nontrivialSymmPredNegRel ≠ Set.univ := by
  intro h
  have hmem : (EpsteinFormula.var 0, EpsteinFormula.var 0) ∈ nontrivialSymmPredNegRel := by
    rw [h]
    trivial
  simp [nontrivialSymmPredNegRel_def] at hmem

/-- Existence of a nontrivial Epstein relation in $\mathcal{R}^{sn}$ distinct from both $\emptyset$
and $\mathrm{FOR}^2$. -/
theorem exists_nontrivial_mem_symmPredNegRelClass :
    ∃ R ∈ symmPredNegRelClass, R ≠ ∅ ∧ R ≠ Set.univ :=
  ⟨nontrivialSymmPredNegRel, nontrivialSymmPredNegRel_mem_symmPredNegRelClass,
    nontrivialSymmPredNegRel_ne_empty, nontrivialSymmPredNegRel_ne_univ⟩

/-! ### Definability and undefinability of relation and model classes -/

/-- A formula set $\Gamma$ defines a class $\mathsf{K}$ of Epstein relations if for every Epstein
relation $\mathfrak{R}$, $\mathfrak{R} \vDash \Gamma$ holds if and only if
$\mathfrak{R} \in \mathsf{K}$. -/
def DefinesRelClass (Γ : Set EpsteinFormula)
    (K : Set (SetRel EpsteinFormula EpsteinFormula)) : Prop :=
  ∀ R : SetRel EpsteinFormula EpsteinFormula, EpsteinModel.RelValidSet R Γ ↔ R ∈ K

/-- Definitional expansion of `DefinesRelClass`. -/
theorem definesRelClass_def (Γ : Set EpsteinFormula)
    (K : Set (SetRel EpsteinFormula EpsteinFormula)) :
    DefinesRelClass Γ K =
      ∀ R : SetRel EpsteinFormula EpsteinFormula, EpsteinModel.RelValidSet R Γ ↔ R ∈ K := rfl

/-- A class $\mathsf{K}$ of Epstein relations is definable if some set of Epstein formulas defines
$\mathsf{K}$. -/
def IsDefinableRelClass (K : Set (SetRel EpsteinFormula EpsteinFormula)) : Prop :=
  ∃ Γ : Set EpsteinFormula, DefinesRelClass Γ K

/-- Definitional expansion of `IsDefinableRelClass`. -/
theorem isDefinableRelClass_def (K : Set (SetRel EpsteinFormula EpsteinFormula)) :
    IsDefinableRelClass K = ∃ Γ : Set EpsteinFormula, DefinesRelClass Γ K := rfl

/-- A formula set $\Gamma$ defines a class $\mathsf{K}$ of generalised Epstein models if for every
Epstein model $\mathfrak{M}$, $\mathfrak{M} \vDash \Gamma$ holds if and only if
$\mathfrak{M} \in \mathsf{K}$. -/
def DefinesModelClass (Γ : Set EpsteinFormula) (K : Set EpsteinModel) : Prop :=
  ∀ M : EpsteinModel, M.SatisfiesSet Γ ↔ M ∈ K

/-- Definitional expansion of `DefinesModelClass`. -/
theorem definesModelClass_def (Γ : Set EpsteinFormula) (K : Set EpsteinModel) :
    DefinesModelClass Γ K = ∀ M : EpsteinModel, M.SatisfiesSet Γ ↔ M ∈ K := rfl

/-- A class $\mathsf{K}$ of generalised Epstein models is definable if some set of Epstein formulas
defines $\mathsf{K}$. -/
def IsDefinableModelClass (K : Set EpsteinModel) : Prop :=
  ∃ Γ : Set EpsteinFormula, DefinesModelClass Γ K

/-- Definitional expansion of `IsDefinableModelClass`. -/
theorem isDefinableModelClass_def (K : Set EpsteinModel) :
    IsDefinableModelClass K = ∃ Γ : Set EpsteinFormula, DefinesModelClass Γ K := rfl

private lemma singleton_mem_sSet_empty_of_omegaSet {v : ℕ → Bool}
    {p : EpsteinFormula × EpsteinFormula}
    (hp : p ∈ (⟨v, ∅⟩ : EpsteinModel).omegaSet) :
    (⟨v, {p}⟩ : EpsteinModel) ∈ (⟨v, ∅⟩ : EpsteinModel).sSet := by
  rw [EpsteinModel.mem_sSet_iff]
  exact ⟨rfl, by simp, Set.singleton_subset_iff.mpr (Or.inr hp)⟩

private lemma modelEquiv_singleton_empty_of_omegaSet {v : ℕ → Bool}
    {p : EpsteinFormula × EpsteinFormula}
    (hp : p ∈ (⟨v, ∅⟩ : EpsteinModel).omegaSet) :
    (⟨v, {p}⟩ : EpsteinModel).ModelEquiv ⟨v, ∅⟩ :=
  (EpsteinModel.mem_sSet_iff_modelEquiv _ _).mp (singleton_mem_sSet_empty_of_omegaSet hp)

private lemma satisfiesSet_singleton_iff_empty {v : ℕ → Bool}
    {p : EpsteinFormula × EpsteinFormula}
    (hp : p ∈ (⟨v, ∅⟩ : EpsteinModel).omegaSet) (Γ : Set EpsteinFormula) :
    (⟨v, {p}⟩ : EpsteinModel).SatisfiesSet Γ ↔ (⟨v, ∅⟩ : EpsteinModel).SatisfiesSet Γ := by
  have heq := modelEquiv_singleton_empty_of_omegaSet hp
  simp only [EpsteinModel.satisfiesSet_iff]
  exact forall₂_congr fun φ _ ↦ heq.satisfies_iff φ

private lemma relValid_singleton_iff_empty {p : EpsteinFormula × EpsteinFormula}
    (hp : ∀ v : ℕ → Bool, p ∈ (⟨v, ∅⟩ : EpsteinModel).omegaSet) (φ : EpsteinFormula) :
    EpsteinModel.RelValid {p} φ ↔ EpsteinModel.RelValid ∅ φ := by
  simp only [EpsteinModel.relValid_iff]
  exact forall_congr' fun v ↦ (modelEquiv_singleton_empty_of_omegaSet (hp v)).satisfies_iff φ

private lemma relValidSet_singleton_iff_empty {p : EpsteinFormula × EpsteinFormula}
    (hp : ∀ v : ℕ → Bool, p ∈ (⟨v, ∅⟩ : EpsteinModel).omegaSet) (Γ : Set EpsteinFormula) :
    EpsteinModel.RelValidSet {p} Γ ↔ EpsteinModel.RelValidSet ∅ Γ := by
  simp only [EpsteinModel.relValidSet_iff]
  exact forall₂_congr fun φ _ ↦ relValid_singleton_iff_empty hp φ

private lemma verum_falsum_mem_omegaSet (M : EpsteinModel) : (.verum, .falsum) ∈ M.omegaSet := by
  simp

private lemma neg_falsum_falsum_mem_omegaSet (M : EpsteinModel) :
    (.neg .falsum, .falsum) ∈ M.omegaSet := by simp

private lemma singleton_verum_falsum_notMem_symmRelClass :
    ({(.verum, .falsum)} : SetRel EpsteinFormula EpsteinFormula) ∉ symmRelClass := by
  rw [mem_symmRelClass_iff]
  intro hsymm
  have hmem : (EpsteinFormula.falsum, EpsteinFormula.verum) ∈
      ({(.verum, .falsum)} : SetRel EpsteinFormula EpsteinFormula) :=
    hsymm.symm .verum .falsum (Set.mem_singleton _)
  rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hsat : (default : EpsteinModel).Satisfies .verum := EpsteinModel.satisfies_verum _
  rw [← hmem.1] at hsat
  exact EpsteinModel.not_satisfies_falsum _ hsat

private lemma singleton_neg_falsum_falsum_notMem_predNegRelClass :
    ({(.neg .falsum, .falsum)} : SetRel EpsteinFormula EpsteinFormula) ∉ predNegRelClass := by
  rw [mem_predNegRelClass_iff, isPredNegElim_iff]
  intro hpred
  have hmem : (EpsteinFormula.falsum, EpsteinFormula.falsum) ∈
      ({(.neg .falsum, .falsum)} : SetRel EpsteinFormula EpsteinFormula) :=
    hpred .falsum .falsum (Set.mem_singleton _)
  rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hsat : (default : EpsteinModel).Satisfies (.neg .falsum) := by simp
  rw [← hmem.1] at hsat
  exact EpsteinModel.not_satisfies_falsum _ hsat

/-- The class $\mathcal{R}^s$ of symmetric Epstein relations is not definable by any set of Epstein
formulas. -/
theorem not_isDefinableRelClass_symmRelClass : ¬ IsDefinableRelClass symmRelClass := by
  rw [isDefinableRelClass_def]
  rintro ⟨Γ, hΓ⟩
  rw [definesRelClass_def] at hΓ
  have h0 : EpsteinModel.RelValidSet ∅ Γ := (hΓ ∅).mpr SetRel.isSymm_empty
  have h1 : EpsteinModel.RelValidSet {(.verum, .falsum)} Γ :=
    (relValidSet_singleton_iff_empty (fun v ↦ verum_falsum_mem_omegaSet ⟨v, ∅⟩) Γ).mpr h0
  exact singleton_verum_falsum_notMem_symmRelClass ((hΓ _).mp h1)

/-- The class $\mathcal{R}^n$ of Epstein relations satisfying predecessor-negation elimination is
not definable by any set of Epstein formulas. -/
theorem not_isDefinableRelClass_predNegRelClass : ¬ IsDefinableRelClass predNegRelClass := by
  rw [isDefinableRelClass_def]
  rintro ⟨Γ, hΓ⟩
  rw [definesRelClass_def] at hΓ
  have h0 : EpsteinModel.RelValidSet ∅ Γ := (hΓ ∅).mpr isPredNegElim_empty
  have h1 : EpsteinModel.RelValidSet {(.neg .falsum, .falsum)} Γ :=
    (relValidSet_singleton_iff_empty (fun v ↦ neg_falsum_falsum_mem_omegaSet ⟨v, ∅⟩) Γ).mpr h0
  exact singleton_neg_falsum_falsum_notMem_predNegRelClass ((hΓ _).mp h1)

/-- Combined undefinability of both $\mathcal{R}^s$ and $\mathcal{R}^n$. -/
theorem not_isDefinableRelClass_symm_and_predNeg :
    ¬ IsDefinableRelClass symmRelClass ∧ ¬ IsDefinableRelClass predNegRelClass :=
  ⟨not_isDefinableRelClass_symmRelClass, not_isDefinableRelClass_predNegRelClass⟩

/-- The class $\mathcal{M}^s$ of symmetric Epstein models is not definable by any set of Epstein
formulas. -/
theorem not_isDefinableModelClass_symmModelClass : ¬ IsDefinableModelClass symmModelClass := by
  rw [isDefinableModelClass_def]
  rintro ⟨Γ, hΓ⟩
  rw [definesModelClass_def] at hΓ
  let v : ℕ → Bool := fun _ ↦ false
  have h0 : (⟨v, ∅⟩ : EpsteinModel).SatisfiesSet Γ :=
    (hΓ ⟨v, ∅⟩).mpr (mem_symmModelClass_iff.mpr SetRel.isSymm_empty)
  have h1 : (⟨v, {(.verum, .falsum)}⟩ : EpsteinModel).SatisfiesSet Γ :=
    (satisfiesSet_singleton_iff_empty (verum_falsum_mem_omegaSet ⟨v, ∅⟩) Γ).mpr h0
  exact singleton_verum_falsum_notMem_symmRelClass
    (mem_symmRelClass_iff.mpr (mem_symmModelClass_iff.mp ((hΓ ⟨v, {(.verum, .falsum)}⟩).mp h1)))

/-- The class $\mathcal{M}^n$ of Epstein models satisfying predecessor-negation elimination is not
definable by any set of Epstein formulas. -/
theorem not_isDefinableModelClass_predNegModelClass :
    ¬ IsDefinableModelClass predNegModelClass := by
  rw [isDefinableModelClass_def]
  rintro ⟨Γ, hΓ⟩
  rw [definesModelClass_def] at hΓ
  let v : ℕ → Bool := fun _ ↦ false
  have h0 : (⟨v, ∅⟩ : EpsteinModel).SatisfiesSet Γ :=
    (hΓ ⟨v, ∅⟩).mpr (mem_predNegModelClass_iff.mpr isPredNegElim_empty)
  have h1 : (⟨v, {(.neg .falsum, .falsum)}⟩ : EpsteinModel).SatisfiesSet Γ :=
    (satisfiesSet_singleton_iff_empty (neg_falsum_falsum_mem_omegaSet ⟨v, ∅⟩) Γ).mpr h0
  exact singleton_neg_falsum_falsum_notMem_predNegRelClass (mem_predNegRelClass_iff.mpr
    (mem_predNegModelClass_iff.mp ((hΓ ⟨v, {(.neg .falsum, .falsum)}⟩).mp h1)))

/-- Combined undefinability of both $\mathcal{M}^s$ and $\mathcal{M}^n$. -/
theorem not_isDefinableModelClass_symm_and_predNeg :
    ¬ IsDefinableModelClass symmModelClass ∧ ¬ IsDefinableModelClass predNegModelClass :=
  ⟨not_isDefinableModelClass_symmModelClass, not_isDefinableModelClass_predNegModelClass⟩

/-- The intersection $\mathcal{M}^s \cap \mathcal{M}^n$ of symmetric and
predecessor-negation-eliminating Epstein models is not definable. -/
theorem not_isDefinableModelClass_symm_inter_predNeg :
    ¬ IsDefinableModelClass (symmModelClass ∩ predNegModelClass) := by
  rw [isDefinableModelClass_def]
  rintro ⟨Γ, hΓ⟩
  rw [definesModelClass_def] at hΓ
  let v : ℕ → Bool := fun _ ↦ false
  have h0 : (⟨v, ∅⟩ : EpsteinModel).SatisfiesSet Γ := (hΓ ⟨v, ∅⟩).mpr
    ⟨mem_symmModelClass_iff.mpr SetRel.isSymm_empty,
      mem_predNegModelClass_iff.mpr isPredNegElim_empty⟩
  have h1 : (⟨v, {(.verum, .falsum)}⟩ : EpsteinModel).SatisfiesSet Γ :=
    (satisfiesSet_singleton_iff_empty (verum_falsum_mem_omegaSet ⟨v, ∅⟩) Γ).mpr h0
  exact singleton_verum_falsum_notMem_symmRelClass
    (mem_symmRelClass_iff.mpr (mem_symmModelClass_iff.mp
      (((hΓ ⟨v, {(.verum, .falsum)}⟩).mp h1).1)))

/-- The intersection $\mathcal{R}^s \cap \mathcal{R}^n$ of symmetric and
predecessor-negation-eliminating Epstein relations is not definable. -/
theorem not_isDefinableRelClass_symm_inter_predNeg :
    ¬ IsDefinableRelClass (symmRelClass ∩ predNegRelClass) := by
  rw [isDefinableRelClass_def]
  rintro ⟨Γ, hΓ⟩
  rw [definesRelClass_def] at hΓ
  have h0 : EpsteinModel.RelValidSet ∅ Γ :=
    (hΓ ∅).mpr ⟨SetRel.isSymm_empty, isPredNegElim_empty⟩
  have h1 : EpsteinModel.RelValidSet {(.verum, .falsum)} Γ :=
    (relValidSet_singleton_iff_empty (fun v ↦ verum_falsum_mem_omegaSet ⟨v, ∅⟩) Γ).mpr h0
  exact singleton_verum_falsum_notMem_symmRelClass (((hΓ _).mp h1).1)

/-- `symmPredNegRelClass` ($\mathcal{R}^{sn}$) is not definable by any set of Epstein formulas. -/
@[simp]
theorem not_isDefinableRelClass_symmPredNegRelClass :
    ¬ IsDefinableRelClass symmPredNegRelClass := by
  rw [symmPredNegRelClass_def]
  exact not_isDefinableRelClass_symm_inter_predNeg

/-! ### Inexpressibility of Epstein relations in $\mathrm{FOR}$ -/

/-- Literal pointwise quantifier order for relation expressibility: for every Epstein relation
$\mathfrak{R}$ and formulas $\varphi, \psi$, there exists $\chi \in \mathrm{FOR}$ (allowed to depend
on $\mathfrak{R}$) such that $\langle \varphi, \psi \rangle \in \mathfrak{R} \iff
\mathfrak{R} \vDash \chi$. -/
def ExpressesRelationsPointwise : Prop :=
  ∀ (R : SetRel EpsteinFormula EpsteinFormula) (φ ψ : EpsteinFormula),
    ∃ χ : EpsteinFormula, ((φ, ψ) ∈ R ↔ EpsteinModel.RelValid R χ)

/-- Definitional expansion of `ExpressesRelationsPointwise`. -/
theorem expressesRelationsPointwise_def :
    ExpressesRelationsPointwise =
      ∀ (R : SetRel EpsteinFormula EpsteinFormula) (φ ψ : EpsteinFormula),
        ∃ χ : EpsteinFormula, ((φ, ψ) ∈ R ↔ EpsteinModel.RelValid R χ) := rfl

/-- `ExpressesRelationsPointwise` holds trivially by choosing $\top$ when
$\langle \varphi, \psi \rangle \in \mathfrak{R}$ and $\bot$ otherwise. -/
theorem expressesRelationsPointwise : ExpressesRelationsPointwise := by
  rw [expressesRelationsPointwise_def]
  intro R φ ψ
  by_cases h : (φ, ψ) ∈ R
  · exact ⟨.verum, iff_of_true h fun v ↦ EpsteinModel.satisfies_verum ⟨v, R⟩⟩
  · exact ⟨.falsum, iff_of_false h fun hval ↦
      EpsteinModel.not_satisfies_falsum ⟨fun _ ↦ false, R⟩ (hval _)⟩

/-- Disproof of the literal negation `¬ ExpressesRelationsPointwise`. -/
theorem not_not_expressesRelationsPointwise : ¬ ¬ ExpressesRelationsPointwise :=
  not_not.mpr expressesRelationsPointwise

/-- Uniform relation expressibility in $\mathrm{FOR}$: for every pair of formulas $\varphi, \psi$,
there exists a single formula $\chi \in \mathrm{FOR}$ such that for every Epstein relation
$\mathfrak{R}$, $\langle \varphi, \psi \rangle \in \mathfrak{R} \iff \mathfrak{R} \vDash \chi$. -/
def ExpressesRelations : Prop :=
  ∀ φ ψ : EpsteinFormula, ∃ χ : EpsteinFormula,
    ∀ R : SetRel EpsteinFormula EpsteinFormula, ((φ, ψ) ∈ R ↔ EpsteinModel.RelValid R χ)

/-- Definitional expansion of `ExpressesRelations`. -/
theorem expressesRelations_def :
    ExpressesRelations = ∀ φ ψ : EpsteinFormula, ∃ χ : EpsteinFormula,
      ∀ R : SetRel EpsteinFormula EpsteinFormula, ((φ, ψ) ∈ R ↔ EpsteinModel.RelValid R χ) := rfl

/-- No single Epstein formula $\chi \in \mathrm{FOR}$ uniformly expresses membership of the pair
$\langle \top, \bot \rangle$ across all Epstein relations $\mathfrak{R}$. -/
theorem not_exists_formula_expresses_verum_falsum :
    ¬ ∃ χ : EpsteinFormula, ∀ R : SetRel EpsteinFormula EpsteinFormula,
      ((.verum, .falsum) ∈ R ↔ EpsteinModel.RelValid R χ) := by
  rintro ⟨χ, hχ⟩
  have h1 : EpsteinModel.RelValid {(.verum, .falsum)} χ :=
    (hχ {(.verum, .falsum)}).mp (Set.mem_singleton _)
  have h0 : EpsteinModel.RelValid ∅ χ :=
    (relValid_singleton_iff_empty (fun v ↦ verum_falsum_mem_omegaSet ⟨v, ∅⟩) χ).mp h1
  exact (hχ ∅).mpr h0

/-- The language $\mathrm{FOR}$ of generalised Epstein logic does not uniformly express Epstein
relations. -/
theorem not_expressesRelations : ¬ ExpressesRelations := by
  rw [expressesRelations_def]
  exact fun h ↦ not_exists_formula_expresses_verum_falsum (h .verum .falsum)

/-! ### Shared completeness infrastructure for extensions of $\mathcal{F}$ -/

private def pairSubst (φ ψ : EpsteinFormula) : EpsteinSubst :=
  EpsteinSubst.ofVar fun n ↦ match n with | 0 => φ | 1 => ψ | k => .var k

@[simp]
private lemma pairSubst_var_zero (φ ψ : EpsteinFormula) : pairSubst φ ψ (.var 0) = φ := rfl

@[simp]
private lemma pairSubst_var_one (φ ψ : EpsteinFormula) : pairSubst φ ψ (.var 1) = ψ := rfl

private lemma pairSubst_mem_of_isMCS {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    {α : EpsteinFormula} (hα : α ∈ Λ) (φ ψ : EpsteinFormula) :
    pairSubst φ ψ α ∈ Δ :=
  hMCS.epsteinExt_subset (epsteinExt_subst (subset_epsteinExt Λ hα) (pairSubst φ ψ))

private def symmCompRel (Δ : Set EpsteinFormula) : SetRel EpsteinFormula EpsteinFormula :=
  {p | .epsteinImp p.2 p.1 ∈ Δ}

@[simp]
private lemma mem_symmCompRel_iff {Δ : Set EpsteinFormula}
    {p : EpsteinFormula × EpsteinFormula} :
    p ∈ symmCompRel Δ ↔ .epsteinImp p.2 p.1 ∈ Δ := Iff.rfl

private def predNegCompRel (Δ : Set EpsteinFormula) : SetRel EpsteinFormula EpsteinFormula :=
  {p | .epsteinImp (.neg p.1) p.2 ∈ Δ}

@[simp]
private lemma mem_predNegCompRel_iff {Δ : Set EpsteinFormula}
    {p : EpsteinFormula × EpsteinFormula} :
    p ∈ predNegCompRel Δ ↔ .epsteinImp (.neg p.1) p.2 ∈ Δ := Iff.rfl

private lemma derivable_of_relEntails_of_mcs_witness {Λ : Set EpsteinFormula}
    {ℛ : Set (SetRel EpsteinFormula EpsteinFormula)}
    (hwit : ∀ Δ, IsMCS Λ Δ → ∃ R ∈ ℛ, syntacticRelMin Δ ⊆ R ∧ R ⊆ syntacticRelMax Δ)
    {Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hent : EpsteinModel.RelEntails ℛ Γ φ) :
    Derivable Λ Γ φ := by
  by_contra hnd
  obtain ⟨Δ, hsub, hMCS⟩ := exists_isMCS_superset (isConsistent_insert_neg_iff.mpr hnd)
  obtain ⟨R, hR, hmin, hmax⟩ := hwit Δ hMCS
  let M : EpsteinModel := ⟨syntacticVal Δ, R⟩
  have hMΔ : M.SatisfiesSet Δ :=
    (satisfiesSet_iff_mem_syntacticSSet hMCS M).mpr
      (mem_syntacticSSet_iff.mpr ⟨rfl, hmin, hmax⟩)
  have hMΓ : M.SatisfiesSet Γ :=
    EpsteinModel.satisfiesSet_mono ((Set.subset_insert _ _).trans hsub) hMΔ
  have hsatφ : M.Satisfies φ := EpsteinModel.relEntails_iff.mp hent M hR hMΓ
  have hsatnφ : M.Satisfies (.neg φ) :=
    EpsteinModel.satisfiesSet_iff.mp hMΔ (.neg φ) (hsub (Set.mem_insert (.neg φ) Γ))
  exact (EpsteinModel.satisfies_neg M φ).mp hsatnφ hsatφ

/-! ### Logic $\mathsf{F}S$ of symmetric Epstein relations -/

/-- Symmetry axiom $(s)$: $(p_0 \looparrowright p_1) \to ((p_1 \looparrowright p_0) \lor
\neg (p_1 \to p_0))$. -/
def axiomSymm : EpsteinFormula :=
  .imp (.epsteinImp (.var 0) (.var 1))
    (.or (.epsteinImp (.var 1) (.var 0)) (.neg (.imp (.var 1) (.var 0))))

/-- Definitional expansion of `axiomSymm`. -/
theorem axiomSymm_def :
    axiomSymm = .imp (.epsteinImp (.var 0) (.var 1))
      (.or (.epsteinImp (.var 1) (.var 0)) (.neg (.imp (.var 1) (.var 0)))) := rfl

/-- Set of theorems of the axiomatic system $\mathsf{F}S := \mathcal{F}\{s\}$. -/
def epsteinFS : Set EpsteinFormula := epsteinExt {axiomSymm}

/-- Definitional expansion of `epsteinFS`. -/
theorem epsteinFS_def : epsteinFS = epsteinExt {axiomSymm} := rfl

/-- Bundled Epstein logic $\mathsf{F}S$ generated by `axiomSymm`. -/
def logicFS : EpsteinLogic := EpsteinLogic.extOf {axiomSymm}

/-- Definitional expansion of `logicFS`. -/
theorem logicFS_def : logicFS = EpsteinLogic.extOf {axiomSymm} := rfl

@[simp]
theorem coe_logicFS : ((logicFS : EpsteinLogic) : Set EpsteinFormula) = epsteinFS := by
  rw [logicFS_def, epsteinFS_def, EpsteinLogic.coe_extOf]

@[simp]
theorem mem_logicFS_iff {φ : EpsteinFormula} : φ ∈ logicFS ↔ φ ∈ epsteinFS := by
  rw [← SetLike.mem_coe, coe_logicFS]

private lemma relClassValid_symmRelClass_subst_axiomSymm (σ : EpsteinSubst) :
    EpsteinModel.RelClassValid symmRelClass (σ axiomSymm) := by
  rw [EpsteinModel.relClassValid_iff]
  intro R hR
  rw [mem_symmRelClass_iff] at hR
  rw [EpsteinModel.relValid_iff]
  intro v
  rw [axiomSymm_def]
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_epsteinImp, EpsteinSubst.map_or,
    EpsteinSubst.map_neg, EpsteinModel.satisfies_imp, EpsteinModel.satisfies_epsteinImp,
    EpsteinModel.satisfies_or, EpsteinModel.satisfies_neg]
  rintro ⟨_, hrel⟩
  have hsymm : (σ (.var 1), σ (.var 0)) ∈ R := hR.symm _ _ hrel
  by_cases himp :
      (⟨v, R⟩ : EpsteinModel).Satisfies (σ (.var 1)) →
        (⟨v, R⟩ : EpsteinModel).Satisfies (σ (.var 0))
  · exact Or.inl ⟨himp, hsymm⟩
  · exact Or.inr himp

/-- Weak soundness of $\mathsf{F}S$ with respect to the class $\mathcal{R}^s$ of symmetric Epstein
relations. -/
theorem relClassValid_symmRelClass_of_mem_epsteinFS {φ : EpsteinFormula} (h : φ ∈ epsteinFS) :
    EpsteinModel.RelClassValid symmRelClass φ := by
  rw [epsteinFS_def] at h
  refine relClassValid_epsteinExt (fun ψ hψ σ ↦ ?_) h
  rw [Set.mem_singleton_iff] at hψ
  rw [hψ]
  exact relClassValid_symmRelClass_subst_axiomSymm σ

/-- Strong soundness of $\mathsf{F}S$ with respect to $\mathcal{R}^s$: if
$\Gamma \vdash_{\mathsf{F}S} \varphi$, then $\Gamma \vDash_{\mathcal{R}^s} \varphi$. -/
theorem relEntails_symmRelClass_of_derivable {Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (h : Derivable {axiomSymm} Γ φ) : EpsteinModel.RelEntails symmRelClass Γ φ := by
  refine relEntails_of_derivable (fun R hR ↦ EpsteinModel.relValidSet_iff.mpr ?_) h
  rintro _ ⟨ψ, hψ, σ, rfl⟩
  rw [Set.mem_singleton_iff] at hψ
  rw [hψ]
  exact EpsteinModel.relClassValid_iff.mp (relClassValid_symmRelClass_subst_axiomSymm σ) R hR

private lemma mcs_symm_step {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    (hs : axiomSymm ∈ Λ) {φ ψ : EpsteinFormula} (h : .epsteinImp φ ψ ∈ Δ) :
    .epsteinImp ψ φ ∈ Δ ∨ .imp ψ φ ∉ Δ := by
  have hax := pairSubst_mem_of_isMCS hMCS hs φ ψ
  rw [axiomSymm_def] at hax
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_epsteinImp, EpsteinSubst.map_or,
    EpsteinSubst.map_neg, pairSubst_var_zero, pairSubst_var_one] at hax
  have hor := hMCS.mp_mem h hax
  rwa [hMCS.or_mem_iff, hMCS.neg_mem_iff] at hor

private lemma symmCompRel_subset_syntacticRelMax {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    (hs : axiomSymm ∈ Λ) : symmCompRel Δ ⊆ syntacticRelMax Δ := by
  rintro ⟨φ, ψ⟩ h
  rw [mem_symmCompRel_iff] at h
  exact mem_syntacticRelMax_iff.mpr (mcs_symm_step hMCS hs h)

/-- Strong completeness of $\mathsf{F}S$ with respect to $\mathcal{R}^s$: if
$\Gamma \vDash_{\mathcal{R}^s} \varphi$, then $\Gamma \vdash_{\mathsf{F}S} \varphi$. -/
theorem derivable_axiomSymm_of_relEntails_symmRelClass {Γ : Set EpsteinFormula}
    {φ : EpsteinFormula} (h : EpsteinModel.RelEntails symmRelClass Γ φ) :
    Derivable {axiomSymm} Γ φ := by
  refine derivable_of_relEntails_of_mcs_witness (fun Δ hMCS ↦ ?_) h
  refine ⟨syntacticRelMin Δ ∪ symmCompRel Δ, ?_, Set.subset_union_left,
    Set.union_subset (syntacticRelMin_subset_syntacticRelMax Δ)
      (symmCompRel_subset_syntacticRelMax hMCS (Set.mem_singleton _))⟩
  rw [mem_symmRelClass_iff]
  refine ⟨fun φ ψ hrel ↦ ?_⟩
  rcases hrel with hmin | hcomp
  · exact Or.inr (mem_syntacticRelMin_iff.mp hmin)
  · exact Or.inl (mem_symmCompRel_iff.mp hcomp)

/-- Strong adequacy (soundness and completeness) of $\mathsf{F}S$ with respect to the class
$\mathcal{R}^s$ of symmetric Epstein relations. -/
theorem derivable_axiomSymm_iff_relEntails_symmRelClass (Γ : Set EpsteinFormula)
    (φ : EpsteinFormula) :
    Derivable {axiomSymm} Γ φ ↔ EpsteinModel.RelEntails symmRelClass Γ φ :=
  ⟨relEntails_symmRelClass_of_derivable, derivable_axiomSymm_of_relEntails_symmRelClass⟩

/-- Weak soundness and completeness of $\mathsf{F}S$ with respect to $\mathcal{R}^s$: a formula
belongs to $\mathsf{F}S$ if and only if it is valid on all symmetric Epstein relations. -/
theorem mem_epsteinFS_iff_relClassValid_symmRelClass (φ : EpsteinFormula) :
    φ ∈ epsteinFS ↔ EpsteinModel.RelClassValid symmRelClass φ := by
  rw [epsteinFS_def, ← derivable_empty_iff, derivable_axiomSymm_iff_relEntails_symmRelClass,
    EpsteinModel.relEntails_empty_premises]

/-! ### Logic $\mathsf{F}N$ of predecessor-negation-eliminating Epstein relations -/

/-- First predecessor-negation elimination axiom $(n1)$:
$(\neg p_0 \looparrowright p_1) \to ((p_0 \looparrowright p_1) \lor \neg (p_0 \to p_1))$. -/
def axiomPredNeg1 : EpsteinFormula :=
  .imp (.epsteinImp (.neg (.var 0)) (.var 1))
    (.or (.epsteinImp (.var 0) (.var 1)) (.neg (.imp (.var 0) (.var 1))))

/-- Definitional expansion of `axiomPredNeg1`. -/
theorem axiomPredNeg1_def :
    axiomPredNeg1 = .imp (.epsteinImp (.neg (.var 0)) (.var 1))
      (.or (.epsteinImp (.var 0) (.var 1)) (.neg (.imp (.var 0) (.var 1)))) := rfl

/-- Second predecessor-negation elimination axiom $(n2)$:
$((\neg \neg p_0 \looparrowright p_1) \land \neg (\neg p_0 \to p_1)) \to
(p_0 \looparrowright p_1)$. -/
def axiomPredNeg2 : EpsteinFormula :=
  .imp (.and (.epsteinImp (.neg (.neg (.var 0))) (.var 1)) (.neg (.imp (.neg (.var 0)) (.var 1))))
    (.epsteinImp (.var 0) (.var 1))

/-- Definitional expansion of `axiomPredNeg2`. -/
theorem axiomPredNeg2_def :
    axiomPredNeg2 = .imp
      (.and (.epsteinImp (.neg (.neg (.var 0))) (.var 1)) (.neg (.imp (.neg (.var 0)) (.var 1))))
      (.epsteinImp (.var 0) (.var 1)) := rfl

/-- Generating axiom set $N = \{n1, n2\}$ for the logic $\mathsf{F}N$. -/
def axiomsN : Set EpsteinFormula := {axiomPredNeg1, axiomPredNeg2}

/-- Definitional expansion of `axiomsN`. -/
theorem axiomsN_def : axiomsN = {axiomPredNeg1, axiomPredNeg2} := rfl

/-- Set of theorems of the axiomatic system $\mathsf{F}N := \mathcal{F}N$. -/
def epsteinFN : Set EpsteinFormula := epsteinExt axiomsN

/-- Definitional expansion of `epsteinFN`. -/
theorem epsteinFN_def : epsteinFN = epsteinExt axiomsN := rfl

/-- Bundled Epstein logic $\mathsf{F}N$ generated by `axiomsN`. -/
def logicFN : EpsteinLogic := EpsteinLogic.extOf axiomsN

/-- Definitional expansion of `logicFN`. -/
theorem logicFN_def : logicFN = EpsteinLogic.extOf axiomsN := rfl

@[simp]
theorem coe_logicFN : ((logicFN : EpsteinLogic) : Set EpsteinFormula) = epsteinFN := by
  rw [logicFN_def, epsteinFN_def, EpsteinLogic.coe_extOf]

@[simp]
theorem mem_logicFN_iff {φ : EpsteinFormula} : φ ∈ logicFN ↔ φ ∈ epsteinFN := by
  rw [← SetLike.mem_coe, coe_logicFN]

private lemma relClassValid_predNegRelClass_subst_n1 (σ : EpsteinSubst) :
    EpsteinModel.RelClassValid predNegRelClass (σ axiomPredNeg1) := by
  rw [EpsteinModel.relClassValid_iff]
  intro R hR
  rw [mem_predNegRelClass_iff, isPredNegElim_iff] at hR
  rw [EpsteinModel.relValid_iff]
  intro v
  rw [axiomPredNeg1_def]
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_epsteinImp, EpsteinSubst.map_neg,
    EpsteinSubst.map_or, EpsteinModel.satisfies_imp, EpsteinModel.satisfies_epsteinImp,
    EpsteinModel.satisfies_or, EpsteinModel.satisfies_neg]
  rintro ⟨_, hrel⟩
  have hpred : (σ (.var 0), σ (.var 1)) ∈ R := hR _ _ hrel
  by_cases himp :
      (⟨v, R⟩ : EpsteinModel).Satisfies (σ (.var 0)) →
        (⟨v, R⟩ : EpsteinModel).Satisfies (σ (.var 1))
  · exact Or.inl ⟨himp, hpred⟩
  · exact Or.inr himp

private lemma relClassValid_predNegRelClass_subst_n2 (σ : EpsteinSubst) :
    EpsteinModel.RelClassValid predNegRelClass (σ axiomPredNeg2) := by
  rw [EpsteinModel.relClassValid_iff]
  intro R hR
  rw [mem_predNegRelClass_iff, isPredNegElim_iff] at hR
  rw [EpsteinModel.relValid_iff]
  intro v
  rw [axiomPredNeg2_def]
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_and, EpsteinSubst.map_epsteinImp,
    EpsteinSubst.map_neg, EpsteinModel.satisfies_imp, EpsteinModel.satisfies_and,
    EpsteinModel.satisfies_epsteinImp, EpsteinModel.satisfies_neg]
  rintro ⟨⟨_, hrel⟩, hnotimp⟩
  have hpred : (σ (.var 0), σ (.var 1)) ∈ R := hR _ _ (hR _ _ hrel)
  have hnφ : ¬ (⟨v, R⟩ : EpsteinModel).Satisfies (σ (.var 0)) :=
    fun hφ ↦ hnotimp fun hn ↦ False.elim (hn hφ)
  exact ⟨fun hφ ↦ False.elim (hnφ hφ), hpred⟩

private lemma relClassValid_predNegRelClass_axiomsN {ψ : EpsteinFormula} (hψ : ψ ∈ axiomsN)
    (σ : EpsteinSubst) : EpsteinModel.RelClassValid predNegRelClass (σ ψ) := by
  rw [axiomsN_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
  rcases hψ with rfl | rfl
  · exact relClassValid_predNegRelClass_subst_n1 σ
  · exact relClassValid_predNegRelClass_subst_n2 σ

/-- Weak soundness of $\mathsf{F}N$ with respect to the class $\mathcal{R}^n$ of Epstein relations
satisfying predecessor-negation elimination. -/
theorem relClassValid_predNegRelClass_of_mem_epsteinFN {φ : EpsteinFormula} (h : φ ∈ epsteinFN) :
    EpsteinModel.RelClassValid predNegRelClass φ := by
  rw [epsteinFN_def] at h
  exact relClassValid_epsteinExt (fun _ hψ σ ↦ relClassValid_predNegRelClass_axiomsN hψ σ) h

/-- Strong soundness of $\mathsf{F}N$ with respect to $\mathcal{R}^n$: if
$\Gamma \vdash_{\mathsf{F}N} \varphi$, then $\Gamma \vDash_{\mathcal{R}^n} \varphi$. -/
theorem relEntails_predNegRelClass_of_derivable {Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (h : Derivable axiomsN Γ φ) : EpsteinModel.RelEntails predNegRelClass Γ φ := by
  refine relEntails_of_derivable (fun R hR ↦ EpsteinModel.relValidSet_iff.mpr ?_) h
  rintro _ ⟨ψ, hψ, σ, rfl⟩
  exact EpsteinModel.relClassValid_iff.mp (relClassValid_predNegRelClass_axiomsN hψ σ) R hR

private lemma mcs_n1_step {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    (hn1 : axiomPredNeg1 ∈ Λ) {φ ψ : EpsteinFormula} (h : .epsteinImp (.neg φ) ψ ∈ Δ) :
    .epsteinImp φ ψ ∈ Δ ∨ .imp φ ψ ∉ Δ := by
  have hax := pairSubst_mem_of_isMCS hMCS hn1 φ ψ
  rw [axiomPredNeg1_def] at hax
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_epsteinImp, EpsteinSubst.map_neg,
    EpsteinSubst.map_or, pairSubst_var_zero, pairSubst_var_one] at hax
  have hor := hMCS.mp_mem h hax
  rwa [hMCS.or_mem_iff, hMCS.neg_mem_iff] at hor

private lemma mcs_n2_step {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    (hn2 : axiomPredNeg2 ∈ Λ) {φ ψ : EpsteinFormula}
    (h1 : .epsteinImp (.neg (.neg φ)) ψ ∈ Δ) (h2 : .imp (.neg φ) ψ ∉ Δ) :
    .epsteinImp φ ψ ∈ Δ := by
  have hax := pairSubst_mem_of_isMCS hMCS hn2 φ ψ
  rw [axiomPredNeg2_def] at hax
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_and, EpsteinSubst.map_epsteinImp,
    EpsteinSubst.map_neg, pairSubst_var_zero, pairSubst_var_one] at hax
  have hand : .and (.epsteinImp (.neg (.neg φ)) ψ) (.neg (.imp (.neg φ) ψ)) ∈ Δ :=
    hMCS.and_mem_iff.mpr ⟨h1, hMCS.neg_mem_iff.mpr h2⟩
  exact hMCS.mp_mem hand hax

private lemma predNegCompRel_subset_syntacticRelMax {Λ Δ : Set EpsteinFormula}
    (hMCS : IsMCS Λ Δ) (hn1 : axiomPredNeg1 ∈ Λ) :
    predNegCompRel Δ ⊆ syntacticRelMax Δ := by
  rintro ⟨φ, ψ⟩ h
  rw [mem_predNegCompRel_iff] at h
  exact mem_syntacticRelMax_iff.mpr (mcs_n1_step hMCS hn1 h)

private lemma predNeg_double_step {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    (hn1 : axiomPredNeg1 ∈ Λ) (hn2 : axiomPredNeg2 ∈ Λ) {φ ψ : EpsteinFormula}
    (h : (.neg φ, ψ) ∈ predNegCompRel Δ) :
    (φ, ψ) ∈ syntacticRelMin Δ ∪ predNegCompRel Δ := by
  rw [mem_predNegCompRel_iff] at h
  rcases mcs_n1_step hMCS hn1 h with hneg | hnimp
  · exact Or.inr hneg
  · exact Or.inl (mcs_n2_step hMCS hn2 h hnimp)

/-- Strong completeness of $\mathsf{F}N$ with respect to $\mathcal{R}^n$: if
$\Gamma \vDash_{\mathcal{R}^n} \varphi$, then $\Gamma \vdash_{\mathsf{F}N} \varphi$. -/
theorem derivable_axiomsN_of_relEntails_predNegRelClass {Γ : Set EpsteinFormula}
    {φ : EpsteinFormula} (h : EpsteinModel.RelEntails predNegRelClass Γ φ) :
    Derivable axiomsN Γ φ := by
  have hn1 : axiomPredNeg1 ∈ axiomsN := by simp [axiomsN_def]
  have hn2 : axiomPredNeg2 ∈ axiomsN := by simp [axiomsN_def]
  refine derivable_of_relEntails_of_mcs_witness (fun Δ hMCS ↦ ?_) h
  refine ⟨syntacticRelMin Δ ∪ predNegCompRel Δ, ?_, Set.subset_union_left,
    Set.union_subset (syntacticRelMin_subset_syntacticRelMax Δ)
      (predNegCompRel_subset_syntacticRelMax hMCS hn1)⟩
  rw [mem_predNegRelClass_iff, isPredNegElim_iff]
  intro ψ χ hrel
  rcases hrel with hmin | hcomp
  · exact Or.inr (mem_syntacticRelMin_iff.mp hmin)
  · exact predNeg_double_step hMCS hn1 hn2 hcomp

/-- Strong adequacy (soundness and completeness) of $\mathsf{F}N$ with respect to the class
$\mathcal{R}^n$ of predecessor-negation-eliminating Epstein relations. -/
theorem derivable_axiomsN_iff_relEntails_predNegRelClass (Γ : Set EpsteinFormula)
    (φ : EpsteinFormula) :
    Derivable axiomsN Γ φ ↔ EpsteinModel.RelEntails predNegRelClass Γ φ :=
  ⟨relEntails_predNegRelClass_of_derivable, derivable_axiomsN_of_relEntails_predNegRelClass⟩

/-- Weak soundness and completeness of $\mathsf{F}N$ with respect to $\mathcal{R}^n$: a formula
belongs to $\mathsf{F}N$ if and only if it is valid on all relations in $\mathcal{R}^n$. -/
theorem mem_epsteinFN_iff_relClassValid_predNegRelClass (φ : EpsteinFormula) :
    φ ∈ epsteinFN ↔ EpsteinModel.RelClassValid predNegRelClass φ := by
  rw [epsteinFN_def, ← derivable_empty_iff, derivable_axiomsN_iff_relEntails_predNegRelClass,
    EpsteinModel.relEntails_empty_premises]

/-! ### Logic $\mathsf{F}SN$ of $\mathcal{R}^{sn}$ and non-additivity -/

/-- Interaction axiom $(sn)$:
$(\neg (p_0 \to p_1) \land (\neg p_0 \looparrowright p_1)) \to (p_1 \looparrowright p_0)$. -/
def axiomSymmPredNeg : EpsteinFormula :=
  .imp (.and (.neg (.imp (.var 0) (.var 1))) (.epsteinImp (.neg (.var 0)) (.var 1)))
    (.epsteinImp (.var 1) (.var 0))

/-- Definitional expansion of `axiomSymmPredNeg`. -/
theorem axiomSymmPredNeg_def :
    axiomSymmPredNeg = .imp
      (.and (.neg (.imp (.var 0) (.var 1))) (.epsteinImp (.neg (.var 0)) (.var 1)))
      (.epsteinImp (.var 1) (.var 0)) := rfl

/-- Interaction axiom $(ns)$:
$(\neg (\neg p_0 \to p_1) \land (p_1 \looparrowright \neg p_0)) \to (p_0 \looparrowright p_1)$. -/
def axiomPredNegSymm : EpsteinFormula :=
  .imp (.and (.neg (.imp (.neg (.var 0)) (.var 1))) (.epsteinImp (.var 1) (.neg (.var 0))))
    (.epsteinImp (.var 0) (.var 1))

/-- Definitional expansion of `axiomPredNegSymm`. -/
theorem axiomPredNegSymm_def :
    axiomPredNegSymm = .imp
      (.and (.neg (.imp (.neg (.var 0)) (.var 1))) (.epsteinImp (.var 1) (.neg (.var 0))))
      (.epsteinImp (.var 0) (.var 1)) := rfl

/-- Generating five-axiom set $\{s, n1, n2, sn, ns\}$ for the logic $\mathsf{F}SN$. -/
def axiomsSN : Set EpsteinFormula :=
  {axiomSymm, axiomPredNeg1, axiomPredNeg2, axiomSymmPredNeg, axiomPredNegSymm}

/-- Definitional expansion of `axiomsSN`. -/
theorem axiomsSN_def :
    axiomsSN = {axiomSymm, axiomPredNeg1, axiomPredNeg2, axiomSymmPredNeg, axiomPredNegSymm} := rfl

/-- Set of theorems of the axiomatic system $\mathsf{F}SN$. -/
def epsteinFSN : Set EpsteinFormula := epsteinExt axiomsSN

/-- Definitional expansion of `epsteinFSN`. -/
theorem epsteinFSN_def : epsteinFSN = epsteinExt axiomsSN := rfl

/-- Bundled Epstein logic $\mathsf{F}SN$ generated by `axiomsSN`. -/
def logicFSN : EpsteinLogic := EpsteinLogic.extOf axiomsSN

/-- Definitional expansion of `logicFSN`. -/
theorem logicFSN_def : logicFSN = EpsteinLogic.extOf axiomsSN := rfl

@[simp]
theorem coe_logicFSN : ((logicFSN : EpsteinLogic) : Set EpsteinFormula) = epsteinFSN := by
  rw [logicFSN_def, epsteinFSN_def, EpsteinLogic.coe_extOf]

@[simp]
theorem mem_logicFSN_iff {φ : EpsteinFormula} : φ ∈ logicFSN ↔ φ ∈ epsteinFSN := by
  rw [← SetLike.mem_coe, coe_logicFSN]

private lemma relClassValid_symmPredNegRelClass_subst_sn (σ : EpsteinSubst) :
    EpsteinModel.RelClassValid symmPredNegRelClass (σ axiomSymmPredNeg) := by
  rw [EpsteinModel.relClassValid_iff]
  intro R hR
  rw [mem_symmPredNegRelClass_iff] at hR
  rcases hR with ⟨hS, hN⟩
  rw [isPredNegElim_iff] at hN
  rw [EpsteinModel.relValid_iff]
  intro v
  rw [axiomSymmPredNeg_def]
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_and, EpsteinSubst.map_neg,
    EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_imp, EpsteinModel.satisfies_and,
    EpsteinModel.satisfies_neg, EpsteinModel.satisfies_epsteinImp]
  rintro ⟨hnotimp, _, hrel⟩
  have hφ : (⟨v, R⟩ : EpsteinModel).Satisfies (σ (.var 0)) :=
    Classical.byContradiction fun hnφ ↦ hnotimp fun hφ ↦ False.elim (hnφ hφ)
  exact ⟨fun _ ↦ hφ, hS.symm _ _ (hN _ _ hrel)⟩

private lemma relClassValid_symmPredNegRelClass_subst_ns (σ : EpsteinSubst) :
    EpsteinModel.RelClassValid symmPredNegRelClass (σ axiomPredNegSymm) := by
  rw [EpsteinModel.relClassValid_iff]
  intro R hR
  rw [mem_symmPredNegRelClass_iff] at hR
  rcases hR with ⟨hS, hN⟩
  rw [isPredNegElim_iff] at hN
  rw [EpsteinModel.relValid_iff]
  intro v
  rw [axiomPredNegSymm_def]
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_and, EpsteinSubst.map_neg,
    EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_imp, EpsteinModel.satisfies_and,
    EpsteinModel.satisfies_neg, EpsteinModel.satisfies_epsteinImp]
  rintro ⟨hnotimp, _, hrel⟩
  have hnφ : ¬ (⟨v, R⟩ : EpsteinModel).Satisfies (σ (.var 0)) :=
    fun hφ ↦ hnotimp fun hn ↦ False.elim (hn hφ)
  exact ⟨fun hφ ↦ False.elim (hnφ hφ), hN _ _ (hS.symm _ _ hrel)⟩

private lemma relClassValid_symmPredNegRelClass_axiomsSN {ψ : EpsteinFormula}
    (hψ : ψ ∈ axiomsSN) (σ : EpsteinSubst) :
    EpsteinModel.RelClassValid symmPredNegRelClass (σ ψ) := by
  rw [axiomsSN_def] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl
  · exact fun R hR ↦
      EpsteinModel.relClassValid_iff.mp (relClassValid_symmRelClass_subst_axiomSymm σ) R hR.1
  · exact fun R hR ↦
      EpsteinModel.relClassValid_iff.mp (relClassValid_predNegRelClass_subst_n1 σ) R hR.2
  · exact fun R hR ↦
      EpsteinModel.relClassValid_iff.mp (relClassValid_predNegRelClass_subst_n2 σ) R hR.2
  · exact relClassValid_symmPredNegRelClass_subst_sn σ
  · exact relClassValid_symmPredNegRelClass_subst_ns σ

/-- Weak soundness of $\mathsf{F}SN$ with respect to $\mathcal{R}^{sn}$. -/
theorem relClassValid_symmPredNegRelClass_of_mem_epsteinFSN {φ : EpsteinFormula}
    (h : φ ∈ epsteinFSN) : EpsteinModel.RelClassValid symmPredNegRelClass φ := by
  rw [epsteinFSN_def] at h
  exact relClassValid_epsteinExt
    (fun _ hψ σ ↦ relClassValid_symmPredNegRelClass_axiomsSN hψ σ) h

/-- Strong soundness of $\mathsf{F}SN$ with respect to $\mathcal{R}^{sn}$: if
$\Gamma \vdash_{\mathsf{F}SN} \varphi$, then $\Gamma \vDash_{\mathcal{R}^{sn}} \varphi$. -/
theorem relEntails_symmPredNegRelClass_of_derivable {Γ : Set EpsteinFormula}
    {φ : EpsteinFormula} (h : Derivable axiomsSN Γ φ) :
    EpsteinModel.RelEntails symmPredNegRelClass Γ φ := by
  refine relEntails_of_derivable (fun R hR ↦ EpsteinModel.relValidSet_iff.mpr ?_) h
  rintro _ ⟨ψ, hψ, σ, rfl⟩
  exact EpsteinModel.relClassValid_iff.mp
    (relClassValid_symmPredNegRelClass_axiomsSN hψ σ) R hR

private lemma mcs_sn_step {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    (hsn : axiomSymmPredNeg ∈ Λ) {φ ψ : EpsteinFormula}
    (h1 : .imp φ ψ ∉ Δ) (h2 : .epsteinImp (.neg φ) ψ ∈ Δ) :
    .epsteinImp ψ φ ∈ Δ := by
  have hax := pairSubst_mem_of_isMCS hMCS hsn φ ψ
  rw [axiomSymmPredNeg_def] at hax
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_and, EpsteinSubst.map_neg,
    EpsteinSubst.map_epsteinImp, pairSubst_var_zero, pairSubst_var_one] at hax
  have hand : .and (.neg (.imp φ ψ)) (.epsteinImp (.neg φ) ψ) ∈ Δ :=
    hMCS.and_mem_iff.mpr ⟨hMCS.neg_mem_iff.mpr h1, h2⟩
  exact hMCS.mp_mem hand hax

private lemma mcs_ns_step {Λ Δ : Set EpsteinFormula} (hMCS : IsMCS Λ Δ)
    (hns : axiomPredNegSymm ∈ Λ) {φ ψ : EpsteinFormula}
    (h1 : .imp (.neg φ) ψ ∉ Δ) (h2 : .epsteinImp ψ (.neg φ) ∈ Δ) :
    .epsteinImp φ ψ ∈ Δ := by
  have hax := pairSubst_mem_of_isMCS hMCS hns φ ψ
  rw [axiomPredNegSymm_def] at hax
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_and, EpsteinSubst.map_neg,
    EpsteinSubst.map_epsteinImp, pairSubst_var_zero, pairSubst_var_one] at hax
  have hand : .and (.neg (.imp (.neg φ) ψ)) (.epsteinImp ψ (.neg φ)) ∈ Δ :=
    hMCS.and_mem_iff.mpr ⟨hMCS.neg_mem_iff.mpr h1, h2⟩
  exact hMCS.mp_mem hand hax

/-- Strong completeness of $\mathsf{F}SN$ with respect to $\mathcal{R}^{sn}$: if
$\Gamma \vDash_{\mathcal{R}^{sn}} \varphi$, then $\Gamma \vdash_{\mathsf{F}SN} \varphi$. -/
theorem derivable_axiomsSN_of_relEntails_symmPredNegRelClass {Γ : Set EpsteinFormula}
    {φ : EpsteinFormula} (h : EpsteinModel.RelEntails symmPredNegRelClass Γ φ) :
    Derivable axiomsSN Γ φ := by
  have hs : axiomSymm ∈ axiomsSN := by simp [axiomsSN_def]
  have hn1 : axiomPredNeg1 ∈ axiomsSN := by simp [axiomsSN_def]
  have hn2 : axiomPredNeg2 ∈ axiomsSN := by simp [axiomsSN_def]
  have hsn : axiomSymmPredNeg ∈ axiomsSN := by simp [axiomsSN_def]
  have hns : axiomPredNegSymm ∈ axiomsSN := by simp [axiomsSN_def]
  refine derivable_of_relEntails_of_mcs_witness (fun Δ hMCS ↦ ?_) h
  refine ⟨syntacticRelMin Δ ∪ symmCompRel Δ ∪ predNegCompRel Δ, ?_,
    Set.subset_union_left.trans Set.subset_union_left,
    Set.union_subset
      (Set.union_subset (syntacticRelMin_subset_syntacticRelMax Δ)
        (symmCompRel_subset_syntacticRelMax hMCS hs))
      (predNegCompRel_subset_syntacticRelMax hMCS hn1)⟩
  rw [mem_symmPredNegRelClass_iff]
  refine ⟨⟨fun ψ χ hrel ↦ ?_⟩, isPredNegElim_iff.mpr fun ψ χ hrel ↦ ?_⟩
  · rcases hrel with (hmin | hS) | hN
    · exact Or.inl (Or.inr (mem_syntacticRelMin_iff.mp hmin))
    · exact Or.inl (Or.inl (mem_symmCompRel_iff.mp hS))
    · rw [mem_predNegCompRel_iff] at hN
      rcases mcs_n1_step hMCS hn1 hN with he | hnimp
      · exact Or.inl (Or.inr he)
      · exact Or.inl (Or.inl (mcs_sn_step hMCS hsn hnimp hN))
  · rcases hrel with (hmin | hS) | hN
    · exact Or.inr (mem_syntacticRelMin_iff.mp hmin)
    · rw [mem_symmCompRel_iff] at hS
      rcases mcs_symm_step hMCS hs hS with he | hnimp
      · exact Or.inr he
      · exact Or.inl (Or.inl (mcs_ns_step hMCS hns hnimp hS))
    · rcases predNeg_double_step hMCS hn1 hn2 hN with hmin | hcomp
      · exact Or.inl (Or.inl hmin)
      · exact Or.inr hcomp

/-- Strong adequacy (soundness and completeness) of $\mathsf{F}SN$ with respect to
$\mathcal{R}^{sn} = \mathcal{R}^s \cap \mathcal{R}^n$. -/
theorem derivable_axiomsSN_iff_relEntails_symmPredNegRelClass (Γ : Set EpsteinFormula)
    (φ : EpsteinFormula) :
    Derivable axiomsSN Γ φ ↔ EpsteinModel.RelEntails symmPredNegRelClass Γ φ :=
  ⟨relEntails_symmPredNegRelClass_of_derivable,
    derivable_axiomsSN_of_relEntails_symmPredNegRelClass⟩

/-- Weak soundness and completeness of $\mathsf{F}SN$ with respect to $\mathcal{R}^{sn}$: a formula
belongs to $\mathsf{F}SN$ if and only if it is valid on all relations in $\mathcal{R}^{sn}$. -/
theorem mem_epsteinFSN_iff_relClassValid_symmPredNegRelClass (φ : EpsteinFormula) :
    φ ∈ epsteinFSN ↔ EpsteinModel.RelClassValid symmPredNegRelClass φ := by
  rw [epsteinFSN_def, ← derivable_empty_iff,
    derivable_axiomsSN_iff_relEntails_symmPredNegRelClass,
    EpsteinModel.relEntails_empty_premises]

private def sepModel : EpsteinModel where
  val n := n == 0
  rel := {(.neg (.var 0), .var 1), (.var 1, .neg (.var 0)), (.var 0, .var 1)}

private lemma sepModel_rel_mem_predNegRelClass : sepModel.rel ∈ predNegRelClass := by
  rw [mem_predNegRelClass_iff, isPredNegElim_iff]
  intro φ ψ h
  rcases h with h | h | h
  · injection h with h₁ h₂; injection h₁ with h₀; subst h₀ h₂; exact Or.inr (Or.inr rfl)
  · injection h with h₁ _; cases h₁
  · injection h with h₁ _; cases h₁

private lemma sepModel_satisfies_subst_axiomSymm (σ : EpsteinSubst) :
    sepModel.Satisfies (σ axiomSymm) := by
  rw [axiomSymm_def]
  simp only [EpsteinSubst.map_imp, EpsteinSubst.map_epsteinImp, EpsteinSubst.map_or,
    EpsteinSubst.map_neg, EpsteinModel.satisfies_imp, EpsteinModel.satisfies_epsteinImp,
    EpsteinModel.satisfies_or, EpsteinModel.satisfies_neg]
  rintro ⟨himp, hrel⟩
  rcases hrel with h | h | h
  · injection h with h₁ h₂; rw [h₁, h₂]
    by_cases h' : sepModel.Satisfies (.var 1) → sepModel.Satisfies (.neg (.var 0))
    · exact Or.inl ⟨h', Or.inr (Or.inl rfl)⟩
    · exact Or.inr h'
  · injection h with h₁ h₂; rw [h₁, h₂]
    by_cases h' : sepModel.Satisfies (.neg (.var 0)) → sepModel.Satisfies (.var 1)
    · exact Or.inl ⟨h', Or.inl rfl⟩
    · exact Or.inr h'
  · injection h with h₁ h₂; rw [h₁, h₂] at himp
    have h0 : sepModel.Satisfies (.var 0) := by simp [sepModel]
    have h1 : ¬ sepModel.Satisfies (.var 1) := by simp [sepModel]
    exact False.elim (h1 (himp h0))

private lemma sepModel_not_satisfies_axiomSymmPredNeg :
    ¬ sepModel.Satisfies axiomSymmPredNeg := by
  rw [axiomSymmPredNeg_def]
  simp [sepModel]

/-- The interaction axiom $(sn)$ is not derivable in the combined system
$\mathcal{F}(\{s\} \cup N)$ obtained merely by taking the union of the axioms of $\mathsf{F}S$ and
$\mathsf{F}N$. -/
theorem axiomSymmPredNeg_notMem_epsteinExt_symm_union_n :
    axiomSymmPredNeg ∉ epsteinExt ({axiomSymm} ∪ axiomsN) := by
  intro hmem
  have hd := (mem_epsteinExt_iff_derivable_substInstances _ _).mp hmem
  have hent := (derivable_empty_iff_entails _ _).mp hd
  refine sepModel_not_satisfies_axiomSymmPredNeg
    (EpsteinModel.entails_iff.mp hent sepModel (EpsteinModel.satisfiesSet_iff.mpr ?_))
  rintro _ ⟨ψ, hψ, σ, rfl⟩
  rcases hψ with hs | hn
  · rw [Set.mem_singleton_iff] at hs
    rw [hs]
    exact sepModel_satisfies_subst_axiomSymm σ
  · exact EpsteinModel.relClassValid_iff.mp
      (relClassValid_predNegRelClass_axiomsN hn σ) sepModel.rel sepModel_rel_mem_predNegRelClass
      sepModel.val

/-- The combined logic $\mathcal{F}(\{s\} \cup N)$ is a strict subset of $\mathsf{F}SN$. -/
theorem epsteinExt_symm_union_n_ssubset_epsteinFSN :
    epsteinExt ({axiomSymm} ∪ axiomsN) ⊂ epsteinFSN := by
  rw [epsteinFSN_def]
  refine ⟨epsteinExt_mono ?_, fun hsub ↦ axiomSymmPredNeg_notMem_epsteinExt_symm_union_n
    (hsub (subset_epsteinExt axiomsSN (by simp [axiomsSN_def])))⟩
  rintro φ (hs | hn)
  · rw [Set.mem_singleton_iff] at hs
    simp [hs, axiomsSN_def]
  · rw [axiomsN_def] at hn
    rcases hn with rfl | rfl <;> simp [axiomsSN_def]

/-- Combining the axiom sets of $\mathsf{F}S$ and $\mathsf{F}N$ does not suffice to axiomatize
$\mathcal{R}^{sn}$: $\mathcal{F}(\{s\} \cup N) \neq \mathsf{F}SN$. -/
theorem epsteinExt_symm_union_n_ne_epsteinFSN :
    epsteinExt ({axiomSymm} ∪ axiomsN) ≠ epsteinFSN :=
  epsteinExt_symm_union_n_ssubset_epsteinFSN.ne

end Papers.arxiv_2402_12931

end
