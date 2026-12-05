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

/-!
# Hilbert Calculi, Maximal Consistent Sets, and Syntactic $\mathsf{S}$-Sets for Epstein Logic

This module formalizes classical propositional tautologies in the Epstein language, the base
axiomatic calculus $\mathcal{F}$ and its extensions $\mathcal{F}\Lambda$, bundled Epstein logics,
Hilbert-style proofs and derivability, Lindenbaum's lemma and maximal consistent set properties,
the syntactic $\mathsf{S}$-set construction, and strong soundness and completeness of $\mathcal{F}$
with respect to all generalised Epstein models:

- `EpsteinFormula.IsBoolAssignment`, `EpsteinFormula.IsClassicalTautology`,
  `EpsteinFormula.cplSet`: truth-functional Boolean assignments on `EpsteinFormula` and the set
  $\mathsf{CPL}$ of classical tautologies in the Epstein language.
- `epsteinAxiomImp`, `epsteinAxiomAnd`, `epsteinExt`, `epsteinF`, `epsteinSingle`, `EpsteinLogic`:
  the two Epstein axioms $(p_0 \looparrowright p_1) \to (p_0 \to p_1)$ and
  $(p_0 \vartriangle p_1) \leftrightarrow (p_0 \looparrowright p_1) \land (p_0 \land p_1)$,
  least closures $\mathcal{F}\Lambda$ and $\mathcal{F} = \mathcal{F}\emptyset$ under uniform
  substitution and Modus Ponens, and the bundled structure `EpsteinLogic` of Epstein logics.
- `substInstances`, `IsHilbertProof`, `Derivable`, `MpClosure`: finite Hilbert-style proofs
  $\Sigma \vdash_{\mathcal{F}\Lambda} \varphi$, inductive Modus Ponens closure, finiteness, the
  deduction theorem, and the reduction
  $\varphi \in \mathcal{F}\Lambda \iff \{\sigma(\psi) : \psi \in \Lambda, \sigma \in
  \mathsf{Subst}\} \vdash \varphi$.
- `IsConsistent`, `IsMCS`, `exists_isMCS_superset`: $\mathcal{F}\Lambda$-consistency, maximal
  consistent sets, Lindenbaum's lemma, and boolean/Epstein closure properties of maximal consistent
  sets.
- `syntacticRelMin`, `syntacticRelMax`, `syntacticVal`, `syntacticSSet`, `canonicalModelMin`,
  `canonicalModelMax`: syntactic $\mathsf{S}$-sets $\mathsf{S}^{\Gamma}$ and canonical bounding
  models, proving $\mathsf{S}^{\mathsf{Th}(\mathfrak{M})} = \{\mathfrak{N} :
  \mathsf{Th}(\mathfrak{M}) = \mathsf{Th}(\mathfrak{N})\} = \mathsf{S}^{\mathfrak{M}}$ and
  $\{\mathfrak{M} : \mathfrak{M} \vDash \Sigma^+\} = \mathsf{S}^{\Sigma^+}$ for every
  $\mathcal{F}\Lambda$-maximal consistent set $\Sigma^+$.
- `relEntails_of_derivable`, `derivable_empty_iff_entails`, `mem_epsteinF_iff_valid`,
  `theory_isMCS_empty`: relation-class soundness for extensions $\mathcal{F}\Lambda$ and strong
  soundness and completeness $\Sigma \vdash \varphi \iff \Sigma \vDash \varphi$ of $\mathcal{F}$.

## Main declarations

- `EpsteinFormula.IsBoolAssignment`, `EpsteinFormula.IsClassicalTautology`,
  `EpsteinFormula.cplSet`, `EpsteinModel.satisfies_of_isClassicalTautology`: classical tautologies
  in $\mathrm{FOR}$ and their validity in all Epstein models.
- `epsteinAxiomImp`, `epsteinAxiomAnd`, `EpsteinExtClosure`, `epsteinExt`, `epsteinF`,
  `epsteinSingle`, `epsteinF_eq_sInf`, `epsteinExt_eq_sInf`, `EpsteinLogic`: axiomatic systems
  $\mathcal{F}$, $\mathcal{F}\Lambda$, $\mathcal{F}\varphi$, and bundled logics.
- `substInstances`, `IsHilbertProof`, `Derivable`, `MpClosure`, `derivable_empty_iff`,
  `derivable_iff_exists_finset`, `derivable_insert_iff`,
  `mem_epsteinExt_iff_derivable_substInstances`, `derivable_iff_base_derivable_substInstances`:
  Hilbert proofs, deduction theorem, compactness, and substitution-instance derivability.
- `IsConsistent`, `IsMCS`, `exists_isMCS_superset`, `IsMCS.derivable_iff_mem`,
  `IsMCS.mem_of_derivable_empty`, `IsMCS.neg_mem_iff`, `IsMCS.or_mem_iff`, `IsMCS.and_mem_iff`,
  `IsMCS.imp_mem_iff`, `IsMCS.iff_mem_iff`, `IsMCS.mem_of_mem_of_derivable_imp`: consistency,
  Lindenbaum's lemma, and maximal consistent set characterizations.
- `syntacticRelMin`, `syntacticRelMax`, `syntacticVal`, `syntacticSSet`, `canonicalModelMin`,
  `canonicalModelMax`, `syntacticSSet_theory_eq`, `syntacticSSet_theory_eq_sSet`,
  `satisfiesSet_iff_mem_syntacticSSet`, `setOf_satisfiesSet_eq_syntacticSSet`: syntactic
  $\mathsf{S}$-sets for model theories and maximal consistent sets.
- `relClassValid_epsteinExt`, `relEntails_of_derivable`, `derivable_empty_iff_entails`,
  `mem_epsteinF_iff_valid`, `theory_isMCS_empty`: general soundness and strong completeness of
  $\mathcal{F}$.

## Source correspondence

- `Epstein_semantics_krawczyk.tex`
  (Section 2, lines 116--125, and Section 5, line 178):
  `EpsteinFormula.cplSet`, `epsteinAxiomImp`, `epsteinAxiomAnd`, `epsteinF`, `epsteinExt`,
  `epsteinSingle`, `EpsteinLogic`, `substInstances`, `mem_epsteinExt_iff_derivable_substInstances`,
  `derivable_empty_iff_entails`, `mem_epsteinF_iff_valid`, `theory_isMCS_empty`.
- `Epstein_semantics_krawczyk.tex`
  (Definition 6.5, `\label{df S set}`):
  `syntacticRelMin`, `syntacticRelMax`, `syntacticVal`, `syntacticSSet`, `canonicalModelMin`,
  `canonicalModelMax`.
- `Epstein_semantics_krawczyk.tex`
  (Lemma 6.6, `\label{lm: S lemma}`):
  `syntacticSSet_theory_eq`, `syntacticSSet_theory_eq_sSet`.
- `Epstein_semantics_krawczyk.tex`
  (Definition 6.7, `\label{df: proof}`):
  `IsHilbertProof`, `Derivable`, `derivable_empty_iff`.
- `Epstein_semantics_krawczyk.tex`
  (Definition 6.8, line 365):
  `IsConsistent`, `IsMCS`.
- `Epstein_semantics_krawczyk.tex`
  (Lemma 6.9, `\label{lind}`):
  `exists_isMCS_superset`.
- `Epstein_semantics_krawczyk.tex`
  (Proposition 6.10, `\label{f: mcsfact}`):
  `IsMCS.mem_of_derivable_empty`, `IsMCS.neg_mem_iff`, `IsMCS.or_mem_iff`, `IsMCS.and_mem_iff`,
  `IsMCS.imp_mem_iff`, `IsMCS.iff_mem_iff`, `IsMCS.mem_of_mem_of_derivable_imp`.
- `Epstein_semantics_krawczyk.tex`
  (Proposition 6.11, `\label{f: canonical set}`):
  `satisfiesSet_iff_mem_syntacticSSet`, `setOf_satisfiesSet_eq_syntacticSSet`,
  `theory_eq_of_mem_syntacticSSet`.

## Formalization notes

- On line 360 (immediately after Definition 6.7), the source writes "Observe that
  $\emptyset \vdash_{\mathcal{F}\Lambda} \varphi$ means $\varphi \in \mathcal{F}$. By theses of
  $\mathcal{F}\Lambda$ we mean elements of $\mathcal{F}$", dropping the $\Lambda$ suffix in two
  places where $\mathcal{F}\Lambda$ is intended (since line 357 puts all of $\mathcal{F}\Lambda$
  into the base step of an $\mathcal{F}\Lambda$-proof). Similarly, line 369 writes "extended to
  $\mathcal{F}$-maximal consistent set ($\mathcal{F}\Lambda$-mcs)" where $\mathcal{F}\Lambda$ is
  intended. `derivable_empty_iff` and `exists_isMCS_superset` formalize the exact mathematical
  statements for arbitrary $\Lambda$ (`Derivable Λ ∅ φ ↔ φ ∈ epsteinExt Λ` and extension of any
  `IsConsistent Λ Σ` set to `IsMCS Λ Σ⁺`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12931

/-! ### Classical tautologies in the Epstein language (`cplSet`) -/

namespace EpsteinFormula

/-- A Boolean truth-value assignment on `EpsteinFormula` respecting the five classical connectives
($\neg, \lor, \land, \to, \leftrightarrow$) while treating propositional letters and Epstein
connectives ($\vartriangle, \looparrowright$) as truth-functional atoms. -/
structure IsBoolAssignment (b : EpsteinFormula → Bool) : Prop where
  /-- Truth-functional law for negation $\neg$. -/
  map_neg : ∀ φ, b (.neg φ) = !b φ
  /-- Truth-functional law for disjunction $\lor$. -/
  map_or : ∀ φ ψ, b (.or φ ψ) = (b φ || b ψ)
  /-- Truth-functional law for conjunction $\land$. -/
  map_and : ∀ φ ψ, b (.and φ ψ) = (b φ && b ψ)
  /-- Truth-functional law for material implication $\to$. -/
  map_imp : ∀ φ ψ, b (.imp φ ψ) = (!b φ || b ψ)
  /-- Truth-functional law for biconditional $\leftrightarrow$. -/
  map_iff : ∀ φ ψ, b (.iff φ ψ) = (b φ == b ψ)

/-- Precomposing a classical Boolean assignment with any formula substitution yields a classical
Boolean assignment. -/
theorem IsBoolAssignment.comp_subst {b : EpsteinFormula → Bool} (hb : IsBoolAssignment b)
    (σ : EpsteinSubst) : IsBoolAssignment (b ∘ σ) where
  map_neg φ := by simp [hb.map_neg]
  map_or φ ψ := by simp [hb.map_or]
  map_and φ ψ := by simp [hb.map_and]
  map_imp φ ψ := by simp [hb.map_imp]
  map_iff φ ψ := by simp [hb.map_iff]

/-- A formula $\varphi \in \mathrm{FOR}$ is a classical tautology ($\varphi \in \mathsf{CPL}$) if
every classical Boolean assignment evaluates $\varphi$ to `true`. -/
def IsClassicalTautology (φ : EpsteinFormula) : Prop :=
  ∀ b : EpsteinFormula → Bool, IsBoolAssignment b → b φ = true

/-- Definitional expansion of `EpsteinFormula.IsClassicalTautology`. -/
theorem isClassicalTautology_def (φ : EpsteinFormula) :
    φ.IsClassicalTautology = (∀ b : EpsteinFormula → Bool, IsBoolAssignment b → b φ = true) := rfl

/-- The set $\mathsf{CPL} \subseteq \mathrm{FOR}$ of all classical tautologies in the language of
Epstein logic. -/
def cplSet : Set EpsteinFormula := {φ | φ.IsClassicalTautology}

/-- Definitional expansion of `EpsteinFormula.cplSet`. -/
theorem cplSet_def : cplSet = {φ | φ.IsClassicalTautology} := rfl

@[simp, grind =]
theorem mem_cplSet_iff {φ : EpsteinFormula} : φ ∈ cplSet ↔ φ.IsClassicalTautology := Iff.rfl

/-- Classical tautologies are closed under uniform substitution. -/
theorem IsClassicalTautology.subst {φ : EpsteinFormula} (hφ : φ.IsClassicalTautology)
    (σ : EpsteinSubst) : (σ φ).IsClassicalTautology :=
  fun _ hb ↦ hφ _ (hb.comp_subst σ)

/-- Classical tautologies are closed under Modus Ponens. -/
theorem IsClassicalTautology.mp {φ ψ : EpsteinFormula} (hφ : φ.IsClassicalTautology)
    (himp : (EpsteinFormula.imp φ ψ).IsClassicalTautology) : ψ.IsClassicalTautology := by
  intro b hb
  have h1 := hφ b hb
  have h2 := himp b hb
  rw [hb.map_imp, h1] at h2
  simpa using h2

/-- `EpsteinFormula.cplSet` is closed under uniform substitution. -/
theorem subst_mem_cplSet {φ : EpsteinFormula} (hφ : φ ∈ cplSet) (σ : EpsteinSubst) :
    σ φ ∈ cplSet :=
  hφ.subst σ

/-- `EpsteinFormula.cplSet` is closed under Modus Ponens. -/
theorem mp_mem_cplSet {φ ψ : EpsteinFormula} (hφ : φ ∈ cplSet) (himp : .imp φ ψ ∈ cplSet) :
    ψ ∈ cplSet :=
  hφ.mp himp

/-- Identity law $\varphi \to \varphi \in \mathsf{CPL}$. -/
theorem imp_self_mem_cplSet (φ : EpsteinFormula) : .imp φ φ ∈ cplSet :=
  fun b hb ↦ by rw [hb.map_imp]; cases b φ <;> rfl

/-- Classical axiom K: $\varphi \to (\psi \to \varphi) \in \mathsf{CPL}$. -/
theorem axiomK_mem_cplSet (φ ψ : EpsteinFormula) : .imp φ (.imp ψ φ) ∈ cplSet :=
  fun b hb ↦ by rw [hb.map_imp, hb.map_imp]; cases b φ <;> cases b ψ <;> rfl

/-- Classical axiom S:
$(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi)) \in \mathsf{CPL}$. -/
theorem axiomS_mem_cplSet (φ ψ χ : EpsteinFormula) :
    .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl

/-- Tautology $\top := p_0 \lor \neg p_0 \in \mathsf{CPL}$. -/
theorem verum_mem_cplSet : verum ∈ cplSet :=
  fun b hb ↦ by rw [verum_def, hb.map_or, hb.map_neg]; cases b (.var 0) <;> rfl

/-- Variable-indexed tautology $p_n \lor \neg p_n \in \mathsf{CPL}$. -/
theorem verumAt_mem_cplSet (n : ℕ) : verumAt n ∈ cplSet :=
  fun b hb ↦ by rw [verumAt_def, hb.map_or, hb.map_neg]; cases b (.var n) <;> rfl

private lemma eval_falsum_eq_false {b : EpsteinFormula → Bool} (hb : IsBoolAssignment b) :
    b falsum = false := by
  rw [falsum_def, hb.map_neg, verum_mem_cplSet b hb]; rfl

/-- Principle of explosion $\bot \to \varphi \in \mathsf{CPL}$. -/
theorem exFalso_mem_cplSet (φ : EpsteinFormula) : .imp falsum φ ∈ cplSet :=
  fun _ hb ↦ by rw [hb.map_imp, eval_falsum_eq_false hb]; rfl

/-- Double negation elimination $\neg \neg \varphi \to \varphi \in \mathsf{CPL}$. -/
theorem not_not_imp_mem_cplSet (φ : EpsteinFormula) : .imp (.neg (.neg φ)) φ ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_neg]; cases b φ <;> rfl

/-- Double negation introduction $\varphi \to \neg \neg \varphi \in \mathsf{CPL}$. -/
theorem imp_not_not_mem_cplSet (φ : EpsteinFormula) : .imp φ (.neg (.neg φ)) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_neg]; cases b φ <;> rfl

/-- Contraposition $(\varphi \to \psi) \to (\neg \psi \to \neg \varphi) \in \mathsf{CPL}$. -/
theorem contrapos_mem_cplSet (φ ψ : EpsteinFormula) :
    .imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ)) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_neg]; cases b φ <;> cases b ψ <;> rfl

/-- Left conjunction elimination $(\varphi \land \psi) \to \varphi \in \mathsf{CPL}$. -/
theorem and_elim_left_mem_cplSet (φ ψ : EpsteinFormula) : .imp (.and φ ψ) φ ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_and]; cases b φ <;> cases b ψ <;> rfl

/-- Right conjunction elimination $(\varphi \land \psi) \to \psi \in \mathsf{CPL}$. -/
theorem and_elim_right_mem_cplSet (φ ψ : EpsteinFormula) : .imp (.and φ ψ) ψ ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_and]; cases b φ <;> cases b ψ <;> rfl

/-- Conjunction introduction $\varphi \to (\psi \to (\varphi \land \psi)) \in \mathsf{CPL}$. -/
theorem and_intro_mem_cplSet (φ ψ : EpsteinFormula) :
    .imp φ (.imp ψ (.and φ ψ)) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_and]; cases b φ <;> cases b ψ <;> rfl

/-- Left disjunction introduction $\varphi \to (\varphi \lor \psi) \in \mathsf{CPL}$. -/
theorem or_intro_left_mem_cplSet (φ ψ : EpsteinFormula) : .imp φ (.or φ ψ) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_or]; cases b φ <;> cases b ψ <;> rfl

/-- Right disjunction introduction $\psi \to (\varphi \lor \psi) \in \mathsf{CPL}$. -/
theorem or_intro_right_mem_cplSet (φ ψ : EpsteinFormula) : .imp ψ (.or φ ψ) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_or]; cases b φ <;> cases b ψ <;> rfl

/-- Disjunction elimination $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \lor \psi) \to
\chi)) \in \mathsf{CPL}$. -/
theorem or_elim_mem_cplSet (φ ψ χ : EpsteinFormula) :
    .imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_or]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl

/-- Forward biconditional elimination $(\varphi \leftrightarrow \psi) \to (\varphi \to \psi) \in
\mathsf{CPL}$. -/
theorem iff_elim_left_mem_cplSet (φ ψ : EpsteinFormula) :
    .imp (.iff φ ψ) (.imp φ ψ) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_iff]; cases b φ <;> cases b ψ <;> rfl

/-- Backward biconditional elimination $(\varphi \leftrightarrow \psi) \to (\psi \to \varphi) \in
\mathsf{CPL}$. -/
theorem iff_elim_right_mem_cplSet (φ ψ : EpsteinFormula) :
    .imp (.iff φ ψ) (.imp ψ φ) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_iff]; cases b φ <;> cases b ψ <;> rfl

/-- Biconditional introduction $(\varphi \to \psi) \to ((\psi \to \varphi) \to (\varphi
\leftrightarrow \psi)) \in \mathsf{CPL}$. -/
theorem iff_intro_mem_cplSet (φ ψ : EpsteinFormula) :
    .imp (.imp φ ψ) (.imp (.imp ψ φ) (.iff φ ψ)) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_iff]; cases b φ <;> cases b ψ <;> rfl

/-- Classical proof by contradiction $(\neg \varphi \to \bot) \to \varphi \in \mathsf{CPL}$. -/
theorem by_contradiction_mem_cplSet (φ : EpsteinFormula) :
    .imp (.imp (.neg φ) falsum) φ ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_neg, eval_falsum_eq_false hb]; cases b φ <;> rfl

/-- Ex falso from negation $\neg \varphi \to (\varphi \to \psi) \in \mathsf{CPL}$. -/
theorem neg_imp_mem_cplSet (φ ψ : EpsteinFormula) : .imp (.neg φ) (.imp φ ψ) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_neg]; cases b φ <;> cases b ψ <;> rfl

/-- Negation introduction $(\varphi \to \bot) \to \neg \varphi \in \mathsf{CPL}$. -/
theorem imp_falsum_imp_neg_mem_cplSet (φ : EpsteinFormula) :
    .imp (.imp φ falsum) (.neg φ) ∈ cplSet :=
  fun b hb ↦ by simp only [hb.map_imp, hb.map_neg, eval_falsum_eq_false hb]; cases b φ <;> rfl

/-- Negation elimination to $\bot$: $\neg \varphi \to (\varphi \to \bot) \in \mathsf{CPL}$. -/
theorem neg_imp_falsum_mem_cplSet (φ : EpsteinFormula) :
    .imp (.neg φ) (.imp φ falsum) ∈ cplSet :=
  neg_imp_mem_cplSet φ falsum

end EpsteinFormula

namespace EpsteinModel

/-- Deciding satisfaction in any generalised Epstein model $\mathfrak{M}$ yields a classical
Boolean assignment on `EpsteinFormula`. -/
theorem isBoolAssignment_decide_satisfies (M : EpsteinModel) :
    EpsteinFormula.IsBoolAssignment
      (fun φ ↦ @decide (M.Satisfies φ) (Classical.propDecidable _)) where
  map_neg _ := Bool.eq_iff_iff.mpr (by simp)
  map_or _ _ := Bool.eq_iff_iff.mpr (by simp)
  map_and _ _ := Bool.eq_iff_iff.mpr (by simp)
  map_imp _ _ := Bool.eq_iff_iff.mpr (by simp [imp_iff_not_or])
  map_iff _ _ := Bool.eq_iff_iff.mpr (by simp)

/-- Every classical tautology in `EpsteinFormula.cplSet` holds in every generalised Epstein
model. -/
theorem satisfies_of_isClassicalTautology (M : EpsteinModel) {φ : EpsteinFormula}
    (hφ : φ ∈ EpsteinFormula.cplSet) : M.Satisfies φ :=
  @of_decide_eq_true (M.Satisfies φ) (Classical.propDecidable _)
    (hφ _ M.isBoolAssignment_decide_satisfies)

end EpsteinModel

/-! ### System $\mathcal{F}$, axiomatic extensions $\mathcal{F}\Lambda$, and `EpsteinLogic` -/

/-- First Epstein axiom $(p_0 \looparrowright p_1) \to (p_0 \to p_1)$ of the base system
$\mathcal{F}$. -/
def epsteinAxiomImp : EpsteinFormula :=
  .imp (.epsteinImp (.var 0) (.var 1)) (.imp (.var 0) (.var 1))

/-- Definitional expansion of `epsteinAxiomImp`. -/
theorem epsteinAxiomImp_def :
    epsteinAxiomImp = .imp (.epsteinImp (.var 0) (.var 1)) (.imp (.var 0) (.var 1)) := rfl

/-- Second Epstein axiom $(p_0 \vartriangle p_1) \leftrightarrow (p_0 \looparrowright p_1) \land
(p_0 \land p_1)$ of the base system $\mathcal{F}$. -/
def epsteinAxiomAnd : EpsteinFormula :=
  .iff (.epsteinAnd (.var 0) (.var 1))
    (.and (.epsteinImp (.var 0) (.var 1)) (.and (.var 0) (.var 1)))

/-- Definitional expansion of `epsteinAxiomAnd`. -/
theorem epsteinAxiomAnd_def :
    epsteinAxiomAnd = .iff (.epsteinAnd (.var 0) (.var 1))
      (.and (.epsteinImp (.var 0) (.var 1)) (.and (.var 0) (.var 1))) := rfl

/-- Inductive generation of the axiomatic extension $\mathcal{F}\Lambda$ from $\mathsf{CPL}$,
`epsteinAxiomImp`, `epsteinAxiomAnd`, and $\Lambda$ under uniform substitution and Modus Ponens. -/
inductive EpsteinExtClosure (Λ : Set EpsteinFormula) : EpsteinFormula → Prop
  /-- Every classical tautology belongs to $\mathcal{F}\Lambda$. -/
  | cpl {φ : EpsteinFormula} : φ ∈ EpsteinFormula.cplSet → EpsteinExtClosure Λ φ
  /-- Axiom $(p_0 \looparrowright p_1) \to (p_0 \to p_1)$ belongs to $\mathcal{F}\Lambda$. -/
  | axiomImp : EpsteinExtClosure Λ epsteinAxiomImp
  /-- Axiom $(p_0 \vartriangle p_1) \leftrightarrow (p_0 \looparrowright p_1) \land (p_0 \land p_1)$
  belongs to $\mathcal{F}\Lambda$. -/
  | axiomAnd : EpsteinExtClosure Λ epsteinAxiomAnd
  /-- Every additional axiom in $\Lambda$ belongs to $\mathcal{F}\Lambda$. -/
  | ax {φ : EpsteinFormula} : φ ∈ Λ → EpsteinExtClosure Λ φ
  /-- Closure under uniform substitution $\sigma \in \mathsf{Subst}$. -/
  | subst {φ : EpsteinFormula} :
      EpsteinExtClosure Λ φ → (σ : EpsteinSubst) → EpsteinExtClosure Λ (σ φ)
  /-- Closure under Modus Ponens $\{\varphi, \varphi \to \psi\} / \psi$. -/
  | mp {φ ψ : EpsteinFormula} :
      EpsteinExtClosure Λ φ → EpsteinExtClosure Λ (.imp φ ψ) → EpsteinExtClosure Λ ψ

/-- Axiomatic extension $\mathcal{F}\Lambda$: the least set of formulas containing $\mathcal{F}$
and $\Lambda$ closed under uniform substitution and Modus Ponens. -/
def epsteinExt (Λ : Set EpsteinFormula) : Set EpsteinFormula :=
  sInf {S : Set EpsteinFormula |
    EpsteinFormula.cplSet ⊆ S ∧ epsteinAxiomImp ∈ S ∧ epsteinAxiomAnd ∈ S ∧ Λ ⊆ S ∧
      (∀ φ ∈ S, ∀ σ : EpsteinSubst, σ φ ∈ S) ∧
      ∀ φ ψ, φ ∈ S → .imp φ ψ ∈ S → ψ ∈ S}

/-- Definitional expansion of `epsteinExt`. -/
theorem epsteinExt_def (Λ : Set EpsteinFormula) :
    epsteinExt Λ = sInf {S : Set EpsteinFormula |
      EpsteinFormula.cplSet ⊆ S ∧ epsteinAxiomImp ∈ S ∧ epsteinAxiomAnd ∈ S ∧ Λ ⊆ S ∧
        (∀ φ ∈ S, ∀ σ : EpsteinSubst, σ φ ∈ S) ∧
        ∀ φ ψ, φ ∈ S → .imp φ ψ ∈ S → ψ ∈ S} := rfl

private lemma epsteinExt_eq_closure (Λ : Set EpsteinFormula) :
    epsteinExt Λ = {φ | EpsteinExtClosure Λ φ} := by
  refine Set.Subset.antisymm ?_ ?_
  · exact sInf_le ⟨fun _ hφ ↦ .cpl hφ, .axiomImp, .axiomAnd, fun _ hφ ↦ .ax hφ,
      fun _ hφ σ ↦ .subst hφ σ, fun _ _ h₁ h₂ ↦ .mp h₁ h₂⟩
  · refine le_sInf fun S ⟨hcpl, hImp, hAnd, hΛ, hsub, hmp⟩ φ h ↦ ?_
    induction h with
    | cpl hφ => exact hcpl hφ
    | axiomImp => exact hImp
    | axiomAnd => exact hAnd
    | ax hφ => exact hΛ hφ
    | subst _ σ ih => exact hsub _ ih σ
    | mp _ _ ih₁ ih₂ => exact hmp _ _ ih₁ ih₂

/-- Equivalence between membership in `epsteinExt Λ` and the inductive closure
`EpsteinExtClosure Λ`. -/
theorem mem_epsteinExt_iff_closure {Λ : Set EpsteinFormula} {φ : EpsteinFormula} :
    φ ∈ epsteinExt Λ ↔ EpsteinExtClosure Λ φ := by
  rw [epsteinExt_eq_closure]
  rfl

/-- Base axiomatic system $\mathcal{F} := \mathcal{F}\emptyset$ for generalised Epstein logic. -/
def epsteinF : Set EpsteinFormula := epsteinExt ∅

/-- Definitional expansion of `epsteinF`. -/
theorem epsteinF_def : epsteinF = epsteinExt ∅ := rfl

@[simp] theorem epsteinExt_empty : epsteinExt ∅ = epsteinF := rfl

/-- Single-axiom extension $\mathcal{F}\varphi := \mathcal{F}\{\varphi\}$. -/
def epsteinSingle (φ : EpsteinFormula) : Set EpsteinFormula := epsteinExt {φ}

/-- Definitional expansion of `epsteinSingle`. -/
theorem epsteinSingle_def (φ : EpsteinFormula) : epsteinSingle φ = epsteinExt {φ} := rfl

/-- Least-set characterization of $\mathcal{F}$: `epsteinF` is the intersection of all formula sets
containing $\mathsf{CPL}$, `epsteinAxiomImp`, and `epsteinAxiomAnd` that are closed under uniform
substitution and Modus Ponens. -/
theorem epsteinF_eq_sInf :
    epsteinF = sInf {S : Set EpsteinFormula |
      EpsteinFormula.cplSet ⊆ S ∧ epsteinAxiomImp ∈ S ∧ epsteinAxiomAnd ∈ S ∧
        (∀ φ ∈ S, ∀ σ : EpsteinSubst, σ φ ∈ S) ∧
        ∀ φ ψ, φ ∈ S → .imp φ ψ ∈ S → ψ ∈ S} := by
  rw [epsteinF_def, epsteinExt_def]; simp

/-- Every classical tautology belongs to $\mathcal{F}$. -/
theorem cplSet_subset_epsteinF : EpsteinFormula.cplSet ⊆ epsteinF :=
  fun _ hφ ↦ mem_epsteinExt_iff_closure.mpr (.cpl hφ)

/-- `epsteinAxiomImp` belongs to $\mathcal{F}$. -/
theorem epsteinAxiomImp_mem_epsteinF : epsteinAxiomImp ∈ epsteinF :=
  mem_epsteinExt_iff_closure.mpr .axiomImp

/-- `epsteinAxiomAnd` belongs to $\mathcal{F}$. -/
theorem epsteinAxiomAnd_mem_epsteinF : epsteinAxiomAnd ∈ epsteinF :=
  mem_epsteinExt_iff_closure.mpr .axiomAnd

/-- Monotonicity of $\mathcal{F}\Lambda$ in the axiom set $\Lambda$. -/
theorem epsteinExt_mono {Λ₁ Λ₂ : Set EpsteinFormula} (h : Λ₁ ⊆ Λ₂) :
    epsteinExt Λ₁ ⊆ epsteinExt Λ₂ := by
  intro φ hφ
  rw [mem_epsteinExt_iff_closure] at hφ ⊢
  induction hφ with
  | cpl h0 => exact .cpl h0
  | axiomImp => exact .axiomImp
  | axiomAnd => exact .axiomAnd
  | ax h0 => exact .ax (h h0)
  | subst _ σ ih => exact .subst ih σ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every extension $\mathcal{F}\Lambda$ contains the base system $\mathcal{F}$. -/
theorem epsteinF_subset_epsteinExt (Λ : Set EpsteinFormula) : epsteinF ⊆ epsteinExt Λ :=
  epsteinExt_mono (Set.empty_subset Λ)

/-- Every extension $\mathcal{F}\Lambda$ contains its generating set $\Lambda$. -/
theorem subset_epsteinExt (Λ : Set EpsteinFormula) : Λ ⊆ epsteinExt Λ :=
  fun _ hφ ↦ mem_epsteinExt_iff_closure.mpr (.ax hφ)

/-- Closure of $\mathcal{F}\Lambda$ under uniform substitution. -/
theorem epsteinExt_subst {Λ : Set EpsteinFormula} {φ : EpsteinFormula} (hφ : φ ∈ epsteinExt Λ)
    (σ : EpsteinSubst) : σ φ ∈ epsteinExt Λ :=
  mem_epsteinExt_iff_closure.mpr (.subst (mem_epsteinExt_iff_closure.mp hφ) σ)

/-- Closure of $\mathcal{F}\Lambda$ under Modus Ponens. -/
theorem epsteinExt_mp {Λ : Set EpsteinFormula} {φ ψ : EpsteinFormula} (hφ : φ ∈ epsteinExt Λ)
    (himp : .imp φ ψ ∈ epsteinExt Λ) : ψ ∈ epsteinExt Λ :=
  mem_epsteinExt_iff_closure.mpr
    (.mp (mem_epsteinExt_iff_closure.mp hφ) (mem_epsteinExt_iff_closure.mp himp))

/-- Least-set characterization of $\mathcal{F}\Lambda$ as the least set containing
$\mathcal{F} \cup \Lambda$ closed under uniform substitution and Modus Ponens. -/
theorem epsteinExt_eq_sInf (Λ : Set EpsteinFormula) :
    epsteinExt Λ = sInf {S : Set EpsteinFormula |
      epsteinF ⊆ S ∧ Λ ⊆ S ∧
        (∀ φ ∈ S, ∀ σ : EpsteinSubst, σ φ ∈ S) ∧
        ∀ φ ψ, φ ∈ S → .imp φ ψ ∈ S → ψ ∈ S} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine le_sInf fun S ⟨hF, hΛ, hsub, hmp⟩ φ hφ ↦ ?_
    have hcl := mem_epsteinExt_iff_closure.mp hφ
    clear hφ
    induction hcl with
    | cpl h0 => exact hF (cplSet_subset_epsteinF h0)
    | axiomImp => exact hF epsteinAxiomImp_mem_epsteinF
    | axiomAnd => exact hF epsteinAxiomAnd_mem_epsteinF
    | ax h0 => exact hΛ h0
    | subst _ σ ih => exact hsub _ ih σ
    | mp _ _ ih₁ ih₂ => exact hmp _ _ ih₁ ih₂
  · exact sInf_le ⟨epsteinF_subset_epsteinExt Λ, subset_epsteinExt Λ,
      fun _ h0 σ ↦ epsteinExt_subst h0 σ, fun _ _ h₁ h₂ ↦ epsteinExt_mp h₁ h₂⟩

/-- Idempotence of the closure operator $\Lambda \mapsto \mathcal{F}\Lambda$. -/
@[simp]
theorem epsteinExt_idem (Λ : Set EpsteinFormula) :
    epsteinExt (epsteinExt Λ) = epsteinExt Λ := by
  refine Set.Subset.antisymm ?_ (subset_epsteinExt _)
  rw [epsteinExt_eq_sInf]
  exact sInf_le ⟨epsteinF_subset_epsteinExt Λ, Set.Subset.rfl,
    fun _ h0 σ ↦ epsteinExt_subst h0 σ, fun _ _ h₁ h₂ ↦ epsteinExt_mp h₁ h₂⟩

private def pairSubst (φ ψ : EpsteinFormula) : EpsteinSubst :=
  EpsteinSubst.ofVar fun n ↦ match n with | 0 => φ | 1 => ψ | k => .var k

/-- Every instance $(\varphi \looparrowright \psi) \to (\varphi \to \psi)$ of the first Epstein
axiom belongs to $\mathcal{F}$. -/
theorem epsteinImp_imp_imp_mem_epsteinF (φ ψ : EpsteinFormula) :
    .imp (.epsteinImp φ ψ) (.imp φ ψ) ∈ epsteinF := by
  simpa [epsteinAxiomImp_def, pairSubst] using
    epsteinExt_subst epsteinAxiomImp_mem_epsteinF (pairSubst φ ψ)

/-- Every instance $(\varphi \vartriangle \psi) \leftrightarrow (\varphi \looparrowright \psi) \land
(\varphi \land \psi)$ of the second Epstein axiom belongs to $\mathcal{F}$. -/
theorem epsteinAnd_iff_mem_epsteinF (φ ψ : EpsteinFormula) :
    .iff (.epsteinAnd φ ψ) (.and (.epsteinImp φ ψ) (.and φ ψ)) ∈ epsteinF := by
  simpa [epsteinAxiomAnd_def, pairSubst] using
    epsteinExt_subst epsteinAxiomAnd_mem_epsteinF (pairSubst φ ψ)

/-- An Epstein logic is a set of formulas containing $\mathcal{F}$ and closed under uniform
substitution and Modus Ponens. -/
@[ext]
structure EpsteinLogic where
  /-- Underlying set of theorems of the logic. -/
  carrier : Set EpsteinFormula
  /-- Inclusion of the base logic $\mathcal{F}$. -/
  epsteinF_subset' : epsteinF ⊆ carrier
  /-- Closure under uniform substitution $\sigma \in \mathsf{Subst}$. -/
  subst_mem' : ∀ {φ}, φ ∈ carrier → ∀ σ : EpsteinSubst, σ φ ∈ carrier
  /-- Closure under Modus Ponens. -/
  mp_mem' : ∀ {φ ψ}, φ ∈ carrier → .imp φ ψ ∈ carrier → ψ ∈ carrier

namespace EpsteinLogic

/-- Coercion of an `EpsteinLogic` to its underlying set of formulas. -/
instance instSetLike : SetLike EpsteinLogic EpsteinFormula where
  coe := EpsteinLogic.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

/-- Every Epstein logic contains `epsteinF`. -/
theorem epsteinF_subset (L : EpsteinLogic) : epsteinF ⊆ (L : Set EpsteinFormula) :=
  L.epsteinF_subset'

/-- Every Epstein logic contains all classical tautologies $\mathsf{CPL}$. -/
theorem cplSet_subset (L : EpsteinLogic) : EpsteinFormula.cplSet ⊆ (L : Set EpsteinFormula) :=
  cplSet_subset_epsteinF.trans L.epsteinF_subset

/-- Closure of an `EpsteinLogic` under uniform substitution. -/
theorem subst_mem (L : EpsteinLogic) {φ : EpsteinFormula} (hφ : φ ∈ L) (σ : EpsteinSubst) :
    σ φ ∈ L :=
  L.subst_mem' hφ σ

/-- Closure of an `EpsteinLogic` under Modus Ponens. -/
theorem mp_mem (L : EpsteinLogic) {φ ψ : EpsteinFormula} (hφ : φ ∈ L) (himp : .imp φ ψ ∈ L) :
    ψ ∈ L :=
  L.mp_mem' hφ himp

/-- The base Epstein logic $\mathcal{F}$. -/
def base : EpsteinLogic where
  carrier := epsteinF
  epsteinF_subset' := Set.Subset.rfl
  subst_mem' hφ σ := epsteinExt_subst hφ σ
  mp_mem' hφ himp := epsteinExt_mp hφ himp

@[simp] theorem coe_base : ((base : EpsteinLogic) : Set EpsteinFormula) = epsteinF := rfl
@[simp] theorem mem_base_iff {φ : EpsteinFormula} : φ ∈ base ↔ φ ∈ epsteinF := Iff.rfl

/-- Default Epstein logic `EpsteinLogic.base`. -/
instance instInhabited : Inhabited EpsteinLogic := ⟨base⟩

/-- The axiomatic extension $\mathcal{F}\Lambda$ as a bundled `EpsteinLogic`. -/
def extOf (Λ : Set EpsteinFormula) : EpsteinLogic where
  carrier := epsteinExt Λ
  epsteinF_subset' := epsteinF_subset_epsteinExt Λ
  subst_mem' hφ σ := epsteinExt_subst hφ σ
  mp_mem' hφ himp := epsteinExt_mp hφ himp

@[simp]
theorem coe_extOf (Λ : Set EpsteinFormula) :
    ((extOf Λ : EpsteinLogic) : Set EpsteinFormula) = epsteinExt Λ := rfl

@[simp]
theorem mem_extOf_iff {Λ : Set EpsteinFormula} {φ : EpsteinFormula} :
    φ ∈ extOf Λ ↔ φ ∈ epsteinExt Λ := Iff.rfl

@[simp]
theorem epsteinExt_coe (L : EpsteinLogic) :
    epsteinExt (L : Set EpsteinFormula) = (L : Set EpsteinFormula) := by
  refine Set.Subset.antisymm ?_ (subset_epsteinExt _)
  rw [epsteinExt_eq_sInf]
  exact sInf_le ⟨L.epsteinF_subset, Set.Subset.rfl,
    fun _ hφ σ ↦ L.subst_mem hφ σ, fun _ _ h₁ h₂ ↦ L.mp_mem h₁ h₂⟩

end EpsteinLogic

/-! ### Hilbert proofs, Modus Ponens closure, and derivability -/

/-- Set $\{\sigma(\varphi) : \varphi \in \Lambda, \sigma \in \mathsf{Subst}\}$ of all uniform
substitution instances of formulas in $\Lambda$. -/
def substInstances (Λ : Set EpsteinFormula) : Set EpsteinFormula :=
  {ψ | ∃ φ ∈ Λ, ∃ σ : EpsteinSubst, ψ = σ φ}

/-- Definitional expansion of `substInstances`. -/
theorem substInstances_def (Λ : Set EpsteinFormula) :
    substInstances Λ = {ψ | ∃ φ ∈ Λ, ∃ σ : EpsteinSubst, ψ = σ φ} := rfl

@[simp, grind =]
theorem mem_substInstances_iff {Λ : Set EpsteinFormula} {ψ : EpsteinFormula} :
    ψ ∈ substInstances Λ ↔ ∃ φ ∈ Λ, ∃ σ : EpsteinSubst, ψ = σ φ := Iff.rfl

/-- Every formula in $\Lambda$ is a substitution instance of itself via `EpsteinSubst.id`. -/
theorem self_subset_substInstances (Λ : Set EpsteinFormula) : Λ ⊆ substInstances Λ :=
  fun φ hφ ↦ ⟨φ, hφ, .id, rfl⟩

/-- `substInstances Λ` is closed under uniform substitution. -/
theorem substInstances_subst {Λ : Set EpsteinFormula} {ψ : EpsteinFormula}
    (hψ : ψ ∈ substInstances Λ) (τ : EpsteinSubst) : τ ψ ∈ substInstances Λ := by
  rcases hψ with ⟨φ, hφ, σ, rfl⟩
  exact ⟨φ, hφ, τ.comp σ, rfl⟩

@[simp]
theorem substInstances_empty : substInstances ∅ = ∅ := by
  ext; simp

/-- Predicate that a finite list `ps` of formulas is a Hilbert-style $\mathcal{F}\Lambda$-proof of
$\varphi$ from premise set $\Sigma$. -/
def IsHilbertProof (Λ Γ : Set EpsteinFormula) (ps : List EpsteinFormula)
    (φ : EpsteinFormula) : Prop :=
  ps ≠ [] ∧ ps.getLast? = some φ ∧
    ∀ i : Fin ps.length, ps[i] ∈ epsteinExt Λ ∪ Γ ∨
      ∃ j k : Fin ps.length, j < i ∧ k < i ∧ ps[j] = .imp ps[k] ps[i]

/-- Definitional expansion of `IsHilbertProof`. -/
theorem isHilbertProof_def (Λ Γ : Set EpsteinFormula) (ps : List EpsteinFormula)
    (φ : EpsteinFormula) :
    IsHilbertProof Λ Γ ps φ = (ps ≠ [] ∧ ps.getLast? = some φ ∧
      ∀ i : Fin ps.length, ps[i] ∈ epsteinExt Λ ∪ Γ ∨
        ∃ j k : Fin ps.length, j < i ∧ k < i ∧ ps[j] = .imp ps[k] ps[i]) := rfl

/-- Syntactic derivability $\Sigma \vdash_{\mathcal{F}\Lambda} \varphi$: existence of a finite
Hilbert-style $\mathcal{F}\Lambda$-proof of $\varphi$ from $\Sigma$. -/
def Derivable (Λ Γ : Set EpsteinFormula) (φ : EpsteinFormula) : Prop :=
  ∃ ps : List EpsteinFormula, IsHilbertProof Λ Γ ps φ

/-- Definitional expansion of `Derivable`. -/
theorem derivable_def (Λ Γ : Set EpsteinFormula) (φ : EpsteinFormula) :
    Derivable Λ Γ φ = ∃ ps : List EpsteinFormula, IsHilbertProof Λ Γ ps φ := rfl

/-- Inductive Modus Ponens closure of a formula set $\Gamma$. -/
inductive MpClosure (Γ : Set EpsteinFormula) : EpsteinFormula → Prop
  /-- Every formula in $\Gamma$ belongs to its Modus Ponens closure. -/
  | base {φ : EpsteinFormula} : φ ∈ Γ → MpClosure Γ φ
  /-- Modus Ponens step $\{\varphi, \varphi \to \psi\} / \psi$. -/
  | mp {φ ψ : EpsteinFormula} : MpClosure Γ φ → MpClosure Γ (.imp φ ψ) → MpClosure Γ ψ

private lemma isHilbertProof_singleton {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hφ : φ ∈ epsteinExt Λ ∪ Γ) : IsHilbertProof Λ Γ [φ] φ :=
  ⟨List.cons_ne_nil _ _, rfl, fun ⟨i, hi⟩ ↦ by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact Or.inl hφ⟩

private lemma isHilbertProof_mp {Λ Γ : Set EpsteinFormula} {ps₁ ps₂ : List EpsteinFormula}
    {φ ψ : EpsteinFormula} (h₁ : IsHilbertProof Λ Γ ps₁ φ)
    (h₂ : IsHilbertProof Λ Γ ps₂ (.imp φ ψ)) :
    IsHilbertProof Λ Γ (ps₁ ++ ps₂ ++ [ψ]) ψ := by
  rcases h₁ with ⟨hne₁, hlast₁, hstep₁⟩
  rcases h₂ with ⟨hne₂, hlast₂, hstep₂⟩
  have hlen₁ : 0 < ps₁.length := List.length_pos_iff_ne_nil.mpr hne₁
  have hlen₂ : 0 < ps₂.length := List.length_pos_iff_ne_nil.mpr hne₂
  have hlast_eq₁ : ps₁[ps₁.length - 1] = φ := by
    rw [List.getLast?_eq_some_getLast hne₁, Option.some.injEq, List.getLast_eq_getElem] at hlast₁
    exact hlast₁
  have hlast_eq₂ : ps₂[ps₂.length - 1] = .imp φ ψ := by
    rw [List.getLast?_eq_some_getLast hne₂, Option.some.injEq, List.getLast_eq_getElem] at hlast₂
    exact hlast₂
  have hlen12 : (ps₁ ++ ps₂).length = ps₁.length + ps₂.length := List.length_append
  have htot : (ps₁ ++ ps₂ ++ [ψ]).length = ps₁.length + ps₂.length + 1 := by
    rw [List.length_append, hlen12, List.length_singleton]
  refine ⟨by simp, by simp, fun ⟨i, hi⟩ ↦ ?_⟩
  simp only [Fin.getElem_fin]
  by_cases hi₁ : i < ps₁.length
  · have hget : (ps₁ ++ ps₂ ++ [ψ])[i] = ps₁[i] := by
      rw [List.getElem_append_left (by rw [hlen12]; omega), List.getElem_append_left hi₁]
    rcases hstep₁ ⟨i, hi₁⟩ with hmem | ⟨j, k, hj, hk, hjk⟩
    · simp only [Fin.getElem_fin] at hmem
      left; rwa [hget]
    · simp only [Fin.getElem_fin] at hjk
      right
      refine ⟨⟨j.1, by rw [htot]; omega⟩, ⟨k.1, by rw [htot]; omega⟩, hj, hk, ?_⟩
      have hj' : (ps₁ ++ ps₂ ++ [ψ])[j.1] = ps₁[j.1] := by
        rw [List.getElem_append_left (by rw [hlen12]; omega), List.getElem_append_left j.2]
      have hk' : (ps₁ ++ ps₂ ++ [ψ])[k.1] = ps₁[k.1] := by
        rw [List.getElem_append_left (by rw [hlen12]; omega), List.getElem_append_left k.2]
      rw [hj', hk', hget]
      exact hjk
  · by_cases hi₂ : i < ps₁.length + ps₂.length
    · let m := i - ps₁.length
      have hm : m < ps₂.length := by omega
      have hget : (ps₁ ++ ps₂ ++ [ψ])[i] = ps₂[m] := by
        rw [List.getElem_append_left (by rw [hlen12]; omega),
          List.getElem_append_right (Nat.not_lt.mp hi₁)]
      rcases hstep₂ ⟨m, hm⟩ with hmem | ⟨j, k, hj, hk, hjk⟩
      · simp only [Fin.getElem_fin] at hmem
        left; rwa [hget]
      · simp only [Fin.getElem_fin] at hjk
        right
        refine ⟨⟨ps₁.length + j.1, by rw [htot]; omega⟩,
          ⟨ps₁.length + k.1, by rw [htot]; omega⟩, ?_, ?_, ?_⟩
        · change ps₁.length + j.1 < i
          have hjlt : j.1 < m := hj; omega
        · change ps₁.length + k.1 < i
          have hklt : k.1 < m := hk; omega
        · have hj' : (ps₁ ++ ps₂ ++ [ψ])[ps₁.length + j.1] = ps₂[j.1] := by
            rw [List.getElem_append_left (by rw [hlen12]; omega),
              List.getElem_append_right (by omega)]
            congr 1; omega
          have hk' : (ps₁ ++ ps₂ ++ [ψ])[ps₁.length + k.1] = ps₂[k.1] := by
            rw [List.getElem_append_left (by rw [hlen12]; omega),
              List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hj', hk', hget]
          exact hjk
    · have hieq : i = ps₁.length + ps₂.length := by rw [htot] at hi; omega
      right
      refine ⟨⟨ps₁.length + (ps₂.length - 1), by rw [htot]; omega⟩,
        ⟨ps₁.length - 1, by rw [htot]; omega⟩, ?_, ?_, ?_⟩
      · change ps₁.length + (ps₂.length - 1) < i; omega
      · change ps₁.length - 1 < i; omega
      · have hi' : (ps₁ ++ ps₂ ++ [ψ])[i] = ψ := by
          subst hieq
          rw [List.getElem_append_right (by rw [hlen12])]
          simp
        have hj' : (ps₁ ++ ps₂ ++ [ψ])[ps₁.length + (ps₂.length - 1)] = .imp φ ψ := by
          rw [List.getElem_append_left (by rw [hlen12]; omega),
            List.getElem_append_right (by omega)]
          simpa [Nat.add_sub_cancel_left] using hlast_eq₂
        have hk' : (ps₁ ++ ps₂ ++ [ψ])[ps₁.length - 1] = φ := by
          rw [List.getElem_append_left (by rw [hlen12]; omega),
            List.getElem_append_left (by omega)]
          exact hlast_eq₁
        rw [hj', hk', hi']

/-- Equivalence between finite Hilbert proofs `Derivable Λ Γ φ` and inductive Modus Ponens closure
`MpClosure (epsteinExt Λ ∪ Γ) φ`. -/
theorem derivable_iff_mpClosure {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula} :
    Derivable Λ Γ φ ↔ MpClosure (epsteinExt Λ ∪ Γ) φ := by
  constructor
  · rintro ⟨ps, hne, hlast, hstep⟩
    have hall : ∀ n, (hn : n < ps.length) → MpClosure (epsteinExt Λ ∪ Γ) ps[n] := by
      intro n
      refine Nat.strongRecOn n fun m ih hm ↦ ?_
      rcases hstep ⟨m, hm⟩ with hmem | ⟨j, k, hj, hk, hjk⟩
      · simp only [Fin.getElem_fin] at hmem
        exact .base hmem
      · simp only [Fin.getElem_fin] at hjk
        have ihj := ih j.1 hj j.2
        have ihk := ih k.1 hk k.2
        rw [hjk] at ihj
        exact .mp ihk ihj
    have hlen : ps.length - 1 < ps.length :=
      Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne) Nat.one_pos
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlast
    rw [← hlast]
    exact hall (ps.length - 1) hlen
  · intro h
    induction h with
    | base hmem => exact ⟨_, isHilbertProof_singleton hmem⟩
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨ps₁, h₁⟩
      rcases ih₂ with ⟨ps₂, h₂⟩
      exact ⟨_, isHilbertProof_mp h₁ h₂⟩

/-- Every formula in $\mathcal{F}\Lambda$ is $\mathcal{F}\Lambda$-derivable from any premise set
$\Sigma$. -/
theorem Derivable.of_mem_epsteinExt {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hφ : φ ∈ epsteinExt Λ) : Derivable Λ Γ φ :=
  derivable_iff_mpClosure.mpr (.base (Or.inl hφ))

/-- Every premise $\varphi \in \Sigma$ is $\mathcal{F}\Lambda$-derivable from $\Sigma$. -/
theorem Derivable.of_mem {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula} (hφ : φ ∈ Γ) :
    Derivable Λ Γ φ :=
  derivable_iff_mpClosure.mpr (.base (Or.inr hφ))

/-- Every classical tautology $\varphi \in \mathsf{CPL}$ is $\mathcal{F}\Lambda$-derivable from any
premise set $\Sigma$. -/
theorem Derivable.of_mem_cplSet {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hφ : φ ∈ EpsteinFormula.cplSet) : Derivable Λ Γ φ :=
  .of_mem_epsteinExt (epsteinF_subset_epsteinExt Λ (cplSet_subset_epsteinF hφ))

/-- Modus Ponens for syntactic derivability $\Sigma \vdash_{\mathcal{F}\Lambda} \varphi$. -/
theorem Derivable.mp {Λ Γ : Set EpsteinFormula} {φ ψ : EpsteinFormula}
    (hφ : Derivable Λ Γ φ) (himp : Derivable Λ Γ (.imp φ ψ)) : Derivable Λ Γ ψ :=
  derivable_iff_mpClosure.mpr
    (.mp (derivable_iff_mpClosure.mp hφ) (derivable_iff_mpClosure.mp himp))

private lemma mpClosure_mono {Γ₁ Γ₂ : Set EpsteinFormula} (h : Γ₁ ⊆ Γ₂) {φ : EpsteinFormula}
    (hφ : MpClosure Γ₁ φ) : MpClosure Γ₂ φ := by
  induction hφ with
  | base h0 => exact .base (h h0)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Monotonicity of `Derivable` in the premise set $\Sigma$. -/
theorem Derivable.mono {Λ Γ₁ Γ₂ : Set EpsteinFormula} (h : Γ₁ ⊆ Γ₂) {φ : EpsteinFormula}
    (hφ : Derivable Λ Γ₁ φ) : Derivable Λ Γ₂ φ :=
  derivable_iff_mpClosure.mpr
    (mpClosure_mono (Set.union_subset_union_right _ h) (derivable_iff_mpClosure.mp hφ))

/-- Monotonicity of `Derivable` in the axiom set $\Lambda$. -/
theorem Derivable.mono_logic {Λ₁ Λ₂ Γ : Set EpsteinFormula} (h : Λ₁ ⊆ Λ₂) {φ : EpsteinFormula}
    (hφ : Derivable Λ₁ Γ φ) : Derivable Λ₂ Γ φ :=
  derivable_iff_mpClosure.mpr
    (mpClosure_mono (Set.union_subset_union_left _ (epsteinExt_mono h))
      (derivable_iff_mpClosure.mp hφ))

/-- Cut / transitivity of `Derivable`: if every formula in $\Delta$ is derivable from $\Sigma$ and
$\varphi$ is derivable from $\Delta$, then $\varphi$ is derivable from $\Sigma$. -/
theorem Derivable.trans {Λ Γ Δ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hΔ : ∀ ψ ∈ Δ, Derivable Λ Γ ψ) (hφ : Derivable Λ Δ φ) : Derivable Λ Γ φ := by
  have hcl := derivable_iff_mpClosure.mp hφ
  clear hφ
  induction hcl with
  | base hmem =>
    rcases hmem with hL | hD
    · exact .of_mem_epsteinExt hL
    · exact hΔ _ hD
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- Derivability from the empty premise set $\emptyset \vdash_{\mathcal{F}\Lambda} \varphi$ holds if
and only if $\varphi \in \mathcal{F}\Lambda$. -/
@[simp]
theorem derivable_empty_iff {Λ : Set EpsteinFormula} {φ : EpsteinFormula} :
    Derivable Λ ∅ φ ↔ φ ∈ epsteinExt Λ := by
  rw [derivable_iff_mpClosure, Set.union_empty]
  refine ⟨fun h ↦ ?_, .base⟩
  induction h with
  | base h0 => exact h0
  | mp _ _ ih₁ ih₂ => exact epsteinExt_mp ih₁ ih₂

/-- Derivability from empty axioms and empty premises $\emptyset \vdash_{\mathcal{F}} \varphi$ holds
if and only if $\varphi \in \mathcal{F}$. -/
theorem derivable_empty_empty_iff {φ : EpsteinFormula} :
    Derivable ∅ ∅ φ ↔ φ ∈ epsteinF := by
  simp

/-- Finiteness (syntactic compactness) of `Derivable`: $\Sigma \vdash_{\mathcal{F}\Lambda} \varphi$
holds if and only if $\Delta \vdash_{\mathcal{F}\Lambda} \varphi$ for some finite subset
$\Delta \subseteq \Sigma$. -/
theorem derivable_iff_exists_finset {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula} :
    Derivable Λ Γ φ ↔
      ∃ Δ : Finset EpsteinFormula, (↑Δ : Set EpsteinFormula) ⊆ Γ ∧ Derivable Λ (↑Δ) φ := by
  constructor
  · intro h
    have hcl := derivable_iff_mpClosure.mp h
    clear h
    induction hcl with
    | @base ψ hmem =>
      rcases hmem with hL | hS
      · exact ⟨∅, by simp, .of_mem_epsteinExt hL⟩
      · exact ⟨{ψ}, by simpa using hS, .of_mem (by simp)⟩
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨Δ₁, hΔ₁, hd₁⟩
      rcases ih₂ with ⟨Δ₂, hΔ₂, hd₂⟩
      refine ⟨Δ₁ ∪ Δ₂, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset hΔ₁ hΔ₂
      · exact (hd₁.mono (by simp)).mp (hd₂.mono (by simp))
  · rintro ⟨Δ, hΔ, hd⟩
    exact hd.mono hΔ

/-- Deduction theorem for $\mathcal{F}\Lambda$: $\Sigma \cup \{\varphi\} \vdash_{\mathcal{F}\Lambda}
\psi$ if and only if $\Sigma \vdash_{\mathcal{F}\Lambda} \varphi \to \psi$. -/
theorem derivable_insert_iff {Λ Γ : Set EpsteinFormula} {φ ψ : EpsteinFormula} :
    Derivable Λ (insert φ Γ) ψ ↔ Derivable Λ Γ (.imp φ ψ) := by
  constructor
  · intro h
    have hcl := derivable_iff_mpClosure.mp h
    clear h
    induction hcl with
    | base hmem =>
      rcases hmem with hL | hS
      · exact (Derivable.of_mem_epsteinExt hL).mp
          (.of_mem_cplSet (EpsteinFormula.axiomK_mem_cplSet _ _))
      · rcases Set.mem_insert_iff.mp hS with rfl | hΓ
        · exact .of_mem_cplSet (EpsteinFormula.imp_self_mem_cplSet _)
        · exact (Derivable.of_mem hΓ).mp
            (.of_mem_cplSet (EpsteinFormula.axiomK_mem_cplSet _ _))
    | mp _ _ ih₁ ih₂ =>
      exact ih₁.mp (ih₂.mp (.of_mem_cplSet (EpsteinFormula.axiomS_mem_cplSet _ _ _)))
  · intro himp
    exact (Derivable.of_mem (Set.mem_insert φ Γ)).mp
      (himp.mono (Set.subset_insert φ Γ))

private lemma mpClosure_subst_base {Γ : Set EpsteinFormula}
    (hΓ : ∀ ψ ∈ Γ, ∀ σ : EpsteinSubst, σ ψ ∈ Γ) {φ : EpsteinFormula}
    (h : MpClosure Γ φ) (σ : EpsteinSubst) : MpClosure Γ (σ φ) := by
  induction h with
  | base h0 => exact .base (hΓ _ h0 σ)
  | @mp ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    have ih₂' : MpClosure Γ (.imp (σ ψ₁) (σ ψ₂)) := by simpa using ih₂
    exact .mp ih₁ ih₂'

/-- Membership in $\mathcal{F}\Lambda$ is equivalent to $\mathcal{F}$-derivability from the set
`substInstances Λ` of all uniform substitution instances of $\Lambda$. -/
theorem mem_epsteinExt_iff_derivable_substInstances (Λ : Set EpsteinFormula)
    (φ : EpsteinFormula) :
    φ ∈ epsteinExt Λ ↔ Derivable ∅ (substInstances Λ) φ := by
  constructor
  · intro hφ
    have hsub_closed : ∀ ψ ∈ epsteinExt ∅ ∪ substInstances Λ, ∀ σ : EpsteinSubst,
        σ ψ ∈ epsteinExt ∅ ∪ substInstances Λ := by
      rintro ψ (hF | hI) σ
      · exact Or.inl (epsteinExt_subst hF σ)
      · exact Or.inr (substInstances_subst hI σ)
    have hS : epsteinExt Λ ⊆ {ψ | Derivable ∅ (substInstances Λ) ψ} := by
      rw [epsteinExt_eq_sInf]
      refine sInf_le ⟨fun ψ hψ ↦ .of_mem_epsteinExt hψ,
        fun ψ hψ ↦ .of_mem (self_subset_substInstances Λ hψ),
        fun ψ hψ σ ↦ derivable_iff_mpClosure.mpr
          (mpClosure_subst_base hsub_closed (derivable_iff_mpClosure.mp hψ) σ),
        fun _ _ h₁ h₂ ↦ h₁.mp h₂⟩
    exact hS hφ
  · intro hd
    have hcl := derivable_iff_mpClosure.mp hd
    clear hd
    induction hcl with
    | base hmem =>
      rcases hmem with hF | ⟨ψ, hψ, σ, rfl⟩
      · exact epsteinF_subset_epsteinExt Λ hF
      · exact epsteinExt_subst (subset_epsteinExt Λ hψ) σ
    | mp _ _ ih₁ ih₂ => exact epsteinExt_mp ih₁ ih₂

/-- Derivability $\Sigma \vdash_{\mathcal{F}\Lambda} \varphi$ is equivalent to base derivability
$\mathsf{Subst}(\Lambda) \cup \Sigma \vdash_{\mathcal{F}} \varphi$. -/
theorem derivable_iff_base_derivable_substInstances (Λ Γ : Set EpsteinFormula)
    (φ : EpsteinFormula) :
    Derivable Λ Γ φ ↔ Derivable ∅ (substInstances Λ ∪ Γ) φ := by
  constructor
  · intro hd
    have hcl := derivable_iff_mpClosure.mp hd
    clear hd
    induction hcl with
    | base hmem =>
      rcases hmem with hL | hS
      · exact ((mem_epsteinExt_iff_derivable_substInstances Λ _).mp hL).mono Set.subset_union_left
      · exact .of_mem (Or.inr hS)
    | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  · intro hd
    have hcl := derivable_iff_mpClosure.mp hd
    clear hd
    induction hcl with
    | base hmem =>
      rcases hmem with hF | (⟨ψ, hψ, σ, rfl⟩ | hS)
      · exact .of_mem_epsteinExt (epsteinF_subset_epsteinExt Λ hF)
      · exact .of_mem_epsteinExt (epsteinExt_subst (subset_epsteinExt Λ hψ) σ)
      · exact .of_mem hS
    | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-! ### Consistency, Lindenbaum's lemma, and maximal consistent sets -/

/-- $\mathcal{F}\Lambda$-consistency of a formula set $\Gamma$: $\Gamma \nvdash_{\mathcal{F}\Lambda}
\bot$. -/
def IsConsistent (Λ Γ : Set EpsteinFormula) : Prop := ¬ Derivable Λ Γ .falsum

/-- Definitional expansion of `IsConsistent`. -/
theorem isConsistent_def (Λ Γ : Set EpsteinFormula) :
    IsConsistent Λ Γ = ¬ Derivable Λ Γ .falsum := rfl

/-- A set $\Gamma$ is $\mathcal{F}\Lambda$-inconsistent if and only if every formula is
$\mathcal{F}\Lambda$-derivable from $\Gamma$. -/
theorem not_isConsistent_iff_forall_derivable {Λ Γ : Set EpsteinFormula} :
    ¬ IsConsistent Λ Γ ↔ ∀ φ, Derivable Λ Γ φ := by
  rw [isConsistent_def, Classical.not_not]
  exact ⟨fun hbot φ ↦ hbot.mp (.of_mem_cplSet (EpsteinFormula.exFalso_mem_cplSet φ)),
    fun h ↦ h .falsum⟩

/-- Compactness of $\mathcal{F}\Lambda$-consistency: $\Gamma$ is $\mathcal{F}\Lambda$-consistent if
and only if every finite subset of $\Gamma$ is $\mathcal{F}\Lambda$-consistent. -/
theorem isConsistent_iff_forall_finset {Λ Γ : Set EpsteinFormula} :
    IsConsistent Λ Γ ↔
      ∀ Δ : Finset EpsteinFormula, (↑Δ : Set EpsteinFormula) ⊆ Γ → IsConsistent Λ (↑Δ) :=
  ⟨fun h _ hΔ hd ↦ h (hd.mono hΔ),
    fun h hd ↦ let ⟨Δ, hΔ, hd'⟩ := derivable_iff_exists_finset.mp hd; h Δ hΔ hd'⟩

/-- Inserting $\varphi$ into $\Gamma$ preserves $\mathcal{F}\Lambda$-consistency if and only if
$\neg \varphi$ is not $\mathcal{F}\Lambda$-derivable from $\Gamma$. -/
theorem isConsistent_insert_iff {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula} :
    IsConsistent Λ (insert φ Γ) ↔ ¬ Derivable Λ Γ (.neg φ) := by
  rw [isConsistent_def, derivable_insert_iff]
  refine not_congr ⟨fun h ↦ h.mp (.of_mem_cplSet (EpsteinFormula.imp_falsum_imp_neg_mem_cplSet φ)),
    fun h ↦ h.mp (.of_mem_cplSet (EpsteinFormula.neg_imp_falsum_mem_cplSet φ))⟩

/-- Inserting $\neg \varphi$ into $\Gamma$ preserves $\mathcal{F}\Lambda$-consistency if and only if
$\varphi$ is not $\mathcal{F}\Lambda$-derivable from $\Gamma$. -/
theorem isConsistent_insert_neg_iff {Λ Γ : Set EpsteinFormula} {φ : EpsteinFormula} :
    IsConsistent Λ (insert (.neg φ) Γ) ↔ ¬ Derivable Λ Γ φ := by
  rw [isConsistent_def, derivable_insert_iff]
  refine not_congr ⟨fun h ↦ h.mp (.of_mem_cplSet (EpsteinFormula.by_contradiction_mem_cplSet φ)),
    fun h ↦ ?_⟩
  have hnn : Derivable Λ Γ (.neg (.neg φ)) :=
    h.mp (.of_mem_cplSet (EpsteinFormula.imp_not_not_mem_cplSet φ))
  exact hnn.mp (.of_mem_cplSet (EpsteinFormula.neg_imp_falsum_mem_cplSet (.neg φ)))

/-- Predicate that $\Gamma$ is an $\mathcal{F}\Lambda$-maximal consistent set
($\mathcal{F}\Lambda$-mcs): $\Gamma$ is $\mathcal{F}\Lambda$-consistent and has no consistent proper
superset. -/
def IsMCS (Λ Γ : Set EpsteinFormula) : Prop :=
  IsConsistent Λ Γ ∧ ∀ Δ : Set EpsteinFormula, Γ ⊂ Δ → ¬ IsConsistent Λ Δ

/-- Definitional expansion of `IsMCS`. -/
theorem isMCS_def (Λ Γ : Set EpsteinFormula) :
    IsMCS Λ Γ = (IsConsistent Λ Γ ∧ ∀ Δ : Set EpsteinFormula, Γ ⊂ Δ → ¬ IsConsistent Λ Δ) := rfl

/-- Every $\mathcal{F}\Lambda$-maximal consistent set is $\mathcal{F}\Lambda$-consistent. -/
theorem IsMCS.isConsistent {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) : IsConsistent Λ Γ :=
  hMCS.1

private lemma exists_mem_chain_superset_finset {c : Set (Set EpsteinFormula)}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) {Δ : Finset EpsteinFormula}
    (hΔ : (↑Δ : Set EpsteinFormula) ⊆ ⋃₀ c) :
    ∃ s ∈ c, (↑Δ : Set EpsteinFormula) ⊆ s := by
  induction Δ using Finset.induction_on with
  | empty =>
    rcases hcne with ⟨s, hs⟩
    exact ⟨s, hs, by simp⟩
  | @insert φ Δ' _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hΔ
    rcases Set.mem_sUnion.mp hΔ.1 with ⟨s₁, hs₁, hφ⟩
    rcases ih hΔ.2 with ⟨s₂, hs₂, hΔ'⟩
    rcases hc.total hs₁ hs₂ with h12 | h21
    · exact ⟨s₂, hs₂, by rw [Finset.coe_insert]; exact Set.insert_subset (h12 hφ) hΔ'⟩
    · exact ⟨s₁, hs₁, by rw [Finset.coe_insert]; exact Set.insert_subset hφ (hΔ'.trans h21)⟩

/-- Lindenbaum's lemma: every $\mathcal{F}\Lambda$-consistent set $\Gamma$ extends to an
$\mathcal{F}\Lambda$-maximal consistent set $\Delta \supseteq \Gamma$. -/
theorem exists_isMCS_superset {Λ Γ : Set EpsteinFormula} (h : IsConsistent Λ Γ) :
    ∃ Δ : Set EpsteinFormula, Γ ⊆ Δ ∧ IsMCS Λ Δ := by
  let S : Set (Set EpsteinFormula) := {Θ | Γ ⊆ Θ ∧ IsConsistent Λ Θ}
  have hub : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hcne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hcne with ⟨s, hs⟩
      exact (hcS hs).1.trans (Set.subset_sUnion_of_mem hs)
    · rw [isConsistent_iff_forall_finset]
      intro Δ hΔ
      rcases exists_mem_chain_superset_finset hc hcne hΔ with ⟨s, hs, hsΔ⟩
      exact fun hbot ↦ (hcS hs).2 (hbot.mono hsΔ)
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty S hub Γ ⟨Set.Subset.rfl, h⟩
  refine ⟨Δ, hΓΔ, hmax.prop.2, fun Θ hΔΘ hΘ ↦ hΔΘ.ne ?_⟩
  exact Set.Subset.antisymm hΔΘ.subset (hmax.le_of_ge ⟨hΓΔ.trans hΔΘ.subset, hΘ⟩ hΔΘ.subset)

namespace IsMCS

/-- Deductive closure of an $\mathcal{F}\Lambda$-mcs: $\Sigma^+ \vdash_{\mathcal{F}\Lambda} \varphi$
if and only if $\varphi \in \Sigma^+$. -/
theorem derivable_iff_mem {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ : EpsteinFormula} :
    Derivable Λ Γ φ ↔ φ ∈ Γ := by
  refine ⟨fun hd ↦ Classical.byContradiction fun hnot ↦ ?_, Derivable.of_mem⟩
  have hssub : Γ ⊂ insert φ Γ :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_insert φ Γ, fun heq ↦ hnot (heq ▸ Set.mem_insert φ Γ)⟩
  have hincons := hMCS.2 (insert φ Γ) hssub
  rw [isConsistent_def, Classical.not_not, derivable_insert_iff] at hincons
  exact hMCS.isConsistent (hd.mp hincons)

/-- Every $\mathcal{F}\Lambda$-theorem ($\emptyset \vdash_{\mathcal{F}\Lambda} \varphi$) belongs to
every $\mathcal{F}\Lambda$-mcs. -/
theorem mem_of_derivable_empty {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ : EpsteinFormula}
    (h : Derivable Λ ∅ φ) : φ ∈ Γ :=
  hMCS.derivable_iff_mem.mp (h.mono (Set.empty_subset Γ))

/-- Every $\mathcal{F}\Lambda$-mcs contains $\mathcal{F}\Lambda$. -/
theorem epsteinExt_subset {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) : epsteinExt Λ ⊆ Γ :=
  fun _ hφ ↦ hMCS.mem_of_derivable_empty (derivable_empty_iff.mpr hφ)

/-- Every $\mathcal{F}\Lambda$-mcs contains all classical tautologies $\mathsf{CPL}$. -/
theorem cplSet_subset {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) :
    EpsteinFormula.cplSet ⊆ Γ :=
  fun _ hφ ↦ hMCS.epsteinExt_subset (epsteinF_subset_epsteinExt Λ (cplSet_subset_epsteinF hφ))

/-- $\top \in \Sigma^+$ for every $\mathcal{F}\Lambda$-mcs $\Sigma^+$. -/
theorem verum_mem {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) : .verum ∈ Γ :=
  hMCS.cplSet_subset EpsteinFormula.verum_mem_cplSet

/-- $\bot \notin \Sigma^+$ for every $\mathcal{F}\Lambda$-mcs $\Sigma^+$. -/
theorem falsum_notMem {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) : .falsum ∉ Γ :=
  fun h ↦ hMCS.isConsistent (.of_mem h)

/-- Modus Ponens inside an $\mathcal{F}\Lambda$-mcs: if $\varphi \in \Sigma^+$ and
$\varphi \to \psi \in \Sigma^+$, then $\psi \in \Sigma^+$. -/
theorem mp_mem {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ ψ : EpsteinFormula}
    (hφ : φ ∈ Γ) (himp : .imp φ ψ ∈ Γ) : ψ ∈ Γ :=
  hMCS.derivable_iff_mem.mp ((Derivable.of_mem hφ).mp (.of_mem himp))

/-- Negation completeness of an $\mathcal{F}\Lambda$-mcs: $\neg \varphi \in \Sigma^+$ if and only if
$\varphi \notin \Sigma^+$. -/
theorem neg_mem_iff {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ : EpsteinFormula} :
    .neg φ ∈ Γ ↔ φ ∉ Γ := by
  constructor
  · intro hneg hφ
    exact hMCS.falsum_notMem
      (hMCS.mp_mem hφ (hMCS.mp_mem hneg (hMCS.cplSet_subset
        (EpsteinFormula.neg_imp_falsum_mem_cplSet φ))))
  · intro hnot
    have hssub : Γ ⊂ insert φ Γ :=
      Set.ssubset_iff_subset_ne.mpr
        ⟨Set.subset_insert φ Γ, fun heq ↦ hnot (heq ▸ Set.mem_insert φ Γ)⟩
    have hincons := hMCS.2 (insert φ Γ) hssub
    rw [isConsistent_insert_iff, Classical.not_not] at hincons
    exact hMCS.derivable_iff_mem.mp hincons

/-- Disjunction property of an $\mathcal{F}\Lambda$-mcs: $\varphi \lor \psi \in \Sigma^+$ if and
only if $\varphi \in \Sigma^+$ or $\psi \in \Sigma^+$. -/
theorem or_mem_iff {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ ψ : EpsteinFormula} :
    .or φ ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  constructor
  · intro hor
    by_contra! h
    rcases h with ⟨hφ, hψ⟩
    have hnφ : .imp φ .falsum ∈ Γ :=
      hMCS.mp_mem (hMCS.neg_mem_iff.mpr hφ)
        (hMCS.cplSet_subset (EpsteinFormula.neg_imp_falsum_mem_cplSet φ))
    have hnψ : .imp ψ .falsum ∈ Γ :=
      hMCS.mp_mem (hMCS.neg_mem_iff.mpr hψ)
        (hMCS.cplSet_subset (EpsteinFormula.neg_imp_falsum_mem_cplSet ψ))
    have hbot := hMCS.mp_mem hor (hMCS.mp_mem hnψ (hMCS.mp_mem hnφ
      (hMCS.cplSet_subset (EpsteinFormula.or_elim_mem_cplSet φ ψ .falsum))))
    exact hMCS.falsum_notMem hbot
  · rintro (hφ | hψ)
    · exact hMCS.mp_mem hφ (hMCS.cplSet_subset (EpsteinFormula.or_intro_left_mem_cplSet φ ψ))
    · exact hMCS.mp_mem hψ (hMCS.cplSet_subset (EpsteinFormula.or_intro_right_mem_cplSet φ ψ))

/-- Conjunction property of an $\mathcal{F}\Lambda$-mcs: $\varphi \land \psi \in \Sigma^+$ if and
only if $\varphi \in \Sigma^+$ and $\psi \in \Sigma^+$. -/
theorem and_mem_iff {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ ψ : EpsteinFormula} :
    .and φ ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ :=
  ⟨fun hand ↦ ⟨hMCS.mp_mem hand (hMCS.cplSet_subset (EpsteinFormula.and_elim_left_mem_cplSet φ ψ)),
      hMCS.mp_mem hand (hMCS.cplSet_subset (EpsteinFormula.and_elim_right_mem_cplSet φ ψ))⟩,
    fun ⟨hφ, hψ⟩ ↦ hMCS.mp_mem hψ (hMCS.mp_mem hφ
      (hMCS.cplSet_subset (EpsteinFormula.and_intro_mem_cplSet φ ψ)))⟩

/-- Material implication property of an $\mathcal{F}\Lambda$-mcs: $\varphi \to \psi \in \Sigma^+$ if
and only if $\varphi \notin \Sigma^+$ or $\psi \in \Sigma^+$. -/
theorem imp_mem_iff {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ ψ : EpsteinFormula} :
    .imp φ ψ ∈ Γ ↔ φ ∉ Γ ∨ ψ ∈ Γ := by
  constructor
  · intro himp
    by_cases hφ : φ ∈ Γ
    · exact Or.inr (hMCS.mp_mem hφ himp)
    · exact Or.inl hφ
  · rintro (hφ | hψ)
    · exact hMCS.mp_mem (hMCS.neg_mem_iff.mpr hφ)
        (hMCS.cplSet_subset (EpsteinFormula.neg_imp_mem_cplSet φ ψ))
    · exact hMCS.mp_mem hψ (hMCS.cplSet_subset (EpsteinFormula.axiomK_mem_cplSet ψ φ))

/-- Implicational form of `IsMCS.imp_mem_iff`: $\varphi \to \psi \in \Sigma^+$ if and only if
$\varphi \in \Sigma^+ \implies \psi \in \Sigma^+$. -/
theorem imp_mem_iff_imp {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ ψ : EpsteinFormula} :
    .imp φ ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  rw [hMCS.imp_mem_iff, imp_iff_not_or]

/-- Biconditional property of an $\mathcal{F}\Lambda$-mcs: $\varphi \leftrightarrow \psi \in
\Sigma^+$ if and only if $(\varphi \in \Sigma^+ \leftrightarrow \psi \in \Sigma^+)$. -/
theorem iff_mem_iff {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ ψ : EpsteinFormula} :
    .iff φ ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  constructor
  · intro hiff
    exact ⟨fun hφ ↦ hMCS.mp_mem hφ
        (hMCS.mp_mem hiff (hMCS.cplSet_subset (EpsteinFormula.iff_elim_left_mem_cplSet φ ψ))),
      fun hψ ↦ hMCS.mp_mem hψ
        (hMCS.mp_mem hiff (hMCS.cplSet_subset (EpsteinFormula.iff_elim_right_mem_cplSet φ ψ)))⟩
  · intro heqv
    have h₁ : .imp φ ψ ∈ Γ := hMCS.imp_mem_iff_imp.mpr heqv.mp
    have h₂ : .imp ψ φ ∈ Γ := hMCS.imp_mem_iff_imp.mpr heqv.mpr
    exact hMCS.mp_mem h₂ (hMCS.mp_mem h₁
      (hMCS.cplSet_subset (EpsteinFormula.iff_intro_mem_cplSet φ ψ)))

/-- Closure of an $\mathcal{F}\Lambda$-mcs under provable implications: if $\varphi \in \Sigma^+$
and $\vdash_{\mathcal{F}\Lambda} \varphi \to \psi$, then $\psi \in \Sigma^+$. -/
theorem mem_of_mem_of_derivable_imp {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ)
    {φ ψ : EpsteinFormula} (hφ : φ ∈ Γ) (himp : Derivable Λ ∅ (.imp φ ψ)) : ψ ∈ Γ :=
  hMCS.mp_mem hφ (hMCS.mem_of_derivable_empty himp)

/-- First Epstein axiom inside an $\mathcal{F}\Lambda$-mcs: if $\varphi \looparrowright \psi \in
\Sigma^+$, then $\varphi \to \psi \in \Sigma^+$. -/
theorem imp_mem_of_epsteinImp_mem {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ)
    {φ ψ : EpsteinFormula} (h : .epsteinImp φ ψ ∈ Γ) : .imp φ ψ ∈ Γ :=
  hMCS.mp_mem h (hMCS.epsteinExt_subset
    (epsteinF_subset_epsteinExt Λ (epsteinImp_imp_imp_mem_epsteinF φ ψ)))

/-- Second Epstein axiom inside an $\mathcal{F}\Lambda$-mcs: $\varphi \vartriangle \psi \in
\Sigma^+$ if and only if $\varphi \looparrowright \psi \in \Sigma^+$, $\varphi \in \Sigma^+$, and
$\psi \in \Sigma^+$. -/
theorem epsteinAnd_mem_iff {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) {φ ψ : EpsteinFormula} :
    .epsteinAnd φ ψ ∈ Γ ↔ .epsteinImp φ ψ ∈ Γ ∧ φ ∈ Γ ∧ ψ ∈ Γ := by
  have hax : .iff (.epsteinAnd φ ψ) (.and (.epsteinImp φ ψ) (.and φ ψ)) ∈ Γ :=
    hMCS.epsteinExt_subset (epsteinF_subset_epsteinExt Λ (epsteinAnd_iff_mem_epsteinF φ ψ))
  rw [hMCS.iff_mem_iff.mp hax, hMCS.and_mem_iff, hMCS.and_mem_iff]

end IsMCS

/-! ### Syntactic $\mathsf{S}$-sets, canonical models, and strong completeness of $\mathcal{F}$ -/

/-- Minimal syntactic relation $\mathfrak{R}^{\Gamma}_{\mathsf{min}} = \{\langle \varphi, \psi
\rangle : \varphi \looparrowright \psi \in \Gamma\}$ determined by a formula set $\Gamma$. -/
def syntacticRelMin (Γ : Set EpsteinFormula) : SetRel EpsteinFormula EpsteinFormula :=
  {p | .epsteinImp p.1 p.2 ∈ Γ}

/-- Definitional expansion of `syntacticRelMin`. -/
theorem syntacticRelMin_def (Γ : Set EpsteinFormula) :
    syntacticRelMin Γ = {p | .epsteinImp p.1 p.2 ∈ Γ} := rfl

@[simp, grind =]
theorem mem_syntacticRelMin_iff {Γ : Set EpsteinFormula}
    {p : EpsteinFormula × EpsteinFormula} :
    p ∈ syntacticRelMin Γ ↔ .epsteinImp p.1 p.2 ∈ Γ := Iff.rfl

/-- Maximal syntactic relation $\mathfrak{R}^{\Gamma}_{\mathsf{max}} = \{\langle \varphi, \psi
\rangle : \varphi \looparrowright \psi \in \Gamma \text{ or } \varphi \to \psi \notin \Gamma\}$
determined by a formula set $\Gamma$. -/
def syntacticRelMax (Γ : Set EpsteinFormula) : SetRel EpsteinFormula EpsteinFormula :=
  {p | .epsteinImp p.1 p.2 ∈ Γ ∨ .imp p.1 p.2 ∉ Γ}

/-- Definitional expansion of `syntacticRelMax`. -/
theorem syntacticRelMax_def (Γ : Set EpsteinFormula) :
    syntacticRelMax Γ = {p | .epsteinImp p.1 p.2 ∈ Γ ∨ .imp p.1 p.2 ∉ Γ} := rfl

@[simp, grind =]
theorem mem_syntacticRelMax_iff {Γ : Set EpsteinFormula}
    {p : EpsteinFormula × EpsteinFormula} :
    p ∈ syntacticRelMax Γ ↔ .epsteinImp p.1 p.2 ∈ Γ ∨ .imp p.1 p.2 ∉ Γ := Iff.rfl

/-- The minimal syntactic relation is always contained in the maximal syntactic relation. -/
theorem syntacticRelMin_subset_syntacticRelMax (Γ : Set EpsteinFormula) :
    syntacticRelMin Γ ⊆ syntacticRelMax Γ :=
  fun _ h ↦ Or.inl h

/-- Syntactic Boolean valuation $v^{\Gamma} : \mathbb{N} \to \mathrm{Bool}$ assigning `true` to
$p_n$ if and only if $p_n \in \Gamma$. -/
noncomputable def syntacticVal (Γ : Set EpsteinFormula) : ℕ → Bool :=
  fun n ↦ @decide (.var n ∈ Γ) (Classical.propDecidable _)

/-- Definitional expansion of `syntacticVal`. -/
theorem syntacticVal_def (Γ : Set EpsteinFormula) :
    syntacticVal Γ = fun n ↦ @decide (.var n ∈ Γ) (Classical.propDecidable _) := rfl

@[simp, grind =]
theorem syntacticVal_eq_true_iff {Γ : Set EpsteinFormula} {n : ℕ} :
    syntacticVal Γ n = true ↔ .var n ∈ Γ :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Syntactic $\mathsf{S}$-set $\mathsf{S}^{\Gamma} = \{\langle v', \mathfrak{R}' \rangle :
v' = v^{\Gamma} \text{ and } \mathfrak{R}^{\Gamma}_{\mathsf{min}} \subseteq \mathfrak{R}' \subseteq
\mathfrak{R}^{\Gamma}_{\mathsf{max}}\}$ associated to a formula set $\Gamma$. -/
def syntacticSSet (Γ : Set EpsteinFormula) : Set EpsteinModel :=
  {N | N.val = syntacticVal Γ ∧ syntacticRelMin Γ ⊆ N.rel ∧ N.rel ⊆ syntacticRelMax Γ}

/-- Definitional expansion of `syntacticSSet`. -/
theorem syntacticSSet_def (Γ : Set EpsteinFormula) :
    syntacticSSet Γ =
      {N | N.val = syntacticVal Γ ∧ syntacticRelMin Γ ⊆ N.rel ∧ N.rel ⊆ syntacticRelMax Γ} := rfl

@[simp, grind =]
theorem mem_syntacticSSet_iff {Γ : Set EpsteinFormula} {N : EpsteinModel} :
    N ∈ syntacticSSet Γ ↔
      N.val = syntacticVal Γ ∧ syntacticRelMin Γ ⊆ N.rel ∧ N.rel ⊆ syntacticRelMax Γ := Iff.rfl

/-- Minimal canonical Epstein model $\langle v^{\Gamma}, \mathfrak{R}^{\Gamma}_{\mathsf{min}}
\rangle$ associated to a formula set $\Gamma$. -/
noncomputable def canonicalModelMin (Γ : Set EpsteinFormula) : EpsteinModel :=
  ⟨syntacticVal Γ, syntacticRelMin Γ⟩

/-- Definitional expansion of `canonicalModelMin`. -/
theorem canonicalModelMin_def (Γ : Set EpsteinFormula) :
    canonicalModelMin Γ = ⟨syntacticVal Γ, syntacticRelMin Γ⟩ := rfl

@[simp] theorem canonicalModelMin_val (Γ : Set EpsteinFormula) :
    (canonicalModelMin Γ).val = syntacticVal Γ := rfl

@[simp] theorem canonicalModelMin_rel (Γ : Set EpsteinFormula) :
    (canonicalModelMin Γ).rel = syntacticRelMin Γ := rfl

/-- `canonicalModelMin Γ` belongs to `syntacticSSet Γ`. -/
theorem canonicalModelMin_mem_syntacticSSet (Γ : Set EpsteinFormula) :
    canonicalModelMin Γ ∈ syntacticSSet Γ :=
  ⟨rfl, Set.Subset.rfl, syntacticRelMin_subset_syntacticRelMax Γ⟩

/-- Maximal canonical Epstein model $\langle v^{\Gamma}, \mathfrak{R}^{\Gamma}_{\mathsf{max}}
\rangle$ associated to a formula set $\Gamma$. -/
noncomputable def canonicalModelMax (Γ : Set EpsteinFormula) : EpsteinModel :=
  ⟨syntacticVal Γ, syntacticRelMax Γ⟩

/-- Definitional expansion of `canonicalModelMax`. -/
theorem canonicalModelMax_def (Γ : Set EpsteinFormula) :
    canonicalModelMax Γ = ⟨syntacticVal Γ, syntacticRelMax Γ⟩ := rfl

@[simp] theorem canonicalModelMax_val (Γ : Set EpsteinFormula) :
    (canonicalModelMax Γ).val = syntacticVal Γ := rfl

@[simp] theorem canonicalModelMax_rel (Γ : Set EpsteinFormula) :
    (canonicalModelMax Γ).rel = syntacticRelMax Γ := rfl

/-- `canonicalModelMax Γ` belongs to `syntacticSSet Γ`. -/
theorem canonicalModelMax_mem_syntacticSSet (Γ : Set EpsteinFormula) :
    canonicalModelMax Γ ∈ syntacticSSet Γ :=
  ⟨rfl, syntacticRelMin_subset_syntacticRelMax Γ, Set.Subset.rfl⟩

@[simp]
theorem syntacticVal_theory (M : EpsteinModel) : syntacticVal M.theory = M.val :=
  funext fun _ ↦ Bool.eq_iff_iff.mpr (by simp)

@[simp]
theorem syntacticRelMin_theory (M : EpsteinModel) :
    syntacticRelMin M.theory = M.rel \ M.omegaSet := by
  ext ⟨φ, ψ⟩
  simp only [mem_syntacticRelMin_iff, EpsteinModel.mem_theory_iff,
    EpsteinModel.satisfies_epsteinImp, Set.mem_sdiff, EpsteinModel.mem_omegaSet_iff]
  by_cases hφ : M.Satisfies φ <;> by_cases hψ : M.Satisfies ψ <;> simp [hφ, hψ]

@[simp]
theorem syntacticRelMax_theory (M : EpsteinModel) :
    syntacticRelMax M.theory = M.rel ∪ M.omegaSet := by
  ext ⟨φ, ψ⟩
  simp only [mem_syntacticRelMax_iff, EpsteinModel.mem_theory_iff,
    EpsteinModel.satisfies_epsteinImp, EpsteinModel.satisfies_imp, Set.mem_union,
    EpsteinModel.mem_omegaSet_iff]
  by_cases hφ : M.Satisfies φ <;> by_cases hψ : M.Satisfies ψ <;> simp [hφ, hψ]

/-- For every Epstein model $\mathfrak{M}$, the syntactic $\mathsf{S}$-set of its theory
$\mathsf{Th}(\mathfrak{M})$ coincides with its semantic $\mathsf{S}$-set
$\mathsf{S}^{\mathfrak{M}}$. -/
theorem syntacticSSet_theory_eq_sSet (M : EpsteinModel) :
    syntacticSSet M.theory = M.sSet := by
  ext N; simp

/-- Syntactic $\mathsf{S}$-set characterization of theoretical equivalence: for every Epstein model
$\mathfrak{M}$, $\mathsf{S}^{\mathsf{Th}(\mathfrak{M})} = \{\mathfrak{N} :
\mathsf{Th}(\mathfrak{M}) = \mathsf{Th}(\mathfrak{N})\}$. -/
theorem syntacticSSet_theory_eq (M : EpsteinModel) :
    syntacticSSet M.theory = {N : EpsteinModel | M.theory = N.theory} := by
  rw [syntacticSSet_theory_eq_sSet, M.sSet_eq_equivClass, M.equivClass_def]
  ext N
  simp [EpsteinModel.modelEquiv_def]

private lemma satisfies_iff_mem_of_mem_syntacticSSet {Λ Γ : Set EpsteinFormula}
    (hMCS : IsMCS Λ Γ) {M : EpsteinModel} (hM : M ∈ syntacticSSet Γ) (φ : EpsteinFormula) :
    M.Satisfies φ ↔ φ ∈ Γ := by
  rcases hM with ⟨hval, hmin, hmax⟩
  induction φ with
  | var n => simp [hval]
  | neg ψ ih => rw [EpsteinModel.satisfies_neg, ih, hMCS.neg_mem_iff]
  | or ψ χ ih₁ ih₂ => rw [EpsteinModel.satisfies_or, ih₁, ih₂, hMCS.or_mem_iff]
  | and ψ χ ih₁ ih₂ => rw [EpsteinModel.satisfies_and, ih₁, ih₂, hMCS.and_mem_iff]
  | imp ψ χ ih₁ ih₂ => rw [EpsteinModel.satisfies_imp, ih₁, ih₂, hMCS.imp_mem_iff_imp]
  | iff ψ χ ih₁ ih₂ => rw [EpsteinModel.satisfies_iff, ih₁, ih₂, hMCS.iff_mem_iff]
  | epsteinImp ψ χ ih₁ ih₂ =>
    rw [EpsteinModel.satisfies_epsteinImp, ih₁, ih₂, ← hMCS.imp_mem_iff_imp]
    exact ⟨fun ⟨himp, hrel⟩ ↦ (hmax hrel).resolve_right (not_not.mpr himp),
      fun he ↦ ⟨hMCS.imp_mem_of_epsteinImp_mem he, hmin he⟩⟩
  | epsteinAnd ψ χ ih₁ ih₂ =>
    rw [EpsteinModel.satisfies_epsteinAnd, ih₁, ih₂, hMCS.epsteinAnd_mem_iff]
    refine ⟨fun ⟨hψ, hχ, hrel⟩ ↦ ?_, fun ⟨he, hψ, hχ⟩ ↦ ⟨hψ, hχ, hmin he⟩⟩
    have himp : .imp ψ χ ∈ Γ := hMCS.imp_mem_iff.mpr (Or.inr hχ)
    exact ⟨(hmax hrel).resolve_right (not_not.mpr himp), hψ, hχ⟩

/-- Every model in `syntacticSSet Γ` for an $\mathcal{F}\Lambda$-mcs $\Gamma$ has exact theory
$\mathsf{Th}(\mathfrak{M}) = \Gamma$. -/
theorem theory_eq_of_mem_syntacticSSet {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ)
    {M : EpsteinModel} (hM : M ∈ syntacticSSet Γ) : M.theory = Γ :=
  Set.ext (satisfies_iff_mem_of_mem_syntacticSSet hMCS hM)

/-- Characterization of all models of an $\mathcal{F}\Lambda$-maximal consistent set $\Sigma^+$: an
Epstein model $\mathfrak{M}$ satisfies $\Sigma^+$ if and only if
$\mathfrak{M} \in \mathsf{S}^{\Sigma^+}$. -/
theorem satisfiesSet_iff_mem_syntacticSSet {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ)
    (M : EpsteinModel) : M.SatisfiesSet Γ ↔ M ∈ syntacticSSet Γ := by
  constructor
  · intro hSat
    have hth : M.theory = Γ := by
      ext φ
      refine ⟨fun hφ ↦ Classical.byContradiction fun hnot ↦ ?_, fun hφ ↦ hSat φ hφ⟩
      exact (EpsteinModel.satisfies_neg M φ).mp (hSat _ (hMCS.neg_mem_iff.mpr hnot)) hφ
    rw [← hth, syntacticSSet_theory_eq_sSet]
    exact M.self_mem_sSet
  · intro hM φ hφ
    exact (satisfies_iff_mem_of_mem_syntacticSSet hMCS hM φ).mpr hφ

/-- Set equality form of `satisfiesSet_iff_mem_syntacticSSet`: the set of all Epstein models
verifying an $\mathcal{F}\Lambda$-mcs $\Sigma^+$ is $\mathsf{S}^{\Sigma^+}$. -/
theorem setOf_satisfiesSet_eq_syntacticSSet {Λ Γ : Set EpsteinFormula} (hMCS : IsMCS Λ Γ) :
    {M : EpsteinModel | M.SatisfiesSet Γ} = syntacticSSet Γ :=
  Set.ext (satisfiesSet_iff_mem_syntacticSSet hMCS)

private lemma satisfies_of_mem_epsteinF {φ : EpsteinFormula} (hφ : φ ∈ epsteinF)
    (M : EpsteinModel) : M.Satisfies φ := by
  have hcl := mem_epsteinExt_iff_closure.mp hφ
  clear hφ
  induction hcl generalizing M with
  | cpl h0 => exact M.satisfies_of_isClassicalTautology h0
  | axiomImp =>
    rw [epsteinAxiomImp_def]
    simp only [EpsteinModel.satisfies_imp, EpsteinModel.satisfies_epsteinImp]
    exact fun h ↦ h.1
  | axiomAnd =>
    rw [epsteinAxiomAnd_def]
    simp only [EpsteinModel.satisfies_iff, EpsteinModel.satisfies_epsteinAnd,
      EpsteinModel.satisfies_and, EpsteinModel.satisfies_epsteinImp]
    exact ⟨fun ⟨h0, h1, hr⟩ ↦ ⟨⟨fun _ ↦ h1, hr⟩, h0, h1⟩,
      fun ⟨⟨_, hr⟩, h0, h1⟩ ↦ ⟨h0, h1, hr⟩⟩
  | ax h0 => exact False.elim h0
  | subst _ σ ih => exact (M.satisfies_pullback σ _).mp (ih (M.pullback σ))
  | mp _ _ ih₁ ih₂ => exact (M.satisfies_imp _ _).mp (ih₂ M) (ih₁ M)

private lemma entails_of_derivable_base {Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hd : Derivable ∅ Γ φ) : EpsteinModel.Entails Γ φ := by
  rw [EpsteinModel.entails_iff]
  intro M hM
  have hcl := derivable_iff_mpClosure.mp hd
  clear hd
  induction hcl with
  | base hmem =>
    rcases hmem with hF | hΓ
    · exact satisfies_of_mem_epsteinF hF M
    · exact EpsteinModel.satisfiesSet_iff.mp hM _ hΓ
  | mp _ _ ih₁ ih₂ => exact (M.satisfies_imp _ _).mp ih₂ ih₁

/-- Relation-class soundness for extensions $\mathcal{F}\Lambda$: if every relation in $\mathsf{R}$
validates all substitution instances of $\Lambda$, then $\Sigma \vdash_{\mathcal{F}\Lambda} \varphi$
implies $\Sigma \vDash_{\mathsf{R}} \varphi$. -/
theorem relEntails_of_derivable {ℛ : Set (SetRel EpsteinFormula EpsteinFormula)}
    {Λ Γ : Set EpsteinFormula}
    (hΛ : ∀ R ∈ ℛ, EpsteinModel.RelValidSet R (substInstances Λ))
    {φ : EpsteinFormula} (hd : Derivable Λ Γ φ) :
    EpsteinModel.RelEntails ℛ Γ φ := by
  rw [EpsteinModel.relEntails_iff]
  intro M hR hMΓ
  have hbase := (derivable_iff_base_derivable_substInstances Λ Γ φ).mp hd
  refine EpsteinModel.entails_iff.mp (entails_of_derivable_base hbase) M ?_
  rw [EpsteinModel.satisfiesSet_union]
  refine ⟨EpsteinModel.satisfiesSet_iff.mpr fun ψ hψ ↦ ?_, hMΓ⟩
  exact EpsteinModel.relValid_iff.mp (EpsteinModel.relValidSet_iff.mp (hΛ M.rel hR) ψ hψ) M.val

/-- Theorem-level soundness for $\mathcal{F}\Lambda$ over a class of Epstein relations
$\mathsf{R}$. -/
theorem relClassValid_epsteinExt {ℛ : Set (SetRel EpsteinFormula EpsteinFormula)}
    {Λ : Set EpsteinFormula}
    (hΛ : ∀ φ ∈ Λ, ∀ σ : EpsteinSubst, EpsteinModel.RelClassValid ℛ (σ φ))
    {φ : EpsteinFormula} (hφ : φ ∈ epsteinExt Λ) :
    EpsteinModel.RelClassValid ℛ φ := by
  rw [← EpsteinModel.relEntails_empty_premises]
  refine relEntails_of_derivable (fun R hR ↦ EpsteinModel.relValidSet_iff.mpr ?_)
    (derivable_empty_iff.mpr hφ)
  rintro _ ⟨ψ, hψ, σ, rfl⟩
  exact EpsteinModel.relClassValid_iff.mp (hΛ ψ hψ σ) R hR

/-- Strong soundness and completeness of the base system $\mathcal{F}$ with respect to all
generalised Epstein models: $\Sigma \vdash \varphi \iff \Sigma \vDash \varphi$. -/
theorem derivable_empty_iff_entails (Γ : Set EpsteinFormula) (φ : EpsteinFormula) :
    Derivable ∅ Γ φ ↔ EpsteinModel.Entails Γ φ := by
  refine ⟨entails_of_derivable_base, fun hent ↦ Classical.byContradiction fun hnd ↦ ?_⟩
  have hcons : IsConsistent ∅ (insert (.neg φ) Γ) :=
    isConsistent_insert_neg_iff.mpr hnd
  obtain ⟨Δ, hsub, hMCS⟩ := exists_isMCS_superset hcons
  let M := canonicalModelMin Δ
  have hMΔ : M.SatisfiesSet Δ :=
    (satisfiesSet_iff_mem_syntacticSSet hMCS M).mpr (canonicalModelMin_mem_syntacticSSet Δ)
  have hMΓ : M.SatisfiesSet Γ :=
    EpsteinModel.satisfiesSet_mono ((Set.subset_insert _ _).trans hsub) hMΔ
  have hsatφ : M.Satisfies φ := EpsteinModel.entails_iff.mp hent M hMΓ
  have hsatnφ : M.Satisfies (.neg φ) :=
    EpsteinModel.satisfiesSet_iff.mp hMΔ (.neg φ) (hsub (Set.mem_insert (.neg φ) Γ))
  exact (EpsteinModel.satisfies_neg M φ).mp hsatnφ hsatφ

/-- Weak soundness and completeness of $\mathcal{F}$: $\varphi \in \mathcal{F}$ if and only if
$\varphi$ holds in every generalised Epstein model. -/
theorem mem_epsteinF_iff_valid (φ : EpsteinFormula) :
    φ ∈ epsteinF ↔ ∀ M : EpsteinModel, M.Satisfies φ := by
  rw [← derivable_empty_empty_iff, derivable_empty_iff_entails, EpsteinModel.entails_empty_iff]

/-- For every generalised Epstein model $\mathfrak{M}$, its theory $\mathsf{Th}(\mathfrak{M})$ is a
maximal consistent set over $\mathcal{F}$. -/
theorem theory_isMCS_empty (M : EpsteinModel) : IsMCS ∅ M.theory := by
  refine ⟨fun hbot ↦ M.not_satisfies_falsum
    (EpsteinModel.entails_iff.mp (entails_of_derivable_base hbot) M M.satisfiesSet_theory),
    fun Δ hssub hcons ↦ ?_⟩
  obtain ⟨φ, hφΔ, hφM⟩ := Set.exists_of_ssubset hssub
  have hnφM : .neg φ ∈ M.theory := by simpa using hφM
  have hnφΔ : .neg φ ∈ Δ := hssub.subset hnφM
  exact hcons ((Derivable.of_mem hφΔ).mp
    ((Derivable.of_mem hnφΔ).mp (.of_mem_cplSet (EpsteinFormula.neg_imp_falsum_mem_cplSet φ))))

end Papers.arxiv_2402_12931

end
