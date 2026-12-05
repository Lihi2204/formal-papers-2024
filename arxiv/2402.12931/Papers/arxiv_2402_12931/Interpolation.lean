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
# Craig Interpolation, Realisable and Separable Pairs, and Disjoint-Variable Trichotomy

This module formalizes realisable and separable formula-set pairs, interpolants, the 0-ary-free
disjoint-variable counterexample to unguarded interpolation, both sharp repaired forms of the Craig
interpolation theorem for the base Epstein logic $\mathcal{F}$, and the closing remarks on
alternative canonical relations and Epstein implication:

- `formulaSetVars`, `IsRealisablePair`, `SeparatesPair`, `IsSeparablePair`: variable sets
  $\mathcal{V}(\Gamma)$, realisable pairs $\langle \Gamma, \Sigma \rangle$ witnessing simultaneous
  satisfaction of $\Gamma$ and refutation of $\Sigma$ in a generalised Epstein model, and separable
  pairs separated by an interpolant formula over $\mathcal{V}(\Gamma) \cap \mathcal{V}(\Sigma)$.
- `IsInterpolant`, `HasInterpolant`, `hasInterpolant_iff_isSeparablePair`: Craig interpolants for
  $\varphi \to \psi \in \mathcal{F}$ and equivalence between existence of an interpolant and
  separability of $\langle \{\varphi\}, \{\psi\} \rangle$.
- `imp_mem_epsteinF_and_not_hasInterpolant_disjoint`, `not_forall_imp_mem_epsteinF_hasInterpolant`:
  disproof of the unguarded literal interpolation claim in the 0-ary-free language via
  $(p_1 \land \neg p_1) \to (p_2 \lor \neg p_2) \in \mathcal{F}$.
- `interpVal`, `interpRel`, `interpModel`, `hasInterpolant_of_imp_mem_epsteinF`,
  `neg_mem_epsteinF_or_mem_epsteinF_of_imp_mem_of_disjoint`, `interpolation_trichotomy`,
  `epsteinAnd_imp_imp_hasInterpolant_nondegenerate`: canonical separating Epstein models, sharp
  Craig interpolation whenever $\mathcal{V}(\varphi) \cap \mathcal{V}(\psi) \ne \emptyset$, the
  unconditional Craig/Lyndon trichotomy ($\neg \varphi \in \mathcal{F}$ or $\psi \in \mathcal{F}$
  or $\varphi, \psi$ have an interpolant), and a non-degenerate Epstein-connective witness.
- `interpRelAlt`, `interpRel_singletons_var_eq_empty`, `interpRelAlt_singletons_var_eq_univ`,
  `epsteinImp_notMem_epsteinF`, `epsteinImp_interpolation_vacuous`: radical divergence between the
  two canonical relation recipes on $\langle \{p_0\}, \{p_1\} \rangle$, and vacuous interpolation
  for Epstein implication $\looparrowright$.

## Main declarations

- `formulaSetVars`, `IsRealisablePair`, `imp_notMem_epsteinF_iff_isRealisablePair`,
  `not_isRealisablePair_singletons_iff`: occurring variables of formula sets and realisable pairs.
- `SeparatesPair`, `IsSeparablePair`, `IsInterpolant`, `HasInterpolant`,
  `separatesPair_singletons_iff_isInterpolant`, `hasInterpolant_iff_isSeparablePair`: separable
  pairs and Craig interpolants.
- `imp_mem_epsteinF_and_not_hasInterpolant_disjoint`, `not_forall_imp_mem_epsteinF_hasInterpolant`:
  0-ary-free disjoint-variable counterexample to unguarded interpolation.
- `interpVal`, `interpRel`, `interpModel`, `hasInterpolant_of_imp_mem_epsteinF`,
  `neg_mem_epsteinF_or_mem_epsteinF_of_imp_mem_of_disjoint`, `interpolation_trichotomy`,
  `epsteinAnd_imp_imp_hasInterpolant_nondegenerate`: canonical separating model construction,
  repaired Craig interpolation under shared variables, unconditional interpolation trichotomy, and
  non-degenerate witness $(p_0 \vartriangle p_1) \to (p_0 \to p_1) \in \mathcal{F}$.
- `interpRelAlt`, `interpRel_singletons_var_eq_empty`, `interpRelAlt_singletons_var_eq_univ`:
  alternative relation definition and explicit $\emptyset$ vs $\mathrm{FOR}^2$ divergence witness.
- `epsteinImp_notMem_epsteinF`, `epsteinImp_interpolation_vacuous`: refutability of every Epstein
  implication $\varphi \looparrowright \psi$ in the empty-relation model and vacuous interpolation
  for $\looparrowright$.

## Source correspondence

- `Epstein_semantics_krawczyk.tex`
  (Section 7, lines 513--519, Theorem 7.1, `\label{t:interpolation}`):
  `IsInterpolant`, `HasInterpolant`, `imp_mem_epsteinF_and_not_hasInterpolant_disjoint`,
  `not_forall_imp_mem_epsteinF_hasInterpolant`, `hasInterpolant_of_imp_mem_epsteinF`,
  `neg_mem_epsteinF_or_mem_epsteinF_of_imp_mem_of_disjoint`, `interpolation_trichotomy`,
  `epsteinAnd_imp_imp_hasInterpolant_nondegenerate`.
- `Epstein_semantics_krawczyk.tex`
  (Section 7, lines 520--523, Definition 7.2, `\label{d:realisable pairs}`):
  `IsRealisablePair`, `isRealisablePair_mono`, `imp_notMem_epsteinF_iff_isRealisablePair`,
  `not_isRealisablePair_singletons_iff`.
- `Epstein_semantics_krawczyk.tex`
  (Section 7, lines 524--526, Definition 7.3, `\label{d:separable pairs}`):
  `formulaSetVars`, `SeparatesPair`, `IsSeparablePair`,
  `separatesPair_singletons_iff_isInterpolant`, `hasInterpolant_iff_isSeparablePair`.
- `Epstein_semantics_krawczyk.tex`
  (Section 7, lines 551--558 and Remark 7.4, lines 592--594):
  `interpVal`, `interpRel`, `interpModel`, `interpRelAlt`, `interpRel_singletons_var_eq_empty`,
  `interpRelAlt_singletons_var_eq_univ`.
- `Epstein_semantics_krawczyk.tex`
  (Section 7, Remark 7.5, lines 601--606):
  `epsteinImp_notMem_epsteinF`, `epsteinImp_interpolation_vacuous`.

## Formalization notes

- In Theorem 7.1 (`\label{t:interpolation}`, lines 516--518), the source states without variable
  side-conditions that $\varphi \to \psi \in \mathcal{F}$ implies the existence of $\chi \in
  \mathrm{FOR}$ with $\mathcal{V}(\chi) \subseteq \mathcal{V}(\varphi) \cap \mathcal{V}(\psi)$,
  $\varphi \to \chi \in \mathcal{F}$, and $\chi \to \psi \in \mathcal{F}$. Because `FOR` has no
  primitive 0-ary connectives ($\top$ and $\bot$ are defined abbreviations built from $p_0$, Section
  2, line 101), every formula $\chi \in \mathrm{FOR}$ satisfies $\mathcal{V}(\chi) \ne \emptyset$
  (`EpsteinFormula.vars_nonempty`). Hence when $\mathcal{V}(\varphi) \cap \mathcal{V}(\psi) =
  \emptyset$, no formula $\chi$ can satisfy $\mathcal{V}(\chi) \subseteq \emptyset$: for example,
  $(p_1 \land \neg p_1) \to (p_2 \lor \neg p_2) \in \mathcal{F}$ has no interpolant in `FOR`
  (`imp_mem_epsteinF_and_not_hasInterpolant_disjoint`,
  `not_forall_imp_mem_epsteinF_hasInterpolant`). In the source proof (lines 566--585), invoking
  $\{\bot\}$ and $\{\neg \bot\}$ as separators implicitly requires a shared variable $p_r \in
  \mathcal{V}(\Gamma_j) \cap \mathcal{V}(\Sigma_k)$ from which $\bot_r := \neg(p_r \lor \neg p_r)$
  and $\top_r := p_r \lor \neg p_r$ can be formed; in addition, line 575 writes
  $\{\neg(\gamma \vartriangle \delta)\}$ for both cases (c) and (d), whereas case (c) requires
  $\{\neg(\gamma \looparrowright \delta)\}$. We formalize (see `README.md#formalization-notes`)
  both the counterexample to the unguarded statement and two sharp repairs:
  `hasInterpolant_of_imp_mem_epsteinF` (under `(φ.vars ∩ ψ.vars).Nonempty`) and
  `interpolation_trichotomy` (requiring zero extra hypotheses:
  $\neg \varphi \in \mathcal{F} \lor \psi \in \mathcal{F} \lor
  \mathrm{HasInterpolant}\;\varphi\;\psi$).
-/

@[expose] public section

namespace Papers.arxiv_2402_12931

/-! ### Occurring variables of formula sets, realisable pairs, and separable pairs -/

/-- Set $\mathcal{V}(\Gamma) = \bigcup_{\varphi \in \Gamma} \mathcal{V}(\varphi)$ of propositional
variable indices occurring in a set $\Gamma$ of Epstein formulas. -/
def formulaSetVars (Γ : Set EpsteinFormula) : Set ℕ :=
  ⋃ φ ∈ Γ, (φ.vars : Set ℕ)

/-- Definitional expansion of `formulaSetVars`. -/
theorem formulaSetVars_def (Γ : Set EpsteinFormula) :
    formulaSetVars Γ = ⋃ φ ∈ Γ, (φ.vars : Set ℕ) := rfl

@[simp, grind =]
theorem mem_formulaSetVars_iff {Γ : Set EpsteinFormula} {n : ℕ} :
    n ∈ formulaSetVars Γ ↔ ∃ φ ∈ Γ, n ∈ φ.vars := by
  simp [formulaSetVars_def]

@[simp]
theorem formulaSetVars_empty : formulaSetVars ∅ = ∅ := by
  ext n; simp

@[simp]
theorem formulaSetVars_singleton (φ : EpsteinFormula) :
    formulaSetVars {φ} = (φ.vars : Set ℕ) := by
  ext n; simp

@[simp]
theorem formulaSetVars_insert (φ : EpsteinFormula) (Γ : Set EpsteinFormula) :
    formulaSetVars (insert φ Γ) = (φ.vars : Set ℕ) ∪ formulaSetVars Γ := by
  ext n; simp [or_and_right, exists_or]

@[simp]
theorem formulaSetVars_union (Γ Δ : Set EpsteinFormula) :
    formulaSetVars (Γ ∪ Δ) = formulaSetVars Γ ∪ formulaSetVars Δ := by
  ext n; simp [or_and_right, exists_or]

/-- Monotonicity of `formulaSetVars` with respect to set inclusion. -/
theorem formulaSetVars_mono {Γ Δ : Set EpsteinFormula} (h : Γ ⊆ Δ) :
    formulaSetVars Γ ⊆ formulaSetVars Δ :=
  Set.biUnion_mono h fun _ _ ↦ Set.Subset.rfl

private lemma subset_formulaSetVars_of_mem {Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hφ : φ ∈ Γ) : (φ.vars : Set ℕ) ⊆ formulaSetVars Γ :=
  fun _ hn ↦ mem_formulaSetVars_iff.mpr ⟨φ, hφ, hn⟩

/-- Realisability of a pair $\langle \Gamma, \Delta \rangle$ of formula sets: there exists a
generalised Epstein model $\mathfrak{M}$ satisfying every formula in $\Gamma$ and refuting every
formula in $\Delta$. -/
def IsRealisablePair (Γ Δ : Set EpsteinFormula) : Prop :=
  ∃ M : EpsteinModel, (∀ φ ∈ Γ, M.Satisfies φ) ∧ (∀ ψ ∈ Δ, ¬ M.Satisfies ψ)

/-- Definitional expansion of `IsRealisablePair`. -/
theorem isRealisablePair_def (Γ Δ : Set EpsteinFormula) :
    IsRealisablePair Γ Δ =
      ∃ M : EpsteinModel, (∀ φ ∈ Γ, M.Satisfies φ) ∧ (∀ ψ ∈ Δ, ¬ M.Satisfies ψ) := rfl

@[grind =]
theorem isRealisablePair_iff {Γ Δ : Set EpsteinFormula} :
    IsRealisablePair Γ Δ ↔
      ∃ M : EpsteinModel, (∀ φ ∈ Γ, M.Satisfies φ) ∧ (∀ ψ ∈ Δ, ¬ M.Satisfies ψ) := Iff.rfl

/-- Downward monotonicity of `IsRealisablePair` in both components. -/
theorem isRealisablePair_mono {Γ₁ Γ₂ Δ₁ Δ₂ : Set EpsteinFormula} (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂)
    (h : IsRealisablePair Γ₂ Δ₂) : IsRealisablePair Γ₁ Δ₁ := by
  rcases h with ⟨M, hMΓ, hMΔ⟩
  exact ⟨M, fun φ hφ ↦ hMΓ φ (hΓ hφ), fun ψ hψ ↦ hMΔ ψ (hΔ hψ)⟩

/-- For any formulas $\varphi, \psi$, $\varphi \to \psi \notin \mathcal{F}$ holds if and only if the
singleton pair $\langle \{\varphi\}, \{\psi\} \rangle$ is realisable. -/
theorem imp_notMem_epsteinF_iff_isRealisablePair (φ ψ : EpsteinFormula) :
    .imp φ ψ ∉ epsteinF ↔ IsRealisablePair {φ} {ψ} := by
  rw [mem_epsteinF_iff_valid, isRealisablePair_iff]
  simp only [EpsteinModel.satisfies_imp, Set.mem_singleton_iff, forall_eq, not_forall,
    exists_prop]

/-- Dual form of `imp_notMem_epsteinF_iff_isRealisablePair`: $\langle \{\varphi\}, \{\psi\} \rangle$
is not realisable if and only if $\varphi \to \psi \in \mathcal{F}$. -/
theorem not_isRealisablePair_singletons_iff (φ ψ : EpsteinFormula) :
    ¬ IsRealisablePair {φ} {ψ} ↔ .imp φ ψ ∈ epsteinF := by
  rw [← imp_notMem_epsteinF_iff_isRealisablePair, Classical.not_not]

/-- Predicate that $\{\chi\}$ separates the pair $\langle \Gamma, \Delta \rangle$:
$\mathcal{V}(\chi) \subseteq \mathcal{V}(\Gamma) \cap \mathcal{V}(\Delta)$ and neither
$\langle \Gamma, \{\chi\} \rangle$ nor $\langle \{\chi\}, \Delta \rangle$ is realisable. -/
def SeparatesPair (χ : EpsteinFormula) (Γ Δ : Set EpsteinFormula) : Prop :=
  (χ.vars : Set ℕ) ⊆ formulaSetVars Γ ∩ formulaSetVars Δ ∧
    ¬ IsRealisablePair Γ {χ} ∧ ¬ IsRealisablePair {χ} Δ

/-- Definitional expansion of `SeparatesPair`. -/
theorem separatesPair_def (χ : EpsteinFormula) (Γ Δ : Set EpsteinFormula) :
    SeparatesPair χ Γ Δ =
      ((χ.vars : Set ℕ) ⊆ formulaSetVars Γ ∩ formulaSetVars Δ ∧
        ¬ IsRealisablePair Γ {χ} ∧ ¬ IsRealisablePair {χ} Δ) := rfl

@[grind =]
theorem separatesPair_iff {χ : EpsteinFormula} {Γ Δ : Set EpsteinFormula} :
    SeparatesPair χ Γ Δ ↔
      (χ.vars : Set ℕ) ⊆ formulaSetVars Γ ∩ formulaSetVars Δ ∧
        ¬ IsRealisablePair Γ {χ} ∧ ¬ IsRealisablePair {χ} Δ := Iff.rfl

/-- Separability of a pair $\langle \Gamma, \Delta \rangle$: existence of a formula $\chi$ such that
`SeparatesPair χ Γ Δ`. -/
def IsSeparablePair (Γ Δ : Set EpsteinFormula) : Prop :=
  ∃ χ : EpsteinFormula, SeparatesPair χ Γ Δ

/-- Definitional expansion of `IsSeparablePair`. -/
theorem isSeparablePair_def (Γ Δ : Set EpsteinFormula) :
    IsSeparablePair Γ Δ = ∃ χ : EpsteinFormula, SeparatesPair χ Γ Δ := rfl

@[grind =]
theorem isSeparablePair_iff {Γ Δ : Set EpsteinFormula} :
    IsSeparablePair Γ Δ ↔ ∃ χ : EpsteinFormula, SeparatesPair χ Γ Δ := Iff.rfl

/-- Predicate that $\chi$ is a Craig interpolant for $\varphi$ and $\psi$ in $\mathcal{F}$:
$\mathcal{V}(\chi) \subseteq \mathcal{V}(\varphi) \cap \mathcal{V}(\psi)$, $\varphi \to \chi \in
\mathcal{F}$, and $\chi \to \psi \in \mathcal{F}$. -/
def IsInterpolant (φ ψ χ : EpsteinFormula) : Prop :=
  χ.vars ⊆ φ.vars ∩ ψ.vars ∧ .imp φ χ ∈ epsteinF ∧ .imp χ ψ ∈ epsteinF

/-- Definitional expansion of `IsInterpolant`. -/
theorem isInterpolant_def (φ ψ χ : EpsteinFormula) :
    IsInterpolant φ ψ χ =
      (χ.vars ⊆ φ.vars ∩ ψ.vars ∧ .imp φ χ ∈ epsteinF ∧ .imp χ ψ ∈ epsteinF) := rfl

@[grind =]
theorem isInterpolant_iff {φ ψ χ : EpsteinFormula} :
    IsInterpolant φ ψ χ ↔
      χ.vars ⊆ φ.vars ∩ ψ.vars ∧ .imp φ χ ∈ epsteinF ∧ .imp χ ψ ∈ epsteinF := Iff.rfl

/-- Existence of a Craig interpolant for $\varphi$ and $\psi$ in $\mathcal{F}$. -/
def HasInterpolant (φ ψ : EpsteinFormula) : Prop :=
  ∃ χ : EpsteinFormula, IsInterpolant φ ψ χ

/-- Definitional expansion of `HasInterpolant`. -/
theorem hasInterpolant_def (φ ψ : EpsteinFormula) :
    HasInterpolant φ ψ = ∃ χ : EpsteinFormula, IsInterpolant φ ψ χ := rfl

@[grind =]
theorem hasInterpolant_iff {φ ψ : EpsteinFormula} :
    HasInterpolant φ ψ ↔ ∃ χ : EpsteinFormula, IsInterpolant φ ψ χ := Iff.rfl

/-- A formula $\chi$ separates $\langle \{\varphi\}, \{\psi\} \rangle$ if and only if $\chi$ is a
Craig interpolant for $\varphi$ and $\psi$. -/
theorem separatesPair_singletons_iff_isInterpolant (φ ψ χ : EpsteinFormula) :
    SeparatesPair χ {φ} {ψ} ↔ IsInterpolant φ ψ χ := by
  rw [separatesPair_iff, isInterpolant_iff, formulaSetVars_singleton, formulaSetVars_singleton,
    ← Finset.coe_inter, Finset.coe_subset, not_isRealisablePair_singletons_iff,
    not_isRealisablePair_singletons_iff]

/-- Existence of a Craig interpolant for $\varphi$ and $\psi$ is equivalent to separability of the
singleton pair $\langle \{\varphi\}, \{\psi\} \rangle$. -/
theorem hasInterpolant_iff_isSeparablePair (φ ψ : EpsteinFormula) :
    HasInterpolant φ ψ ↔ IsSeparablePair {φ} {ψ} :=
  exists_congr fun χ ↦ (separatesPair_singletons_iff_isInterpolant φ ψ χ).symm

/-! ### Disproof of unguarded disjoint-variable interpolation in the 0-ary-free language -/

/-- Concrete counterexample to unguarded Craig interpolation in the 0-ary-free language `FOR`:
$(p_1 \land \neg p_1) \to (p_2 \lor \neg p_2) \in \mathcal{F}$, yet no formula $\chi \in
\mathrm{FOR}$ is an interpolant because $\mathcal{V}(p_1 \land \neg p_1) \cap
\mathcal{V}(p_2 \lor \neg p_2) = \emptyset$ while every $\chi \in \mathrm{FOR}$ contains at least
one variable. -/
theorem imp_mem_epsteinF_and_not_hasInterpolant_disjoint :
    EpsteinFormula.imp (.and (.var 1) (.neg (.var 1))) (.or (.var 2) (.neg (.var 2))) ∈ epsteinF ∧
      ¬ HasInterpolant (.and (.var 1) (.neg (.var 1))) (.or (.var 2) (.neg (.var 2))) := by
  refine ⟨?_, ?_⟩
  · rw [mem_epsteinF_iff_valid]
    intro M
    simp only [EpsteinModel.satisfies_imp, EpsteinModel.satisfies_and, EpsteinModel.satisfies_neg]
    rintro ⟨h1, hn1⟩
    exact False.elim (hn1 h1)
  · rintro ⟨χ, hvars, -, -⟩
    obtain ⟨n, hn⟩ := χ.vars_nonempty
    have hn' := hvars hn
    simp at hn'

/-- Negation of the unguarded universally quantified interpolation claim over the 0-ary-free
language `FOR`. -/
theorem not_forall_imp_mem_epsteinF_hasInterpolant :
    ¬ ∀ φ ψ : EpsteinFormula, .imp φ ψ ∈ epsteinF → HasInterpolant φ ψ := by
  intro h
  obtain ⟨himp, hno⟩ := imp_mem_epsteinF_and_not_hasInterpolant_disjoint
  exact hno (h _ _ himp)

/-! ### Canonical separating model and sharp Craig interpolation Theorems -/

/-- Canonical valuation $v_{\Gamma,\Delta} : \mathbb{N} \to \mathrm{Bool}$ for a pair
$\langle \Gamma, \Delta \rangle$, assigning `true` to $p_n$ iff $p_n \in \Gamma$ or
$\neg p_n \in \Delta$. -/
noncomputable def interpVal (Γ Δ : Set EpsteinFormula) : ℕ → Bool :=
  fun n ↦ @decide (.var n ∈ Γ ∨ .neg (.var n) ∈ Δ) (Classical.propDecidable _)

/-- Definitional expansion of `interpVal`. -/
theorem interpVal_def (Γ Δ : Set EpsteinFormula) :
    interpVal Γ Δ =
      fun n ↦ @decide (.var n ∈ Γ ∨ .neg (.var n) ∈ Δ) (Classical.propDecidable _) := rfl

@[simp, grind =]
theorem interpVal_eq_true_iff {Γ Δ : Set EpsteinFormula} {n : ℕ} :
    interpVal Γ Δ n = true ↔ .var n ∈ Γ ∨ .neg (.var n) ∈ Δ :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Canonical relatedness relation $\mathfrak{R}_{\Gamma,\Delta} \subseteq \mathrm{FOR}^2$ for a
pair $\langle \Gamma, \Delta \rangle$, containing $\langle \varphi, \psi \rangle$ iff at least one
of $\varphi \looparrowright \psi \in \Gamma$, $\varphi \vartriangle \psi \in \Gamma$,
$\neg(\varphi \looparrowright \psi) \in \Delta$, or $\neg(\varphi \vartriangle \psi) \in \Delta$
holds. -/
def interpRel (Γ Δ : Set EpsteinFormula) : SetRel EpsteinFormula EpsteinFormula :=
  {p | .epsteinImp p.1 p.2 ∈ Γ ∨ .epsteinAnd p.1 p.2 ∈ Γ ∨
    .neg (.epsteinImp p.1 p.2) ∈ Δ ∨ .neg (.epsteinAnd p.1 p.2) ∈ Δ}

/-- Definitional expansion of `interpRel`. -/
theorem interpRel_def (Γ Δ : Set EpsteinFormula) :
    interpRel Γ Δ =
      {p | .epsteinImp p.1 p.2 ∈ Γ ∨ .epsteinAnd p.1 p.2 ∈ Γ ∨
        .neg (.epsteinImp p.1 p.2) ∈ Δ ∨ .neg (.epsteinAnd p.1 p.2) ∈ Δ} := rfl

@[simp, grind =]
theorem mem_interpRel_iff {Γ Δ : Set EpsteinFormula} {p : EpsteinFormula × EpsteinFormula} :
    p ∈ interpRel Γ Δ ↔
      .epsteinImp p.1 p.2 ∈ Γ ∨ .epsteinAnd p.1 p.2 ∈ Γ ∨
        .neg (.epsteinImp p.1 p.2) ∈ Δ ∨ .neg (.epsteinAnd p.1 p.2) ∈ Δ := Iff.rfl

/-- Canonical separating Epstein model $\langle v_{\Gamma,\Delta}, \mathfrak{R}_{\Gamma,\Delta}
\rangle$ associated to a pair $\langle \Gamma, \Delta \rangle$. -/
noncomputable def interpModel (Γ Δ : Set EpsteinFormula) : EpsteinModel :=
  ⟨interpVal Γ Δ, interpRel Γ Δ⟩

/-- Definitional expansion of `interpModel`. -/
theorem interpModel_def (Γ Δ : Set EpsteinFormula) :
    interpModel Γ Δ = ⟨interpVal Γ Δ, interpRel Γ Δ⟩ := rfl

@[simp]
theorem interpModel_val (Γ Δ : Set EpsteinFormula) :
    (interpModel Γ Δ).val = interpVal Γ Δ := rfl

@[simp]
theorem interpModel_rel (Γ Δ : Set EpsteinFormula) :
    (interpModel Γ Δ).rel = interpRel Γ Δ := rfl

private lemma not_isSeparablePair_insert_or_insert_neg_left {Γ Δ : Set EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ) {θ : EpsteinFormula}
    (hθ : (θ.vars : Set ℕ) ⊆ formulaSetVars Γ) :
    ¬ IsSeparablePair (insert θ Γ) Δ ∨ ¬ IsSeparablePair (insert (.neg θ) Γ) Δ := by
  by_contra! hboth
  rcases hboth with ⟨⟨χ₁, hv₁, hL₁, hR₁⟩, ⟨χ₂, hv₂, hL₂, hR₂⟩⟩
  have hvars_pos : formulaSetVars (insert θ Γ) = formulaSetVars Γ := by
    rw [formulaSetVars_insert, Set.union_eq_self_of_subset_left hθ]
  have hvars_neg : formulaSetVars (insert (.neg θ) Γ) = formulaSetVars Γ := by
    rw [formulaSetVars_insert, EpsteinFormula.vars_neg, Set.union_eq_self_of_subset_left hθ]
  rw [hvars_pos] at hv₁
  rw [hvars_neg] at hv₂
  refine hsep ⟨.or χ₁ χ₂, ?_, ?_, ?_⟩
  · rw [EpsteinFormula.vars_or, Finset.coe_union]
    exact Set.union_subset hv₁ hv₂
  · rintro ⟨M, hMΓ, hMor⟩
    have hnor : ¬ (M.Satisfies χ₁ ∨ M.Satisfies χ₂) := by
      simpa using hMor (.or χ₁ χ₂) rfl
    rcases not_or.mp hnor with ⟨hn₁, hn₂⟩
    by_cases hMθ : M.Satisfies θ
    · exact hL₁ ⟨M, Set.forall_mem_insert.mpr ⟨hMθ, hMΓ⟩, by simpa using hn₁⟩
    · exact hL₂ ⟨M, Set.forall_mem_insert.mpr ⟨by simpa using hMθ, hMΓ⟩, by simpa using hn₂⟩
  · rintro ⟨M, hMor, hMΔ⟩
    rcases (M.satisfies_or χ₁ χ₂).mp (hMor (.or χ₁ χ₂) rfl) with h₁ | h₂
    · exact hR₁ ⟨M, by simpa using h₁, hMΔ⟩
    · exact hR₂ ⟨M, by simpa using h₂, hMΔ⟩

private lemma not_isSeparablePair_insert_or_insert_neg_right {Γ Δ : Set EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ) {θ : EpsteinFormula}
    (hθ : (θ.vars : Set ℕ) ⊆ formulaSetVars Δ) :
    ¬ IsSeparablePair Γ (insert θ Δ) ∨ ¬ IsSeparablePair Γ (insert (.neg θ) Δ) := by
  by_contra! hboth
  rcases hboth with ⟨⟨χ₁, hv₁, hL₁, hR₁⟩, ⟨χ₂, hv₂, hL₂, hR₂⟩⟩
  have hvars_pos : formulaSetVars (insert θ Δ) = formulaSetVars Δ := by
    rw [formulaSetVars_insert, Set.union_eq_self_of_subset_left hθ]
  have hvars_neg : formulaSetVars (insert (.neg θ) Δ) = formulaSetVars Δ := by
    rw [formulaSetVars_insert, EpsteinFormula.vars_neg, Set.union_eq_self_of_subset_left hθ]
  rw [hvars_pos] at hv₁
  rw [hvars_neg] at hv₂
  refine hsep ⟨.and χ₁ χ₂, ?_, ?_, ?_⟩
  · rw [EpsteinFormula.vars_and, Finset.coe_union]
    exact Set.union_subset hv₁ hv₂
  · rintro ⟨M, hMΓ, hMand⟩
    have hnand : ¬ (M.Satisfies χ₁ ∧ M.Satisfies χ₂) := by
      simpa using hMand (.and χ₁ χ₂) rfl
    rcases not_and_or.mp hnand with hn₁ | hn₂
    · exact hL₁ ⟨M, hMΓ, by simpa using hn₁⟩
    · exact hL₂ ⟨M, hMΓ, by simpa using hn₂⟩
  · rintro ⟨M, hMand, hMΔ⟩
    rcases (M.satisfies_and χ₁ χ₂).mp (hMand (.and χ₁ χ₂) rfl) with ⟨h₁, h₂⟩
    by_cases hMθ : M.Satisfies θ
    · exact hR₂ ⟨M, by simpa using h₂, Set.forall_mem_insert.mpr ⟨by simpa using hMθ, hMΔ⟩⟩
    · exact hR₁ ⟨M, by simpa using h₁, Set.forall_mem_insert.mpr ⟨hMθ, hMΔ⟩⟩

private lemma exists_superset_not_isSeparablePair_left {Γ Δ : Set EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ) (S : Finset EpsteinFormula)
    (hS : ∀ θ ∈ S, (θ.vars : Set ℕ) ⊆ formulaSetVars Γ) :
    ∃ Γ' : Set EpsteinFormula,
      Γ ⊆ Γ' ∧
      formulaSetVars Γ' = formulaSetVars Γ ∧
      (∀ θ ∈ S, θ ∈ Γ' ∨ .neg θ ∈ Γ') ∧
      ¬ IsSeparablePair Γ' Δ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Γ, Set.Subset.rfl, rfl, by simp, hsep⟩
  | @insert θ S' _ ih =>
    obtain ⟨Γ₁, hsub₁, hv₁, hcomp₁, hsep₁⟩ := ih fun ξ hξ ↦ hS ξ (Finset.mem_insert_of_mem hξ)
    have hθ : (θ.vars : Set ℕ) ⊆ formulaSetVars Γ₁ :=
      hv₁.symm ▸ hS θ (Finset.mem_insert_self θ S')
    rcases not_isSeparablePair_insert_or_insert_neg_left hsep₁ hθ with h₁ | h₂
    · refine ⟨insert θ Γ₁, hsub₁.trans (Set.subset_insert _ _), ?_, ?_, h₁⟩
      · rw [formulaSetVars_insert, Set.union_eq_self_of_subset_left hθ, hv₁]
      · intro ξ hξ
        rcases Finset.mem_insert.mp hξ with rfl | hξ'
        · exact Or.inl (Set.mem_insert _ _)
        · exact (hcomp₁ ξ hξ').imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)
    · refine ⟨insert (.neg θ) Γ₁, hsub₁.trans (Set.subset_insert _ _), ?_, ?_, h₂⟩
      · rw [formulaSetVars_insert, EpsteinFormula.vars_neg,
          Set.union_eq_self_of_subset_left hθ, hv₁]
      · intro ξ hξ
        rcases Finset.mem_insert.mp hξ with rfl | hξ'
        · exact Or.inr (Set.mem_insert _ _)
        · exact (hcomp₁ ξ hξ').imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)

private lemma exists_superset_not_isSeparablePair_right {Γ Δ : Set EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ) (S : Finset EpsteinFormula)
    (hS : ∀ θ ∈ S, (θ.vars : Set ℕ) ⊆ formulaSetVars Δ) :
    ∃ Δ' : Set EpsteinFormula,
      Δ ⊆ Δ' ∧
      formulaSetVars Δ' = formulaSetVars Δ ∧
      (∀ θ ∈ S, θ ∈ Δ' ∨ .neg θ ∈ Δ') ∧
      ¬ IsSeparablePair Γ Δ' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Δ, Set.Subset.rfl, rfl, by simp, hsep⟩
  | @insert θ S' _ ih =>
    obtain ⟨Δ₁, hsub₁, hv₁, hcomp₁, hsep₁⟩ := ih fun ξ hξ ↦ hS ξ (Finset.mem_insert_of_mem hξ)
    have hθ : (θ.vars : Set ℕ) ⊆ formulaSetVars Δ₁ :=
      hv₁.symm ▸ hS θ (Finset.mem_insert_self θ S')
    rcases not_isSeparablePair_insert_or_insert_neg_right hsep₁ hθ with h₁ | h₂
    · refine ⟨insert θ Δ₁, hsub₁.trans (Set.subset_insert _ _), ?_, ?_, h₁⟩
      · rw [formulaSetVars_insert, Set.union_eq_self_of_subset_left hθ, hv₁]
      · intro ξ hξ
        rcases Finset.mem_insert.mp hξ with rfl | hξ'
        · exact Or.inl (Set.mem_insert _ _)
        · exact (hcomp₁ ξ hξ').imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)
    · refine ⟨insert (.neg θ) Δ₁, hsub₁.trans (Set.subset_insert _ _), ?_, ?_, h₂⟩
      · rw [formulaSetVars_insert, EpsteinFormula.vars_neg,
          Set.union_eq_self_of_subset_left hθ, hv₁]
      · intro ξ hξ
        rcases Finset.mem_insert.mp hξ with rfl | hξ'
        · exact Or.inr (Set.mem_insert _ _)
        · exact (hcomp₁ ξ hξ').imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)

private lemma exists_model_satisfies_of_not_isSeparablePair {Γ Δ : Set EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ) {r : ℕ} (hr : r ∈ formulaSetVars Γ ∩ formulaSetVars Δ) :
    ∃ M : EpsteinModel, ∀ α ∈ Γ, M.Satisfies α := by
  by_contra hno
  refine hsep ⟨.falsumAt r, ?_, ?_, ?_⟩
  · rw [EpsteinFormula.vars_falsumAt, Finset.coe_singleton, Set.singleton_subset_iff]
    exact hr
  · rintro ⟨M, hMΓ, -⟩
    exact hno ⟨M, hMΓ⟩
  · rintro ⟨M, hMχ, -⟩
    exact M.not_satisfies_falsumAt r (hMχ (.falsumAt r) rfl)

private lemma exists_model_not_satisfies_of_not_isSeparablePair {Γ Δ : Set EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ) {r : ℕ} (hr : r ∈ formulaSetVars Γ ∩ formulaSetVars Δ) :
    ∃ M : EpsteinModel, ∀ β ∈ Δ, ¬ M.Satisfies β := by
  by_contra hno
  refine hsep ⟨.verumAt r, ?_, ?_, ?_⟩
  · rw [EpsteinFormula.vars_verumAt, Finset.coe_singleton, Set.singleton_subset_iff]
    exact hr
  · rintro ⟨M, -, hMχ⟩
    exact hMχ (.verumAt r) rfl (M.satisfies_verumAt r)
  · rintro ⟨M, -, hMΔ⟩
    exact hno ⟨M, hMΔ⟩

private lemma not_mem_and_mem_of_not_isSeparablePair {Γ Δ : Set EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ) {χ : EpsteinFormula} (hΓ : χ ∈ Γ) (hΔ : χ ∈ Δ) : False := by
  refine hsep ⟨χ, Set.subset_inter (subset_formulaSetVars_of_mem hΓ)
    (subset_formulaSetVars_of_mem hΔ), ?_, ?_⟩
  · rintro ⟨M, hMΓ, hMχ⟩
    exact hMχ χ rfl (hMΓ χ hΓ)
  · rintro ⟨M, hMχ, hMΔ⟩
    exact hMΔ χ hΔ (hMχ χ rfl)

private lemma separatesPair_of_entails_left {Γ Δ : Set EpsteinFormula} {χ : EpsteinFormula}
    (hv : (χ.vars : Set ℕ) ⊆ formulaSetVars Γ) (hΔ : χ ∈ Δ)
    (hent : ∀ M : EpsteinModel, (∀ α ∈ Γ, M.Satisfies α) → M.Satisfies χ) :
    SeparatesPair χ Γ Δ :=
  ⟨Set.subset_inter hv (subset_formulaSetVars_of_mem hΔ),
    fun ⟨M, hMΓ, hMχ⟩ ↦ hMχ χ rfl (hent M hMΓ),
    fun ⟨_, hMχ, hMΔ⟩ ↦ hMΔ χ hΔ (hMχ χ rfl)⟩

private lemma separatesPair_of_entails_right {Γ Δ : Set EpsteinFormula} {χ : EpsteinFormula}
    (hΓ : χ ∈ Γ) (hv : (χ.vars : Set ℕ) ⊆ formulaSetVars Δ)
    (hent : ∀ M : EpsteinModel, (∀ β ∈ Δ, ¬ M.Satisfies β) → ¬ M.Satisfies χ) :
    SeparatesPair χ Γ Δ :=
  ⟨Set.subset_inter (subset_formulaSetVars_of_mem hΓ) hv,
    fun ⟨_, hMΓ, hMχ⟩ ↦ hMχ χ rfl (hMΓ χ hΓ),
    fun ⟨M, hMχ, hMΔ⟩ ↦ hent M hMΔ (hMχ χ rfl)⟩

private lemma mem_iff_satisfies_left {Γ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hcomp : ∀ θ ∈ φ.subformulas, θ ∈ Γ ∨ .neg θ ∈ Γ)
    {M₁ : EpsteinModel} (hM₁ : ∀ α ∈ Γ, M₁.Satisfies α)
    {θ : EpsteinFormula} (hθ : θ ∈ φ.subformulas) :
    θ ∈ Γ ↔ M₁.Satisfies θ :=
  ⟨hM₁ θ, fun hsat ↦ (hcomp θ hθ).resolve_right fun hneg ↦ (hM₁ _ hneg) hsat⟩

private lemma mem_iff_not_satisfies_right {Δ : Set EpsteinFormula} {ψ : EpsteinFormula}
    (hcomp : ∀ θ ∈ ψ.subformulas, θ ∈ Δ ∨ .neg θ ∈ Δ)
    {M₂ : EpsteinModel} (hM₂ : ∀ β ∈ Δ, ¬ M₂.Satisfies β)
    {θ : EpsteinFormula} (hθ : θ ∈ ψ.subformulas) :
    θ ∈ Δ ↔ ¬ M₂.Satisfies θ :=
  ⟨hM₂ θ, fun hnsat ↦ (hcomp θ hθ).resolve_right fun hneg ↦ hM₂ _ hneg hnsat⟩

private lemma interpModel_satisfies_iff_mem_left {Γ Δ : Set EpsteinFormula} {φ : EpsteinFormula}
    (hsep : ¬ IsSeparablePair Γ Δ)
    (hvΓ : formulaSetVars Γ = (φ.vars : Set ℕ))
    (hcompΓ : ∀ θ ∈ φ.subformulas, θ ∈ Γ ∨ .neg θ ∈ Γ)
    {M₁ : EpsteinModel} (hM₁ : ∀ α ∈ Γ, M₁.Satisfies α)
    {θ : EpsteinFormula} (hθ : θ ∈ φ.subformulas) :
    (interpModel Γ Δ).Satisfies θ ↔ θ ∈ Γ := by
  induction θ with
  | var n =>
    simp only [EpsteinModel.satisfies_var, interpModel_val, interpVal_eq_true_iff]
    refine ⟨?_, Or.inl⟩
    rintro (hΓ | hnΔ)
    · exact hΓ
    · rcases hcompΓ (.var n) hθ with hΓ | hnΓ
      · exact hΓ
      · exact False.elim (not_mem_and_mem_of_not_isSeparablePair hsep hnΓ hnΔ)
  | neg γ ih =>
    have hγ : γ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    rw [EpsteinModel.satisfies_neg, ih hγ, mem_iff_satisfies_left hcompΓ hM₁ hγ,
      mem_iff_satisfies_left hcompΓ hM₁ hθ, EpsteinModel.satisfies_neg]
  | or γ δ ih₁ ih₂ =>
    have hγ : γ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    rw [EpsteinModel.satisfies_or, ih₁ hγ, ih₂ hδ, mem_iff_satisfies_left hcompΓ hM₁ hγ,
      mem_iff_satisfies_left hcompΓ hM₁ hδ, mem_iff_satisfies_left hcompΓ hM₁ hθ,
      EpsteinModel.satisfies_or]
  | and γ δ ih₁ ih₂ =>
    have hγ : γ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    rw [EpsteinModel.satisfies_and, ih₁ hγ, ih₂ hδ, mem_iff_satisfies_left hcompΓ hM₁ hγ,
      mem_iff_satisfies_left hcompΓ hM₁ hδ, mem_iff_satisfies_left hcompΓ hM₁ hθ,
      EpsteinModel.satisfies_and]
  | imp γ δ ih₁ ih₂ =>
    have hγ : γ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    rw [EpsteinModel.satisfies_imp, ih₁ hγ, ih₂ hδ, mem_iff_satisfies_left hcompΓ hM₁ hγ,
      mem_iff_satisfies_left hcompΓ hM₁ hδ, mem_iff_satisfies_left hcompΓ hM₁ hθ,
      EpsteinModel.satisfies_imp]
  | iff γ δ ih₁ ih₂ =>
    have hγ : γ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    rw [EpsteinModel.satisfies_iff, ih₁ hγ, ih₂ hδ, mem_iff_satisfies_left hcompΓ hM₁ hγ,
      mem_iff_satisfies_left hcompΓ hM₁ hδ, mem_iff_satisfies_left hcompΓ hM₁ hθ,
      EpsteinModel.satisfies_iff]
  | epsteinImp γ δ ih₁ ih₂ =>
    have hγ : γ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    rw [EpsteinModel.satisfies_epsteinImp, ih₁ hγ, ih₂ hδ, interpModel_rel, mem_interpRel_iff]
    refine ⟨fun ⟨_, hrel⟩ ↦ ?_, fun he ↦ ⟨fun hγΓ ↦ ?_, Or.inl he⟩⟩
    · by_contra hnot
      have hne : .neg (.epsteinImp γ δ) ∈ Γ := (hcompΓ _ hθ).resolve_left hnot
      rcases hrel with ha | hb | hc | hd
      · exact hnot ha
      · obtain ⟨_, hδ₁, hr₁⟩ := hM₁ _ hb
        exact (hM₁ _ hne) ⟨fun _ ↦ hδ₁, hr₁⟩
      · exact not_mem_and_mem_of_not_isSeparablePair hsep hne hc
      · refine hsep ⟨.neg (.epsteinAnd γ δ), separatesPair_of_entails_left ?_ hd fun M' hM' ↦ ?_⟩
        · rw [hvΓ, EpsteinFormula.vars_neg, EpsteinFormula.vars_epsteinAnd, Finset.coe_subset]
          simpa using EpsteinFormula.vars_subset_of_mem_subformulas hθ
        · intro ⟨_, hδ', hr'⟩
          exact (hM' _ hne) ⟨fun _ ↦ hδ', hr'⟩
    · exact (mem_iff_satisfies_left hcompΓ hM₁ hδ).mpr ((hM₁ _ he).1 (hM₁ _ hγΓ))
  | epsteinAnd γ δ ih₁ ih₂ =>
    have hγ : γ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ φ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    rw [EpsteinModel.satisfies_epsteinAnd, ih₁ hγ, ih₂ hδ, interpModel_rel, mem_interpRel_iff]
    refine ⟨fun ⟨hγΓ, hδΓ, hrel⟩ ↦ ?_, fun ha ↦ ?_⟩
    · by_contra hnot
      have hna : .neg (.epsteinAnd γ δ) ∈ Γ := (hcompΓ _ hθ).resolve_left hnot
      rcases hrel with ha | hb | hc | hd
      · exact (hM₁ _ hna) ⟨hM₁ _ hγΓ, hM₁ _ hδΓ, (hM₁ _ ha).2⟩
      · exact hnot hb
      · refine hsep ⟨.neg (.epsteinImp γ δ), separatesPair_of_entails_left ?_ hc fun M' hM' ↦ ?_⟩
        · rw [hvΓ, EpsteinFormula.vars_neg, EpsteinFormula.vars_epsteinImp, Finset.coe_subset]
          simpa using EpsteinFormula.vars_subset_of_mem_subformulas hθ
        · intro ⟨_, hr'⟩
          exact (hM' _ hna) ⟨hM' _ hγΓ, hM' _ hδΓ, hr'⟩
      · exact not_mem_and_mem_of_not_isSeparablePair hsep hna hd
    · obtain ⟨hγ₁, hδ₁, _⟩ := hM₁ _ ha
      exact ⟨(mem_iff_satisfies_left hcompΓ hM₁ hγ).mpr hγ₁,
        (mem_iff_satisfies_left hcompΓ hM₁ hδ).mpr hδ₁, Or.inr (Or.inl ha)⟩

private lemma interpModel_not_satisfies_iff_mem_right {Γ Δ : Set EpsteinFormula}
    {ψ : EpsteinFormula} (hsep : ¬ IsSeparablePair Γ Δ)
    (hvΔ : formulaSetVars Δ = (ψ.vars : Set ℕ))
    (hcompΔ : ∀ θ ∈ ψ.subformulas, θ ∈ Δ ∨ .neg θ ∈ Δ)
    {M₂ : EpsteinModel} (hM₂ : ∀ β ∈ Δ, ¬ M₂.Satisfies β)
    {θ : EpsteinFormula} (hθ : θ ∈ ψ.subformulas) :
    ¬ (interpModel Γ Δ).Satisfies θ ↔ θ ∈ Δ := by
  induction θ with
  | var n =>
    simp only [EpsteinModel.satisfies_var, interpModel_val, interpVal_eq_true_iff, not_or]
    refine ⟨fun ⟨_, hnΔ⟩ ↦ (hcompΔ (.var n) hθ).resolve_right hnΔ, fun hΔ ↦ ⟨?_, ?_⟩⟩
    · exact fun hΓ ↦ not_mem_and_mem_of_not_isSeparablePair hsep hΓ hΔ
    · exact fun hnΔ ↦ hM₂ _ hnΔ (hM₂ _ hΔ)
  | neg γ ih =>
    have hγ : γ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have heqv : (interpModel Γ Δ).Satisfies γ ↔ M₂.Satisfies γ :=
      not_iff_not.mp ((ih hγ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hγ))
    rw [EpsteinModel.satisfies_neg, heqv, mem_iff_not_satisfies_right hcompΔ hM₂ hθ,
      EpsteinModel.satisfies_neg]
  | or γ δ ih₁ ih₂ =>
    have hγ : γ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have heqv₁ : (interpModel Γ Δ).Satisfies γ ↔ M₂.Satisfies γ :=
      not_iff_not.mp ((ih₁ hγ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hγ))
    have heqv₂ : (interpModel Γ Δ).Satisfies δ ↔ M₂.Satisfies δ :=
      not_iff_not.mp ((ih₂ hδ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hδ))
    rw [EpsteinModel.satisfies_or, heqv₁, heqv₂, mem_iff_not_satisfies_right hcompΔ hM₂ hθ,
      EpsteinModel.satisfies_or]
  | and γ δ ih₁ ih₂ =>
    have hγ : γ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have heqv₁ : (interpModel Γ Δ).Satisfies γ ↔ M₂.Satisfies γ :=
      not_iff_not.mp ((ih₁ hγ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hγ))
    have heqv₂ : (interpModel Γ Δ).Satisfies δ ↔ M₂.Satisfies δ :=
      not_iff_not.mp ((ih₂ hδ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hδ))
    rw [EpsteinModel.satisfies_and, heqv₁, heqv₂, mem_iff_not_satisfies_right hcompΔ hM₂ hθ,
      EpsteinModel.satisfies_and]
  | imp γ δ ih₁ ih₂ =>
    have hγ : γ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have heqv₁ : (interpModel Γ Δ).Satisfies γ ↔ M₂.Satisfies γ :=
      not_iff_not.mp ((ih₁ hγ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hγ))
    have heqv₂ : (interpModel Γ Δ).Satisfies δ ↔ M₂.Satisfies δ :=
      not_iff_not.mp ((ih₂ hδ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hδ))
    rw [EpsteinModel.satisfies_imp, heqv₁, heqv₂, mem_iff_not_satisfies_right hcompΔ hM₂ hθ,
      EpsteinModel.satisfies_imp]
  | iff γ δ ih₁ ih₂ =>
    have hγ : γ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have heqv₁ : (interpModel Γ Δ).Satisfies γ ↔ M₂.Satisfies γ :=
      not_iff_not.mp ((ih₁ hγ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hγ))
    have heqv₂ : (interpModel Γ Δ).Satisfies δ ↔ M₂.Satisfies δ :=
      not_iff_not.mp ((ih₂ hδ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hδ))
    rw [EpsteinModel.satisfies_iff, heqv₁, heqv₂, mem_iff_not_satisfies_right hcompΔ hM₂ hθ,
      EpsteinModel.satisfies_iff]
  | epsteinImp γ δ ih₁ ih₂ =>
    have hγ : γ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have heqv₁ : (interpModel Γ Δ).Satisfies γ ↔ M₂.Satisfies γ :=
      not_iff_not.mp ((ih₁ hγ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hγ))
    have heqv₂ : (interpModel Γ Δ).Satisfies δ ↔ M₂.Satisfies δ :=
      not_iff_not.mp ((ih₂ hδ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hδ))
    rw [EpsteinModel.satisfies_epsteinImp, heqv₁, heqv₂, interpModel_rel, mem_interpRel_iff]
    refine ⟨fun hnsat ↦ ?_, fun he ⟨_, hrel⟩ ↦ ?_⟩
    · by_contra hnot
      have hne : .neg (.epsteinImp γ δ) ∈ Δ := (hcompΔ _ hθ).resolve_left hnot
      have he₂ : M₂.Satisfies (.epsteinImp γ δ) := Classical.not_not.mp (hM₂ _ hne)
      exact hnsat ⟨he₂.1, Or.inr (Or.inr (Or.inl hne))⟩
    · rcases hrel with ha | hb | hc | hd
      · exact not_mem_and_mem_of_not_isSeparablePair hsep ha he
      · refine hsep ⟨.epsteinAnd γ δ, separatesPair_of_entails_right hb ?_ fun M' hM' ↦ ?_⟩
        · rw [hvΔ, EpsteinFormula.vars_epsteinAnd, Finset.coe_subset]
          simpa using EpsteinFormula.vars_subset_of_mem_subformulas hθ
        · intro ⟨_, hδ', hr'⟩
          exact hM' _ he ⟨fun _ ↦ hδ', hr'⟩
      · exact hM₂ _ hc (hM₂ _ he)
      · obtain ⟨_, hδ₂, hr₂⟩ := Classical.not_not.mp (hM₂ _ hd)
        exact hM₂ _ he ⟨fun _ ↦ hδ₂, hr₂⟩
  | epsteinAnd γ δ ih₁ ih₂ =>
    have hγ : γ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have hδ : δ ∈ ψ.subformulas := EpsteinFormula.mem_subformulas_trans (by simp) hθ
    have heqv₁ : (interpModel Γ Δ).Satisfies γ ↔ M₂.Satisfies γ :=
      not_iff_not.mp ((ih₁ hγ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hγ))
    have heqv₂ : (interpModel Γ Δ).Satisfies δ ↔ M₂.Satisfies δ :=
      not_iff_not.mp ((ih₂ hδ).trans (mem_iff_not_satisfies_right hcompΔ hM₂ hδ))
    rw [EpsteinModel.satisfies_epsteinAnd, heqv₁, heqv₂, interpModel_rel, mem_interpRel_iff]
    refine ⟨fun hnsat ↦ ?_, fun ha ⟨hγ₂, hδ₂, hrel⟩ ↦ ?_⟩
    · by_contra hnot
      have hna : .neg (.epsteinAnd γ δ) ∈ Δ := (hcompΔ _ hθ).resolve_left hnot
      obtain ⟨hγ₂, hδ₂, _⟩ := Classical.not_not.mp (hM₂ _ hna)
      exact hnsat ⟨hγ₂, hδ₂, Or.inr (Or.inr (Or.inr hna))⟩
    · rcases hrel with ha' | hb | hc | hd
      · have hnγΔ : .neg γ ∈ Δ := (hcompΔ γ hγ).resolve_left fun hγΔ ↦ hM₂ _ hγΔ hγ₂
        have hnδΔ : .neg δ ∈ Δ := (hcompΔ δ hδ).resolve_left fun hδΔ ↦ hM₂ _ hδΔ hδ₂
        refine hsep ⟨.epsteinImp γ δ, separatesPair_of_entails_right ha' ?_ fun M' hM' ↦ ?_⟩
        · rw [hvΔ, EpsteinFormula.vars_epsteinImp, Finset.coe_subset]
          simpa using EpsteinFormula.vars_subset_of_mem_subformulas hθ
        · intro ⟨_, hr'⟩
          exact hM' _ ha ⟨Classical.not_not.mp (hM' _ hnγΔ),
            Classical.not_not.mp (hM' _ hnδΔ), hr'⟩
      · exact not_mem_and_mem_of_not_isSeparablePair hsep hb ha
      · have he₂ : M₂.Satisfies (.epsteinImp γ δ) := Classical.not_not.mp (hM₂ _ hc)
        exact hM₂ _ ha ⟨hγ₂, hδ₂, he₂.2⟩
      · exact hM₂ _ hd (hM₂ _ ha)

/-- Sharp Craig interpolation for the base Epstein logic $\mathcal{F}$ under shared variables: if
$\varphi \to \psi \in \mathcal{F}$ and $\mathcal{V}(\varphi) \cap \mathcal{V}(\psi) \ne \emptyset$,
then there exists $\chi \in \mathrm{FOR}$ with $\mathcal{V}(\chi) \subseteq \mathcal{V}(\varphi)
\cap \mathcal{V}(\psi)$, $\varphi \to \chi \in \mathcal{F}$, and $\chi \to \psi \in
\mathcal{F}$. -/
theorem hasInterpolant_of_imp_mem_epsteinF {φ ψ : EpsteinFormula}
    (h : .imp φ ψ ∈ epsteinF) (hvars : (φ.vars ∩ ψ.vars).Nonempty) :
    HasInterpolant φ ψ := by
  by_contra hno
  have hsep₀ : ¬ IsSeparablePair {φ} {ψ} :=
    mt (hasInterpolant_iff_isSeparablePair φ ψ).mpr hno
  obtain ⟨Γ, hφΓ_sub, hvΓ, hcompΓ, hsep₁⟩ :=
    exists_superset_not_isSeparablePair_left hsep₀ φ.subformulas fun θ hθ ↦ by
      rw [formulaSetVars_singleton, Finset.coe_subset]
      exact EpsteinFormula.vars_subset_of_mem_subformulas hθ
  obtain ⟨Δ, hψΔ_sub, hvΔ, hcompΔ, hsep⟩ :=
    exists_superset_not_isSeparablePair_right hsep₁ ψ.subformulas fun θ hθ ↦ by
      rw [formulaSetVars_singleton, Finset.coe_subset]
      exact EpsteinFormula.vars_subset_of_mem_subformulas hθ
  rw [formulaSetVars_singleton] at hvΓ hvΔ
  obtain ⟨r, hr⟩ := hvars
  have hr' : r ∈ formulaSetVars Γ ∩ formulaSetVars Δ := by
    rw [hvΓ, hvΔ, ← Finset.coe_inter]
    exact hr
  obtain ⟨M₁, hM₁⟩ := exists_model_satisfies_of_not_isSeparablePair hsep hr'
  obtain ⟨M₂, hM₂⟩ := exists_model_not_satisfies_of_not_isSeparablePair hsep hr'
  have hsatφ : (interpModel Γ Δ).Satisfies φ :=
    (interpModel_satisfies_iff_mem_left hsep hvΓ hcompΓ hM₁ φ.self_mem_subformulas).mpr
      (hφΓ_sub rfl)
  have hnsatψ : ¬ (interpModel Γ Δ).Satisfies ψ :=
    (interpModel_not_satisfies_iff_mem_right hsep hvΔ hcompΔ hM₂ ψ.self_mem_subformulas).mpr
      (hψΔ_sub rfl)
  exact hnsatψ (((mem_epsteinF_iff_valid (.imp φ ψ)).mp h (interpModel Γ Δ)) hsatφ)

/-- Disjoint-variable dichotomy for $\mathcal{F}$: if $\varphi \to \psi \in \mathcal{F}$ and
$\mathcal{V}(\varphi) \cap \mathcal{V}(\psi) = \emptyset$, then either $\neg \varphi \in
\mathcal{F}$ or $\psi \in \mathcal{F}$. -/
theorem neg_mem_epsteinF_or_mem_epsteinF_of_imp_mem_of_disjoint {φ ψ : EpsteinFormula}
    (h : .imp φ ψ ∈ epsteinF) (hdisj : Disjoint φ.vars ψ.vars) :
    .neg φ ∈ epsteinF ∨ ψ ∈ epsteinF := by
  by_contra! hnot
  rcases hnot with ⟨hnφ, hnψ⟩
  rw [mem_epsteinF_iff_valid, not_forall] at hnφ hnψ
  obtain ⟨M₁, hM₁⟩ := hnφ
  obtain ⟨M₂, hψ₂⟩ := hnψ
  have hφ₁ : M₁.Satisfies φ := Classical.not_not.mp hM₁
  let M : EpsteinModel :=
    { val := fun n ↦ if n ∈ φ.vars then M₁.val n else M₂.val n
      rel := {p | p.1.vars ⊆ φ.vars ∧ p.2.vars ⊆ φ.vars ∧ p ∈ M₁.rel} ∪
        {p | p.1.vars ⊆ ψ.vars ∧ p.2.vars ⊆ ψ.vars ∧ p ∈ M₂.rel} }
  have hnot_both : ∀ α : EpsteinFormula, ¬ (α.vars ⊆ φ.vars ∧ α.vars ⊆ ψ.vars) := by
    rintro α ⟨hα₁, hα₂⟩
    obtain ⟨k, hk⟩ := α.vars_nonempty
    exact Finset.disjoint_left.mp hdisj (hα₁ hk) (hα₂ hk)
  have hsatφ : M.Satisfies φ := by
    refine (EpsteinModel.satisfies_congr_subformulas (fun n hn ↦ by simp [M, hn])
      fun χ hχ θ hθ ↦ ?_).mpr hφ₁
    have hχφ : χ.vars ⊆ φ.vars := EpsteinFormula.vars_subset_of_mem_subformulas hχ
    have hθφ : θ.vars ⊆ φ.vars := EpsteinFormula.vars_subset_of_mem_subformulas hθ
    have hχnψ : ¬ χ.vars ⊆ ψ.vars := fun hχψ ↦ hnot_both χ ⟨hχφ, hχψ⟩
    simp [M, hχφ, hθφ, hχnψ]
  have hnsatψ : ¬ M.Satisfies ψ := by
    refine mt (EpsteinModel.satisfies_congr_subformulas
      (fun n hn ↦ by simp [M, Finset.disjoint_right.mp hdisj hn]) fun χ hχ θ hθ ↦ ?_).mp hψ₂
    have hχψ : χ.vars ⊆ ψ.vars := EpsteinFormula.vars_subset_of_mem_subformulas hχ
    have hθψ : θ.vars ⊆ ψ.vars := EpsteinFormula.vars_subset_of_mem_subformulas hθ
    have hχnφ : ¬ χ.vars ⊆ φ.vars := fun hχφ ↦ hnot_both χ ⟨hχφ, hχψ⟩
    simp [M, hχψ, hθψ, hχnφ]
  exact hnsatψ (((mem_epsteinF_iff_valid (.imp φ ψ)).mp h M) hsatφ)

/-- Unconditional Craig/Lyndon interpolation trichotomy for the base Epstein logic $\mathcal{F}$:
for every $\varphi, \psi \in \mathrm{FOR}$ with $\varphi \to \psi \in \mathcal{F}$, either
$\neg \varphi \in \mathcal{F}$, or $\psi \in \mathcal{F}$, or $\varphi$ and $\psi$ possess a Craig
interpolant in `FOR`. -/
theorem interpolation_trichotomy {φ ψ : EpsteinFormula} (h : .imp φ ψ ∈ epsteinF) :
    .neg φ ∈ epsteinF ∨ ψ ∈ epsteinF ∨ HasInterpolant φ ψ := by
  by_cases hne : (φ.vars ∩ ψ.vars).Nonempty
  · exact Or.inr (Or.inr (hasInterpolant_of_imp_mem_epsteinF h hne))
  · rcases neg_mem_epsteinF_or_mem_epsteinF_of_imp_mem_of_disjoint h
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)) with
      hnφ | hψ
    · exact Or.inl hnφ
    · exact Or.inr (Or.inl hψ)

/-- Non-degenerate intended-domain witness for Craig interpolation in $\mathcal{F}$: the genuine
Epstein-connective implication $(p_0 \vartriangle p_1) \to (p_0 \to p_1)$ belongs to $\mathcal{F}$,
has neither an unsatisfiable antecedent ($\neg(p_0 \vartriangle p_1) \notin \mathcal{F}$) nor a
valid consequent ($p_0 \to p_1 \notin \mathcal{F}$), and admits a Craig interpolant. -/
theorem epsteinAnd_imp_imp_hasInterpolant_nondegenerate :
    (EpsteinFormula.imp (.epsteinAnd (.var 0) (.var 1)) (.imp (.var 0) (.var 1)) ∈ epsteinF) ∧
      (EpsteinFormula.neg (.epsteinAnd (.var 0) (.var 1)) ∉ epsteinF) ∧
      (EpsteinFormula.imp (.var 0) (.var 1) ∉ epsteinF) ∧
      HasInterpolant (.epsteinAnd (.var 0) (.var 1)) (.imp (.var 0) (.var 1)) := by
  have himp :
      EpsteinFormula.imp (.epsteinAnd (.var 0) (.var 1)) (.imp (.var 0) (.var 1)) ∈ epsteinF := by
    rw [mem_epsteinF_iff_valid]
    intro M
    simp only [EpsteinModel.satisfies_imp, EpsteinModel.satisfies_epsteinAnd]
    exact fun ⟨_, h1, _⟩ _ ↦ h1
  refine ⟨himp, ?_, ?_, hasInterpolant_of_imp_mem_epsteinF himp ⟨0, by simp⟩⟩
  · rw [mem_epsteinF_iff_valid]
    intro h
    have hM := h ⟨fun _ ↦ true, Set.univ⟩
    simp at hM
  · rw [mem_epsteinF_iff_valid]
    intro h
    have hM := h ⟨fun n ↦ n == 0, ∅⟩
    simp at hM

/-! ### Alternative canonical relation and vacuous interpolation for Epstein implication -/

/-- Literal transcription of the alternative canonical relation from Remark 7.4:
$\mathfrak{R}^{\mathrm{alt}}_{\Gamma,\Delta} \subseteq \mathrm{FOR}^2$ containing
$\langle \varphi, \psi \rangle$ iff $\neg(\varphi \looparrowright \psi) \notin \Gamma$, or
$\neg(\varphi \vartriangle \psi) \notin \Delta$, or $\varphi \looparrowright \psi \notin \Gamma$,
or $\varphi \vartriangle \psi \notin \Delta$. Note that for every satisfiable $\Gamma$, this
literal disjunction collapses to $\mathrm{FOR} \times \mathrm{FOR}$
(`interpRelAlt_eq_univ_of_satisfiable`). -/
def interpRelAlt (Γ Δ : Set EpsteinFormula) : SetRel EpsteinFormula EpsteinFormula :=
  {p | .neg (.epsteinImp p.1 p.2) ∉ Γ ∨ .neg (.epsteinAnd p.1 p.2) ∉ Δ ∨
    .epsteinImp p.1 p.2 ∉ Γ ∨ .epsteinAnd p.1 p.2 ∉ Δ}

/-- Definitional expansion of `interpRelAlt`. -/
theorem interpRelAlt_def (Γ Δ : Set EpsteinFormula) :
    interpRelAlt Γ Δ =
      {p | .neg (.epsteinImp p.1 p.2) ∉ Γ ∨ .neg (.epsteinAnd p.1 p.2) ∉ Δ ∨
        .epsteinImp p.1 p.2 ∉ Γ ∨ .epsteinAnd p.1 p.2 ∉ Δ} := rfl

@[simp, grind =]
theorem mem_interpRelAlt_iff {Γ Δ : Set EpsteinFormula} {p : EpsteinFormula × EpsteinFormula} :
    p ∈ interpRelAlt Γ Δ ↔
      .neg (.epsteinImp p.1 p.2) ∉ Γ ∨ .neg (.epsteinAnd p.1 p.2) ∉ Δ ∨
        .epsteinImp p.1 p.2 ∉ Γ ∨ .epsteinAnd p.1 p.2 ∉ Δ := Iff.rfl

/-- On the singleton variable pair $\langle \{p_0\}, \{p_1\} \rangle$, the canonical relation
`interpRel` is empty ($\mathfrak{R} = \emptyset$). -/
theorem interpRel_singletons_var_eq_empty : interpRel {.var 0} {.var 1} = ∅ := by
  ext ⟨φ, ψ⟩; simp

/-- On the singleton variable pair $\langle \{p_0\}, \{p_1\} \rangle$, the alternative relation
`interpRelAlt` is the universal relation $\mathrm{FOR} \times \mathrm{FOR}$. -/
theorem interpRelAlt_singletons_var_eq_univ : interpRelAlt {.var 0} {.var 1} = Set.univ := by
  ext ⟨φ, ψ⟩; simp

/-- Whenever $\Gamma$ is satisfied by some generalised Epstein model $\mathfrak{M}$, the literal
relation `interpRelAlt Γ Δ` from Remark 7.4 collapses to $\mathrm{FOR} \times \mathrm{FOR}$, because
no model can satisfy both $\varphi \looparrowright \psi$ and $\neg(\varphi \looparrowright
\psi)$. -/
theorem interpRelAlt_eq_univ_of_satisfiable {Γ Δ : Set EpsteinFormula}
    (hSat : ∃ M : EpsteinModel, M.SatisfiesSet Γ) :
    interpRelAlt Γ Δ = Set.univ := by
  rcases hSat with ⟨M, hM⟩
  ext ⟨φ, ψ⟩
  simp only [mem_interpRelAlt_iff, Set.mem_univ, iff_true]
  by_cases h : .epsteinImp φ ψ ∈ Γ
  · left
    intro hneg
    exact (EpsteinModel.satisfies_neg M _).mp (hM _ hneg) (hM _ h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- No Epstein implication $\varphi \looparrowright \psi$ belongs to $\mathcal{F}$, since every
Epstein model with $\mathfrak{R} = \emptyset$ refutes $\varphi \looparrowright \psi$. -/
theorem epsteinImp_notMem_epsteinF (φ ψ : EpsteinFormula) :
    .epsteinImp φ ψ ∉ epsteinF := by
  rw [mem_epsteinF_iff_valid]
  intro h
  have h0 := h ⟨fun _ ↦ false, ∅⟩
  simp at h0

/-- Interpolation holds vacuously when material implication $\to$ is replaced by Epstein implication
$\looparrowright$, because $\varphi \looparrowright \psi \notin \mathcal{F}$ for all
$\varphi, \psi \in \mathrm{FOR}$. -/
theorem epsteinImp_interpolation_vacuous {φ ψ : EpsteinFormula}
    (h : .epsteinImp φ ψ ∈ epsteinF) :
    ∃ χ : EpsteinFormula,
      χ.vars ⊆ φ.vars ∩ ψ.vars ∧ .epsteinImp φ χ ∈ epsteinF ∧ .epsteinImp χ ψ ∈ epsteinF :=
  False.elim (epsteinImp_notMem_epsteinF φ ψ h)

end Papers.arxiv_2402_12931

end
