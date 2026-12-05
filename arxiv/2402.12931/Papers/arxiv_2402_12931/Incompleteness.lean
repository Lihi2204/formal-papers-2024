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
# Epstein Completeness, Epstein Incompleteness, and Continuum Cardinalities of Extensions

This module formalizes Epstein completeness and Epstein incompleteness of extensions of the base
generalised Epstein logic $\mathcal{F}$, constructs explicit families of $2^{\aleph_0}$ pairwise
distinct Epstein-complete logics and $2^{\aleph_0}$ pairwise distinct Epstein-incomplete logics,
exhibits a single-axiom Epstein-incomplete logic $\mathcal{F}\alpha$, and establishes that both the
set of Epstein-complete logics and the set of Epstein-incomplete logics have the exact cardinality
of the continuum $2^{\aleph_0}$:

- `EpsteinLogic.IsEpsteinComplete`, `EpsteinLogic.IsEpsteinIncomplete`,
  `EpsteinLogic.isEpsteinComplete_base`, `mk_epsteinLogic_le_continuum`: adequacy of an Epstein
  logic with respect to a set of Epstein relations
  $\mathsf{R} \subseteq \mathcal{P}(\mathrm{FOR}^2)$, Epstein completeness of the base logic
  $\mathcal{F}$, and the upper bound $|\{\lambda : \lambda \text{ is an Epstein logic}\}| \le
  2^{\aleph_0}$.
- `completeIter`, `completeKappa`, `completeRelClass`, `epsteinExt_completeKappa_injective`,
  `epsteinExt_completeKappa_ne`, `isEpsteinComplete_extOf_completeKappa`, `mk_isEpsteinComplete`:
  the iterated implication sequence $p_0^0 := p_0$, $p_0^{n+1} := p_0 \to p_0^n$, the axiom sets
  $K_T = \{p_0 \looparrowright p_0^k : k \in T\}$, injectivity of $T \mapsto \mathcal{F}K_T$ on
  $\mathcal{P}(\mathbb{N})$, Epstein completeness of every $\mathcal{F}K_T$ via
  $\mathsf{R}^T = \{\mathfrak{R} : \mathfrak{R}_0^T \subseteq \mathfrak{R}\}$, and the continuum
  cardinality $|\{\lambda : \lambda \text{ is Epstein-complete}\}| = 2^{\aleph_0}$.
- `incompleteAlpha`, `relValid_self_of_relValidSet_incompleteAlpha`,
  `self_epsteinImp_notMem_epsteinSingle_incompleteAlpha`, `isEpsteinIncomplete_incompleteAlpha`:
  the single axiom $\alpha := p_0 \to (p_1 \looparrowright p_0)$, relation-level forcing of
  $p_0 \looparrowright p_0$ from $\mathsf{Subst}(\{\alpha\})$, non-derivability
  $p_0 \looparrowright p_0 \notin \mathcal{F}\alpha$, and Epstein incompleteness of
  $\mathcal{F}\alpha$.
- `incompleteIter`, `incompleteLambda`, `relValid_self_of_relValidSet_incompleteIter`,
  `not_entails_substInstances_incompleteLambda`,
  `self_epsteinImp_notMem_epsteinExt_incompleteLambda`, `epsteinExt_incompleteLambda_ne`,
  `isEpsteinIncomplete_extOf_incompleteLambda`,
  `isEpsteinIncomplete_extOf_incompleteLambda_iff`, `mk_isEpsteinIncomplete`:
  the iterated sequence $p^0 := p_1 \looparrowright p_0$, $p^{n+1} := p_0 \to p^n$, the axiom sets
  $\Lambda_S = \{p_1 \looparrowright p^n : n \in S\}$, sharp characterization of Epstein
  incompleteness of $\mathcal{F}\Lambda_S$ by $S \ne \emptyset \land 0 \notin S$, pairwise
  distinctness of $\mathcal{F}\Lambda_S$ for subsets of $\mathbb{N} \setminus \{0\}$, and the
  continuum cardinality $|\{\lambda : \lambda \text{ is Epstein-incomplete}\}| = 2^{\aleph_0}$.

## Main declarations

- `EpsteinLogic.IsEpsteinComplete`, `EpsteinLogic.IsEpsteinIncomplete`,
  `EpsteinLogic.isEpsteinComplete_base`, `EpsteinLogic.isEpsteinComplete_extOf_univ`,
  `mk_epsteinLogic_le_continuum`: Epstein completeness/incompleteness predicates on `EpsteinLogic`
  and the continuum upper bound on all Epstein logics.
- `completeIter`, `completeKappa`, `completeRelClass`, `epsteinExt_completeKappa_injective`,
  `epsteinExt_completeKappa_ne`, `epsteinExt_completeKappa_eq_relClassValid`,
  `isEpsteinComplete_extOf_completeKappa`, `mk_isEpsteinComplete`,
  `not_countable_isEpsteinComplete`: continuum many Epstein-complete extensions of $\mathcal{F}$.
- `incompleteAlpha`, `relValid_self_of_relValidSet_incompleteAlpha`,
  `not_entails_substInstances_incompleteAlpha`,
  `self_epsteinImp_notMem_epsteinSingle_incompleteAlpha`, `isEpsteinIncomplete_incompleteAlpha`:
  single-axiom Epstein-incomplete logic $\mathcal{F}\alpha$.
- `incompleteIter`, `rightImpDepth_subst_incompleteIter`, `incompleteLambda`,
  `relValid_self_of_relValidSet_incompleteIter`,
  `entails_substInstances_incompleteLambda_singleton_zero`,
  `not_forall_nonempty_not_entails_incompleteLambda`,
  `not_entails_substInstances_incompleteLambda`,
  `self_epsteinImp_notMem_epsteinExt_incompleteLambda`, `epsteinExt_incompleteLambda_ne`,
  `injOn_epsteinExt_incompleteLambda`, `isEpsteinIncomplete_extOf_incompleteLambda`,
  `isEpsteinIncomplete_extOf_incompleteLambda_iff`, `mk_isEpsteinIncomplete`,
  `not_countable_isEpsteinIncomplete`: continuum many Epstein-incomplete extensions of
  $\mathcal{F}$ and counterexample/repair for $0 \in S$.

## Source correspondence

- `Epstein_semantics_krawczyk.tex` (Section 5, line 178):
  `EpsteinLogic.IsEpsteinComplete`, `EpsteinLogic.IsEpsteinIncomplete`,
  `EpsteinLogic.isEpsteinComplete_base`, `mk_epsteinLogic_le_continuum`.
- `Epstein_semantics_krawczyk.tex`
  (Theorem 5.1, `\label{t: uncountably many complete extensions}`, lines 181--188):
  `completeIter`, `completeKappa`, `completeRelClass`, `epsteinExt_completeKappa_injective`,
  `epsteinExt_completeKappa_ne`, `epsteinExt_completeKappa_eq_relClassValid`,
  `isEpsteinComplete_extOf_completeKappa`, `mk_isEpsteinComplete`,
  `not_countable_isEpsteinComplete`.
- `Epstein_semantics_krawczyk.tex`
  (Section 5, line 190, and Lemma 5.2, `\label{l: single icomplete logic formula}`, lines 191--196):
  `incompleteAlpha`, `relValid_self_of_relValidSet_incompleteAlpha`.
- `Epstein_semantics_krawczyk.tex`
  (Lemma 5.3, `\label{l: single incomplete logic does not contain}`, lines 197--202):
  `not_entails_substInstances_incompleteAlpha`,
  `self_epsteinImp_notMem_epsteinSingle_incompleteAlpha`.
- `Epstein_semantics_krawczyk.tex`
  (Theorem 5.4, `\label{t: incomplete logic example}`, lines 203--208):
  `isEpsteinIncomplete_incompleteAlpha`.
- `Epstein_semantics_krawczyk.tex`
  (Section 5, lines 220--223, and Lemma 5.5, `\label{l: continuum incomplete R satisifes}`,
  lines 224--229):
  `incompleteIter`, `rightImpDepth_subst_incompleteIter`, `incompleteLambda`,
  `relValid_self_of_relValidSet_incompleteIter`.
- `Epstein_semantics_krawczyk.tex`
  (Lemma 5.6, `\label{l: continuum incomplete formula notin}`, lines 230--235):
  `entails_substInstances_incompleteLambda_singleton_zero`,
  `not_forall_nonempty_not_entails_incompleteLambda`,
  `not_entails_substInstances_incompleteLambda`,
  `self_epsteinImp_notMem_epsteinExt_incompleteLambda`.
- `Epstein_semantics_krawczyk.tex`
  (Section 5, line 236, and Lemma 5.7, `\label{l:continuum incomplete each different}`,
  lines 237--248):
  `epsteinExt_incompleteLambda_ne`, `injOn_epsteinExt_incompleteLambda`.
- `Epstein_semantics_krawczyk.tex`
  (Theorem 5.8, lines 251--256):
  `isEpsteinIncomplete_extOf_incompleteLambda`,
  `isEpsteinIncomplete_extOf_incompleteLambda_iff`, `mk_isEpsteinIncomplete`,
  `not_countable_isEpsteinIncomplete`.

## Formalization notes

- **Lemma 5.6 (`\label{l: continuum incomplete formula notin}`, line 231; see
  `README.md#formalization-notes`)**:
  The paper states that for every non-empty subset $S \subseteq \omega$,
  $\{\sigma(q \looparrowright p^n) : n \in S, \sigma \in \mathsf{Subst}\} \nvDash
  p \looparrowright p$. This fails whenever $0 \in S$ (for example $S = \{0\}$): since
  $p^0 = q \looparrowright p$, the formula $q \looparrowright (q \looparrowright p)$ belongs to
  $\Lambda_S$, and its substitution instance $\top \looparrowright (\top \looparrowright \bot)$
  under $\sigma(p) = \bot$, $\sigma(q) = \top$ is refuted in every generalised Epstein model
  $\mathfrak{M}$ (because $\mathfrak{M} \vDash \top$ forces
  $\mathfrak{M} \vDash \top \looparrowright \bot$ and hence $\mathfrak{M} \vDash \bot$). Thus
  $\mathsf{Subst}(\Lambda_S)$ is unsatisfiable whenever $0 \in S$, so it vacuously entails every
  formula including $p \looparrowright p$ (making $\mathcal{F}\Lambda_S = \mathrm{FOR}$, which is
  Epstein-complete via $\mathsf{R} = \emptyset$). We formalize both the counterexample declarations
  (`entails_substInstances_incompleteLambda_singleton_zero`,
  `not_forall_nonempty_not_entails_incompleteLambda`,
  `isEpsteinComplete_extOf_incompleteLambda_of_zero_mem`) and the sharp repaired theorem under
  $0 \notin S$ (`not_entails_substInstances_incompleteLambda`,
  `self_epsteinImp_notMem_epsteinExt_incompleteLambda`), matching the paper's restriction
  $S \subseteq \omega \setminus \{0\}$ in Lemma 5.5, line 236, Lemma 5.7, and Theorem 5.8.
- Minor notation typos in the proofs of Lemma 5.6 (line 234 writes
  $\{\sigma(p \looparrowright p^n) : n \in S, \sigma \in \mathsf{Subst}\}$ for
  $\{\sigma(q \looparrowright p^n) : n \in S, \sigma \in \mathsf{Subst}\}$) and Lemma 5.7 (line 247
  writes $\mathcal{F}\Lambda_S \neq \mathcal{F}\Lambda_T$ for
  $\mathcal{F}\Lambda_P \neq \mathcal{F}\Lambda_T$) do not affect the repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2402_12931

/-! ### Epstein completeness and Epstein incompleteness of logics -/

namespace EpsteinLogic

/-- An Epstein logic $\lambda$ is Epstein-complete if there exists a set $X \subseteq
\mathcal{P}(\mathrm{FOR}^2)$ of Epstein relations whose valid formulas are precisely $\lambda$,
i.e., $\lambda = \{\varphi \in \mathrm{FOR} : X \vDash \varphi\}$. -/
def IsEpsteinComplete (L : EpsteinLogic) : Prop :=
  ∃ X : Set (SetRel EpsteinFormula EpsteinFormula),
    (L : Set EpsteinFormula) = {φ | EpsteinModel.RelClassValid X φ}

/-- Definitional expansion of `EpsteinLogic.IsEpsteinComplete`. -/
theorem isEpsteinComplete_def (L : EpsteinLogic) :
    L.IsEpsteinComplete =
      ∃ X : Set (SetRel EpsteinFormula EpsteinFormula),
        (L : Set EpsteinFormula) = {φ | EpsteinModel.RelClassValid X φ} := rfl

/-- Equivalence characterization of `EpsteinLogic.IsEpsteinComplete`. -/
theorem isEpsteinComplete_iff {L : EpsteinLogic} :
    L.IsEpsteinComplete ↔
      ∃ X : Set (SetRel EpsteinFormula EpsteinFormula),
        (L : Set EpsteinFormula) = {φ | EpsteinModel.RelClassValid X φ} := Iff.rfl

/-- An Epstein logic $\lambda$ is Epstein-incomplete if no set of Epstein relations validates
precisely the formulas in $\lambda$. -/
def IsEpsteinIncomplete (L : EpsteinLogic) : Prop :=
  ¬ L.IsEpsteinComplete

/-- Definitional expansion of `EpsteinLogic.IsEpsteinIncomplete`. -/
theorem isEpsteinIncomplete_def (L : EpsteinLogic) :
    L.IsEpsteinIncomplete = ¬ L.IsEpsteinComplete := rfl

@[simp, grind =]
theorem isEpsteinIncomplete_iff {L : EpsteinLogic} :
    L.IsEpsteinIncomplete ↔ ¬ L.IsEpsteinComplete := Iff.rfl

/-- The base generalised Epstein logic $\mathcal{F}$ is Epstein-complete, witnessed by the class
`Set.univ` of all Epstein relations. -/
theorem isEpsteinComplete_base : EpsteinLogic.base.IsEpsteinComplete := by
  refine ⟨Set.univ, ?_⟩
  ext φ
  simp [mem_epsteinF_iff_valid]

/-- The inconsistent Epstein logic $\mathcal{F}(\mathrm{FOR}) = \mathrm{FOR}$ is Epstein-complete,
witnessed by the empty class $\emptyset$ of Epstein relations. -/
theorem isEpsteinComplete_extOf_univ : (EpsteinLogic.extOf Set.univ).IsEpsteinComplete := by
  refine ⟨∅, ?_⟩
  ext φ
  simp only [coe_extOf, Set.mem_ofPred_eq, EpsteinModel.relClassValid_empty, iff_true]
  exact subset_epsteinExt Set.univ trivial

end EpsteinLogic

/-- The cardinality of the type `EpsteinLogic` of all Epstein logics is at most the continuum
$2^{\aleph_0}$, since `EpsteinLogic` embeds injectively into `Set EpsteinFormula`. -/
theorem mk_epsteinLogic_le_continuum : Cardinal.mk EpsteinLogic ≤ Cardinal.continuum := by
  calc
    Cardinal.mk EpsteinLogic ≤ Cardinal.mk (Set EpsteinFormula) :=
      Cardinal.mk_le_of_injective SetLike.coe_injective
    _ = 2 ^ Cardinal.mk EpsteinFormula := Cardinal.mk_set
    _ = 2 ^ Cardinal.aleph0 := by rw [mk_epsteinFormula]
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

/-! ### Continuum many Epstein-complete extensions of $\mathcal{F}$ -/

/-- Right-nested single-variable implication sequence $p_0^0 := p_0$ and
$p_0^{n+1} := p_0 \to p_0^n$ used to construct $2^{\aleph_0}$ Epstein-complete extensions of
$\mathcal{F}$. -/
def completeIter : ℕ → EpsteinFormula
  | 0 => .var 0
  | n + 1 => .imp (.var 0) (completeIter n)

/-- Structural match expansion of `completeIter`. -/
theorem completeIter_def (n : ℕ) :
    completeIter n = match n with | 0 => .var 0 | m + 1 => .imp (.var 0) (completeIter m) := by
  cases n <;> rfl

@[simp, grind =] theorem completeIter_zero : completeIter 0 = .var 0 := rfl

@[simp, grind =]
theorem completeIter_succ (n : ℕ) : completeIter (n + 1) = .imp (.var 0) (completeIter n) := rfl

@[simp, grind =]
theorem rightImpDepth_completeIter (n : ℕ) : (completeIter n).rightImpDepth = n := by
  induction n with
  | zero => simp
  | succ m ih => simp [ih]

/-- `completeIter` is injective because `(completeIter n).rightImpDepth = n`. -/
theorem completeIter_injective : Function.Injective completeIter :=
  fun _ _ h ↦ by simpa using congrArg EpsteinFormula.rightImpDepth h

@[simp, grind =]
theorem vars_completeIter (n : ℕ) : (completeIter n).vars = {0} := by
  induction n with
  | zero => simp
  | succ m ih => simp [ih]

/-- For every $k \in \mathbb{N}$, $p_0^{k+1}$ is a classical tautology in
`EpsteinFormula.cplSet`. -/
theorem completeIter_succ_mem_cplSet (k : ℕ) : completeIter (k + 1) ∈ EpsteinFormula.cplSet := by
  induction k with
  | zero => exact EpsteinFormula.imp_self_mem_cplSet (.var 0)
  | succ m ih =>
    exact EpsteinFormula.mp_mem_cplSet ih
      (EpsteinFormula.axiomK_mem_cplSet (completeIter (m + 1)) (.var 0))

/-- For every nonzero $n \in \mathbb{N}$, $p_0^n$ is a classical tautology in
`EpsteinFormula.cplSet`. -/
theorem completeIter_mem_cplSet {n : ℕ} (hn : n ≠ 0) :
    completeIter n ∈ EpsteinFormula.cplSet := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact completeIter_succ_mem_cplSet k

private lemma satisfies_imp_subst_completeIter (M : EpsteinModel) (σ : EpsteinSubst) (k : ℕ) :
    M.Satisfies (σ (.var 0)) → M.Satisfies (σ (completeIter k)) := by
  have hcpl : σ (completeIter (k + 1)) ∈ EpsteinFormula.cplSet :=
    EpsteinFormula.subst_mem_cplSet (completeIter_succ_mem_cplSet k) σ
  simpa using M.satisfies_of_isClassicalTautology hcpl

/-- Axiom family $K_T = \{p_0 \looparrowright p_0^k : k \in T\}$ indexed by a subset
$T \subseteq \mathbb{N}$. -/
def completeKappa (T : Set ℕ) : Set EpsteinFormula :=
  {φ | ∃ k ∈ T, φ = .epsteinImp (.var 0) (completeIter k)}

/-- Definitional expansion of `completeKappa`. -/
theorem completeKappa_def (T : Set ℕ) :
    completeKappa T = {φ | ∃ k ∈ T, φ = .epsteinImp (.var 0) (completeIter k)} := rfl

@[simp, grind =]
theorem mem_completeKappa_iff {T : Set ℕ} {φ : EpsteinFormula} :
    φ ∈ completeKappa T ↔ ∃ k ∈ T, φ = .epsteinImp (.var 0) (completeIter k) := Iff.rfl

/-- Relation class $\mathsf{R}^T = \{\mathfrak{R} \subseteq \mathrm{FOR}^2 : \forall k \in T,\,
\forall \sigma \in \mathsf{Subst},\, \langle \sigma(p_0), \sigma(p_0^k) \rangle \in \mathfrak{R}\}$
characterizing the logic $\mathcal{F}K_T$. -/
def completeRelClass (T : Set ℕ) : Set (SetRel EpsteinFormula EpsteinFormula) :=
  {R | ∀ k ∈ T, ∀ σ : EpsteinSubst, (σ (.var 0), σ (completeIter k)) ∈ R}

/-- Definitional expansion of `completeRelClass`. -/
theorem completeRelClass_def (T : Set ℕ) :
    completeRelClass T =
      {R | ∀ k ∈ T, ∀ σ : EpsteinSubst, (σ (.var 0), σ (completeIter k)) ∈ R} := rfl

@[simp, grind =]
theorem mem_completeRelClass_iff {T : Set ℕ} {R : SetRel EpsteinFormula EpsteinFormula} :
    R ∈ completeRelClass T ↔
      ∀ k ∈ T, ∀ σ : EpsteinSubst, (σ (.var 0), σ (completeIter k)) ∈ R := Iff.rfl

private lemma not_mem_epsteinExt_completeKappa_of_notMem {V : Set ℕ} {n : ℕ} (hn : n ∉ V) :
    EpsteinFormula.epsteinImp (.var 0) (completeIter n) ∉ epsteinExt (completeKappa V) := by
  rw [mem_epsteinExt_iff_derivable_substInstances, derivable_empty_iff_entails,
    EpsteinModel.entails_iff]
  intro hent
  let M : EpsteinModel := ⟨fun _ ↦ false, Set.univ \ {(.var 0, completeIter n)}⟩
  have hMV : M.SatisfiesSet (substInstances (completeKappa V)) := by
    rw [EpsteinModel.satisfiesSet_iff]
    rintro _ ⟨_, ⟨k, hkV, rfl⟩, σ, rfl⟩
    simp only [EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_epsteinImp]
    refine ⟨satisfies_imp_subst_completeIter M σ k, Set.mem_univ _, ?_⟩
    intro heq
    injection heq with hvar hiter
    have hσeq : σ (completeIter k) = completeIter k := by
      refine (EpsteinSubst.apply_eq_of_eqOn_vars fun m hm ↦ ?_).trans
        (EpsteinSubst.id_apply _)
      rw [vars_completeIter, Finset.mem_singleton] at hm
      subst hm
      simpa using hvar
    rw [hσeq] at hiter
    exact hn (completeIter_injective hiter ▸ hkV)
  have hsat := hent M hMV
  simp only [EpsteinModel.satisfies_epsteinImp, M] at hsat
  exact hsat.2.2 rfl

/-- The mapping $T \mapsto \mathcal{F}K_T$ is injective on all subsets $T \subseteq \mathbb{N}$. -/
theorem epsteinExt_completeKappa_injective :
    Function.Injective (fun T : Set ℕ ↦ epsteinExt (completeKappa T)) := by
  intro T V hTV
  dsimp only at hTV
  ext n
  constructor
  · intro hnT
    by_contra hnV
    have hmem : .epsteinImp (.var 0) (completeIter n) ∈ epsteinExt (completeKappa T) :=
      subset_epsteinExt (completeKappa T) ⟨n, hnT, rfl⟩
    rw [hTV] at hmem
    exact not_mem_epsteinExt_completeKappa_of_notMem hnV hmem
  · intro hnV
    by_contra hnT
    have hmem : .epsteinImp (.var 0) (completeIter n) ∈ epsteinExt (completeKappa V) :=
      subset_epsteinExt (completeKappa V) ⟨n, hnV, rfl⟩
    rw [← hTV] at hmem
    exact not_mem_epsteinExt_completeKappa_of_notMem hnT hmem

/-- Distinct index sets $T \ne V$ generate distinct axiomatic extensions
$\mathcal{F}K_T \ne \mathcal{F}K_V$. -/
theorem epsteinExt_completeKappa_ne {T V : Set ℕ} (hne : T ≠ V) :
    epsteinExt (completeKappa T) ≠ epsteinExt (completeKappa V) :=
  epsteinExt_completeKappa_injective.ne hne

/-- Adequacy identity $\mathcal{F}K_T = \{\varphi \in \mathrm{FOR} : \mathsf{R}^T \vDash \varphi\}$
for every subset $T \subseteq \mathbb{N}$. -/
theorem epsteinExt_completeKappa_eq_relClassValid (T : Set ℕ) :
    epsteinExt (completeKappa T) =
      {φ | EpsteinModel.RelClassValid (completeRelClass T) φ} := by
  ext φ
  simp only [Set.mem_ofPred_eq]
  constructor
  · refine relClassValid_epsteinExt fun ψ hψ σ ↦ ?_
    rcases mem_completeKappa_iff.mp hψ with ⟨k, hkT, rfl⟩
    rw [EpsteinModel.relClassValid_iff]
    intro R hR
    rw [EpsteinModel.relValid_iff]
    intro v
    simp only [EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_epsteinImp]
    exact ⟨satisfies_imp_subst_completeIter ⟨v, R⟩ σ k,
      (mem_completeRelClass_iff.mp hR) k hkT σ⟩
  · intro hvalid
    by_contra hnot
    have hnd : ¬ Derivable (completeKappa T) ∅ φ := mt derivable_empty_iff.mp hnot
    have hcons : IsConsistent (completeKappa T) (insert (.neg φ) ∅) :=
      isConsistent_insert_neg_iff.mpr hnd
    obtain ⟨Δ, hsub, hMCS⟩ := exists_isMCS_superset hcons
    let M := canonicalModelMin Δ
    have hMΔ : M.SatisfiesSet Δ :=
      (satisfiesSet_iff_mem_syntacticSSet hMCS M).mpr (canonicalModelMin_mem_syntacticSSet Δ)
    have hMrel : M.rel ∈ completeRelClass T := by
      rw [mem_completeRelClass_iff]
      intro k hkT σ
      have hax : σ (.epsteinImp (.var 0) (completeIter k)) ∈ epsteinExt (completeKappa T) :=
        epsteinExt_subst (subset_epsteinExt (completeKappa T) ⟨k, hkT, rfl⟩) σ
      have hmemΔ : .epsteinImp (σ (.var 0)) (σ (completeIter k)) ∈ Δ := by
        simpa using hMCS.epsteinExt_subset hax
      simpa [M] using hmemΔ
    have hsatφ : M.Satisfies φ :=
      EpsteinModel.relValid_iff.mp (EpsteinModel.relClassValid_iff.mp hvalid M.rel hMrel) M.val
    have hsatnφ : M.Satisfies (.neg φ) :=
      EpsteinModel.satisfiesSet_iff.mp hMΔ (.neg φ)
        (hsub (Set.mem_insert (EpsteinFormula.neg φ) ∅))
    exact (EpsteinModel.satisfies_neg M φ).mp hsatnφ hsatφ

/-- For every subset $T \subseteq \mathbb{N}$, the axiomatic extension $\mathcal{F}K_T$ is
Epstein-complete. -/
theorem isEpsteinComplete_extOf_completeKappa (T : Set ℕ) :
    (EpsteinLogic.extOf (completeKappa T)).IsEpsteinComplete :=
  ⟨completeRelClass T, epsteinExt_completeKappa_eq_relClassValid T⟩

/-- There are $2^{\aleph_0}$ Epstein-complete extensions of $\mathcal{F}$. -/
theorem mk_isEpsteinComplete :
    Cardinal.mk {L : EpsteinLogic // L.IsEpsteinComplete} = Cardinal.continuum := by
  refine le_antisymm
    ((Cardinal.mk_le_of_injective Subtype.val_injective).trans mk_epsteinLogic_le_continuum) ?_
  let f : Set ℕ → {L : EpsteinLogic // L.IsEpsteinComplete} :=
    fun T ↦ ⟨EpsteinLogic.extOf (completeKappa T), isEpsteinComplete_extOf_completeKappa T⟩
  have hf : Function.Injective f := fun T V h ↦
    epsteinExt_completeKappa_injective (congrArg (fun x ↦ (x.1 : Set EpsteinFormula)) h)
  calc
    Cardinal.continuum = 2 ^ Cardinal.aleph0 := Cardinal.two_power_aleph0.symm
    _ = 2 ^ Cardinal.mk ℕ := by rw [Cardinal.mk_nat]
    _ = Cardinal.mk (Set ℕ) := Cardinal.mk_set.symm
    _ ≤ Cardinal.mk {L : EpsteinLogic // L.IsEpsteinComplete} := Cardinal.mk_le_of_injective hf

/-- The set of Epstein-complete logics is uncountable. -/
theorem not_countable_isEpsteinComplete :
    ¬ ({L : EpsteinLogic | L.IsEpsteinComplete}).Countable := by
  intro h
  have hle : Cardinal.mk {L : EpsteinLogic // L.IsEpsteinComplete} ≤ Cardinal.aleph0 :=
    @Cardinal.mk_le_aleph0 {L : EpsteinLogic | L.IsEpsteinComplete} h.to_subtype
  rw [mk_isEpsteinComplete] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-! ### Single-axiom Epstein-incomplete logic $\mathcal{F}\alpha$ -/

/-- The formula $\alpha := p_0 \to (p_1 \looparrowright p_0)$ generating an Epstein-incomplete
single-axiom extension $\mathcal{F}\alpha$. -/
def incompleteAlpha : EpsteinFormula :=
  .imp (.var 0) (.epsteinImp (.var 1) (.var 0))

/-- Definitional expansion of `incompleteAlpha`. -/
theorem incompleteAlpha_def :
    incompleteAlpha = .imp (.var 0) (.epsteinImp (.var 1) (.var 0)) := rfl

/-- Every Epstein relation $\mathfrak{R}$ that validates all substitution instances of
$\alpha = p_0 \to (p_1 \looparrowright p_0)$ also validates $p_0 \looparrowright p_0$. -/
theorem relValid_self_of_relValidSet_incompleteAlpha
    {R : SetRel EpsteinFormula EpsteinFormula}
    (hR : EpsteinModel.RelValidSet R (substInstances {incompleteAlpha})) :
    EpsteinModel.RelValid R (.epsteinImp (.var 0) (.var 0)) := by
  let σ : EpsteinSubst := EpsteinSubst.single 1 (.var 0)
  have hmem : σ incompleteAlpha ∈ substInstances {incompleteAlpha} :=
    ⟨incompleteAlpha, rfl, σ, rfl⟩
  have hval := EpsteinModel.relValid_iff.mp (EpsteinModel.relValidSet_iff.mp hR _ hmem)
    (fun _ ↦ true)
  rw [incompleteAlpha_def] at hval
  simp only [σ, EpsteinSubst.map_imp, EpsteinSubst.map_epsteinImp, EpsteinSubst.single_apply_var,
    Nat.reduceEqDiff, ↓reduceIte, EpsteinModel.satisfies_imp, EpsteinModel.satisfies_var,
    EpsteinModel.satisfies_epsteinImp, forall_const] at hval
  rw [EpsteinModel.relValid_iff]
  intro v
  simp [hval]

/-- The substitution instances $\{\sigma(\alpha) : \sigma \in \mathsf{Subst}\}$ do not semantically
entail $p_0 \looparrowright p_0$. -/
theorem not_entails_substInstances_incompleteAlpha :
    ¬ EpsteinModel.Entails (substInstances {incompleteAlpha})
      (.epsteinImp (.var 0) (.var 0)) := by
  rw [EpsteinModel.entails_iff]
  intro hent
  let M : EpsteinModel := ⟨fun _ ↦ false, Set.univ \ {(.var 0, .var 0)}⟩
  have hM : M.SatisfiesSet (substInstances {incompleteAlpha}) := by
    rw [EpsteinModel.satisfiesSet_iff]
    rintro _ ⟨_, rfl, σ, rfl⟩
    rw [incompleteAlpha_def]
    simp only [EpsteinSubst.map_imp, EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_imp,
      EpsteinModel.satisfies_epsteinImp]
    intro h0
    refine ⟨fun _ ↦ h0, Set.mem_univ _, ?_⟩
    intro heq
    injection heq with _ hψ
    rw [hψ] at h0
    simp [M] at h0
  have hsat := hent M hM
  simp [M] at hsat

/-- The formula $p_0 \looparrowright p_0$ does not belong to $\mathcal{F}\alpha$. -/
theorem self_epsteinImp_notMem_epsteinSingle_incompleteAlpha :
    EpsteinFormula.epsteinImp (.var 0) (.var 0) ∉ epsteinSingle incompleteAlpha := by
  rw [epsteinSingle_def, mem_epsteinExt_iff_derivable_substInstances, derivable_empty_iff_entails]
  exact not_entails_substInstances_incompleteAlpha

/-- The single-axiom extension $\mathcal{F}\alpha$ is Epstein-incomplete. -/
theorem isEpsteinIncomplete_incompleteAlpha :
    (EpsteinLogic.extOf {incompleteAlpha}).IsEpsteinIncomplete := by
  rw [EpsteinLogic.isEpsteinIncomplete_iff, EpsteinLogic.isEpsteinComplete_iff]
  rintro ⟨X, hX⟩
  rw [EpsteinLogic.coe_extOf] at hX
  have hvalid : EpsteinModel.RelClassValid X (.epsteinImp (.var 0) (.var 0)) := by
    rw [EpsteinModel.relClassValid_iff]
    intro R hR
    refine relValid_self_of_relValidSet_incompleteAlpha
      (EpsteinModel.relValidSet_iff.mpr ?_)
    rintro _ ⟨_, rfl, σ, rfl⟩
    have hmem : σ incompleteAlpha ∈ epsteinExt {incompleteAlpha} :=
      epsteinExt_subst (subset_epsteinExt _ rfl) σ
    rw [hX] at hmem
    exact EpsteinModel.relClassValid_iff.mp hmem R hR
  have hmem : EpsteinFormula.epsteinImp (.var 0) (.var 0) ∈ epsteinSingle incompleteAlpha := by
    rw [epsteinSingle_def, hX]
    exact hvalid
  exact self_epsteinImp_notMem_epsteinSingle_incompleteAlpha hmem

/-! ### Continuum many Epstein-incomplete extensions of $\mathcal{F}$ -/

/-- Iterated implication sequence $p^0 := p_1 \looparrowright p_0$ and $p^{n+1} := p_0 \to p^n$
used to construct $2^{\aleph_0}$ Epstein-incomplete extensions of $\mathcal{F}$. -/
def incompleteIter : ℕ → EpsteinFormula
  | 0 => .epsteinImp (.var 1) (.var 0)
  | n + 1 => .imp (.var 0) (incompleteIter n)

/-- Structural match expansion of `incompleteIter`. -/
theorem incompleteIter_def (n : ℕ) :
    incompleteIter n = match n with
      | 0 => .epsteinImp (.var 1) (.var 0)
      | m + 1 => .imp (.var 0) (incompleteIter m) := by
  cases n <;> rfl

@[simp, grind =]
theorem incompleteIter_zero : incompleteIter 0 = .epsteinImp (.var 1) (.var 0) := rfl

@[simp, grind =]
theorem incompleteIter_succ (n : ℕ) :
    incompleteIter (n + 1) = .imp (.var 0) (incompleteIter n) := rfl

/-- Under any uniform substitution $\sigma \in \mathsf{Subst}$, $\sigma(p^n)$ has exact
right-implication depth $n$ because the base formula $p^0 = p_1 \looparrowright p_0$ is headed by
$\looparrowright$. -/
@[simp, grind =]
theorem rightImpDepth_subst_incompleteIter (σ : EpsteinSubst) (n : ℕ) :
    (σ (incompleteIter n)).rightImpDepth = n := by
  induction n with
  | zero => simp
  | succ m ih => simp [ih]

@[simp, grind =]
theorem rightImpDepth_incompleteIter (n : ℕ) : (incompleteIter n).rightImpDepth = n := by
  simpa using rightImpDepth_subst_incompleteIter .id n

/-- `incompleteIter` is injective because `(incompleteIter n).rightImpDepth = n`. -/
theorem incompleteIter_injective : Function.Injective incompleteIter :=
  fun _ _ h ↦ by simpa using congrArg EpsteinFormula.rightImpDepth h

/-- Axiom family $\Lambda_S = \{p_1 \looparrowright p^n : n \in S\}$ indexed by a subset
$S \subseteq \mathbb{N}$. -/
def incompleteLambda (S : Set ℕ) : Set EpsteinFormula :=
  {φ | ∃ n ∈ S, φ = .epsteinImp (.var 1) (incompleteIter n)}

/-- Definitional expansion of `incompleteLambda`. -/
theorem incompleteLambda_def (S : Set ℕ) :
    incompleteLambda S = {φ | ∃ n ∈ S, φ = .epsteinImp (.var 1) (incompleteIter n)} := rfl

@[simp, grind =]
theorem mem_incompleteLambda_iff {S : Set ℕ} {φ : EpsteinFormula} :
    φ ∈ incompleteLambda S ↔ ∃ n ∈ S, φ = .epsteinImp (.var 1) (incompleteIter n) := Iff.rfl

@[simp]
theorem incompleteLambda_empty : incompleteLambda ∅ = ∅ := by
  ext; simp

/-- For every $n \in \mathbb{N}$ and every Epstein relation $\mathfrak{R}$, if $\mathfrak{R}$
validates all substitution instances of $p_1 \looparrowright p^n$, then $\mathfrak{R}$ validates
$p_0 \looparrowright p_0$. -/
theorem relValid_self_of_relValidSet_incompleteIter (n : ℕ)
    {R : SetRel EpsteinFormula EpsteinFormula}
    (hR : EpsteinModel.RelValidSet R
      (substInstances {.epsteinImp (.var 1) (incompleteIter n)})) :
    EpsteinModel.RelValid R (.epsteinImp (.var 0) (.var 0)) := by
  suffices hrel : (.var 0, .var 0) ∈ R by
    rw [EpsteinModel.relValid_iff]
    intro v
    simp [hrel]
  by_contra hnot
  let σ : EpsteinSubst := EpsteinSubst.single 1 (.var 0)
  let M : EpsteinModel := ⟨fun _ ↦ true, R⟩
  have hrefute : ∀ m : ℕ, ¬ M.Satisfies (σ (incompleteIter m)) := by
    intro m
    induction m with
    | zero =>
      simp [σ, M, hnot]
    | succ k ih =>
      simp [σ, M, ih]
  have hmem : σ (.epsteinImp (.var 1) (incompleteIter n)) ∈
      substInstances {.epsteinImp (.var 1) (incompleteIter n)} :=
    ⟨_, rfl, σ, rfl⟩
  have hsat : M.Satisfies (σ (.epsteinImp (.var 1) (incompleteIter n))) :=
    EpsteinModel.relValid_iff.mp (EpsteinModel.relValidSet_iff.mp hR _ hmem) (fun _ ↦ true)
  simp only [σ, EpsteinSubst.map_epsteinImp, EpsteinSubst.single_apply_var_self,
    EpsteinModel.satisfies_epsteinImp] at hsat
  exact hrefute n (hsat.1 (by simp [M]))

/-! #### Counterexample ($0 \in S$) and sharp repair ($0 \notin S$) -/

/-- Whenever $0 \in S$, no generalised Epstein model satisfies
`substInstances (incompleteLambda S)`, because substituting $p_0 \mapsto \bot$ and
$p_1 \mapsto \top$ into $p_1 \looparrowright (p_1 \looparrowright p_0) \in \Lambda_S$ produces the
unsatisfiable formula $\top \looparrowright (\top \looparrowright \bot)$. -/
theorem not_satisfiesSet_substInstances_incompleteLambda_of_zero_mem {S : Set ℕ} (h0 : 0 ∈ S)
    (M : EpsteinModel) :
    ¬ M.SatisfiesSet (substInstances (incompleteLambda S)) := by
  intro hM
  let σ : EpsteinSubst := EpsteinSubst.ofVar fun m ↦ match m with | 0 => .falsum | _ => .verum
  have hmem : σ (.epsteinImp (.var 1) (incompleteIter 0)) ∈
      substInstances (incompleteLambda S) :=
    ⟨_, ⟨0, h0, rfl⟩, σ, rfl⟩
  have hsat := EpsteinModel.satisfiesSet_iff.mp hM _ hmem
  simp only [σ, incompleteIter_zero, EpsteinSubst.map_epsteinImp, EpsteinSubst.ofVar_apply_var,
    EpsteinModel.satisfies_epsteinImp, EpsteinModel.satisfies_verum,
    EpsteinModel.not_satisfies_falsum, imp_false, not_true_eq_false, false_and] at hsat

/-- Concrete counterexample at $S = \{0\}$ to the unguarded statement of `incompleteLambda`
non-entailment: $\{0\}$ is non-empty, yet $\mathsf{Subst}(\Lambda_{\{0\}})$ vacuously entails
$p_0 \looparrowright p_0$. -/
theorem entails_substInstances_incompleteLambda_singleton_zero :
    ({0} : Set ℕ).Nonempty ∧
      EpsteinModel.Entails (substInstances (incompleteLambda {0}))
        (.epsteinImp (.var 0) (.var 0)) := by
  refine ⟨Set.singleton_nonempty 0, EpsteinModel.entails_iff.mpr fun M hM ↦ ?_⟩
  exact False.elim
    (not_satisfiesSet_substInstances_incompleteLambda_of_zero_mem (Set.mem_singleton 0) M hM)

/-- Disproof of the unguarded claim that every non-empty $S \subseteq \mathbb{N}$ satisfies
$\mathsf{Subst}(\Lambda_S) \nvDash p_0 \looparrowright p_0$. -/
theorem not_forall_nonempty_not_entails_incompleteLambda :
    ¬ ∀ S : Set ℕ, S.Nonempty →
      ¬ EpsteinModel.Entails (substInstances (incompleteLambda S))
        (.epsteinImp (.var 0) (.var 0)) := by
  intro h
  obtain ⟨hne, hent⟩ := entails_substInstances_incompleteLambda_singleton_zero
  exact h {0} hne hent

/-- Whenever $0 \in S$, the axiomatic extension $\mathcal{F}\Lambda_S$ is inconsistent and equals
`Set.univ`. -/
theorem epsteinExt_incompleteLambda_eq_univ_of_zero_mem {S : Set ℕ} (h0 : 0 ∈ S) :
    epsteinExt (incompleteLambda S) = Set.univ := by
  ext φ
  simp only [Set.mem_univ, iff_true, mem_epsteinExt_iff_derivable_substInstances,
    derivable_empty_iff_entails, EpsteinModel.entails_iff]
  intro M hM
  exact False.elim (not_satisfiesSet_substInstances_incompleteLambda_of_zero_mem h0 M hM)

/-- Whenever $0 \in S$, the logic $\mathcal{F}\Lambda_S$ is Epstein-complete (witnessed by the
empty relation class $\emptyset$), showing that $0 \notin S$ is strictly required for Epstein
incompleteness of $\mathcal{F}\Lambda_S$. -/
theorem isEpsteinComplete_extOf_incompleteLambda_of_zero_mem {S : Set ℕ} (h0 : 0 ∈ S) :
    (EpsteinLogic.extOf (incompleteLambda S)).IsEpsteinComplete := by
  refine ⟨∅, ?_⟩
  rw [EpsteinLogic.coe_extOf, epsteinExt_incompleteLambda_eq_univ_of_zero_mem h0]
  ext φ
  simp

/-- Sharp repaired non-entailment for $\Lambda_S$: for every $S \subseteq \mathbb{N}$ with
$0 \notin S$, the substitution instances $\mathsf{Subst}(\Lambda_S)$ do not semantically entail
$p_0 \looparrowright p_0$. -/
theorem not_entails_substInstances_incompleteLambda {S : Set ℕ} (h0 : 0 ∉ S) :
    ¬ EpsteinModel.Entails (substInstances (incompleteLambda S))
      (.epsteinImp (.var 0) (.var 0)) := by
  rw [EpsteinModel.entails_iff]
  intro hent
  let M : EpsteinModel := ⟨fun _ ↦ false, Set.univ \ {(.var 0, .var 0)}⟩
  have hiter : ∀ (m : ℕ) (σ : EpsteinSubst), M.Satisfies (σ (incompleteIter (m + 1))) := by
    intro m σ
    induction m with
    | zero =>
      simp only [incompleteIter_succ, incompleteIter_zero, EpsteinSubst.map_imp,
        EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_imp,
        EpsteinModel.satisfies_epsteinImp]
      intro h0sat
      refine ⟨fun _ ↦ h0sat, Set.mem_univ _, ?_⟩
      intro heq
      injection heq with _ hψ
      rw [hψ] at h0sat
      simp [M] at h0sat
    | succ k ih =>
      rw [incompleteIter_succ, EpsteinSubst.map_imp, EpsteinModel.satisfies_imp]
      exact fun _ ↦ ih
  have hMS : M.SatisfiesSet (substInstances (incompleteLambda S)) := by
    rw [EpsteinModel.satisfiesSet_iff]
    rintro _ ⟨_, ⟨n, hnS, rfl⟩, σ, rfl⟩
    have hn0 : n ≠ 0 := fun h ↦ h0 (h ▸ hnS)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp only [EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_epsteinImp]
    refine ⟨fun _ ↦ hiter m σ, Set.mem_univ _, ?_⟩
    intro heq
    injection heq with _ hrhs
    have hdepth := congrArg EpsteinFormula.rightImpDepth hrhs
    simp at hdepth
  have hsat := hent M hMS
  simp [M] at hsat

/-- For every $S \subseteq \mathbb{N}$ with $0 \notin S$, the formula $p_0 \looparrowright p_0$ does
not belong to $\mathcal{F}\Lambda_S$. -/
theorem self_epsteinImp_notMem_epsteinExt_incompleteLambda {S : Set ℕ} (h0 : 0 ∉ S) :
    EpsteinFormula.epsteinImp (.var 0) (.var 0) ∉ epsteinExt (incompleteLambda S) := by
  rw [mem_epsteinExt_iff_derivable_substInstances, derivable_empty_iff_entails]
  exact not_entails_substInstances_incompleteLambda h0

/-! #### Pairwise distinctness and continuum cardinality of Epstein-incomplete logics -/

private lemma not_mem_epsteinExt_incompleteLambda_of_notMem {T : Set ℕ} (hT0 : 0 ∉ T) {k : ℕ}
    (hkT : k ∉ T) :
    EpsteinFormula.epsteinImp (.var 1) (incompleteIter k) ∉ epsteinExt (incompleteLambda T) := by
  rw [mem_epsteinExt_iff_derivable_substInstances, derivable_empty_iff_entails,
    EpsteinModel.entails_iff]
  intro hent
  let M : EpsteinModel := ⟨fun _ ↦ false, Set.univ \ {(.var 1, incompleteIter k)}⟩
  have hiter : ∀ (m : ℕ) (σ : EpsteinSubst),
      σ (.var 1) ≠ .var 1 → M.Satisfies (σ (incompleteIter (m + 1))) := by
    intro m σ hne1
    induction m with
    | zero =>
      simp only [incompleteIter_succ, incompleteIter_zero, EpsteinSubst.map_imp,
        EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_imp,
        EpsteinModel.satisfies_epsteinImp]
      intro hp
      refine ⟨fun _ ↦ hp, Set.mem_univ _, ?_⟩
      intro heq
      injection heq with h1 _
      exact hne1 h1
    | succ r ih =>
      rw [incompleteIter_succ, EpsteinSubst.map_imp, EpsteinModel.satisfies_imp]
      exact fun _ ↦ ih
  have hMT : M.SatisfiesSet (substInstances (incompleteLambda T)) := by
    rw [EpsteinModel.satisfiesSet_iff]
    rintro _ ⟨_, ⟨n, hnT, rfl⟩, σ, rfl⟩
    have hn0 : n ≠ 0 := fun h ↦ hT0 (h ▸ hnT)
    have hnk : n ≠ k := fun h ↦ hkT (h ▸ hnT)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp only [EpsteinSubst.map_epsteinImp, EpsteinModel.satisfies_epsteinImp]
    refine ⟨fun hq ↦ hiter m σ (fun h1 ↦ by rw [h1] at hq; simp [M] at hq),
      Set.mem_univ _, ?_⟩
    intro heq
    injection heq with _ hrhs
    have hdepth := congrArg EpsteinFormula.rightImpDepth hrhs
    simp only [rightImpDepth_subst_incompleteIter, rightImpDepth_incompleteIter] at hdepth
    exact hnk hdepth
  have hsat := hent M hMT
  simp [M] at hsat

/-- Distinct subsets $P \ne T$ of $\mathbb{N} \setminus \{0\}$ generate distinct axiomatic
extensions $\mathcal{F}\Lambda_P \ne \mathcal{F}\Lambda_T$. -/
theorem epsteinExt_incompleteLambda_ne {P T : Set ℕ} (hP0 : 0 ∉ P) (hT0 : 0 ∉ T) (hne : P ≠ T) :
    epsteinExt (incompleteLambda P) ≠ epsteinExt (incompleteLambda T) := by
  intro heq
  apply hne
  ext k
  constructor
  · intro hkP
    by_contra hkT
    have hmem : .epsteinImp (.var 1) (incompleteIter k) ∈ epsteinExt (incompleteLambda P) :=
      subset_epsteinExt _ ⟨k, hkP, rfl⟩
    rw [heq] at hmem
    exact not_mem_epsteinExt_incompleteLambda_of_notMem hT0 hkT hmem
  · intro hkT
    by_contra hkP
    have hmem : .epsteinImp (.var 1) (incompleteIter k) ∈ epsteinExt (incompleteLambda T) :=
      subset_epsteinExt _ ⟨k, hkT, rfl⟩
    rw [← heq] at hmem
    exact not_mem_epsteinExt_incompleteLambda_of_notMem hP0 hkP hmem

/-- `S ↦ epsteinExt (incompleteLambda S)` is injective on
$\{S \subseteq \mathbb{N} : 0 \notin S\}$. -/
theorem injOn_epsteinExt_incompleteLambda :
    Set.InjOn (fun S : Set ℕ ↦ epsteinExt (incompleteLambda S)) {S | 0 ∉ S} :=
  fun _ hP0 _ hT0 heq ↦ Classical.byContradiction fun hne ↦
    epsteinExt_incompleteLambda_ne hP0 hT0 hne heq

/-- For every non-empty subset $S \subseteq \mathbb{N}$ with $0 \notin S$, the axiomatic extension
$\mathcal{F}\Lambda_S$ is Epstein-incomplete. -/
theorem isEpsteinIncomplete_extOf_incompleteLambda {S : Set ℕ} (hS : S.Nonempty) (h0 : 0 ∉ S) :
    (EpsteinLogic.extOf (incompleteLambda S)).IsEpsteinIncomplete := by
  rw [EpsteinLogic.isEpsteinIncomplete_iff, EpsteinLogic.isEpsteinComplete_iff]
  rintro ⟨X, hX⟩
  rw [EpsteinLogic.coe_extOf] at hX
  obtain ⟨n, hnS⟩ := hS
  have hvalid : EpsteinModel.RelClassValid X (.epsteinImp (.var 0) (.var 0)) := by
    rw [EpsteinModel.relClassValid_iff]
    intro R hR
    refine relValid_self_of_relValidSet_incompleteIter n
      (EpsteinModel.relValidSet_iff.mpr ?_)
    rintro _ ⟨_, rfl, σ, rfl⟩
    have hmem : σ (.epsteinImp (.var 1) (incompleteIter n)) ∈ epsteinExt (incompleteLambda S) :=
      epsteinExt_subst (subset_epsteinExt (incompleteLambda S) ⟨n, hnS, rfl⟩) σ
    rw [hX] at hmem
    exact EpsteinModel.relClassValid_iff.mp hmem R hR
  have hmem : EpsteinFormula.epsteinImp (.var 0) (.var 0) ∈ epsteinExt (incompleteLambda S) := by
    rw [hX]
    exact hvalid
  exact self_epsteinImp_notMem_epsteinExt_incompleteLambda h0 hmem

/-- Exact characterization of Epstein incompleteness across the family $\mathcal{F}\Lambda_S$:
$\mathcal{F}\Lambda_S$ is Epstein-incomplete if and only if $S$ is non-empty and $0 \notin S$. -/
theorem isEpsteinIncomplete_extOf_incompleteLambda_iff {S : Set ℕ} :
    (EpsteinLogic.extOf (incompleteLambda S)).IsEpsteinIncomplete ↔ S.Nonempty ∧ 0 ∉ S := by
  refine ⟨fun hinc ↦ ⟨?_, ?_⟩, fun ⟨hS, h0⟩ ↦ isEpsteinIncomplete_extOf_incompleteLambda hS h0⟩
  · rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have heq : EpsteinLogic.extOf (incompleteLambda ∅) = EpsteinLogic.base :=
      SetLike.ext fun φ ↦ by simp
    rw [heq] at hinc
    exact hinc EpsteinLogic.isEpsteinComplete_base
  · intro h0
    exact hinc (isEpsteinComplete_extOf_incompleteLambda_of_zero_mem h0)

/-- There are $2^{\aleph_0}$ Epstein-incomplete extensions of $\mathcal{F}$. -/
theorem mk_isEpsteinIncomplete :
    Cardinal.mk {L : EpsteinLogic // L.IsEpsteinIncomplete} = Cardinal.continuum := by
  refine le_antisymm
    ((Cardinal.mk_le_of_injective Subtype.val_injective).trans mk_epsteinLogic_le_continuum) ?_
  let idxSet : Set ℕ → Set ℕ := fun A ↦ insert 1 ((fun m ↦ m + 2) '' A)
  have hne : ∀ A, (idxSet A).Nonempty := fun A ↦ ⟨1, Set.mem_insert 1 _⟩
  have h0 : ∀ A, 0 ∉ idxSet A := by
    intro A hA
    simp only [idxSet, Set.mem_insert_iff, Set.mem_image] at hA
    rcases hA with h1 | ⟨m, -, hm⟩ <;> omega
  have hidx_inj : Function.Injective idxSet := by
    intro A B hAB
    ext m
    have hmA : m + 2 ∈ idxSet A ↔ m ∈ A := by
      simp only [idxSet, Set.mem_insert_iff, Set.mem_image]
      refine ⟨?_, fun hm ↦ Or.inr ⟨m, hm, rfl⟩⟩
      rintro (h1 | ⟨r, hr, hrm⟩)
      · omega
      · exact (by omega : r = m) ▸ hr
    have hmB : m + 2 ∈ idxSet B ↔ m ∈ B := by
      simp only [idxSet, Set.mem_insert_iff, Set.mem_image]
      refine ⟨?_, fun hm ↦ Or.inr ⟨m, hm, rfl⟩⟩
      rintro (h1 | ⟨r, hr, hrm⟩)
      · omega
      · exact (by omega : r = m) ▸ hr
    rw [← hmA, hAB, hmB]
  let f : Set ℕ → {L : EpsteinLogic // L.IsEpsteinIncomplete} := fun A ↦
    ⟨EpsteinLogic.extOf (incompleteLambda (idxSet A)),
      isEpsteinIncomplete_extOf_incompleteLambda (hne A) (h0 A)⟩
  have hf : Function.Injective f := by
    intro A B h
    have hcoe : epsteinExt (incompleteLambda (idxSet A)) =
        epsteinExt (incompleteLambda (idxSet B)) :=
      congrArg (fun x ↦ (x.1 : Set EpsteinFormula)) h
    exact hidx_inj (injOn_epsteinExt_incompleteLambda (h0 A) (h0 B) hcoe)
  calc
    Cardinal.continuum = 2 ^ Cardinal.aleph0 := Cardinal.two_power_aleph0.symm
    _ = 2 ^ Cardinal.mk ℕ := by rw [Cardinal.mk_nat]
    _ = Cardinal.mk (Set ℕ) := Cardinal.mk_set.symm
    _ ≤ Cardinal.mk {L : EpsteinLogic // L.IsEpsteinIncomplete} := Cardinal.mk_le_of_injective hf

/-- The set of Epstein-incomplete logics is uncountable. -/
theorem not_countable_isEpsteinIncomplete :
    ¬ ({L : EpsteinLogic | L.IsEpsteinIncomplete}).Countable := by
  intro h
  have hle : Cardinal.mk {L : EpsteinLogic // L.IsEpsteinIncomplete} ≤ Cardinal.aleph0 :=
    @Cardinal.mk_le_aleph0 {L : EpsteinLogic | L.IsEpsteinIncomplete} h.to_subtype
  rw [mk_isEpsteinIncomplete] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

end Papers.arxiv_2402_12931

end
