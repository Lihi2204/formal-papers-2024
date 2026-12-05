module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Greati, Giuseppe Greco, Sérgio
   Marcelino, Alessandra Palmigiano, Umberto Rivieccio, "Generating proof systems for
   three-valued propositional logics", arXiv:2401.03274, https://arxiv.org/abs/2401.03274v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03274.MultipleConclusion

/-!
# Concrete Multiple-Conclusion Calculi and Proof Trees ($\mathbf{S3}$, $\mathbf{BK}$, $\mathbf{PK}$)

This module formalizes the concrete $\textsc{Set-Set}$ Hilbert-style calculi and derivation trees in
Section 5 (`MultipleConclusionCalculi.tex`, lines 55–209 and 372–420) of Greati, Greco, Marcelino,
Palmigiano, and Rivieccio (`arXiv:2401.03274v1`), under standard Lean axioms:

1. **Concrete three-valued $\textsc{Set-Set}$ calculi** (Examples, lines 55–209):
   Sobociński's 9-rule calculus `s3ImpNegCalculus` ($\mathsf{R}^{\to\neg}_{\mathbf{S3}}$),
   Bochvar–Kleene's 29-rule calculus `bkCalculus` ($\mathsf{R}_{\mathbf{BK}}$) and its 11-rule
   $\{\land, \neg\}$-fragment `bkConjNegCalculus` ($\mathsf{R}^{\land\neg}_{\mathbf{BK}}$), the
   non-replaceability of empty succedents by fresh propositional variables
   (`bkCalculus_freshVarSuccedent_not_equivalent`, lines 161–168), and Paraconsistent Weak Kleene's
   30-rule calculus `pwkCalculus` ($\mathsf{R}_{\mathbf{PK}}$).
2. **Concrete proof trees** (Example, lines 372–420): explicit derivations in
   $\mathsf{R}^{\to\neg}_{\mathbf{S3}}$ (`s3ImpNegCalculus_example_provable`) and
   $\mathsf{R}^{\land\neg}_{\mathbf{BK}}$ (`bkConjNegCalculus_example_provable`, using a
   $\star$-discontinued branch).

## Main declarations

- `Papers.arxiv_2401_03274.s3ImpNegCalculus`,
  `Papers.arxiv_2401_03274.s3ImpNegCalculus_isFinitary`,
  `Papers.arxiv_2401_03274.s3ImpNegCalculus_soundForMatrix`.
- `Papers.arxiv_2401_03274.bkEmptyNegRule`, `Papers.arxiv_2401_03274.bkConjNegCalculus`,
  `Papers.arxiv_2401_03274.bkCalculus`, `Papers.arxiv_2401_03274.bkCalculus_isFinitary`,
  `Papers.arxiv_2401_03274.bkCalculus_soundForMatrix`,
  `Papers.arxiv_2401_03274.bkCalculus_freshVarSuccedent_not_equivalent`.
- `Papers.arxiv_2401_03274.pwkCalculus`, `Papers.arxiv_2401_03274.pwkCalculus_isFinitary`,
  `Papers.arxiv_2401_03274.pwkCalculus_soundForMatrix`.
- `Papers.arxiv_2401_03274.s3ImpNegCalculus_example_provable`,
  `Papers.arxiv_2401_03274.bkConjNegCalculus_example_provable`.

## Source correspondence

- `MultipleConclusionCalculi.tex` (`arXiv:2401.03274v1`):
  - Examples (lines 55–209): `s3ImpNegCalculus`, `bkConjNegCalculus`, `bkCalculus`,
    `bkCalculus_freshVarSuccedent_not_equivalent`, `pwkCalculus`.
  - Example (lines 372–420): `s3ImpNegCalculus_example_provable`,
    `bkConjNegCalculus_example_provable`.

## Formalization Notes

None in lines 55–209 or 372–420.
-/

public section

universe w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Concrete Example Calculi (`MultipleConclusionCalculi.tex` L55–209) -/

section ConcreteCalculi

variable {P : Type w}

/-- Negation term constructor $\neg \varphi$ in Sobociński's signature `logicLanguage .sobocinski`.
-/
abbrev s3Neg {α : Type*} (t : (logicLanguage .sobocinski).Term α) :
    (logicLanguage .sobocinski).Term α :=
  mkUnaryTerm (tag := .sobocinski) .neg (by decide) t

/-- Implication term constructor $\varphi \to \psi$ in Sobociński's signature
`logicLanguage .sobocinski`. -/
abbrev s3Imp {α : Type*} (t₁ t₂ : (logicLanguage .sobocinski).Term α) :
    (logicLanguage .sobocinski).Term α :=
  mkBinaryTerm (tag := .sobocinski) .imp (by decide) t₁ t₂

/-- Sobociński's 9-rule $\textsc{Set-Set}$ calculus $\mathsf{R}^{\to\neg}_{\mathbf{S3}}$
(`MultipleConclusionCalculi.tex`, lines 55–82). -/
def s3ImpNegCalculus (p q : P) : SetSetCalculus (logicLanguage .sobocinski) P where
  schemas :=
    let vp : (logicLanguage .sobocinski).Term P := Term.var p
    let vq : (logicLanguage .sobocinski).Term P := Term.var q
    { ⟨{vp}, {s3Neg (s3Neg vp)}⟩,
      ⟨{s3Neg (s3Neg vp)}, {vp}⟩,
      ⟨∅, {vp, s3Neg vp}⟩,
      ⟨{s3Neg vp, vq}, {s3Imp vp vq}⟩,
      ⟨{vp, s3Neg vq}, {s3Neg (s3Imp vp vq)}⟩,
      ⟨{s3Imp vp vq, s3Neg vq}, {s3Neg vp}⟩,
      ⟨{s3Neg (s3Imp vp vq)}, {vp}⟩,
      ⟨{s3Neg (s3Imp vp vq)}, {s3Neg vq}⟩,
      ⟨{vp, s3Imp vp vq}, {vq}⟩ }

/-- Every rule of `s3ImpNegCalculus p q` is finitary. -/
theorem s3ImpNegCalculus_isFinitary (p q : P) : (s3ImpNegCalculus p q).IsFinitary := by
  intro r hr
  dsimp only [s3ImpNegCalculus] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by simp⟩

/-- `s3ImpNegCalculus p q` is sound for Sobociński's matrix `logicMatrix .sobocinski`. -/
theorem s3ImpNegCalculus_soundForMatrix (p q : P) :
    (s3ImpNegCalculus p q).SoundForMatrix (logicMatrix .sobocinski) := by
  intro r hr
  rw [LogicalMatrix.setSetRel_iff]
  intro v
  generalize hxp : v p = xp
  generalize hxq : v q = xq
  dsimp only [s3ImpNegCalculus] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, exists_eq_or_imp,
      exists_eq_left, logicMatrix_designated, logicDesignated_sobocinski, mem_desTwo_iff,
      realize_mkUnaryTerm, realize_mkBinaryTerm, Term.realize_var, hxp, hxq] <;>
    (fin_cases xp <;> fin_cases xq <;> decide)

/-- Negation term constructor $\neg \varphi$ in Bochvar–Kleene's signature `logicLanguage .bk`. -/
abbrev bkNeg {α : Type*} (t : (logicLanguage .bk).Term α) :
    (logicLanguage .bk).Term α :=
  mkUnaryTerm (tag := .bk) .neg (by decide) t

/-- Conjunction term constructor $\varphi \land \psi$ in Bochvar–Kleene's signature
`logicLanguage .bk`. -/
abbrev bkConjT {α : Type*} (t₁ t₂ : (logicLanguage .bk).Term α) :
    (logicLanguage .bk).Term α :=
  mkBinaryTerm (tag := .bk) .conj (by decide) t₁ t₂

/-- Disjunction term constructor $\varphi \lor \psi$ in Bochvar–Kleene's signature
`logicLanguage .bk`. -/
abbrev bkDisjT {α : Type*} (t₁ t₂ : (logicLanguage .bk).Term α) :
    (logicLanguage .bk).Term α :=
  mkBinaryTerm (tag := .bk) .disj (by decide) t₁ t₂

/-- Implication term constructor $\varphi \to \psi$ in Bochvar–Kleene's signature
`logicLanguage .bk`. -/
abbrev bkImpT {α : Type*} (t₁ t₂ : (logicLanguage .bk).Term α) :
    (logicLanguage .bk).Term α :=
  mkBinaryTerm (tag := .bk) .imp (by decide) t₁ t₂

/-- The empty-succedent contradiction rule $\mathsf{r}^{\neg_{\mathbf{BK}}}_{3} =
(\{p, \neg p\}, \varnothing)$ of `bkCalculus` (`MultipleConclusionCalculi.tex`, line 100). -/
def bkEmptyNegRule (p : P) : SetSetRule (logicLanguage .bk) P :=
  ⟨{Term.var p, bkNeg (Term.var p)}, ∅⟩

/-- The 11-rule $\{\land, \neg\}$-fragment $\mathsf{R}^{\land\neg}_{\mathbf{BK}}$ of `bkCalculus`
(`MultipleConclusionCalculi.tex`, lines 96–110, 374). -/
def bkConjNegCalculus (p q : P) : SetSetCalculus (logicLanguage .bk) P where
  schemas :=
    let vp : (logicLanguage .bk).Term P := Term.var p
    let vq : (logicLanguage .bk).Term P := Term.var q
    { ⟨{vp}, {bkNeg (bkNeg vp)}⟩,
      ⟨{bkNeg (bkNeg vp)}, {vp}⟩,
      bkEmptyNegRule p,
      ⟨{vp, vq}, {bkConjT vp vq}⟩,
      ⟨{bkConjT vp vq}, {vp}⟩,
      ⟨{bkConjT vp vq}, {vq}⟩,
      ⟨{bkNeg vp, bkNeg vq}, {bkNeg (bkConjT vp vq)}⟩,
      ⟨{bkNeg (bkConjT vp vq)}, {vp, bkNeg vp}⟩,
      ⟨{bkNeg (bkConjT vp vq)}, {vq, bkNeg vq}⟩,
      ⟨{vp, bkNeg vq}, {bkNeg (bkConjT vp vq)}⟩,
      ⟨{bkNeg vp, vq}, {bkNeg (bkConjT vp vq)}⟩ }

/-- Bochvar–Kleene's 29-rule $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbf{BK}}$
(`MultipleConclusionCalculi.tex`, lines 92–150). -/
def bkCalculus (p q : P) : SetSetCalculus (logicLanguage .bk) P where
  schemas :=
    let vp : (logicLanguage .bk).Term P := Term.var p
    let vq : (logicLanguage .bk).Term P := Term.var q
    (bkConjNegCalculus p q).schemas ∪
      { ⟨{bkNeg vp, bkNeg vq}, {bkImpT vp vq}⟩,
        ⟨{bkNeg vp, vq}, {bkImpT vp vq}⟩,
        ⟨{vp, vq}, {bkImpT vp vq}⟩,
        ⟨{vp, bkNeg vq}, {bkNeg (bkImpT vp vq)}⟩,
        ⟨{bkImpT vp vq}, {bkNeg vp, vp}⟩,
        ⟨{bkNeg (bkImpT vp vq)}, {bkNeg vq}⟩,
        ⟨{bkImpT vp vq}, {bkNeg vq, vq}⟩,
        ⟨{bkNeg (bkImpT vp vq)}, {vp}⟩,
        ⟨{bkImpT vp vq, vp}, {vq}⟩,
        ⟨{bkNeg vp, bkNeg vq}, {bkNeg (bkDisjT vp vq)}⟩,
        ⟨{bkNeg (bkDisjT vp vq)}, {bkNeg vp}⟩,
        ⟨{bkDisjT vp vq}, {bkNeg vp, vp}⟩,
        ⟨{bkNeg (bkDisjT vp vq)}, {bkNeg vq}⟩,
        ⟨{bkDisjT vp vq}, {bkNeg vq, vq}⟩,
        ⟨{bkNeg vp, vq}, {bkDisjT vp vq}⟩,
        ⟨{vp, bkNeg vq}, {bkDisjT vp vq}⟩,
        ⟨{vp, vq}, {bkDisjT vp vq}⟩,
        ⟨{bkDisjT vp vq}, {vp, vq}⟩ }

/-- Every rule of `bkCalculus p q` is finitary. -/
theorem bkCalculus_isFinitary (p q : P) : (bkCalculus p q).IsFinitary := by
  intro r hr
  dsimp only [bkCalculus, bkConjNegCalculus, bkEmptyNegRule] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨by simp, by simp⟩

/-- `bkCalculus p q` is sound for the Bochvar–Kleene matrix `logicMatrix .bk`. -/
theorem bkCalculus_soundForMatrix (p q : P) :
    (bkCalculus p q).SoundForMatrix (logicMatrix .bk) := by
  intro r hr
  rw [LogicalMatrix.setSetRel_iff]
  intro v
  generalize hxp : v p = xp
  generalize hxq : v q = xq
  dsimp only [bkCalculus, bkConjNegCalculus, bkEmptyNegRule] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      forall_eq_or_imp, forall_eq, false_and, exists_false, exists_eq_or_imp, exists_eq_left,
      logicMatrix_designated, logicDesignated_bk, mem_desOne_iff,
      realize_mkUnaryTerm, realize_mkBinaryTerm, Term.realize_var, hxp, hxq] <;>
    (fin_cases xp <;> fin_cases xq <;> decide)

/-- Replacing the empty-succedent rule $\mathsf{r}^{\neg_{\mathbf{BK}}}_{3} =
(\{p, \neg p\}, \varnothing)$ in `bkCalculus p q` with $(\{p, \neg p\}, \{q\})$ fails to derive
the $\mathbf{BK}$-valid consecution $\{p, \neg p\} \rhd \varnothing$, yielding a strictly weaker
$\textsc{Set-Set}$ logic (`MultipleConclusionCalculi.tex`, lines 161–168). -/
theorem bkCalculus_freshVarSuccedent_not_equivalent (p q : P) :
    let rFresh : SetSetRule (logicLanguage .bk) P :=
      ⟨{Term.var p, bkNeg (Term.var p)}, {Term.var q}⟩
    let R' := (bkCalculus p q).replace (bkEmptyNegRule p) rFresh
    (logicMatrix .bk).setSetRel P {Term.var p, bkNeg (Term.var p)} ∅ ∧
      SetSetProvable (bkCalculus p q) {Term.var p, bkNeg (Term.var p)} ∅ ∧
      ¬ SetSetProvable R' {Term.var p, bkNeg (Term.var p)} ∅ ∧
      SetSetProvable R' ≠ SetSetProvable (bkCalculus p q) := by
  intro rFresh R'
  have hbkProv : SetSetProvable (bkCalculus p q) {Term.var p, bkNeg (Term.var p)} ∅ := by
    have hr : bkEmptyNegRule p ∈ (bkCalculus p q).schemas :=
      Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    exact SetSetProvable.rule_base hr
  have hbkSem : (logicMatrix .bk).setSetRel P {Term.var p, bkNeg (Term.var p)} ∅ :=
    SetSetCalculus.sound (bkCalculus_soundForMatrix p q) hbkProv
  have hne : ∀ r ∈ R'.schemas, r.conclusions.Nonempty := by
    intro r hr
    rw [SetSetCalculus.schemas_replace] at hr
    rcases hr with rfl | ⟨hr_in, hr_ne⟩
    · exact ⟨Term.var q, Set.mem_singleton _⟩
    · dsimp only [bkCalculus, bkConjNegCalculus] at hr_in
      rcases hr_in with (rfl | rfl | hr3 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨_, Set.mem_singleton _⟩
      · exact ⟨_, Set.mem_singleton _⟩
      · exact False.elim (hr_ne hr3)
      all_goals simp
  have hnotProv : ¬ SetSetProvable R' {Term.var p, bkNeg (Term.var p)} ∅ :=
    not_setSetProvable_empty_of_conclusions_nonempty hne _
  refine ⟨hbkSem, hbkProv, hnotProv, fun heq ↦ hnotProv ?_⟩
  rwa [heq]

/-- Negation term constructor $\neg \varphi$ in Paraconsistent Weak Kleene's signature
`logicLanguage .pwk`. -/
abbrev pwkNeg {α : Type*} (t : (logicLanguage .pwk).Term α) :
    (logicLanguage .pwk).Term α :=
  mkUnaryTerm (tag := .pwk) .neg (by decide) t

/-- Conjunction term constructor $\varphi \land \psi$ in Paraconsistent Weak Kleene's signature
`logicLanguage .pwk`. -/
abbrev pwkConj {α : Type*} (t₁ t₂ : (logicLanguage .pwk).Term α) :
    (logicLanguage .pwk).Term α :=
  mkBinaryTerm (tag := .pwk) .conj (by decide) t₁ t₂

/-- Disjunction term constructor $\varphi \lor \psi$ in Paraconsistent Weak Kleene's signature
`logicLanguage .pwk`. -/
abbrev pwkDisj {α : Type*} (t₁ t₂ : (logicLanguage .pwk).Term α) :
    (logicLanguage .pwk).Term α :=
  mkBinaryTerm (tag := .pwk) .disj (by decide) t₁ t₂

/-- Implication term constructor $\varphi \to \psi$ in Paraconsistent Weak Kleene's signature
`logicLanguage .pwk`. -/
abbrev pwkImp {α : Type*} (t₁ t₂ : (logicLanguage .pwk).Term α) :
    (logicLanguage .pwk).Term α :=
  mkBinaryTerm (tag := .pwk) .imp (by decide) t₁ t₂

/-- Paraconsistent Weak Kleene's 30-rule $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbf{PK}}$,
comprising the upside-down $\mathbf{BK}$ negation rules, the upside-down
$\land \leftrightarrow \lor$-swapped $\mathbf{BK}$ conjunction and disjunction rules, and the 10
implication rules $\mathsf{r}^{\to_{\mathbf{PK}}}_{1..10}$ (`MultipleConclusionCalculi.tex`,
lines 175–209). -/
def pwkCalculus (p q : P) : SetSetCalculus (logicLanguage .pwk) P where
  schemas :=
    let vp : (logicLanguage .pwk).Term P := Term.var p
    let vq : (logicLanguage .pwk).Term P := Term.var q
    { -- Upside-down BK negation rules (3 rules)
      ⟨{pwkNeg (pwkNeg vp)}, {vp}⟩,
      ⟨{vp}, {pwkNeg (pwkNeg vp)}⟩,
      ⟨∅, {vp, pwkNeg vp}⟩,
      -- Upside-down ∧↔∨-swapped BK conjunction rules (8 rules)
      ⟨{pwkDisj vp vq}, {vp, vq}⟩,
      ⟨{vp}, {pwkDisj vp vq}⟩,
      ⟨{vq}, {pwkDisj vp vq}⟩,
      ⟨{pwkNeg (pwkDisj vp vq)}, {pwkNeg vp, pwkNeg vq}⟩,
      ⟨{vp, pwkNeg vp}, {pwkNeg (pwkDisj vp vq)}⟩,
      ⟨{vq, pwkNeg vq}, {pwkNeg (pwkDisj vp vq)}⟩,
      ⟨{pwkNeg (pwkDisj vp vq)}, {vp, pwkNeg vq}⟩,
      ⟨{pwkNeg (pwkDisj vp vq)}, {pwkNeg vp, vq}⟩,
      -- Upside-down ∧↔∨-swapped BK disjunction rules (9 rules)
      ⟨{pwkNeg (pwkConj vp vq)}, {pwkNeg vp, pwkNeg vq}⟩,
      ⟨{pwkNeg vp}, {pwkNeg (pwkConj vp vq)}⟩,
      ⟨{pwkNeg vp, vp}, {pwkConj vp vq}⟩,
      ⟨{pwkNeg vq}, {pwkNeg (pwkConj vp vq)}⟩,
      ⟨{pwkNeg vq, vq}, {pwkConj vp vq}⟩,
      ⟨{pwkConj vp vq}, {pwkNeg vp, vq}⟩,
      ⟨{pwkConj vp vq}, {vp, pwkNeg vq}⟩,
      ⟨{pwkConj vp vq}, {vp, vq}⟩,
      ⟨{vp, vq}, {pwkConj vp vq}⟩,
      -- PK implication rules r^{→}_{1..10} (10 rules)
      ⟨{pwkNeg vp}, {pwkImp vp vq}⟩,
      ⟨{vq}, {pwkImp vp vq}⟩,
      ⟨∅, {vp, pwkImp vp vq}⟩,
      ⟨{vp, pwkNeg vp}, {pwkNeg (pwkImp vp vq)}⟩,
      ⟨{vq, pwkNeg vq}, {pwkNeg (pwkImp vp vq)}⟩,
      ⟨{vp}, {pwkNeg (pwkImp vp vq), vq}⟩,
      ⟨{pwkNeg (pwkImp vp vq)}, {pwkNeg vp, pwkNeg vq}⟩,
      ⟨{pwkImp vp vq}, {pwkNeg vp, vq}⟩,
      ⟨{pwkNeg (pwkImp vp vq)}, {vp, pwkNeg vq}⟩,
      ⟨{pwkNeg (pwkImp vp vq)}, {vp, vq}⟩ }

/-- Every rule of `pwkCalculus p q` is finitary. -/
theorem pwkCalculus_isFinitary (p q : P) : (pwkCalculus p q).IsFinitary := by
  intro r hr
  dsimp only [pwkCalculus] at hr
  rcases hr with rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by simp⟩

/-- `pwkCalculus p q` is sound for Paraconsistent Weak Kleene's matrix `logicMatrix .pwk`. -/
theorem pwkCalculus_soundForMatrix (p q : P) :
    (pwkCalculus p q).SoundForMatrix (logicMatrix .pwk) := by
  intro r hr
  rw [LogicalMatrix.setSetRel_iff]
  intro v
  generalize hxp : v p = xp
  generalize hxq : v q = xq
  dsimp only [pwkCalculus] at hr
  rcases hr with rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, exists_eq_or_imp,
      exists_eq_left, logicMatrix_designated, logicDesignated_pwk, mem_desTwo_iff,
      realize_mkUnaryTerm, realize_mkBinaryTerm, Term.realize_var, hxp, hxq] <;>
    (fin_cases xp <;> fin_cases xq <;> decide)

/-- Explicit rule-schema set of `s3ImpNegCalculus p q`. -/
theorem schemas_s3ImpNegCalculus (p q : P) :
    (s3ImpNegCalculus p q).schemas =
      let vp : (logicLanguage .sobocinski).Term P := Term.var p
      let vq : (logicLanguage .sobocinski).Term P := Term.var q
      { ⟨{vp}, {s3Neg (s3Neg vp)}⟩, ⟨{s3Neg (s3Neg vp)}, {vp}⟩, ⟨∅, {vp, s3Neg vp}⟩,
        ⟨{s3Neg vp, vq}, {s3Imp vp vq}⟩, ⟨{vp, s3Neg vq}, {s3Neg (s3Imp vp vq)}⟩,
        ⟨{s3Imp vp vq, s3Neg vq}, {s3Neg vp}⟩, ⟨{s3Neg (s3Imp vp vq)}, {vp}⟩,
        ⟨{s3Neg (s3Imp vp vq)}, {s3Neg vq}⟩, ⟨{vp, s3Imp vp vq}, {vq}⟩ } := by rfl

/-- Explicit unfolding of `bkEmptyNegRule p`. -/
theorem bkEmptyNegRule_def (p : P) :
    bkEmptyNegRule p = ⟨{Term.var p, bkNeg (Term.var p)}, ∅⟩ := by rfl

/-- Explicit rule-schema set of `bkConjNegCalculus p q`. -/
theorem schemas_bkConjNegCalculus (p q : P) :
    (bkConjNegCalculus p q).schemas =
      let vp : (logicLanguage .bk).Term P := Term.var p
      let vq : (logicLanguage .bk).Term P := Term.var q
      { ⟨{vp}, {bkNeg (bkNeg vp)}⟩, ⟨{bkNeg (bkNeg vp)}, {vp}⟩, bkEmptyNegRule p,
        ⟨{vp, vq}, {bkConjT vp vq}⟩, ⟨{bkConjT vp vq}, {vp}⟩, ⟨{bkConjT vp vq}, {vq}⟩,
        ⟨{bkNeg vp, bkNeg vq}, {bkNeg (bkConjT vp vq)}⟩,
        ⟨{bkNeg (bkConjT vp vq)}, {vp, bkNeg vp}⟩, ⟨{bkNeg (bkConjT vp vq)}, {vq, bkNeg vq}⟩,
        ⟨{vp, bkNeg vq}, {bkNeg (bkConjT vp vq)}⟩,
        ⟨{bkNeg vp, vq}, {bkNeg (bkConjT vp vq)}⟩ } := by rfl

/-- Explicit rule-schema set of `bkCalculus p q`. -/
theorem schemas_bkCalculus (p q : P) :
    (bkCalculus p q).schemas =
      let vp : (logicLanguage .bk).Term P := Term.var p
      let vq : (logicLanguage .bk).Term P := Term.var q
      (bkConjNegCalculus p q).schemas ∪
        { ⟨{bkNeg vp, bkNeg vq}, {bkImpT vp vq}⟩, ⟨{bkNeg vp, vq}, {bkImpT vp vq}⟩,
          ⟨{vp, vq}, {bkImpT vp vq}⟩, ⟨{vp, bkNeg vq}, {bkNeg (bkImpT vp vq)}⟩,
          ⟨{bkImpT vp vq}, {bkNeg vp, vp}⟩, ⟨{bkNeg (bkImpT vp vq)}, {bkNeg vq}⟩,
          ⟨{bkImpT vp vq}, {bkNeg vq, vq}⟩, ⟨{bkNeg (bkImpT vp vq)}, {vp}⟩,
          ⟨{bkImpT vp vq, vp}, {vq}⟩, ⟨{bkNeg vp, bkNeg vq}, {bkNeg (bkDisjT vp vq)}⟩,
          ⟨{bkNeg (bkDisjT vp vq)}, {bkNeg vp}⟩, ⟨{bkDisjT vp vq}, {bkNeg vp, vp}⟩,
          ⟨{bkNeg (bkDisjT vp vq)}, {bkNeg vq}⟩, ⟨{bkDisjT vp vq}, {bkNeg vq, vq}⟩,
          ⟨{bkNeg vp, vq}, {bkDisjT vp vq}⟩, ⟨{vp, bkNeg vq}, {bkDisjT vp vq}⟩,
          ⟨{vp, vq}, {bkDisjT vp vq}⟩, ⟨{bkDisjT vp vq}, {vp, vq}⟩ } := by rfl

/-- Explicit rule-schema set of `pwkCalculus p q`. -/
theorem schemas_pwkCalculus (p q : P) :
    (pwkCalculus p q).schemas =
      let vp : (logicLanguage .pwk).Term P := Term.var p
      let vq : (logicLanguage .pwk).Term P := Term.var q
      { ⟨{pwkNeg (pwkNeg vp)}, {vp}⟩, ⟨{vp}, {pwkNeg (pwkNeg vp)}⟩, ⟨∅, {vp, pwkNeg vp}⟩,
        ⟨{pwkDisj vp vq}, {vp, vq}⟩, ⟨{vp}, {pwkDisj vp vq}⟩, ⟨{vq}, {pwkDisj vp vq}⟩,
        ⟨{pwkNeg (pwkDisj vp vq)}, {pwkNeg vp, pwkNeg vq}⟩,
        ⟨{vp, pwkNeg vp}, {pwkNeg (pwkDisj vp vq)}⟩, ⟨{vq, pwkNeg vq}, {pwkNeg (pwkDisj vp vq)}⟩,
        ⟨{pwkNeg (pwkDisj vp vq)}, {vp, pwkNeg vq}⟩, ⟨{pwkNeg (pwkDisj vp vq)}, {pwkNeg vp, vq}⟩,
        ⟨{pwkNeg (pwkConj vp vq)}, {pwkNeg vp, pwkNeg vq}⟩,
        ⟨{pwkNeg vp}, {pwkNeg (pwkConj vp vq)}⟩, ⟨{pwkNeg vp, vp}, {pwkConj vp vq}⟩,
        ⟨{pwkNeg vq}, {pwkNeg (pwkConj vp vq)}⟩, ⟨{pwkNeg vq, vq}, {pwkConj vp vq}⟩,
        ⟨{pwkConj vp vq}, {pwkNeg vp, vq}⟩, ⟨{pwkConj vp vq}, {vp, pwkNeg vq}⟩,
        ⟨{pwkConj vp vq}, {vp, vq}⟩, ⟨{vp, vq}, {pwkConj vp vq}⟩,
        ⟨{pwkNeg vp}, {pwkImp vp vq}⟩, ⟨{vq}, {pwkImp vp vq}⟩, ⟨∅, {vp, pwkImp vp vq}⟩,
        ⟨{vp, pwkNeg vp}, {pwkNeg (pwkImp vp vq)}⟩, ⟨{vq, pwkNeg vq}, {pwkNeg (pwkImp vp vq)}⟩,
        ⟨{vp}, {pwkNeg (pwkImp vp vq), vq}⟩, ⟨{pwkNeg (pwkImp vp vq)}, {pwkNeg vp, pwkNeg vq}⟩,
        ⟨{pwkImp vp vq}, {pwkNeg vp, vq}⟩, ⟨{pwkNeg (pwkImp vp vq)}, {vp, pwkNeg vq}⟩,
        ⟨{pwkNeg (pwkImp vp vq)}, {vp, vq}⟩ } := by rfl

end ConcreteCalculi

/-! ### Concrete Proof Trees (`MultipleConclusionCalculi.tex`, Example L372–420) -/

section ConcreteProofTrees

variable {P : Type w}

/-- First derivation tree of Example L372–420 (`MultipleConclusionCalculi.tex`, lines 376,
383–401): in $\mathsf{R}^{\to\neg}_{\mathbf{S3}}$,
$\{\neg p, q, r\} \rhd \{(q \to p) \to (s \to r),\, p \to s\}$. -/
theorem s3ImpNegCalculus_example_provable {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (p q r s : P) :
    let vp : (logicLanguage .sobocinski).Term P := Term.var p
    let vq : (logicLanguage .sobocinski).Term P := Term.var q
    let vr : (logicLanguage .sobocinski).Term P := Term.var r
    let vs : (logicLanguage .sobocinski).Term P := Term.var s
    SetSetProvable (s3ImpNegCalculus p₀ q₀)
      {s3Neg vp, vq, vr} {s3Imp (s3Imp vq vp) (s3Imp vs vr), s3Imp vp vs} := by
  classical
  intro vp vq vr vs
  let R := s3ImpNegCalculus p₀ q₀
  let vp₀ : (logicLanguage .sobocinski).Term P := Term.var p₀
  let vq₀ : (logicLanguage .sobocinski).Term P := Term.var q₀
  let rNeg3 : SetSetRule (logicLanguage .sobocinski) P := ⟨∅, {vp₀, s3Neg vp₀}⟩
  let rImp1 : SetSetRule (logicLanguage .sobocinski) P := ⟨{s3Neg vp₀, vq₀}, {s3Imp vp₀ vq₀}⟩
  let rImp2 : SetSetRule (logicLanguage .sobocinski) P :=
    ⟨{vp₀, s3Neg vq₀}, {s3Neg (s3Imp vp₀ vq₀)}⟩
  have hrNeg3 : rNeg3 ∈ R.schemas := Or.inr (Or.inr (Or.inl rfl))
  have hrImp1 : rImp1 ∈ R.schemas := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hrImp2 : rImp2 ∈ R.schemas := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  let binSub (t₁ t₂ : (logicLanguage .sobocinski).Term P) :
      P → (logicLanguage .sobocinski).Term P :=
    fun x ↦ if x = p₀ then t₁ else t₂
  refine setSetProvable_step hrNeg3 (fun _ ↦ vs)
    (fun _ h ↦ False.elim (Set.notMem_empty _ h)) fun δ hδ ↦ ?_
  rcases hδ with rfl | hδ'
  · -- Left branch (s added): apply r^{→}_1 with p₀ ↦ p, q₀ ↦ s to derive p → s
    have hvp₀ : vp₀.subst (fun _ ↦ vs) = vs := by rfl
    rw [hvp₀]
    refine setSetProvable_step hrImp1 (binSub vp vs) ?_ fun χ hχ ↦ ?_
    · rintro _ (rfl | h)
      · simp only [vp₀, binSub, subst_mkUnaryTerm, Term.subst, ↓reduceIte]
        exact Set.mem_insert_of_mem _ (Or.inl rfl)
      · rw [Set.mem_singleton_iff] at h; subst h
        simp only [vq₀, binSub, Term.subst, hpq.symm, ↓reduceIte]
        exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff] at hχ; subst hχ
      simp only [vp₀, vq₀, binSub, subst_mkBinaryTerm, Term.subst, ↓reduceIte, hpq.symm]
      exact SetSetProvable.overlap ⟨s3Imp vp vs, Set.mem_insert _ _, Or.inr (Set.mem_singleton _)⟩
  · -- Right branch (¬s added): apply r^{→}_2, then r^{→}_1 twice
    rw [Set.mem_singleton_iff] at hδ'; subst hδ'
    simp only [vp₀, subst_mkUnaryTerm, Term.subst]
    refine setSetProvable_step hrImp2 (binSub vq vp) ?_ fun χ₁ hχ₁ ↦ ?_
    · rintro _ (rfl | h)
      · simp only [vp₀, binSub, Term.subst, ↓reduceIte]
        exact Set.mem_insert_of_mem _ (Or.inr (Or.inl rfl))
      · rw [Set.mem_singleton_iff] at h; subst h
        simp only [vq₀, binSub, subst_mkUnaryTerm, Term.subst, hpq.symm, ↓reduceIte]
        exact Set.mem_insert_of_mem _ (Or.inl rfl)
    · rw [Set.mem_singleton_iff] at hχ₁; subst hχ₁
      simp only [vp₀, vq₀, binSub, subst_mkUnaryTerm, subst_mkBinaryTerm, Term.subst, ↓reduceIte,
        hpq.symm]
      refine setSetProvable_step hrImp1 (binSub vs vr) ?_ fun χ₂ hχ₂ ↦ ?_
      · rintro _ (rfl | h)
        · simp only [vp₀, binSub, subst_mkUnaryTerm, Term.subst, ↓reduceIte]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rw [Set.mem_singleton_iff] at h; subst h
          simp only [vq₀, binSub, Term.subst, hpq.symm, ↓reduceIte]
          exact Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Or.inr (Or.inr (Set.mem_singleton _))))
      · rw [Set.mem_singleton_iff] at hχ₂; subst hχ₂
        simp only [vp₀, vq₀, binSub, subst_mkBinaryTerm, Term.subst, ↓reduceIte, hpq.symm]
        refine setSetProvable_step hrImp1 (binSub (s3Imp vq vp) (s3Imp vs vr)) ?_ fun χ₃ hχ₃ ↦ ?_
        · rintro _ (rfl | h)
          · simp only [vp₀, binSub, subst_mkUnaryTerm, Term.subst, ↓reduceIte]
            exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · rw [Set.mem_singleton_iff] at h; subst h
            simp only [vq₀, binSub, Term.subst, hpq.symm, ↓reduceIte]
            exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff] at hχ₃; subst hχ₃
          simp only [vp₀, vq₀, binSub, subst_mkBinaryTerm, Term.subst, ↓reduceIte, hpq.symm]
          exact SetSetProvable.overlap ⟨_, Set.mem_insert _ _, Or.inl rfl⟩

/-- Second derivation tree of Example L372–420 (`MultipleConclusionCalculi.tex`, lines 377,
406–418): in $\mathsf{R}^{\land\neg}_{\mathbf{BK}}$,
$\{\neg(p \land q), p\} \rhd \{\neg q\}$ via a $\star$-discontinued left branch. -/
theorem bkConjNegCalculus_example_provable {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (p q : P) :
    let vp : (logicLanguage .bk).Term P := Term.var p
    let vq : (logicLanguage .bk).Term P := Term.var q
    SetSetProvable (bkConjNegCalculus p₀ q₀)
      {bkNeg (bkConjT vp vq), vp} {bkNeg vq} := by
  classical
  intro vp vq
  let R := bkConjNegCalculus p₀ q₀
  let vp₀ : (logicLanguage .bk).Term P := Term.var p₀
  let vq₀ : (logicLanguage .bk).Term P := Term.var q₀
  let rConj6 : SetSetRule (logicLanguage .bk) P :=
    ⟨{bkNeg (bkConjT vp₀ vq₀)}, {vq₀, bkNeg vq₀}⟩
  let rConj1 : SetSetRule (logicLanguage .bk) P := ⟨{vp₀, vq₀}, {bkConjT vp₀ vq₀}⟩
  have hrConj6 : rConj6 ∈ R.schemas :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have hrConj1 : rConj1 ∈ R.schemas := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hrNeg3 : bkEmptyNegRule p₀ ∈ R.schemas := Or.inr (Or.inr (Or.inl rfl))
  let σ₁ : P → (logicLanguage .bk).Term P := fun x ↦ if x = p₀ then vp else vq
  refine setSetProvable_step hrConj6 σ₁ ?_ fun δ hδ ↦ ?_
  · intro γ hγ
    rw [Set.mem_singleton_iff] at hγ; subst hγ
    simp only [vp₀, vq₀, σ₁, subst_mkUnaryTerm, subst_mkBinaryTerm, Term.subst, ↓reduceIte,
      hpq.symm]
    exact Or.inl rfl
  · rcases hδ with rfl | hδ'
    · -- Left branch (q added): apply r^{∧}_1 to get p ∧ q, then discontinue via r^{¬}_3 -> ⋆
      simp only [vq₀, σ₁, Term.subst, hpq.symm, ↓reduceIte]
      refine setSetProvable_step hrConj1 σ₁ ?_ fun χ hχ ↦ ?_
      · rintro _ (rfl | h)
        · simp only [vp₀, σ₁, Term.subst, ↓reduceIte]
          exact Set.mem_insert_of_mem _ (Or.inr (Set.mem_singleton _))
        · rw [Set.mem_singleton_iff] at h; subst h
          simp only [vq₀, σ₁, Term.subst, hpq.symm, ↓reduceIte]
          exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff] at hχ; subst hχ
        simp only [vp₀, vq₀, σ₁, subst_mkBinaryTerm, Term.subst, ↓reduceIte, hpq.symm]
        rw [setSetProvable_iff]
        refine ⟨SetSetDerivIn.discont (bkEmptyNegRule p₀) (fun _ ↦ bkConjT vp vq) hrNeg3 ?_ rfl⟩
        rintro _ (rfl | h)
        · exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff] at h; subst h
          simp only [subst_mkUnaryTerm, Term.subst]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl rfl))
    · -- Right branch (¬q added): immediate overlap with {¬q}
      rw [Set.mem_singleton_iff] at hδ'; subst hδ'
      simp only [vq₀, σ₁, subst_mkUnaryTerm, Term.subst, hpq.symm, ↓reduceIte]
      exact SetSetProvable.overlap ⟨bkNeg vq, Set.mem_insert _ _, Set.mem_singleton _⟩

end ConcreteProofTrees

end Papers.arxiv_2401_03274
