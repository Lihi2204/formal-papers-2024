module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantin Kovalyov, "Axiomatization of Büchi arithmetic", arXiv:2411.03043,
https://arxiv.org/abs/2411.03043. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2411.03043/README.md. -/

public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof
public import PaperLib.ModelTheory.Buchi.Language
public import Papers.arxiv_2411_03043.Defs
public import Mathlib.ModelTheory.Complexity

import PaperLib.ModelTheory.Buchi.Automata
import Mathlib.Tactic.FinCases

/-!
# Syntactic Proof of Completeness for Kovalyov's Büchi Arithmetic $\mathsf{T_{BA}}_p$

This module formalizes Kovalyov's syntactic proof of completeness for the axiomatization
$\mathsf{T_{BA}}_p$ (`buchiAxioms p`) of base-$p$ Büchi arithmetic ($p \ge 2$). Starting from
computable bounded disjunctions `disjRange` and derived Hilbert-calculus equality, substitution,
and congruence rules, it establishes arithmetic decidability for numerals and closed terms,
decidability of quantifier-free sentences in `buchiAxioms p`, syntactic quantifier elimination for
all Büchi sentences via the witness-bounding schema `(Bound_φ)`, syntactic completeness
`hilbertProves_or_not`, and semantic completeness `buchiAxioms_entails_buchiTheory_syntactic`.

## Main declarations

- **Bounded disjunction**: `Papers.arxiv_2411_03043.disjRange`, `disjRange_def`,
  `disjRange_zero`, `disjRange_succ`, `realize_disjRange`, `realize_sentence_disjRange`,
  `isQF_disjRange`.
- **Hilbert calculus & substitution helpers**: `subst_zero`, `subst_succTerm`, `subst_one`,
  `subst_add`, `subst_vpTerm`, `subst_natCast`, `subst_nsmul`, `relabel_natCast`, `weakenIter`,
  `weakenIter_def`, `weakenIter_zero`, `weakenIter_succ`, `weakenIter_eq_substBound`,
  `hilbertProves_weakenIter_closed`, `hilbertProves_substBound`, `hilbertProves_substLast`,
  `hilbertProves_eq_symm`, `hilbertProves_eq_trans`, `hilbertProves_iff_refl`,
  `hilbertProves_iff_trans`, `hilbertProves_succTerm_congr`, `hilbertProves_add_congr`,
  `hilbertProves_vpTerm_congr`, `hilbertProves_nsmul_congr`, `hilbertProves_imp_disjRange`,
  `hilbertProves_disjRange_inl`, `hilbertProves_disjRange_imp_elim`,
  `hilbertProves_disjRange_elim`, `hilbertProves_natCast_succ`, `hilbertProves_not_congr`,
  `hilbertProves_imp_congr`, `hilbertProves_inf_congr`, `hilbertProves_sup_congr`,
  `hilbertProves_disjRange_congr`, `hilbertProves_substLast_all_iff`,
  `hilbertProves_all_iff_not_ex_not`, `hilbertProves_ex_iff_disjRange`.
- **Arithmetic & term lemmas**: `hilbertProves_numeral_add`, `hilbertProves_nsmul_numeral`,
  `hilbertProves_vp_numeral`, `hilbertProves_numeral_ne`, `hilbertProves_closedTerm_eq`,
  `hilbertProves_leFormula_numeral_iff`.
- **Quantifier-free decidability & quantifier elimination**: `hilbertProves_of_isQF`,
  `numAll_substBound`, `numAll_substLast`, `exists_isQF_hilbertProves_iff`.
- **Syntactic completeness & main theorem**: `hilbertProves_or_not`,
  `hilbertProves_of_realize_nat`, `hilbertProves_buchiAxioms_iff_realize_nat`,
  `buchiAxioms_entails_buchiTheory_syntactic`, `buchiAxioms_isComplete_syntactic`.

## Source correspondence

- `main.tex` (`arXiv:2411.03043`):
  - Section 4 (`\label{lemma_about_terms}`, lines 248–291): `hilbertProves_numeral_add` (`(1)`),
    `hilbertProves_vp_numeral` (`(2)`), `hilbertProves_numeral_ne` (`(3)`),
    `hilbertProves_closedTerm_eq` (`(4)`), `hilbertProves_leFormula_numeral_iff` (`(5)`).
  - Section 4 (`\label{lemma_about_quantifier_free_sentences}`, lines 294–304):
    `hilbertProves_of_isQF`.
  - Section 4 (`\label{lemma_about_quantifier_elimination_in_sentences}`, lines 306–316):
    `exists_isQF_hilbertProves_iff`.
  - Sections 2 & 4 (`\label{theorem_completeness}`, lines 211–213, 318–320):
    `hilbertProves_or_not`, `hilbertProves_of_realize_nat`,
    `hilbertProves_buchiAxioms_iff_realize_nat`, `buchiAxioms_entails_buchiTheory_syntactic`,
    `buchiAxioms_isComplete_syntactic`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03043

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Buchi
open PaperLib.FirstOrder.BoundedFormula PaperLib.FirstOrder.Language.BoundedFormula
open PaperLib.FirstOrder.Language (IsLogicalAxiom)
open PaperLib.FirstOrder.Language.Theory (HilbertProves)

/-! ### 1. Bounded Disjunction `disjRange` and Substitution Lemmas -/

/-- Computable finite disjunction `⋁_{i = a}^{a + k - 1} f i` of bounded formulas over
`Language.buchi`. -/
def disjRange {α : Type*} {n : ℕ} (f : ℕ → Language.buchi.BoundedFormula α n) :
    ℕ → ℕ → Language.buchi.BoundedFormula α n
  | _, 0 => ⊥
  | a, k + 1 => f a ⊔ disjRange f (a + 1) k

/-- Definitional equation unfolding `disjRange`. -/
theorem disjRange_def {α : Type*} {n : ℕ} (f : ℕ → Language.buchi.BoundedFormula α n)
    (a k : ℕ) :
    disjRange f a k =
      match k with | 0 => ⊥ | k + 1 => f a ⊔ disjRange f (a + 1) k := by
  cases k <;> rfl

@[simp, grind =] theorem disjRange_zero {α : Type*} {n : ℕ}
    (f : ℕ → Language.buchi.BoundedFormula α n) (a : ℕ) : disjRange f a 0 = ⊥ := rfl

@[simp, grind =] theorem disjRange_succ {α : Type*} {n : ℕ}
    (f : ℕ → Language.buchi.BoundedFormula α n) (a k : ℕ) :
    disjRange f a (k + 1) = f a ⊔ disjRange f (a + 1) k := rfl

@[simp, grind =] theorem realize_disjRange {M : Type*} [Language.buchi.Structure M]
    {α : Type*} {n : ℕ} (f : ℕ → Language.buchi.BoundedFormula α n) (a k : ℕ)
    (v : α → M) (xs : Fin n → M) :
    (disjRange f a k).Realize v xs ↔ ∃ i : ℕ, a ≤ i ∧ i < a + k ∧ (f i).Realize v xs := by
  induction k generalizing a with
  | zero =>
    simp only [disjRange_zero, realize_bot, Nat.add_zero, false_iff]
    rintro ⟨i, hai, hik, _⟩; omega
  | succ k ih =>
    simp only [disjRange_succ, realize_sup, ih]
    refine ⟨?_, ?_⟩
    · rintro (ha | ⟨i, h1, h2, hi⟩)
      · exact ⟨a, le_rfl, by omega, ha⟩
      · exact ⟨i, by omega, by omega, hi⟩
    · rintro ⟨i, h1, h2, hi⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl hi
      · exact Or.inr ⟨i, hlt, by omega, hi⟩

@[simp, grind =] theorem realize_sentence_disjRange {M : Type*} [Language.buchi.Structure M]
    (f : ℕ → Language.buchi.Sentence) (a k : ℕ) :
    M ⊨ disjRange f a k ↔ ∃ i : ℕ, a ≤ i ∧ i < a + k ∧ M ⊨ f i :=
  realize_disjRange f a k default default

/-- `disjRange f a k` is quantifier-free whenever each disjunct `f i` (`a ≤ i < a + k`) is
quantifier-free. -/
theorem isQF_disjRange {α : Type*} {n : ℕ}
    {f : ℕ → Language.buchi.BoundedFormula α n} (a k : ℕ)
    (hf : ∀ i : ℕ, a ≤ i → i < a + k → (f i).IsQF) :
    (disjRange f a k).IsQF := by
  induction k generalizing a with
  | zero => rw [disjRange_zero]; exact isQF_bot
  | succ k ih =>
    rw [disjRange_succ]
    exact (hf a le_rfl (by omega)).sup (ih (a + 1) fun i h1 h2 ↦ hf i (by omega) (by omega))

section TermAndFormulaSubst

variable {α β : Type*}

@[simp, grind =] theorem subst_zero (σ : α → Language.buchi.Term β) :
    (0 : Language.buchi.Term α).subst σ = 0 := by
  rw [zero_def, zeroTerm_def, Constants.term, Term.subst]
  exact congr rfl (Subsingleton.elim _ _)

@[simp, grind =] theorem subst_succTerm (t : Language.buchi.Term α)
    (σ : α → Language.buchi.Term β) :
    (succTerm t).subst σ = succTerm (t.subst σ) := by
  rw [succTerm_def, Functions.apply₁, Term.subst, succTerm_def, Functions.apply₁]
  exact congr rfl (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem subst_one (σ : α → Language.buchi.Term β) :
    (1 : Language.buchi.Term α).subst σ = 1 := by
  rw [one_def, oneTerm_def, subst_succTerm, zeroTerm_eq_zero, subst_zero]; rfl

@[simp, grind =] theorem subst_add (t₁ t₂ : Language.buchi.Term α)
    (σ : α → Language.buchi.Term β) :
    (t₁ + t₂).subst σ = t₁.subst σ + t₂.subst σ := by
  rw [add_def, addTerm_def, Functions.apply₂, Term.subst, add_def, addTerm_def, Functions.apply₂]
  exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem subst_vpTerm (t : Language.buchi.Term α)
    (σ : α → Language.buchi.Term β) :
    (vpTerm t).subst σ = vpTerm (t.subst σ) := by
  rw [vpTerm_def, Functions.apply₁, Term.subst, vpTerm_def, Functions.apply₁]
  exact congr rfl (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem subst_natCast (n : ℕ) (σ : α → Language.buchi.Term β) :
    (n : Language.buchi.Term α).subst σ = n := by
  induction n with
  | zero => exact subst_zero σ
  | succ n ih => rw [natCast_succ, subst_add, ih, subst_one, natCast_succ]

@[simp, grind =] theorem subst_nsmul (n : ℕ) (t : Language.buchi.Term α)
    (σ : α → Language.buchi.Term β) :
    (n • t).subst σ = n • (t.subst σ) := by
  induction n with
  | zero => exact subst_zero σ
  | succ n ih => rw [succ_nsmul, subst_add, ih, succ_nsmul]

@[simp, grind =] theorem relabel_natCast (g : α → β) (n : ℕ) :
    (n : Language.buchi.Term α).relabel g = n := by
  induction n with
  | zero => exact relabel_zero g
  | succ n ih => rw [natCast_succ, relabel_add, ih, relabel_one, natCast_succ]

end TermAndFormulaSubst

private lemma substBound_falsum {L : Language} {α : Type*} {n m : ℕ}
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (⊥ : L.BoundedFormula α n) σ = (⊥ : L.BoundedFormula α m) := rfl
private lemma substBound_equal {L : Language} {α : Type*} {n m : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (t₁ =' t₂) σ =
      t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ) ='
        t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ) := rfl
private lemma substBound_rel {L : Language} {α : Type*} {n m l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (BoundedFormula.rel R ts) σ =
      BoundedFormula.rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl
private lemma substBound_imp {L : Language} {α : Type*} {n m : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (φ₁ ⟹ φ₂) σ = (substBound φ₁ σ ⟹ substBound φ₂ σ) := rfl
private lemma substBound_all {L : Language} {α : Type*} {n m : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (∀' φ) σ =
      ∀' (substBound φ (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (&(Fin.last m)))) := rfl
private lemma substBound_not {L : Language} {α : Type*} {n m : ℕ}
    (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (∼φ) σ = ∼(substBound φ σ) := rfl
private lemma substBound_sup {L : Language} {α : Type*} {n m : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (φ₁ ⊔ φ₂) σ = (substBound φ₁ σ ⊔ substBound φ₂ σ) := rfl
private lemma substBound_impOfFin {L : Language} {α : Type*} {n m : ℕ} :
    ∀ {l : ℕ} (φs : Fin l → L.BoundedFormula α n) (ψ : L.BoundedFormula α n)
      (σ : Fin n → L.Term (α ⊕ Fin m)),
      substBound (impOfFin φs ψ) σ =
        impOfFin (fun i ↦ substBound (φs i) σ) (substBound ψ σ)
  | 0, _, _, _ => rfl
  | _ + 1, φs, ψ, σ => by rw [impOfFin_succ, substBound_imp, impOfFin_succ, substBound_impOfFin]
private lemma substBound_disjRange {α : Type*} {n m : ℕ}
    (f : ℕ → Language.buchi.BoundedFormula α n) (a k : ℕ)
    (σ : Fin n → Language.buchi.Term (α ⊕ Fin m)) :
    substBound (disjRange f a k) σ = disjRange (fun i ↦ substBound (f i) σ) a k := by
  induction k generalizing a with
  | zero => rw [disjRange_zero, disjRange_zero, substBound_falsum]
  | succ k ih => rw [disjRange_succ, substBound_sup, ih, disjRange_succ]
private lemma weakenLast_disjRange {α : Type*} {n : ℕ}
    (f : ℕ → Language.buchi.BoundedFormula α n) (a k : ℕ) :
    (weakenLast (disjRange f a k)) = disjRange (fun i ↦ weakenLast (f i)) a k := by
  rw [weakenLast_def, substBound_disjRange]; rfl
private lemma term_relabel_eq_subst {L : Language} {β γ : Type*} (t : L.Term β) (g : β → γ) :
    t.relabel g = t.subst (Term.var ∘ g) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.relabel, Term.subst, ih]
private lemma term_subst_subst {L : Language} {β γ δ : Type*} (t : L.Term β)
    (σ : β → L.Term γ) (τ : γ → L.Term δ) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, ih]
private lemma term_relabel_subst {L : Language} {β γ δ : Type*} (t : L.Term β)
    (g : β → γ) (σ : γ → L.Term δ) : (t.relabel g).subst σ = t.subst (σ ∘ g) := by
  rw [term_relabel_eq_subst, term_subst_subst]; rfl
private lemma term_subst_var {L : Language} {β : Type*} (t : L.Term β) :
    t.subst Term.var = t := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, ih]

/-! ### 2. Hilbert Calculus Weakening, Substitution, Congruence, and Range Helpers -/

/-- `k`-fold bound-variable weakening of a closed sentence `σ : L.Sentence`. -/
def weakenIter {L : Language} (σ : L.Sentence) : ∀ k : ℕ, L.BoundedFormula Empty k
  | 0 => σ
  | k + 1 => (weakenLast (weakenIter σ k))

/-- Definitional equation unfolding `weakenIter`. -/
theorem weakenIter_def {L : Language} (σ : L.Sentence) (k : ℕ) :
    weakenIter σ k = match k with | 0 => σ | k + 1 => (weakenLast (weakenIter σ k)) := by
  cases k <;> rfl

@[simp, grind =] theorem weakenIter_zero {L : Language} (σ : L.Sentence) :
    weakenIter σ 0 = σ := rfl

@[simp, grind =] theorem weakenIter_succ {L : Language} (σ : L.Sentence) (k : ℕ) :
    weakenIter σ (k + 1) = weakenLast (weakenIter σ k) := rfl

/-- Closed-sentence weakening `weakenIter σ k` coincides with `substBound finZeroElim`. -/
theorem weakenIter_eq_substBound {L : Language} (σ : L.Sentence) (k : ℕ) :
    weakenIter σ k = substBound σ (finZeroElim : Fin 0 → L.Term (Empty ⊕ Fin k)) := by
  induction k with
  | zero =>
    rw [weakenIter_zero, Subsingleton.elim (finZeroElim : Fin 0 → L.Term (Empty ⊕ Fin 0))
      (fun i : Fin 0 ↦ Term.var (.inr i)), substBound_id]
  | succ k ih =>
    rw [weakenIter_succ, ih, weakenLast_def, substBound_substBound]
    exact congrArg (substBound σ ·) (Subsingleton.elim _ _)

/-- Closed-sentence weakening preserves Hilbert provability. -/
theorem hilbertProves_weakenIter_closed {L : Language} {T : L.Theory} {σ : L.Sentence}
    (h : HilbertProves T σ) (k : ℕ) : HilbertProves T (weakenIter σ k) := by
  induction k with | zero => exact h | succ _ ih => exact .weaken ih

private lemma substBound_weakenLast_aux {L : Language} {n k : ℕ} (ψ : L.BoundedFormula Empty n)
    (σ : Fin n → L.Term (Empty ⊕ Fin k)) :
    substBound (weakenLast ψ)
        (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last k))) =
      (weakenLast (substBound ψ σ)) := by
  rw [weakenLast_def, weakenLast_def, substBound_substBound, substBound_substBound]
  congr 1; funext i
  simp only [Term.subst, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc,
    term_relabel_eq_subst]
  exact congrArg ((σ i).subst ·) (by ext (_ | _) <;> rfl)

private lemma isLogicalAxiom_substBound {L : Language} {n k : ℕ}
    {φ : L.BoundedFormula Empty n} (h : IsLogicalAxiom φ)
    (σ : Fin n → L.Term (Empty ⊕ Fin k)) : IsLogicalAxiom (substBound φ σ) := by
  cases h with
  | propK _ _ => rw [substBound_imp, substBound_imp]; exact .propK _ _
  | propS _ _ _ =>
    rw [substBound_imp, substBound_imp, substBound_imp, substBound_imp, substBound_imp,
      substBound_imp]
    exact .propS _ _ _
  | propDN _ => rw [substBound_imp, substBound_not, substBound_not]; exact .propDN _
  | allDist _ _ =>
    rw [substBound_imp, substBound_imp, substBound_all, substBound_all, substBound_all,
      substBound_imp]
    exact .allDist _ _
  | allVac ψ => rw [substBound_imp, substBound_all, substBound_weakenLast_aux]; exact .allVac _
  | allNonempty ψ =>
    rw [substBound_imp, substBound_all, substBound_weakenLast_aux]; exact .allNonempty _
  | allInst ψ t =>
    rw [substBound_imp, substBound_all]
    let t' := t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)
    have hsub : substBound (substLast ψ t) σ =
        substLast (substBound ψ
          (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last k))))
          t' := by
      rw [substLast_def, substLast_def, substBound_substBound, substBound_substBound]
      congr 1; funext i
      refine Fin.lastCases (by simp [t', Term.subst]) (fun j ↦ ?_) i
      simp only [Fin.snoc_castSucc, Term.subst, Function.comp_apply, Sum.elim_inr,
        term_relabel_subst]
      exact (term_subst_var (σ j)).symm.trans
        (congrArg ((σ j).subst ·) (by ext (_ | _) <;> simp))
    rw [hsub]; exact .allInst _ t'
  | eqRefl _ => rw [substBound_equal]; exact .eqRefl _
  | eqSymm _ _ => rw [substBound_imp, substBound_equal, substBound_equal]; exact .eqSymm _ _
  | eqTrans _ _ _ =>
    rw [substBound_imp, substBound_imp, substBound_equal, substBound_equal, substBound_equal]
    exact .eqTrans _ _ _
  | eqFunc f ts₁ ts₂ =>
    rw [substBound_impOfFin, substBound_equal]
    simpa only [substBound_equal, Term.subst] using
      IsLogicalAxiom.eqFunc f (fun i ↦ (ts₁ i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (fun i ↦ (ts₂ i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | eqRel R ts₁ ts₂ =>
    rw [substBound_impOfFin, substBound_imp, substBound_rel, substBound_rel]
    simpa only [substBound_equal] using
      IsLogicalAxiom.eqRel R (fun i ↦ (ts₁ i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (fun i ↦ (ts₂ i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))

/-- Simultaneous bound-variable substitution preserves Hilbert provability. -/
theorem hilbertProves_substBound {L : Language} {T : L.Theory} {n k : ℕ}
    {φ : L.BoundedFormula Empty n} (h : HilbertProves T φ)
    (σ : Fin n → L.Term (Empty ⊕ Fin k)) : HilbertProves T (substBound φ σ) := by
  induction h generalizing k with
  | ax hσ =>
    rw [Subsingleton.elim σ finZeroElim, ← weakenIter_eq_substBound]
    exact hilbertProves_weakenIter_closed (.ax hσ) k
  | logicAx hlog => exact .logicAx (isLogicalAxiom_substBound hlog σ)
  | mp _ _ ih₁ ih₂ =>
    have hmp := ih₁ σ; rw [substBound_imp] at hmp; exact .mp hmp (ih₂ σ)
  | gen _ ih => rw [substBound_all]; exact .gen (ih _)
  | weaken _ ih => rw [weakenLast_def, substBound_substBound]; exact ih _

/-- Last-variable substitution preserves Hilbert provability. -/
theorem hilbertProves_substLast {L : Language} {T : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty (k + 1)} (h : HilbertProves T φ)
    (t : L.Term (Empty ⊕ Fin k)) : HilbertProves T (substLast φ t) := by
  rw [substLast_def]; exact hilbertProves_substBound h _

section PropositionalAndQuantifierHelpers

variable {L : Language} {T : L.Theory} {k : ℕ}

private lemma imp_comp {φ ψ χ : L.BoundedFormula Empty k} (h : HilbertProves T (ψ ⟹ χ)) :
    HilbertProves T ((φ ⟹ ψ) ⟹ φ ⟹ χ) :=
  .mp (.logicAx (.propS φ ψ χ)) (.mp (.logicAx (.propK (ψ ⟹ χ) φ)) h)

private lemma imp_mp_right {φ ψ χ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ ⟹ χ)) (h₂ : HilbertProves T ψ) :
    HilbertProves T (φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS φ ψ χ)) h₁) (.mp (.logicAx (.propK ψ φ)) h₂)

private lemma syllogism (φ ψ χ : L.BoundedFormula Empty k) :
    HilbertProves T ((ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ) :=
  HilbertProves.imp_trans (.logicAx (.propK (ψ ⟹ χ) φ)) (.logicAx (.propS φ ψ χ))

private lemma imp_swap (φ ψ χ : L.BoundedFormula Empty k) :
    HilbertProves T ((φ ⟹ ψ ⟹ χ) ⟹ ψ ⟹ φ ⟹ χ) :=
  imp_mp_right
    (HilbertProves.imp_trans (.logicAx (.propS φ ψ χ)) (syllogism ψ (φ ⟹ ψ) (φ ⟹ χ)))
    (.logicAx (.propK ψ φ))

private lemma imp_swap_mp {φ ψ χ : L.BoundedFormula Empty k}
    (h : HilbertProves T (φ ⟹ ψ ⟹ χ)) : HilbertProves T (ψ ⟹ φ ⟹ χ) :=
  .mp (imp_swap φ ψ χ) h

private lemma imp_not_not (φ : L.BoundedFormula Empty k) : HilbertProves T (φ ⟹ ∼∼φ) :=
  imp_swap_mp (HilbertProves.id (∼φ))

private lemma or_imp {φ ψ χ : L.BoundedFormula Empty k} (hφ : HilbertProves T (φ ⟹ χ))
    (hψ : HilbertProves T (ψ ⟹ χ)) : HilbertProves T ((φ ⊔ ψ) ⟹ χ) :=
  HilbertProves.imp_trans
    (.mp (imp_swap_mp (syllogism (∼χ) (∼φ) ψ)) (HilbertProves.contrapose hφ))
    (HilbertProves.imp_trans (imp_comp hψ)
      (HilbertProves.imp_trans (.mp (.logicAx (.propS (∼χ) χ ⊥))
        (HilbertProves.id (∼χ))) (.logicAx (.propDN χ))))

private lemma imp_or_inl (φ ψ : L.BoundedFormula Empty k) : HilbertProves T (φ ⟹ (φ ⊔ ψ)) :=
  .mp (imp_swap (∼φ) φ ψ) (.mp (syllogism φ ⊥ ψ) (HilbertProves.efq ψ))

private lemma imp_or_inr (φ ψ : L.BoundedFormula Empty k) : HilbertProves T (ψ ⟹ (φ ⊔ ψ)) :=
  .logicAx (.propK ψ (∼φ))

private lemma and_imp_left (φ ψ : L.BoundedFormula Empty k) : HilbertProves T ((φ ⊓ ψ) ⟹ φ) :=
  HilbertProves.imp_trans
    (HilbertProves.contrapose (.mp (syllogism φ ⊥ (∼ψ)) (HilbertProves.efq (∼ψ))))
    (.logicAx (.propDN φ))

private lemma and_imp_right (φ ψ : L.BoundedFormula Empty k) : HilbertProves T ((φ ⊓ ψ) ⟹ ψ) :=
  HilbertProves.imp_trans (HilbertProves.contrapose (.logicAx (.propK (∼ψ) φ)))
    (.logicAx (.propDN ψ))

private lemma imp_and_intro (φ ψ : L.BoundedFormula Empty k) :
    HilbertProves T (φ ⟹ ψ ⟹ (φ ⊓ ψ)) :=
  HilbertProves.imp_trans (imp_swap_mp (HilbertProves.id (φ ⟹ ∼ψ)))
    (imp_swap (φ ⟹ ∼ψ) ψ ⊥)

private lemma and_imp_of_imp {φ ψ χ : L.BoundedFormula Empty k}
    (h : HilbertProves T (φ ⟹ ψ ⟹ χ)) : HilbertProves T ((φ ⊓ ψ) ⟹ χ) :=
  HilbertProves.imp_trans
    (HilbertProves.contrapose
      (imp_swap_mp (HilbertProves.imp_trans h
        (.mp (imp_swap (∼χ) (ψ ⟹ χ) (∼ψ)) (syllogism ψ χ ⊥)))))
    (.logicAx (.propDN χ))

private lemma ex_imp {φ : L.BoundedFormula Empty (k + 1)} {ψ : L.BoundedFormula Empty k}
    (h : HilbertProves T (φ ⟹ weakenLast ψ)) : HilbertProves T ((∃' φ) ⟹ ψ) :=
  HilbertProves.imp_trans
    (HilbertProves.contrapose
      (HilbertProves.imp_trans (.logicAx (.allVac (∼ψ)))
        (.mp (.logicAx (.allDist _ _)) (.gen (HilbertProves.contrapose h)))))
    (.logicAx (.propDN ψ))

private lemma imp_ex_intro {φ : L.BoundedFormula Empty (k + 1)} (t : L.Term (Empty ⊕ Fin k)) :
    HilbertProves T (substLast φ t ⟹ ∃' φ) :=
  HilbertProves.imp_trans (imp_not_not _)
    (HilbertProves.contrapose (.logicAx (.allInst (∼φ) t)))

/-- Symmetry of provable equality. -/
theorem hilbertProves_eq_symm {t₁ t₂ : L.Term (Empty ⊕ Fin k)}
    (h : HilbertProves T (t₁ =' t₂)) : HilbertProves T (t₂ =' t₁) :=
  .mp (.logicAx (.eqSymm t₁ t₂)) h

/-- Transitivity of provable equality. -/
theorem hilbertProves_eq_trans {t₁ t₂ t₃ : L.Term (Empty ⊕ Fin k)}
    (h₁ : HilbertProves T (t₁ =' t₂)) (h₂ : HilbertProves T (t₂ =' t₃)) :
    HilbertProves T (t₁ =' t₃) :=
  .mp (.mp (.logicAx (.eqTrans t₁ t₂ t₃)) h₁) h₂

private lemma hilbertProves_eq_congr_imp {a₁ a₂ b₁ b₂ : L.Term (Empty ⊕ Fin k)}
    (ha : HilbertProves T (a₁ =' a₂)) (hb : HilbertProves T (b₁ =' b₂)) :
    HilbertProves T ((a₁ =' b₁) ⟹ (a₂ =' b₂)) :=
  HilbertProves.imp_trans
    (.mp (.logicAx (.eqTrans a₂ a₁ b₁)) (hilbertProves_eq_symm ha))
    (.mp (imp_swap_mp (.logicAx (.eqTrans a₂ b₁ b₂))) hb)

/-- Reflexivity of provable equivalence. -/
theorem hilbertProves_iff_refl (φ : L.BoundedFormula Empty k) : HilbertProves T (φ ⇔ φ) :=
  HilbertProves.iff_intro (HilbertProves.id φ) (HilbertProves.id φ)

/-- Transitivity of provable equivalence. -/
theorem hilbertProves_iff_trans {φ ψ χ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⇔ ψ)) (h₂ : HilbertProves T (ψ ⇔ χ)) :
    HilbertProves T (φ ⇔ χ) :=
  HilbertProves.iff_intro
    (HilbertProves.imp_trans (HilbertProves.iff_mp h₁)
      (HilbertProves.iff_mp h₂))
    (HilbertProves.imp_trans (HilbertProves.iff_mpr h₂)
      (HilbertProves.iff_mpr h₁))

/-- Congruence of provable equivalence under negation `∼`. -/
theorem hilbertProves_not_congr {φ ψ : L.BoundedFormula Empty k}
    (h : HilbertProves T (φ ⇔ ψ)) : HilbertProves T (∼φ ⇔ ∼ψ) :=
  HilbertProves.iff_intro
    (HilbertProves.contrapose (HilbertProves.iff_mpr h))
    (HilbertProves.contrapose (HilbertProves.iff_mp h))

/-- Congruence of provable equivalence under implication `⟹`. -/
theorem hilbertProves_imp_congr {φ₁ φ₂ ψ₁ ψ₂ : L.BoundedFormula Empty k}
    (hφ : HilbertProves T (φ₁ ⇔ φ₂)) (hψ : HilbertProves T (ψ₁ ⇔ ψ₂)) :
    HilbertProves T ((φ₁ ⟹ ψ₁) ⇔ (φ₂ ⟹ ψ₂)) :=
  HilbertProves.iff_intro
    (HilbertProves.imp_trans
      (.mp (imp_swap_mp (syllogism φ₂ φ₁ ψ₁)) (HilbertProves.iff_mpr hφ))
      (imp_comp (HilbertProves.iff_mp hψ)))
    (HilbertProves.imp_trans
      (.mp (imp_swap_mp (syllogism φ₁ φ₂ ψ₂)) (HilbertProves.iff_mp hφ))
      (imp_comp (HilbertProves.iff_mpr hψ)))

/-- Congruence of provable equivalence under conjunction `⊓`. -/
theorem hilbertProves_inf_congr {φ₁ φ₂ ψ₁ ψ₂ : L.BoundedFormula Empty k}
    (hφ : HilbertProves T (φ₁ ⇔ φ₂)) (hψ : HilbertProves T (ψ₁ ⇔ ψ₂)) :
    HilbertProves T ((φ₁ ⊓ ψ₁) ⇔ (φ₂ ⊓ ψ₂)) :=
  hilbertProves_not_congr (hilbertProves_imp_congr hφ (hilbertProves_not_congr hψ))

/-- Congruence of provable equivalence under disjunction `⊔`. -/
theorem hilbertProves_sup_congr {φ₁ φ₂ ψ₁ ψ₂ : L.BoundedFormula Empty k}
    (hφ : HilbertProves T (φ₁ ⇔ φ₂)) (hψ : HilbertProves T (ψ₁ ⇔ ψ₂)) :
    HilbertProves T ((φ₁ ⊔ ψ₁) ⇔ (φ₂ ⊔ ψ₂)) :=
  hilbertProves_imp_congr (hilbertProves_not_congr hφ) hψ

/-- Instantiating a provable universal biconditional `∀' (φ ⇔ ψ)` at `t` yields
`φ.substLast t ⇔ ψ.substLast t`. -/
theorem hilbertProves_substLast_all_iff {φ ψ : L.BoundedFormula Empty (k + 1)}
    (t : L.Term (Empty ⊕ Fin k)) (h : HilbertProves T (∀' (φ ⇔ ψ))) :
    HilbertProves T (substLast φ t ⇔ substLast ψ t) :=
  HilbertProves.all_inst t h

/-- Universal quantification is Hilbert-equivalent to `∼(∃' ∼ψ)`. -/
theorem hilbertProves_all_iff_not_ex_not (ψ : L.BoundedFormula Empty (k + 1)) :
    HilbertProves T ((∀' ψ) ⇔ ∼(∃' ∼ψ)) :=
  HilbertProves.iff_intro
    (HilbertProves.imp_trans
      (.mp (.logicAx (.allDist ψ (∼∼ψ))) (.gen (imp_not_not ψ))) (imp_not_not (∀' ∼∼ψ)))
    (HilbertProves.imp_trans (.logicAx (.propDN (∀' ∼∼ψ)))
      (.mp (.logicAx (.allDist (∼∼ψ) ψ)) (.gen (.logicAx (.propDN ψ)))))

end PropositionalAndQuantifierHelpers

section ImpOfFinAndLeibniz

variable {L : Language} {T : L.Theory} {k : ℕ}

private lemma impOfFin_dist :
    ∀ {n : ℕ} (φs : Fin n → L.BoundedFormula Empty k) (A B : L.BoundedFormula Empty k),
      HilbertProves T (impOfFin φs (A ⟹ B) ⟹ impOfFin φs A ⟹ impOfFin φs B)
  | 0, _, A, B => HilbertProves.id (A ⟹ B)
  | _ + 1, φs, A, B =>
    HilbertProves.imp_trans
      (imp_comp (impOfFin_dist (fun i ↦ φs i.succ) A B)) (.logicAx (.propS (φs 0) _ _))

private lemma impOfFin_mp {n : ℕ} {φs : Fin n → L.BoundedFormula Empty k}
    {A B : L.BoundedFormula Empty k} (h1 : HilbertProves T (impOfFin φs (A ⟹ B)))
    (h2 : HilbertProves T (impOfFin φs A)) : HilbertProves T (impOfFin φs B) :=
  .mp (.mp (impOfFin_dist φs A B) h1) h2

private lemma impOfFin_lift :
    ∀ {n : ℕ} (φs : Fin n → L.BoundedFormula Empty k) {ψ : L.BoundedFormula Empty k},
      HilbertProves T ψ → HilbertProves T (impOfFin φs ψ)
  | 0, _, _, h => h
  | _ + 1, φs, _, h => .mp (.logicAx (.propK _ (φs 0))) (impOfFin_lift (fun i ↦ φs i.succ) h)

private lemma impOfFin_const_imp :
    ∀ {n : ℕ} (ψs : Fin n → L.BoundedFormula Empty k) (χ : L.BoundedFormula Empty k),
      HilbertProves T (χ ⟹ impOfFin ψs χ)
  | 0, _, χ => HilbertProves.id χ
  | _ + 1, ψs, χ =>
    HilbertProves.imp_trans (impOfFin_const_imp (fun i ↦ ψs i.succ) χ)
      (.logicAx (.propK _ (ψs 0)))

private lemma impOfFin_proj :
    ∀ {n : ℕ} (φs : Fin n → L.BoundedFormula Empty k) (i : Fin n),
      HilbertProves T (impOfFin φs (φs i))
  | 0, _, i => Fin.elim0 i
  | _ + 1, φs, i => by
    rw [impOfFin_succ]
    refine Fin.cases (impOfFin_const_imp (fun j ↦ φs j.succ) (φs 0)) (fun j ↦ ?_) i
    exact .mp (.logicAx (.propK _ (φs 0))) (impOfFin_proj (fun r ↦ φs r.succ) j)

private lemma impOfFin_compose {n : ℕ} {φs : Fin n → L.BoundedFormula Empty k} :
    ∀ {l : ℕ} {ψs : Fin l → L.BoundedFormula Empty k} {χ : L.BoundedFormula Empty k},
      HilbertProves T (impOfFin φs (impOfFin ψs χ)) →
        (∀ j, HilbertProves T (impOfFin φs (ψs j))) → HilbertProves T (impOfFin φs χ)
  | 0, _, _, h, _ => h
  | _ + 1, _, _, h, hs => by
    rw [impOfFin_succ] at h; exact impOfFin_compose (impOfFin_mp h (hs 0)) (fun j ↦ hs j.succ)

private lemma impOfFin_snoc_imp :
    ∀ {n : ℕ} (φs : Fin n → L.BoundedFormula Empty k) (lastF ψ : L.BoundedFormula Empty k),
      HilbertProves T (impOfFin (Fin.snoc φs lastF) ψ ⟹ impOfFin φs (lastF ⟹ ψ))
  | 0, _, lastF, ψ => HilbertProves.id (lastF ⟹ ψ)
  | n + 1, φs, lastF, ψ => by
    rw [impOfFin_succ (Fin.snoc φs lastF) ψ, impOfFin_succ φs (lastF ⟹ ψ)]
    have h0 : Fin.snoc (α := fun _ ↦ L.BoundedFormula Empty k) φs lastF (0 : Fin (n + 2)) =
        φs 0 := by
      change Fin.snoc (α := fun _ ↦ L.BoundedFormula Empty k) φs lastF
        (Fin.castSucc (0 : Fin (n + 1))) = φs 0
      simp
    have hsuc : (fun i : Fin (n + 1) ↦
        Fin.snoc (α := fun _ ↦ L.BoundedFormula Empty k) φs lastF i.succ) =
        Fin.snoc (α := fun _ ↦ L.BoundedFormula Empty k) (fun i : Fin n ↦ φs i.succ) lastF := by
      funext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      have hcs : (Fin.castSucc j).succ = Fin.castSucc j.succ := rfl
      rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [h0, hsuc]; exact imp_comp (impOfFin_snoc_imp (fun i ↦ φs i.succ) lastF ψ)

private lemma impOfFin_all_aux :
    ∀ {n : ℕ} (φs : Fin n → L.BoundedFormula Empty k) (ψ : L.BoundedFormula Empty (k + 1)),
      HilbertProves T ((∀' impOfFin (fun i ↦ weakenLast (φs i)) ψ) ⟹ impOfFin φs (∀' ψ))
  | 0, _, ψ => HilbertProves.id (∀' ψ)
  | _ + 1, φs, ψ => by
    rw [impOfFin_succ, impOfFin_succ]
    have h1 : HilbertProves T
        ((∀' ((weakenLast (φs 0)) ⟹ impOfFin (fun i ↦ weakenLast (φs i.succ)) ψ)) ⟹
          (φs 0 ⟹ ∀' impOfFin (fun i ↦ weakenLast (φs i.succ)) ψ)) :=
      imp_swap_mp (HilbertProves.imp_trans (.logicAx (.allVac (φs 0)))
        (imp_swap_mp (.logicAx (.allDist _ _))))
    exact HilbertProves.imp_trans h1 (imp_comp (impOfFin_all_aux (fun i ↦ φs i.succ) ψ))

private lemma impOfFin_all {n : ℕ} (φs : Fin n → L.BoundedFormula Empty k)
    {ψ : L.BoundedFormula Empty (k + 1)}
    (h : HilbertProves T (impOfFin (fun i ↦ weakenLast (φs i)) ψ)) :
    HilbertProves T (impOfFin φs (∀' ψ)) :=
  .mp (impOfFin_all_aux φs ψ) (.gen h)

private lemma hilbertProves_term_subst_congr {n m : ℕ} (t : L.Term (Empty ⊕ Fin n))
    (σ₁ σ₂ : Fin n → L.Term (Empty ⊕ Fin m)) :
    HilbertProves T
      (impOfFin (fun i ↦ σ₁ i =' σ₂ i)
        (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ₁) ='
          t.subst (Sum.elim (Term.var ∘ Sum.inl) σ₂))) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · exact impOfFin_proj (fun i ↦ σ₁ i =' σ₂ i) i
  | func f ts ih => exact impOfFin_compose (impOfFin_lift _ (.logicAx (.eqFunc f _ _))) ih

private lemma impOfFin_equal_imp {n : ℕ} {φs : Fin n → L.BoundedFormula Empty k}
    {a₁ a₂ b₁ b₂ : L.Term (Empty ⊕ Fin k)}
    (ha : HilbertProves T (impOfFin φs (a₂ =' a₁)))
    (hb : HilbertProves T (impOfFin φs (b₁ =' b₂))) :
    HilbertProves T (impOfFin φs ((a₁ =' b₁) ⟹ (a₂ =' b₂))) :=
  impOfFin_mp (impOfFin_mp (impOfFin_lift φs (syllogism (a₁ =' b₁) (a₂ =' b₁) (a₂ =' b₂)))
    (impOfFin_mp (impOfFin_lift φs (imp_swap_mp (.logicAx (.eqTrans a₂ b₁ b₂)))) hb))
    (impOfFin_mp (impOfFin_lift φs (.logicAx (.eqTrans a₂ a₁ b₁))) ha)

private lemma impOfFin_imp_mono {n : ℕ} {φs : Fin n → L.BoundedFormula Empty k}
    {A₁ A₂ B₁ B₂ : L.BoundedFormula Empty k}
    (hA : HilbertProves T (impOfFin φs (A₂ ⟹ A₁)))
    (hB : HilbertProves T (impOfFin φs (B₁ ⟹ B₂))) :
    HilbertProves T (impOfFin φs ((A₁ ⟹ B₁) ⟹ (A₂ ⟹ B₂))) :=
  impOfFin_mp (impOfFin_mp (impOfFin_lift φs (syllogism (A₁ ⟹ B₁) (A₂ ⟹ B₁) (A₂ ⟹ B₂)))
    (impOfFin_mp (impOfFin_lift φs (HilbertProves.imp_trans
      (.logicAx (.propK (B₁ ⟹ B₂) A₂)) (.logicAx (.propS A₂ B₁ B₂)))) hB))
    (impOfFin_mp (impOfFin_lift φs (imp_swap_mp (syllogism A₂ A₁ B₁))) hA)

private lemma hilbertProves_all_iff_schema (A B : L.BoundedFormula Empty (k + 1)) :
    HilbertProves T ((∀' (A ⇔ B)) ⟹ ((∀' A) ⇔ (∀' B))) :=
  .mp (.mp (.logicAx (.propS _ _ _))
    (HilbertProves.imp_trans
      (HilbertProves.imp_trans
        (.mp (.logicAx (.allDist (A ⇔ B) (A ⟹ B))) (.gen (and_imp_left (A ⟹ B) (B ⟹ A))))
        (.logicAx (.allDist A B)))
      (imp_and_intro ((∀' A) ⟹ ∀' B) ((∀' B) ⟹ ∀' A))))
    (HilbertProves.imp_trans
      (.mp (.logicAx (.allDist (A ⇔ B) (B ⟹ A))) (.gen (and_imp_right (A ⟹ B) (B ⟹ A))))
      (.logicAx (.allDist B A)))

private lemma hilbertProves_substBound_congr :
    ∀ {n m : ℕ} (φ : L.BoundedFormula Empty n) (σ₁ σ₂ : Fin n → L.Term (Empty ⊕ Fin m)),
      HilbertProves T (impOfFin (fun i ↦ σ₁ i =' σ₂ i) (substBound φ σ₁ ⇔ substBound φ σ₂))
  | _, _, .falsum, _, _ => impOfFin_lift _ (hilbertProves_iff_refl ⊥)
  | _, _, .equal t₁ t₂, σ₁, σ₂ => by
    change HilbertProves T (impOfFin _ (substBound (t₁ =' t₂) σ₁ ⇔ substBound (t₁ =' t₂) σ₂))
    rw [substBound_equal, substBound_equal]
    have ha := hilbertProves_term_subst_congr (T := T) t₁ σ₁ σ₂
    have hb := hilbertProves_term_subst_congr (T := T) t₂ σ₁ σ₂
    exact impOfFin_mp (impOfFin_mp (impOfFin_lift _ (imp_and_intro _ _))
      (impOfFin_equal_imp (impOfFin_mp (impOfFin_lift _ (.logicAx (.eqSymm _ _))) ha) hb))
      (impOfFin_equal_imp ha (impOfFin_mp (impOfFin_lift _ (.logicAx (.eqSymm _ _))) hb))
  | _, _, .rel R ts, σ₁, σ₂ => by
    rw [substBound_rel, substBound_rel]
    have hb : HilbertProves T (impOfFin (fun j ↦
        (ts j).subst (Sum.elim (Term.var ∘ Sum.inl) σ₁) ='
          (ts j).subst (Sum.elim (Term.var ∘ Sum.inl) σ₂))
        (BoundedFormula.rel R (fun j ↦ (ts j).subst (Sum.elim (Term.var ∘ Sum.inl) σ₂)) ⟹
          BoundedFormula.rel R (fun j ↦ (ts j).subst (Sum.elim (Term.var ∘ Sum.inl) σ₁)))) :=
      impOfFin_compose (impOfFin_lift _ (.logicAx (.eqRel R _ _))) fun j ↦
        impOfFin_mp (impOfFin_lift _ (.logicAx (.eqSymm _ _))) (impOfFin_proj _ j)
    exact impOfFin_compose
      (impOfFin_lift _ (impOfFin_mp (impOfFin_mp (impOfFin_lift _ (imp_and_intro _ _))
        (.logicAx (.eqRel R _ _))) hb))
      fun j ↦ hilbertProves_term_subst_congr (ts j) σ₁ σ₂
  | _, _, .imp φ₁ φ₂, σ₁, σ₂ => by
    rw [substBound_imp, substBound_imp]
    have hA := hilbertProves_substBound_congr φ₁ σ₁ σ₂
    have hB := hilbertProves_substBound_congr φ₂ σ₁ σ₂
    exact impOfFin_mp (impOfFin_mp (impOfFin_lift _ (imp_and_intro _ _))
      (impOfFin_imp_mono
        (impOfFin_mp (impOfFin_lift _ (and_imp_right _ _)) hA)
        (impOfFin_mp (impOfFin_lift _ (and_imp_left _ _)) hB)))
      (impOfFin_imp_mono
        (impOfFin_mp (impOfFin_lift _ (and_imp_left _ _)) hA)
        (impOfFin_mp (impOfFin_lift _ (and_imp_right _ _)) hB))
  | n, m, .all φ, σ₁, σ₂ => by
    rw [substBound_all, substBound_all]
    let σ₁' : Fin (n + 1) → L.Term (Empty ⊕ Fin (m + 1)) :=
      Fin.snoc (fun i : Fin n ↦ (σ₁ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m))
    let σ₂' : Fin (n + 1) → L.Term (Empty ⊕ Fin (m + 1)) :=
      Fin.snoc (fun i : Fin n ↦ (σ₂ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m))
    have hih := hilbertProves_substBound_congr φ σ₁' σ₂'
    have hsnoc := HilbertProves.mp
      (impOfFin_snoc_imp (fun i : Fin n ↦ σ₁' i.castSucc =' σ₂' i.castSucc)
        (&(Fin.last m) =' &(Fin.last m)) (substBound φ σ₁' ⇔ substBound φ σ₂'))
      (by convert hih using 2; funext i
          exact Fin.lastCases (by simp [σ₁', σ₂']) (fun _ ↦ by simp) i)
    have hdrop := impOfFin_mp hsnoc (impOfFin_lift _ (.logicAx (.eqRefl _)))
    have hweak : (fun i : Fin n ↦ σ₁' i.castSucc =' σ₂' i.castSucc) =
        (fun i : Fin n ↦ weakenLast (σ₁ i =' σ₂ i)) := by
      funext i; simp only [σ₁', σ₂', Fin.snoc_castSucc, weakenLast_def, substBound_equal]
      congr 1 <;> rw [term_relabel_eq_subst] <;> congr 1 <;> ext (_ | _) <;> rfl
    rw [hweak] at hdrop
    exact impOfFin_mp (impOfFin_lift _ (hilbertProves_all_iff_schema _ _)) (impOfFin_all _ hdrop)

private lemma hilbertProves_substBound_one_iff_of_eq {φ : L.BoundedFormula Empty 1}
    (t₁ t₂ : L.Term (Empty ⊕ Fin k)) :
    HilbertProves T ((t₁ =' t₂) ⟹ (substBound φ ![t₁] ⇔ substBound φ ![t₂])) :=
  hilbertProves_substBound_congr (T := T) φ ![t₁] ![t₂]

end ImpOfFinAndLeibniz

section BuchiHilbertHelpers

variable {T : Language.buchi.Theory} {k : ℕ}

/-- Congruence of provable equality under `succTerm`. -/
theorem hilbertProves_succTerm_congr {t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)}
    (h : HilbertProves T (t₁ =' t₂)) : HilbertProves T (succTerm t₁ =' succTerm t₂) := by
  have hax : HilbertProves T ((t₁ =' t₂) ⟹ (succTerm t₁ =' succTerm t₂)) := by
    rw [succTerm_def, Functions.apply₁, succTerm_def, Functions.apply₁]
    exact .logicAx (.eqFunc succFunc ![t₁] ![t₂])
  exact .mp hax h

/-- Congruence of provable equality under `vpTerm`. -/
theorem hilbertProves_vpTerm_congr {t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)}
    (h : HilbertProves T (t₁ =' t₂)) : HilbertProves T (vpTerm t₁ =' vpTerm t₂) := by
  have hax : HilbertProves T ((t₁ =' t₂) ⟹ (vpTerm t₁ =' vpTerm t₂)) := by
    rw [vpTerm_def, Functions.apply₁, vpTerm_def, Functions.apply₁]
    exact .logicAx (.eqFunc vpFunc ![t₁] ![t₂])
  exact .mp hax h

/-- Congruence of provable equality under addition `+`. -/
theorem hilbertProves_add_congr {t₁ t₂ s₁ s₂ : Language.buchi.Term (Empty ⊕ Fin k)}
    (ht : HilbertProves T (t₁ =' t₂)) (hs : HilbertProves T (s₁ =' s₂)) :
    HilbertProves T ((t₁ + s₁) =' (t₂ + s₂)) := by
  have hax : HilbertProves T ((t₁ =' t₂) ⟹ (s₁ =' s₂) ⟹ ((t₁ + s₁) =' (t₂ + s₂))) := by
    rw [add_def, addTerm_def, Functions.apply₂, add_def, addTerm_def, Functions.apply₂]
    exact .logicAx (.eqFunc addFunc ![t₁, s₁] ![t₂, s₂])
  exact .mp (.mp hax ht) hs

/-- Congruence of provable equality under scalar multiplication `n • ·`. -/
theorem hilbertProves_nsmul_congr (n : ℕ) {t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)}
    (h : HilbertProves T (t₁ =' t₂)) : HilbertProves T ((n • t₁) =' (n • t₂)) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact .logicAx (.eqRefl _)
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact hilbertProves_add_congr ih h

/-- Implication introduction into a bounded disjunction `disjRange`. -/
theorem hilbertProves_imp_disjRange {f : ℕ → Language.buchi.BoundedFormula Empty k}
    {a m i : ℕ} (hai : a ≤ i) (him : i < a + m) :
    HilbertProves T (f i ⟹ disjRange f a m) := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rw [disjRange_succ]
    rcases Nat.eq_or_lt_of_le hai with rfl | hlt
    · exact imp_or_inl _ _
    · exact HilbertProves.imp_trans (ih hlt (by omega)) (imp_or_inr _ _)

/-- Bounded disjunction introduction from a provable disjunct at index `a ≤ i < a + m`. -/
theorem hilbertProves_disjRange_inl {f : ℕ → Language.buchi.BoundedFormula Empty k}
    {a m i : ℕ} (hai : a ≤ i) (him : i < a + m) (h : HilbertProves T (f i)) :
    HilbertProves T (disjRange f a m) :=
  .mp (hilbertProves_imp_disjRange hai him) h

/-- Implication elimination from a bounded disjunction `disjRange`. -/
theorem hilbertProves_disjRange_imp_elim {f : ℕ → Language.buchi.BoundedFormula Empty k}
    {χ : Language.buchi.BoundedFormula Empty k} {a m : ℕ}
    (h : ∀ i : ℕ, a ≤ i → i < a + m → HilbertProves T (f i ⟹ χ)) :
    HilbertProves T (disjRange f a m ⟹ χ) := by
  induction m generalizing a with
  | zero => rw [disjRange_zero]; exact HilbertProves.efq χ
  | succ m ih =>
    rw [disjRange_succ]
    exact or_imp (h a le_rfl (by omega)) (ih fun i h1 h2 ↦ h i (by omega) (by omega))

/-- Elimination rule for a provable bounded disjunction `disjRange`. -/
theorem hilbertProves_disjRange_elim {f : ℕ → Language.buchi.BoundedFormula Empty k}
    {χ : Language.buchi.BoundedFormula Empty k} {a m : ℕ}
    (hd : HilbertProves T (disjRange f a m))
    (h : ∀ i : ℕ, a ≤ i → i < a + m → HilbertProves T (f i ⟹ χ)) :
    HilbertProves T χ :=
  .mp (hilbertProves_disjRange_imp_elim h) hd

/-- Congruence of provable equivalence across `disjRange`. -/
theorem hilbertProves_disjRange_congr {f g : ℕ → Language.buchi.BoundedFormula Empty k}
    {a m : ℕ} (h : ∀ i : ℕ, a ≤ i → i < a + m → HilbertProves T (f i ⇔ g i)) :
    HilbertProves T (disjRange f a m ⇔ disjRange g a m) := by
  induction m generalizing a with
  | zero => rw [disjRange_zero, disjRange_zero]; exact hilbertProves_iff_refl _
  | succ m ih =>
    rw [disjRange_succ, disjRange_succ]
    exact hilbertProves_sup_congr (h a le_rfl (by omega))
      (ih fun i h1 h2 ↦ h i (by omega) (by omega))

end BuchiHilbertHelpers

private lemma imp_add_congr_right {T : Language.buchi.Theory} {k : ℕ}
    (a b₁ b₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves T ((b₁ =' b₂) ⟹ ((a + b₁) =' (a + b₂))) := by
  rw [add_def, addTerm_def, Functions.apply₂]
  exact .mp (.logicAx (.eqFunc addFunc ![a, b₁] ![a, b₂])) (.logicAx (.eqRefl a))

private lemma imp_add_congr_left {T : Language.buchi.Theory} {k : ℕ}
    (a₁ a₂ b : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves T ((a₁ =' a₂) ⟹ ((a₁ + b) =' (a₂ + b))) := by
  rw [add_def, addTerm_def, Functions.apply₂]
  exact imp_mp_right (.logicAx (.eqFunc addFunc ![a₁, b] ![a₂, b])) (.logicAx (.eqRefl b))

private lemma hilbertProves_conjRange_elim {T : Language.buchi.Theory} {k : ℕ}
    {f : ℕ → Language.buchi.BoundedFormula Empty k} {a m i : ℕ}
    (hc : HilbertProves T (conjRange f a m)) (hai : a ≤ i) (him : i < a + m) :
    HilbertProves T (f i) := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rw [conjRange_succ] at hc
    rcases Nat.eq_or_lt_of_le hai with rfl | hlt
    · exact HilbertProves.and_left hc
    · exact ih (HilbertProves.and_right hc) hlt (by omega)

private lemma hilbertProves_all_inst_closed {T : Language.buchi.Theory} {k : ℕ}
    {φ : Language.buchi.BoundedFormula Empty 1}
    (h : HilbertProves T (∀' φ)) (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves T (substBound φ ![t]) := by
  have hw := hilbertProves_weakenIter_closed h k
  rw [weakenIter_eq_substBound, substBound_all] at hw
  have hi := HilbertProves.all_inst t hw
  rw [substLast_def, substBound_substBound] at hi
  convert hi using 2; funext i; obtain rfl : i = Fin.last 0 := Subsingleton.elim i _
  rw [Fin.snoc_last]; simp

private lemma axiomA0_inst (p : ℕ) {k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves (buchiAxioms p) ((t + 0) =' t) := by
  have hax : (∀' ((&0 + 0) =' &0)) ∈ buchiAxioms p := by
    rw [← axiomA0_def]; exact axiomA0_mem_buchiAxioms p
  simpa [substBound_equal] using hilbertProves_all_inst_closed (.ax hax) t

private lemma hilbertProves_all₂_inst_closed {T : Language.buchi.Theory} {k : ℕ}
    {φ : Language.buchi.BoundedFormula Empty 2}
    (h : HilbertProves T (∀' ∀' φ)) (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves T (substBound φ ![t₁, t₂]) := by
  have hw := hilbertProves_weakenIter_closed h k
  rw [weakenIter_eq_substBound, substBound_all] at hw
  have h1 := HilbertProves.all_inst t₁ hw
  rw [substLast_def, substBound_substBound, substBound_all] at h1
  have h2 := HilbertProves.all_inst t₂ h1
  rw [substLast_def, substBound_substBound] at h2
  convert h2 using 2
  funext i
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; simp
  | cast j =>
    obtain rfl : j = Fin.last 0 := Subsingleton.elim j _
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [Term.subst, Function.comp_apply, Sum.elim_inr, term_relabel_subst]
    rw [Fin.snoc_last]
    change t₁ = t₁.subst _
    exact (term_subst_var t₁).symm.trans (congrArg (t₁.subst ·) (by ext (_ | _) <;> simp))

private lemma axiomA1_inst (p : ℕ) {k : ℕ} (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves (buchiAxioms p) ((t₁ + succTerm t₂) =' succTerm (t₁ + t₂)) := by
  have hax : (∀' ∀' ((&0 + succTerm &1) =' succTerm (&0 + &1))) ∈ buchiAxioms p := by
    rw [← axiomA1_def]; exact axiomA1_mem_buchiAxioms p
  simpa [substBound_equal] using hilbertProves_all₂_inst_closed (.ax hax) t₁ t₂

private lemma axiomS0_inst (p : ℕ) {k : ℕ} (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves (buchiAxioms p) ((succTerm t₁ =' succTerm t₂) ⟹ (t₁ =' t₂)) := by
  have hax : (∀' ∀' ((succTerm &0 =' succTerm &1) ⟹ (&0 =' &1))) ∈ buchiAxioms p := by
    rw [← axiomS0_def]; exact axiomS0_mem_buchiAxioms p
  simpa [substBound_imp, substBound_equal] using hilbertProves_all₂_inst_closed (.ax hax) t₁ t₂

private lemma axiomS1_inst (p : ℕ) {k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves (buchiAxioms p) (∼((0 : Language.buchi.Term (Empty ⊕ Fin k)) =' succTerm t)) := by
  have hax : (∀' (∼((0 : Language.buchi.Term _) =' succTerm &0))) ∈ buchiAxioms p := by
    rw [← axiomS1_def]; exact axiomS1_mem_buchiAxioms p
  simpa [substBound_not, substBound_equal] using hilbertProves_all_inst_closed (.ax hax) t

private lemma axiomS2_inst (p : ℕ) {k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    HilbertProves (buchiAxioms p)
      ((t =' 0) ⊔ (∃' (t.relabel (Sum.map id Fin.castSucc) =' succTerm &(Fin.last k)))) := by
  have hax : (∀' ((&0 =' 0) ⊔ (∃' (&0 =' succTerm &1)))) ∈ buchiAxioms p := by
    rw [← axiomS2_def]; exact axiomS2_mem_buchiAxioms p
  have h := hilbertProves_all_inst_closed (.ax hax) t
  have heq : substBound ((&0 =' 0) ⊔ (∃' (&0 =' succTerm &1))) ![t] =
      ((t =' 0) ⊔ (∃' (t.relabel (Sum.map id Fin.castSucc) =' succTerm &(Fin.last k)))) := by
    change (substBound ((&0 =' 0) ⊔ ∼(∀' ∼(&0 =' succTerm &1))) ![t]) =
      ((t =' 0) ⊔ ∼(∀' ∼(t.relabel (Sum.map id Fin.castSucc) =' succTerm &(Fin.last k))))
    rw [substBound_sup, substBound_equal, substBound_not, substBound_all, substBound_not,
      substBound_equal]
    simp only [Term.subst, Function.comp_apply, Sum.elim_inr, subst_zero, subst_succTerm,
      Matrix.cons_val_zero]
    rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, show (1 : Fin 2) = Fin.last 1 from rfl,
      Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  rwa [heq] at h

/-- Successor identity for numerals in `buchiAxioms p`:
`(n + 1 : ℕ) =' succTerm n`. -/
theorem hilbertProves_natCast_succ (p n : ℕ) {k : ℕ} :
    HilbertProves (buchiAxioms p)
      (((n + 1 : ℕ) : Language.buchi.Term (Empty ⊕ Fin k)) ='
        succTerm (n : Language.buchi.Term (Empty ⊕ Fin k))) := by
  rw [natCast_succ, one_def, oneTerm_def, ← zero_def]
  exact hilbertProves_eq_trans (axiomA1_inst p (n : Language.buchi.Term (Empty ⊕ Fin k)) 0)
    (hilbertProves_succTerm_congr (axiomA0_inst p (n : Language.buchi.Term (Empty ⊕ Fin k))))

private lemma hilbertProves_natCast_one_eq_one (p : ℕ) {k : ℕ} :
    HilbertProves (buchiAxioms p)
      (((1 : ℕ) : Language.buchi.Term (Empty ⊕ Fin k)) =' 1) := by
  have h := hilbertProves_natCast_succ p 0 (k := k)
  rw [Nat.zero_add, natCast_zero] at h
  rw [one_def, oneTerm_def, zeroTerm_eq_zero]
  exact h

/-! ### 3. Arithmetic Lemmas on Numerals, Valuation, and Closed Terms -/

/-- Addition of numerals in `buchiAxioms p`:
`(n : Language.buchi.Term _) + m =' ((n + m : ℕ) : _)`. -/
theorem hilbertProves_numeral_add (p n m : ℕ) {k : ℕ} :
    HilbertProves (buchiAxioms p)
      (((n : Language.buchi.Term (Empty ⊕ Fin k)) +
        (m : Language.buchi.Term (Empty ⊕ Fin k))) ='
        ((n + m : ℕ) : Language.buchi.Term (Empty ⊕ Fin k))) := by
  induction m with
  | zero => rw [Nat.add_zero, natCast_zero]; exact axiomA0_inst p _
  | succ m ih =>
    have h1 := hilbertProves_add_congr
      (.logicAx (.eqRefl (n : Language.buchi.Term (Empty ⊕ Fin k))))
      (hilbertProves_natCast_succ p m (k := k))
    have h2 := axiomA1_inst p (n : Language.buchi.Term (Empty ⊕ Fin k))
      (m : Language.buchi.Term (Empty ⊕ Fin k))
    exact hilbertProves_eq_trans h1 (hilbertProves_eq_trans h2
      (hilbertProves_eq_trans (hilbertProves_succTerm_congr ih)
        (hilbertProves_eq_symm (hilbertProves_natCast_succ p (n + m) (k := k)))))

/-- Scalar multiplication of numerals in `buchiAxioms p`:
`n • (m : Language.buchi.Term _) =' ((n * m : ℕ) : _)`. -/
theorem hilbertProves_nsmul_numeral (p n m : ℕ) {k : ℕ} :
    HilbertProves (buchiAxioms p)
      ((n • (m : Language.buchi.Term (Empty ⊕ Fin k))) ='
        ((n * m : ℕ) : Language.buchi.Term (Empty ⊕ Fin k))) := by
  induction n with
  | zero => rw [zero_nsmul, Nat.zero_mul, natCast_zero]; exact .logicAx (.eqRefl _)
  | succ n ih =>
    rw [succ_nsmul, Nat.add_one_mul]
    exact hilbertProves_eq_trans (hilbertProves_add_congr ih (.logicAx (.eqRefl _)))
      (hilbertProves_numeral_add p (n * m) m)

/-- Base-`p` valuation of numerals in `buchiAxioms p` (`2 ≤ p`):
`vpTerm (n : Language.buchi.Term _) =' ((Nat.powVal p n : ℕ) : _)`. -/
theorem hilbertProves_vp_numeral {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {k : ℕ} :
    HilbertProves (buchiAxioms p)
      (vpTerm (n : Language.buchi.Term (Empty ⊕ Fin k)) ='
        ((Nat.powVal p n : ℕ) : Language.buchi.Term (Empty ⊕ Fin k))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [Nat.powVal_zero, natCast_zero]
      have hw := hilbertProves_weakenIter_closed (.ax (axiomV0_mem_buchiAxioms p)) k
      rw [weakenIter_eq_substBound, axiomV0_def, substBound_equal] at hw; simpa using hw
    · rw [Nat.powVal_one]
      have hw := hilbertProves_weakenIter_closed (.ax (axiomV1_mem_buchiAxioms p)) k
      rw [weakenIter_eq_substBound, axiomV1_def, substBound_equal] at hw
      have hv1 : HilbertProves (buchiAxioms p)
          (vpTerm (1 : Language.buchi.Term (Empty ⊕ Fin k)) =' 1) := by simpa using hw
      exact hilbertProves_eq_trans
        (hilbertProves_vpTerm_congr (hilbertProves_natCast_one_eq_one p (k := k)))
        (hilbertProves_eq_trans hv1
          (hilbertProves_eq_symm (hilbertProves_natCast_one_eq_one p (k := k))))
    · by_cases hdvd : p ∣ (n + 2)
      · obtain ⟨n', hn'⟩ := hdvd
        have hn'_lt : n' < n + 2 := by nlinarith
        rw [hn', Nat.powVal_mul_left hp]
        have h1 : HilbertProves (buchiAxioms p)
            (vpTerm ((p * n' : ℕ) : Language.buchi.Term (Empty ⊕ Fin k)) ='
              vpTerm (p • (n' : Language.buchi.Term (Empty ⊕ Fin k)))) :=
          hilbertProves_vpTerm_congr (hilbertProves_eq_symm (hilbertProves_nsmul_numeral p p n'))
        have hv2 : (∀' (vpTerm (p • &0) =' (p • vpTerm &0))) ∈ buchiAxioms p := by
          rw [← axiomV2_def]; exact axiomV2_mem_buchiAxioms p
        have h2 := hilbertProves_all_inst_closed (.ax hv2)
          (n' : Language.buchi.Term (Empty ⊕ Fin k))
        rw [substBound_equal] at h2; simp only [subst_vpTerm, subst_nsmul] at h2
        exact hilbertProves_eq_trans h1 (hilbertProves_eq_trans h2
          (hilbertProves_eq_trans (hilbertProves_nsmul_congr p (ih n' hn'_lt))
            (hilbertProves_nsmul_numeral p p (Nat.powVal p n') (k := k))))
      · let n' := (n + 2) / p
        let i := (n + 2) % p
        have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hi_lt : i < p := Nat.mod_lt (n + 2) (by omega)
        have hdecomp : p * n' + i = n + 2 := Nat.div_add_mod (n + 2) p
        rw [Nat.powVal_eq_one_of_not_dvd hdvd]
        have hmul_add : HilbertProves (buchiAxioms p)
            ((p • (n' : Language.buchi.Term (Empty ⊕ Fin k)) +
              (i : Language.buchi.Term (Empty ⊕ Fin k))) ='
              ((n + 2 : ℕ) : Language.buchi.Term (Empty ⊕ Fin k))) := by
          rw [← hdecomp]
          exact hilbertProves_eq_trans
            (hilbertProves_add_congr (hilbertProves_nsmul_numeral p p n') (.logicAx (.eqRefl _)))
            (hilbertProves_numeral_add p (p * n') i)
        have hv3all : HilbertProves (buchiAxioms p) (conjRange (axiomV3Step p) 1 (p - 1)) := by
          rw [← axiomV3_def]; exact .ax (axiomV3_mem_buchiAxioms p)
        have hv3 := hilbertProves_conjRange_elim hv3all hi_pos (by omega)
        rw [axiomV3Step_def] at hv3
        have h2 := hilbertProves_all_inst_closed hv3 (n' : Language.buchi.Term (Empty ⊕ Fin k))
        rw [substBound_equal] at h2
        simp only [subst_vpTerm, subst_add, subst_nsmul, subst_natCast, subst_one,
          Term.subst, Function.comp_apply, Sum.elim_inr, Matrix.cons_val_zero] at h2
        exact hilbertProves_eq_trans (hilbertProves_vpTerm_congr (hilbertProves_eq_symm hmul_add))
          (hilbertProves_eq_trans h2
            (hilbertProves_eq_symm (hilbertProves_natCast_one_eq_one p (k := k))))

private lemma hilbertProves_numeral_lt_ne (p : ℕ) {n m : ℕ} (hlt : n < m) {k : ℕ} :
    HilbertProves (buchiAxioms p)
      (∼((n : Language.buchi.Term (Empty ⊕ Fin k)) ='
        (m : Language.buchi.Term (Empty ⊕ Fin k)))) := by
  induction n generalizing m with
  | zero =>
    rcases m with _ | m
    · omega
    · exact .mp (HilbertProves.contrapose
        (hilbertProves_eq_congr_imp (.logicAx (.eqRefl (0 : Language.buchi.Term (Empty ⊕ Fin k))))
          (hilbertProves_natCast_succ p m (k := k))))
        (axiomS1_inst p (m : Language.buchi.Term (Empty ⊕ Fin k)))
  | succ n ih =>
    rcases m with _ | m
    · omega
    · exact .mp (HilbertProves.contrapose (HilbertProves.imp_trans
        (hilbertProves_eq_congr_imp (hilbertProves_natCast_succ p n (k := k))
          (hilbertProves_natCast_succ p m (k := k)))
        (axiomS0_inst p (n : Language.buchi.Term (Empty ⊕ Fin k))
          (m : Language.buchi.Term (Empty ⊕ Fin k))))) (ih (by omega))

/-- Distinct numerals are provably unequal in `buchiAxioms p`: `∼((n : _) =' (m : _))`. -/
theorem hilbertProves_numeral_ne (p : ℕ) {n m : ℕ} (hne : n ≠ m) {k : ℕ} :
    HilbertProves (buchiAxioms p)
      (∼((n : Language.buchi.Term (Empty ⊕ Fin k)) ='
        (m : Language.buchi.Term (Empty ⊕ Fin k)))) := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact hilbertProves_numeral_lt_ne p hlt
  · exact absurd rfl hne
  · exact .mp (HilbertProves.contrapose (.logicAx (.eqSymm _ _)))
      (hilbertProves_numeral_lt_ne p hgt)

/-- Every closed Büchi term is provably equal in `buchiAxioms p` (`2 ≤ p`) to the numeral of its
standard realization in `buchiStructureNat p`. -/
theorem hilbertProves_closedTerm_eq {p : ℕ} (hp : 2 ≤ p)
    (t : Language.buchi.Term (Empty ⊕ Fin 0)) :
    HilbertProves (buchiAxioms p)
      (t =' ((@Term.realize Language.buchi ℕ (buchiStructureNat p) _ default t : ℕ) :
        Language.buchi.Term (Empty ⊕ Fin 0))) := by
  let _ := buchiStructureNat p
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · exact i.elim0
  | func f ts ih =>
    cases f with
    | zero =>
      have hts : Term.func (zeroFunc : Language.buchi.Functions 0) ts = 0 := by
        rw [zero_def, zeroTerm_def, Constants.term]; exact congr rfl (Subsingleton.elim _ _)
      rw [hts, realize_zero, buchiZero_buchiStructureNat, natCast_zero]
      exact .logicAx (.eqRefl 0)
    | succ =>
      have hts : Term.func (succFunc : Language.buchi.Functions 1) ts = succTerm (ts 0) := by
        rw [succTerm_def, Functions.apply₁]; exact congr rfl (funext fun i ↦ by fin_cases i; rfl)
      rw [hts, realize_succTerm, buchiSucc_buchiStructureNat]
      exact hilbertProves_eq_trans (hilbertProves_succTerm_congr (ih 0))
        (hilbertProves_eq_symm (hilbertProves_natCast_succ p _))
    | add =>
      have hts : Term.func (addFunc : Language.buchi.Functions 2) ts = ts 0 + ts 1 := by
        rw [add_def, addTerm_def, Functions.apply₂]
        exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)
      rw [hts, realize_add, buchiAdd_buchiStructureNat]
      exact hilbertProves_eq_trans (hilbertProves_add_congr (ih 0) (ih 1))
        (hilbertProves_numeral_add p _ _)
    | vp =>
      have hts : Term.func (vpFunc : Language.buchi.Functions 1) ts = vpTerm (ts 0) := by
        rw [vpTerm_def, Functions.apply₁]; exact congr rfl (funext fun i ↦ by fin_cases i; rfl)
      rw [hts, realize_vpTerm, buchiVp_buchiStructureNat]
      exact hilbertProves_eq_trans (hilbertProves_vpTerm_congr (ih 0))
        (hilbertProves_vp_numeral hp _)

private lemma leFormula_add_zero_case (p n : ℕ) :
    HilbertProves (buchiAxioms p)
      ((&1 =' (0 : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
        (((&0 + &1) =' (n : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
          disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2)))) 0 (n + 1))) := by
  let tn : Language.buchi.Term (Empty ⊕ Fin 2) := n
  have hsub2 : HilbertProves (buchiAxioms p)
      (((&1 : Language.buchi.Term (Empty ⊕ Fin 2)) =' 0) ⟹ ((&0 + &1) =' &0)) :=
    HilbertProves.imp_trans (imp_add_congr_right &0 &1 0)
      (.mp (imp_swap_mp (.logicAx (.eqTrans (&0 + &1) (&0 + 0) &0)))
        (axiomA0_inst p (&0 : Language.buchi.Term (Empty ⊕ Fin 2))))
  have hstep : HilbertProves (buchiAxioms p)
      (((&1 : Language.buchi.Term (Empty ⊕ Fin 2)) =' 0) ⟹
        (((&0 + &1) =' tn) ⟹ (&0 =' tn))) :=
    HilbertProves.imp_trans
      (HilbertProves.imp_trans hsub2 (.logicAx (.eqSymm (&0 + &1) &0)))
      (.logicAx (.eqTrans &0 (&0 + &1) tn))
  have hdisj : HilbertProves (buchiAxioms p)
      (((&0 : Language.buchi.Term (Empty ⊕ Fin 2)) =' tn) ⟹
        disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2)))) 0 (n + 1)) :=
    hilbertProves_imp_disjRange (f := fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2))))
      (a := 0) (m := n + 1) (i := n) (Nat.zero_le _) (by omega)
  exact HilbertProves.imp_trans hstep (imp_comp hdisj)

private lemma leFormula_add_succ_sub (p n : ℕ) :
    HilbertProves (buchiAxioms p)
      (((&1 : Language.buchi.Term (Empty ⊕ Fin 3)) =' succTerm &2) ⟹
        (((&0 + &1) =' (n : Language.buchi.Term (Empty ⊕ Fin 3))) ⟹
          ((&0 + succTerm &2) =' (n : Language.buchi.Term (Empty ⊕ Fin 3))))) := by
  let tn : Language.buchi.Term (Empty ⊕ Fin 3) := n
  exact HilbertProves.imp_trans
    (HilbertProves.imp_trans (imp_add_congr_right &0 &1 (succTerm &2))
      (.logicAx (.eqSymm (&0 + &1) (&0 + succTerm &2))))
    (.logicAx (.eqTrans (&0 + succTerm &2) (&0 + &1) tn))

private lemma weakenLast_var0_eq_natCast (k j : ℕ) :
    (weakenLast ((&0 : Language.buchi.Term (Empty ⊕ Fin (k + 1))) =' (j : _))) =
      (&0 =' (j : Language.buchi.Term (Empty ⊕ Fin (k + 2)))) := by
  rw [weakenLast_def, substBound_equal]; simp

private lemma weakenLast_var0_add_var1_eq_natCast (n : ℕ) :
    (weakenLast (((&0 + &1) =' (n : Language.buchi.Term (Empty ⊕ Fin 2))))) =
      ((&0 + &1) =' (n : Language.buchi.Term (Empty ⊕ Fin 3))) := by
  rw [weakenLast_def, substBound_equal]; simp

private lemma hilbertProves_leFormula_numeral_mp (p n : ℕ) :
    HilbertProves (buchiAxioms p)
      (((&0 + &1) =' (n : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
        disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2)))) 0 (n + 1)) := by
  induction n with
  | zero =>
    have hcase0 := leFormula_add_zero_case p 0
    have hcaseS : HilbertProves (buchiAxioms p)
        ((∃' ((&1 : Language.buchi.Term (Empty ⊕ Fin 3)) =' succTerm &2)) ⟹
          (((&0 + &1) =' (0 : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
            disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2)))) 0 1)) := by
      have hbot : HilbertProves (buchiAxioms p)
          (((&0 + succTerm &2) =' (0 : Language.buchi.Term (Empty ⊕ Fin 3))) ⟹ ⊥) :=
        HilbertProves.imp_trans
          (HilbertProves.imp_trans
            (.mp (.logicAx (.eqTrans (succTerm (&0 + &2)) (&0 + succTerm &2) 0))
              (hilbertProves_eq_symm
                (axiomA1_inst p (&0 : Language.buchi.Term (Empty ⊕ Fin 3)) &2)))
            (.logicAx (.eqSymm (succTerm (&0 + &2)) 0)))
          (axiomS1_inst p ((&0 + &2) : Language.buchi.Term (Empty ⊕ Fin 3)))
      have hfin : HilbertProves (buchiAxioms p)
          (((&1 : Language.buchi.Term (Empty ⊕ Fin 3)) =' succTerm &2) ⟹
            (weakenLast (((&0 + &1) =' (0 : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
              disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2)))) 0
                1))) := by
        rw [weakenLast_imp, ← natCast_zero (α := Empty ⊕ Fin 2),
          weakenLast_var0_add_var1_eq_natCast, natCast_zero, weakenLast_disjRange]
        simp_rw [weakenLast_var0_eq_natCast 1]
        exact HilbertProves.imp_trans (leFormula_add_succ_sub p 0)
          (imp_comp (HilbertProves.imp_trans hbot (HilbertProves.efq _)))
      exact ex_imp hfin
    exact .mp (or_imp hcase0 hcaseS)
      (by simpa using axiomS2_inst p (&1 : Language.buchi.Term (Empty ⊕ Fin 2)))
  | succ n ih =>
    have hcase0 := leFormula_add_zero_case p (n + 1)
    have hcaseS : HilbertProves (buchiAxioms p)
        ((∃' ((&1 : Language.buchi.Term (Empty ⊕ Fin 3)) =' succTerm &2)) ⟹
          (((&0 + &1) =' ((n + 1 : ℕ) : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
            disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2)))) 0 (n + 2))) := by
      have hred := HilbertProves.imp_trans
        (hilbertProves_eq_congr_imp
          (axiomA1_inst p (&0 : Language.buchi.Term (Empty ⊕ Fin 3)) &2)
          (hilbertProves_natCast_succ p n (k := 3)))
        (axiomS0_inst p (&0 + &2) (n : _))
      have hih := hilbertProves_substBound ih
        (![&0, &2] : Fin 2 → Language.buchi.Term (Empty ⊕ Fin 3))
      rw [substBound_imp, substBound_equal, substBound_disjRange] at hih
      simp only [subst_add, subst_natCast, Term.subst, Function.comp_apply, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, substBound_equal] at hih
      have hmono : HilbertProves (buchiAxioms p)
          (disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 3)))) 0 (n + 1) ⟹
            disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 3)))) 0 (n + 2)) :=
        hilbertProves_disjRange_imp_elim fun j hj1 hj2 ↦
          hilbertProves_imp_disjRange
            (f := fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 3)))) hj1 (by omega)
      have hfin : HilbertProves (buchiAxioms p)
          (((&1 : Language.buchi.Term (Empty ⊕ Fin 3)) =' succTerm &2) ⟹
            (weakenLast (((&0 + &1) =' ((n + 1 : ℕ) : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
              disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 2)))) 0
                (n + 2)))) := by
        rw [weakenLast_imp, weakenLast_var0_add_var1_eq_natCast, weakenLast_disjRange]
        simp_rw [weakenLast_var0_eq_natCast 1]
        exact HilbertProves.imp_trans (leFormula_add_succ_sub p (n + 1))
          (imp_comp (HilbertProves.imp_trans hred
            (HilbertProves.imp_trans hih hmono)))
      exact ex_imp hfin
    exact .mp (or_imp hcase0 hcaseS)
      (by simpa using axiomS2_inst p (&1 : Language.buchi.Term (Empty ⊕ Fin 2)))

/-- Bounded-order characterization for numerals in `buchiAxioms p`:
`∀' (leFormula (&0) (n : _) ⇔ disjRange (fun k ↦ &0 =' (k : _)) 0 (n + 1))`. -/
theorem hilbertProves_leFormula_numeral_iff (p n : ℕ) :
    HilbertProves (buchiAxioms p)
      ((∀' (leFormula (&0) (n : Language.buchi.Term _) ⇔
        disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term _))) 0 (n + 1))) :
        Language.buchi.Sentence) := by
  refine .gen (HilbertProves.iff_intro ?_ ?_)
  · have hmp : HilbertProves (buchiAxioms p)
        (((&0 + &1) =' (n : Language.buchi.Term (Empty ⊕ Fin 2))) ⟹
          (weakenLast (disjRange (fun k ↦ (&0 =' (k : Language.buchi.Term (Empty ⊕ Fin 1)))) 0
            (n + 1)))) := by
      rw [weakenLast_disjRange]; simp_rw [weakenLast_var0_eq_natCast 0]
      exact hilbertProves_leFormula_numeral_mp p n
    rw [leFormula_def]
    have hex := ex_imp hmp
    simpa [Term.relabel, relabel_natCast, show Fin.last 1 = (1 : Fin 2) from rfl] using hex
  · refine hilbertProves_disjRange_imp_elim fun j hj0 hjn ↦ ?_
    let tj : Language.buchi.Term (Empty ⊕ Fin 1) := j
    let td : Language.buchi.Term (Empty ⊕ Fin 1) := (n - j : ℕ)
    let tn : Language.buchi.Term (Empty ⊕ Fin 1) := n
    have hadd : HilbertProves (buchiAxioms p) ((tj + td) =' tn) := by
      have hsum : j + (n - j) = n := by omega
      simpa [tj, td, tn, hsum] using hilbertProves_numeral_add p j (n - j) (k := 1)
    have himp₂ : HilbertProves (buchiAxioms p)
        (((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' tj) ⟹ ((&0 + td) =' tn)) :=
      HilbertProves.imp_trans (imp_add_congr_left &0 tj td)
        (.mp (imp_swap_mp (.logicAx (.eqTrans (&0 + td) (tj + td) tn))) hadd)
    have hex := imp_ex_intro (T := buchiAxioms p)
      (φ := (&0 + &1) =' (n : Language.buchi.Term (Empty ⊕ Fin 2))) td
    rw [substLast_def, substBound_equal] at hex
    simp only [subst_add, subst_natCast, Term.subst, Function.comp_apply, Sum.elim_inr] at hex
    rw [leFormula_def]
    simpa [Term.relabel, relabel_natCast, show Fin.last 1 = (1 : Fin 2) from rfl] using
      HilbertProves.imp_trans himp₂ hex

/-! ### 4. Quantifier-Free Sentences and Syntactic Quantifier Elimination -/

/-- Every quantifier-free Büchi sentence is decided by `buchiAxioms p` (`2 ≤ p`) according to its
truth value in `buchiStructureNat p`. -/
theorem hilbertProves_of_isQF {p : ℕ} (hp : 2 ≤ p) {θ : Language.buchi.Sentence}
    (hθ : θ.IsQF) :
    @ite _ (@Sentence.Realize Language.buchi ℕ (buchiStructureNat p) θ)
      (Classical.propDecidable _)
      (HilbertProves (buchiAxioms p) θ)
      (HilbertProves (buchiAxioms p) (∼θ)) := by
  let _ := buchiStructureNat p
  induction hθ with
  | falsum =>
    split_ifs with h
    · exact absurd h (Sentence.not_realize_bot (M := ℕ))
    · exact HilbertProves.id ⊥
  | @of_isAtomic φ hat =>
    cases hat with
    | equal t₁ t₂ =>
      let n₁ : ℕ := @Term.realize Language.buchi ℕ (buchiStructureNat p) _ default t₁
      let n₂ : ℕ := @Term.realize Language.buchi ℕ (buchiStructureNat p) _ default t₂
      have ht₁ := hilbertProves_closedTerm_eq hp t₁
      have ht₂ := hilbertProves_closedTerm_eq hp t₂
      have hreal : @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) (t₁ =' t₂) ↔
          n₁ = n₂ := by
        rw [Sentence.Realize, Formula.Realize, realize_bdEqual]
        have hv : ∀ v₁ v₂ : Empty ⊕ Fin 0 → ℕ, v₁ = v₂ := Subsingleton.elim
        exact iff_of_eq (congrArg₂ (· = ·)
          (congrArg (fun v ↦ @Term.realize Language.buchi ℕ (buchiStructureNat p) _ v t₁)
            (hv _ _))
          (congrArg (fun v ↦ @Term.realize Language.buchi ℕ (buchiStructureNat p) _ v t₂)
            (hv _ _)))
      split_ifs with h
      · have heq : n₁ = n₂ := hreal.mp h
        have ht₂' : HilbertProves (buchiAxioms p) ((n₁ : Language.buchi.Term _) =' t₂) := by
          rw [heq]; exact hilbertProves_eq_symm ht₂
        exact hilbertProves_eq_trans ht₁ ht₂'
      · exact .mp (HilbertProves.contrapose (hilbertProves_eq_congr_imp ht₁ ht₂))
          (hilbertProves_numeral_ne p (mt hreal.mpr h) (k := 0))
    | rel R _ => exact (IsEmpty.false R).elim
  | @imp φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
    split_ifs at ih₁ with hp₁
    · split_ifs at ih₂ with hp₂ <;> split_ifs with h12
      · exact .mp (.logicAx (.propK φ₂ φ₁)) ih₂
      · exfalso; tauto
      · exfalso; tauto
      · exact .mp (.mp (imp_swap (φ₁ ⟹ φ₂) φ₁ ⊥) (.mp (syllogism φ₁ φ₂ ⊥) ih₂)) ih₁
    · split_ifs with h12
      · exact HilbertProves.imp_trans ih₁ (HilbertProves.efq φ₂)
      · rw [Sentence.realize_imp] at h12; exact absurd (fun h ↦ absurd h hp₁) h12

/-- Simultaneous bound-variable substitution preserves `BoundedFormula.numAll`. -/
@[simp, grind =] theorem numAll_substBound {L : Language} {α : Type*} {n m : ℕ}
    (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (substBound φ σ).numAll = φ.numAll := by
  induction φ generalizing m with
  | falsum => rfl
  | equal _ _ => rfl
  | rel _ _ => rfl
  | imp φ₁ φ₂ ih₁ ih₂ => rw [substBound_imp, numAll_imp, numAll_imp, ih₁, ih₂]
  | all φ ih => rw [substBound_all, numAll_all, numAll_all, ih]

/-- Last-variable substitution preserves `BoundedFormula.numAll`. -/
@[simp, grind =] theorem numAll_substLast {L : Language} {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    (substLast φ t).numAll = φ.numAll := by
  rw [substLast_def, numAll_substBound]

private lemma numAll_eq_zero_iff_isQF {L : Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.numAll = 0 ↔ φ.IsQF
  | _, .falsum => ⟨fun _ ↦ .falsum, fun _ ↦ rfl⟩
  | _, .equal t₁ t₂ => ⟨fun _ ↦ (IsAtomic.equal t₁ t₂).isQF, fun _ ↦ rfl⟩
  | _, .rel R ts => ⟨fun _ ↦ (IsAtomic.rel R ts).isQF, fun _ ↦ rfl⟩
  | _, .imp φ₁ φ₂ => by
    rw [numAll_imp, Nat.add_eq_zero_iff, numAll_eq_zero_iff_isQF, numAll_eq_zero_iff_isQF]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.imp h₂, fun h ↦ by cases h with
      | of_isAtomic hat => cases hat | imp h₁ h₂ => exact ⟨h₁, h₂⟩⟩
  | _, .all φ => by
    rw [numAll_all]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h (not_all_isQF φ)⟩

/-- Bounded existential elimination via `axiomBound`: in `buchiAxioms p`, `∃' χ` is equivalent
to the finite disjunction `disjRange (fun k ↦ χ.substLast (k : _)) 0 (boundNum p χ + 1)`. -/
theorem hilbertProves_ex_iff_disjRange (p : ℕ) (χ : Language.buchi.BoundedFormula Empty 1) :
    HilbertProves (buchiAxioms p)
      ((∃' χ) ⇔ disjRange (fun k ↦ substLast χ (k : Language.buchi.Term _)) 0
        (boundNum p χ + 1)) := by
  let N := boundNum p χ
  let D : Language.buchi.Sentence :=
    disjRange (fun k ↦ substLast χ (k : Language.buchi.Term _)) 0 (N + 1)
  refine HilbertProves.iff_intro ?_ ?_
  · have hbound : HilbertProves (buchiAxioms p)
        ((∃' χ) ⟹ ∃' (leFormula (&0) (N : Language.buchi.Term _) ⊓ χ)) := by
      rw [← axiomBound_def]; exact .ax (axiomBound_mem_buchiAxioms p χ)
    have hle_iff := hilbertProves_all_inst_closed (hilbertProves_leFormula_numeral_iff p N)
      (&0 : Language.buchi.Term (Empty ⊕ Fin 1))
    have hle_eq : (![(&0 : Language.buchi.Term (Empty ⊕ Fin 1))] :
        Fin 1 → Language.buchi.Term (Empty ⊕ Fin 1)) = fun i ↦ Term.var (.inr i) := by
      funext i; fin_cases i; rfl
    rw [hle_eq, substBound_id] at hle_iff
    have hle := HilbertProves.iff_mp hle_iff
    have hdisj : HilbertProves (buchiAxioms p)
        (disjRange (fun j ↦ (&0 =' (j : Language.buchi.Term (Empty ⊕ Fin 1)))) 0 (N + 1) ⟹
          (χ ⟹ weakenLast D)) := by
      refine hilbertProves_disjRange_imp_elim fun j hj0 hjn ↦ ?_
      have hleib := hilbertProves_substBound_one_iff_of_eq (T := buchiAxioms p) (φ := χ)
        (&0 : Language.buchi.Term (Empty ⊕ Fin 1)) (j : Language.buchi.Term (Empty ⊕ Fin 1))
      have hχ_id : substBound χ ![(&0 : Language.buchi.Term (Empty ⊕ Fin 1))] = χ := by
        rw [hle_eq, substBound_id]
      have hχ_j : substBound χ ![(j : Language.buchi.Term (Empty ⊕ Fin 1))] =
          (weakenLast (substLast χ (j : Language.buchi.Term (Empty ⊕ Fin 0)))) := by
        rw [weakenLast_def, substLast_def, substBound_substBound]
        congr 1; funext i; obtain rfl : i = Fin.last 0 := Subsingleton.elim i _
        rw [Fin.snoc_last]; simp
      rw [hχ_id, hχ_j] at hleib
      have h1 : HilbertProves (buchiAxioms p)
          ((&0 =' (j : Language.buchi.Term (Empty ⊕ Fin 1))) ⟹
            (χ ⟹ weakenLast (substLast χ (j : Language.buchi.Term (Empty ⊕ Fin 0))))) :=
        HilbertProves.imp_trans hleib (and_imp_left _ _)
      have h2 : HilbertProves (buchiAxioms p)
          (weakenLast (substLast χ (j : Language.buchi.Term (Empty ⊕ Fin 0))) ⟹
            weakenLast D) := by
        rw [show D = disjRange (fun k ↦ substLast χ (k : Language.buchi.Term _)) 0 (N + 1)
          from rfl, weakenLast_disjRange]
        exact hilbertProves_imp_disjRange
          (f := fun k ↦ weakenLast (substLast χ (k : Language.buchi.Term (Empty ⊕ Fin 0))))
          hj0 hjn
      exact HilbertProves.imp_trans h1 (imp_comp h2)
    exact HilbertProves.imp_trans hbound
      (ex_imp (and_imp_of_imp (HilbertProves.imp_trans hle hdisj)))
  · exact hilbertProves_disjRange_imp_elim fun j _ _ ↦
      imp_ex_intro (j : Language.buchi.Term (Empty ⊕ Fin 0))

/-- **Quantifier elimination in sentences**: every sentence in `Language.buchi` is
Hilbert-equivalent over `buchiAxioms p` to a quantifier-free sentence. -/
theorem exists_isQF_hilbertProves_iff (p : ℕ) (φ : Language.buchi.Sentence) :
    ∃ θ : Language.buchi.Sentence, θ.IsQF ∧ HilbertProves (buchiAxioms p) (φ ⇔ θ) := by
  suffices h : ∀ m : ℕ, ∀ φ : Language.buchi.Sentence, φ.numAll = m →
      ∃ θ : Language.buchi.Sentence, θ.IsQF ∧ HilbertProves (buchiAxioms p) (φ ⇔ θ) from
    h φ.numAll φ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_num =>
    intro φ hφ_num
    suffices hlen : ∀ l : ℕ, ∀ φ : Language.buchi.Sentence,
        φ.numAll = m → formulaLength φ = l →
        ∃ θ : Language.buchi.Sentence, θ.IsQF ∧ HilbertProves (buchiAxioms p) (φ ⇔ θ) from
      hlen (formulaLength φ) φ hφ_num rfl
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ih_len =>
      intro ψ hψ_num hψ_len
      rcases eq_or_ne m 0 with rfl | hm_pos
      · exact ⟨ψ, numAll_eq_zero_iff_isQF.mp hψ_num, hilbertProves_iff_refl ψ⟩
      · cases ψ with
        | falsum => exact ⟨⊥, isQF_bot, hilbertProves_iff_refl ⊥⟩
        | equal t₁ t₂ => exact ⟨t₁ =' t₂, (IsAtomic.equal t₁ t₂).isQF, hilbertProves_iff_refl _⟩
        | rel R _ => exact (IsEmpty.false R).elim
        | imp ψ₁ ψ₂ =>
          have hadd : ψ₁.numAll + ψ₂.numAll = m := by simpa [numAll_imp] using hψ_num
          have hlen_add : 1 + formulaLength ψ₁ + formulaLength ψ₂ = l := by
            simpa [formulaLength_imp] using hψ_len
          have h1 : ∃ θ₁ : Language.buchi.Sentence,
              θ₁.IsQF ∧ HilbertProves (buchiAxioms p) (ψ₁ ⇔ θ₁) :=
            if hlt₁ : ψ₁.numAll < m then ih_num ψ₁.numAll hlt₁ ψ₁ rfl
            else ih_len (formulaLength ψ₁) (by omega) ψ₁ (by omega) rfl
          have h2 : ∃ θ₂ : Language.buchi.Sentence,
              θ₂.IsQF ∧ HilbertProves (buchiAxioms p) (ψ₂ ⇔ θ₂) :=
            if hlt₂ : ψ₂.numAll < m then ih_num ψ₂.numAll hlt₂ ψ₂ rfl
            else ih_len (formulaLength ψ₂) (by omega) ψ₂ (by omega) rfl
          obtain ⟨θ₁, hθ₁, hiff₁⟩ := h1
          obtain ⟨θ₂, hθ₂, hiff₂⟩ := h2
          exact ⟨θ₁ ⟹ θ₂, hθ₁.imp hθ₂, hilbertProves_imp_congr hiff₁ hiff₂⟩
        | all ψ =>
          have hnum : ψ.numAll < m := by rw [numAll_all] at hψ_num; omega
          have hinst : ∀ k : ℕ, ∃ θk : Language.buchi.Sentence,
              θk.IsQF ∧
                HilbertProves (buchiAxioms p)
                  (substLast (∼ψ) (k : Language.buchi.Term _) ⇔ θk) := fun k ↦
            ih_num ψ.numAll hnum (substLast (∼ψ) (k : Language.buchi.Term _))
              (by simp [numAll_substLast, numAll_not])
          choose θ hθ_qf hθ_iff using hinst
          let N := boundNum p (∼ψ)
          refine ⟨∼(disjRange θ 0 (N + 1)), (isQF_disjRange 0 (N + 1) fun i _ _ ↦ hθ_qf i).not,
            ?_⟩
          exact hilbertProves_iff_trans (hilbertProves_all_iff_not_ex_not ψ)
            (hilbertProves_iff_trans
              (hilbertProves_not_congr (hilbertProves_ex_iff_disjRange p (∼ψ)))
              (hilbertProves_not_congr (hilbertProves_disjRange_congr fun i _ _ ↦ hθ_iff i)))

/-! ### 5. Syntactic Proof of Completeness -/

/-- **Syntactic completeness of `buchiAxioms p`** (`2 ≤ p`): for every Büchi sentence `φ`,
`buchiAxioms p` proves either `φ` or `∼φ`. -/
theorem hilbertProves_or_not {p : ℕ} (hp : 2 ≤ p) (φ : Language.buchi.Sentence) :
    HilbertProves (buchiAxioms p) φ ∨ HilbertProves (buchiAxioms p) (∼φ) := by
  obtain ⟨θ, hθ, hiff⟩ := exists_isQF_hilbertProves_iff p φ
  have hdec := hilbertProves_of_isQF hp hθ
  split_ifs at hdec
  · exact Or.inl (.mp (HilbertProves.iff_mpr hiff) hdec)
  · exact Or.inr (.mp (HilbertProves.contrapose (HilbertProves.iff_mp hiff)) hdec)

private lemma models_buchiAxioms_nat {p : ℕ} (hp : 2 ≤ p) :
    @Theory.Model Language.buchi ℕ (buchiStructureNat p) (buchiAxioms p) := by
  let _ := buchiStructureNat p
  rw [models_buchiAxioms_iff]
  obtain ⟨hs0, hs1, hs2, ha0, ha1, hv0, hv1, hv2, hv3⟩ := buchiStructureNat_realize_core_axioms hp
  refine ⟨hs0, hs1, hs2, ha0, ha1, hv0, hv1, hv2, hv3, fun ψ ↦ ?_⟩
  rw [realize_axiomBound]
  rintro ⟨x₀, hx₀⟩
  have hex : @Language.Sentence.Realize Language.buchi ℕ (buchiStructureNat p) (∃' ψ) := by
    rw [Language.Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_ex]
    exact ⟨x₀, by convert hx₀ using 2; funext i; fin_cases i; rfl⟩
  obtain ⟨x, hxle, hx⟩ := exists_le_pow_iterate_of_realize_ex hp ψ hex
  refine ⟨x, ⟨boundNum p ψ - x, ?_⟩, hx⟩
  rw [buchiAdd_buchiStructureNat, buchiNumeral_buchiStructureNat, boundNum_def, iterTwo_eq_iterate]
  exact Nat.add_sub_of_le hxle

/-- Every Büchi sentence true in `(ℕ, buchiStructureNat p)` (`2 ≤ p`) is Hilbert-provable from
`buchiAxioms p`. -/
theorem hilbertProves_of_realize_nat {p : ℕ} (hp : 2 ≤ p) {φ : Language.buchi.Sentence}
    (hφ : @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) φ) :
    HilbertProves (buchiAxioms p) φ := by
  rcases hilbertProves_or_not hp φ with h | hn
  · exact h
  · let _ := buchiStructureNat p
    have hmod : ℕ ⊨ buchiAxioms p := models_buchiAxioms_nat hp
    have hnot : @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) (∼φ) :=
      hn.models.realize_sentence ℕ
    rw [Sentence.realize_not] at hnot
    exact absurd hφ hnot

/-- Equivalence between Hilbert provability from `buchiAxioms p` (`2 ≤ p`) and truth in the
standard base-`p` structure `buchiStructureNat p`. -/
theorem hilbertProves_buchiAxioms_iff_realize_nat {p : ℕ} (hp : 2 ≤ p)
    (φ : Language.buchi.Sentence) :
    HilbertProves (buchiAxioms p) φ ↔
      @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) φ := by
  refine ⟨fun h ↦ ?_, hilbertProves_of_realize_nat hp⟩
  let _ := buchiStructureNat p
  have hmod : ℕ ⊨ buchiAxioms p := models_buchiAxioms_nat hp
  exact h.models.realize_sentence ℕ

/-- **Syntactic completeness theorem (`T_BA_p ⊨ BA_p`)**: for every `p ≥ 2`, `buchiAxioms p`
semantically entails every sentence of `buchiTheory p`. -/
theorem buchiAxioms_entails_buchiTheory_syntactic {p : ℕ} (hp : 2 ≤ p)
    {φ : Language.buchi.Sentence} (hφ : φ ∈ buchiTheory p) :
    buchiAxioms p ⊨ᵇ φ :=
  (hilbertProves_of_realize_nat hp ((mem_buchiTheory_iff p φ).mp hφ)).models

/-- For every `p ≥ 2`, `buchiAxioms p` is a complete first-order theory. -/
theorem buchiAxioms_isComplete_syntactic {p : ℕ} (hp : 2 ≤ p) :
    (buchiAxioms p).IsComplete := by
  let _ := buchiStructureNat p
  have hmod : ℕ ⊨ buchiAxioms p := models_buchiAxioms_nat hp
  exact ⟨Theory.Model.isSatisfiable ℕ, fun φ ↦
    (hilbertProves_or_not hp φ).imp HilbertProves.models HilbertProves.models⟩

end Papers.arxiv_2411_03043
