module

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_08843.Defs

import TauCeti.ModelTheory.Term.Substitution

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Penza, Anna B. Romanowska, "Mal'tsev
   products of varieties, II", arXiv:2404.08843, https://arxiv.org/abs/2404.08843, DOI:
   https://doi.org/10.1007/s00012-022-00777-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Term Idempotent Varieties (Section 3 of `arXiv:2404.08843`)

This module formalizes Section 3 of Penza and Romanowska, *"Mal'tsev products of varieties, II"*:

- The substitution preorder `TermSubstLe` (`p ⪯ q`), Lemma `L:preorder`
  (`isTermIdempotent_of_termSubstLe`), the quotient partial order `TermSubstLeQuot`, and the
  characterization of idempotent varieties as those whose term idempotents contain a variable
  (hence all terms).
- Definition `D:termidemvar` (`IsTermIdempotentEquation`, `IsTermIdempotentVariety`), and
  closure of idempotent varieties under this property.
- Examples `Ex:cs` (`csVariety`, constant semigroups), `Ex:ca` (`constAlgVariety`, constant
  algebras), `Ex:RS` (`rsVariety`, rectangular semigroups), and `Ex:Un` (`monounaryVariety`,
  monounary varieties $U_n$ for $n = 0$, $n = 1$, and $n \ge 2$).
- Proposition `P:regularization` (`isTermIdempotentVariety_regularization`), the unlabelled
  proposition (`isIdempotent_of_isTermIdempotentVariety_of_isStronglyIrregular`), Proposition
  `P:singleelement` (`isTermIdempotentVariety_iff_forall_equivClass_singleton`), Corollary
  `C:onesubalg` (`equivClass_isSubuniverse_or_singleton_of_mem_maltsevProduct`), and the
  `xx⁻¹ = yy⁻¹` counterexample showing a basis of term idempotent identities need not generate
  a term idempotent variety.
-/

public section

universe u v w w' u'

open CategoryTheory (Bundled)
open FirstOrder
open FirstOrder.Language
open PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Congruence (equivClass)

namespace Papers.arxiv_2404_08843

/-! ### Term Substitution Preorder and Lemma `L:preorder` -/

section TermPreorder

variable {L : Language.{u, v}}

/-- The substitution preorder `p ⪯ q` on `L.Term α`: there exists `σ : α → L.Term α` such that
`q = p.subst σ`. -/
def TermSubstLe {α : Type u'} (p q : L.Term α) : Prop :=
  ∃ σ : α → L.Term α, q = p.subst σ

/-- Definitional equality for `TermSubstLe`. -/
theorem termSubstLe_def {α : Type u'} (p q : L.Term α) :
    TermSubstLe p q = ∃ σ : α → L.Term α, q = p.subst σ := by rfl

/-- Unfolding characterization for `TermSubstLe`. -/
@[simp, grind =] theorem termSubstLe_iff {α : Type u'} {p q : L.Term α} :
    TermSubstLe p q ↔ ∃ σ : α → L.Term α, q = p.subst σ := by rfl

/-- Reflexivity of `TermSubstLe`. -/
theorem termSubstLe_refl {α : Type u'} (p : L.Term α) : TermSubstLe p p :=
  ⟨Term.var, p.subst_var.symm⟩

/-- Transitivity of `TermSubstLe`. -/
theorem termSubstLe_trans {α : Type u'} {p q r : L.Term α}
    (hpq : TermSubstLe p q) (hqr : TermSubstLe q r) : TermSubstLe p r := by
  rcases hpq with ⟨σ, rfl⟩
  rcases hqr with ⟨τ, rfl⟩
  exact ⟨fun a ↦ (σ a).subst τ, Term.subst_subst p σ τ⟩

/-- Every variable is minimal in the `TermSubstLe` preorder. -/
theorem termSubstLe_var {α : Type u'} (x : α) (q : L.Term α) :
    TermSubstLe (Term.var x : L.Term α) q :=
  ⟨fun _ ↦ q, rfl⟩

/-- Mutual `TermSubstLe`-equivalence `α` on `L.Term α`. -/
@[expose] def termSubstLeSetoid (L : Language.{u, v}) (α : Type u') :
    Setoid (L.Term α) where
  r p q := TermSubstLe p q ∧ TermSubstLe q p
  iseqv :=
    ⟨fun p ↦ ⟨termSubstLe_refl p, termSubstLe_refl p⟩,
     fun h ↦ ⟨h.2, h.1⟩,
     fun h₁ h₂ ↦ ⟨termSubstLe_trans h₁.1 h₂.1, termSubstLe_trans h₂.2 h₁.2⟩⟩

/-- The quotient partial order on `L.Term α` modulo mutual `TermSubstLe`-equivalence. -/
abbrev TermSubstLeQuot (L : Language.{u, v}) (α : Type u') : Type (max u u') :=
  Quotient (termSubstLeSetoid L α)

instance instPartialOrderTermSubstLeQuot {α : Type u'} :
    PartialOrder (TermSubstLeQuot L α) where
  le := Quotient.lift₂ TermSubstLe fun _ _ _ _ ⟨h₁₂, h₂₁⟩ ⟨h₃₄, h₄₃⟩ ↦
    propext ⟨fun h ↦ termSubstLe_trans h₂₁ (termSubstLe_trans h h₃₄),
      fun h ↦ termSubstLe_trans h₁₂ (termSubstLe_trans h h₄₃)⟩
  le_refl := Quotient.ind fun p ↦ termSubstLe_refl p
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    termSubstLe_trans h₁ h₂
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    Quotient.sound ⟨h₁, h₂⟩

/-- **Lemma `L:preorder`**: if `p` is a term idempotent of `V` and `p ⪯ q`, then `q` is also a
term idempotent of `V`. -/
theorem isTermIdempotent_of_termSubstLe {V : L.Variety} {α : Type u'} {p q : L.Term α}
    (hp : V.IsTermIdempotent p) (hpq : TermSubstLe p q) : V.IsTermIdempotent q := by
  rcases hpq with ⟨σ, rfl⟩
  exact hp.subst σ

/-- Term idempotents of `V` form an upper set under `TermSubstLe`. -/
theorem termIdempotent_upper {V : L.Variety} {α : Type u'} :
    ∀ ⦃p q : L.Term α⦄, TermSubstLe p q → V.IsTermIdempotent p → V.IsTermIdempotent q :=
  fun _ _ hpq hp ↦ isTermIdempotent_of_termSubstLe hp hpq

/-- A variety `V` is idempotent iff every term over `α` (assuming `[Nonempty α]`) is a term
idempotent of `V`. -/
theorem isIdempotent_iff_forall_isTermIdempotent {V : L.Variety} {α : Type u'} [Nonempty α] :
    V.IsIdempotent ↔ ∀ t : L.Term α, V.IsTermIdempotent t :=
  ⟨fun hV t ↦ hV.isTermIdempotent t,
   fun h ↦ Variety.isIdempotent_iff_isTermIdempotent_var.mpr
     ⟨Classical.arbitrary α, h _⟩⟩

end TermPreorder

/-! ### Definition `D:termidemvar`: Term Idempotent Varieties -/

section TermIdempotentDef

variable {L : Language.{u, v}}

/-- An equation `p = q` is *term idempotent* in `V` if it is nontrivial (`p ≠ q`), entailed by `V`,
and both `p` and `q` are term idempotents of `V`. -/
def IsTermIdempotentEquation (V : L.Variety) {α : Type u'} (p q : L.Term α) : Prop :=
  p ≠ q ∧ V.Entails p q ∧ V.IsTermIdempotent p ∧ V.IsTermIdempotent q

/-- Definitional equality for `IsTermIdempotentEquation`. -/
theorem isTermIdempotentEquation_def (V : L.Variety) {α : Type u'} (p q : L.Term α) :
    IsTermIdempotentEquation V p q =
      (p ≠ q ∧ V.Entails p q ∧ V.IsTermIdempotent p ∧ V.IsTermIdempotent q) := by rfl

/-- Unfolding characterization of `IsTermIdempotentEquation`. -/
@[simp, grind =] theorem isTermIdempotentEquation_iff {V : L.Variety} {α : Type u'}
    {p q : L.Term α} :
    IsTermIdempotentEquation V p q ↔
      p ≠ q ∧ V.Entails p q ∧ V.IsTermIdempotent p ∧ V.IsTermIdempotent q := by rfl

/-- **Definition `D:termidemvar`**: a variety `V` is *term idempotent* if every nontrivial finitary
identity satisfied by `V` has both sides term idempotents of `V`. -/
def IsTermIdempotentVariety (V : L.Variety) : Prop :=
  ∀ {n : ℕ} (p q : L.Term (Fin n)), p ≠ q → V.Entails p q →
    V.IsTermIdempotent p ∧ V.IsTermIdempotent q

/-- Definitional equality for `IsTermIdempotentVariety`. -/
theorem isTermIdempotentVariety_def (V : L.Variety) :
    IsTermIdempotentVariety V =
      ∀ {n : ℕ} (p q : L.Term (Fin n)), p ≠ q → V.Entails p q →
        V.IsTermIdempotent p ∧ V.IsTermIdempotent q := by rfl

/-- Unfolding characterization of `IsTermIdempotentVariety`. -/
@[simp, grind =] theorem isTermIdempotentVariety_iff {V : L.Variety} :
    IsTermIdempotentVariety V ↔
      ∀ {n : ℕ} (p q : L.Term (Fin n)), p ≠ q → V.Entails p q →
        V.IsTermIdempotent p ∧ V.IsTermIdempotent q := by rfl

private lemma relabel_relabel_id_of {α β : Type*} (t : L.Term α) {g : α → β} {h : β → α}
    (hinv : ∀ a ∈ t.varSet, h (g a) = a) : (t.relabel g).relabel h = t := by
  induction t with
  | var a =>
      simp only [Term.relabel]
      exact congrArg Term.var (hinv a (by simp [Term.varSet_var]))
  | func f ts ih =>
      simp only [Term.relabel]
      exact congrArg (Term.func f)
        (funext fun i ↦ ih i fun a ha ↦
          hinv a (by rw [Term.varSet_func]; exact Set.mem_iUnion.mpr ⟨i, ha⟩))

private def closedToFinZero {α : Type u'} :
    ∀ (t : L.Term α), t.varSet = ∅ → L.Term (Fin 0)
  | Term.var a, ht => False.elim <| by
      have ha : a ∈ (Term.var a : L.Term α).varSet := by simp [Term.varSet_var]
      rw [ht] at ha
      exact ha
  | Term.func f ts, ht =>
      Term.func f fun i ↦ closedToFinZero (ts i) (by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hmem : x ∈ (Term.func f ts).varSet := by
          rw [Term.varSet_func]
          exact Set.mem_iUnion.mpr ⟨i, hx⟩
        rw [ht] at hmem
        exact hmem)

private lemma subst_closedToFinZero {α : Type u'} (t : L.Term α) (ht : t.varSet = ∅)
    (σ : α → L.Term (Fin 0)) : t.subst σ = closedToFinZero t ht := by
  induction t with
  | var a =>
      exfalso
      have ha : a ∈ (Term.var a : L.Term α).varSet := by simp [Term.varSet_var]
      rw [ht] at ha
      exact ha
  | func f ts ih =>
      simp only [Term.subst, closedToFinZero]
      exact congrArg (Term.func f) (funext fun i ↦ ih i _)

private lemma relabel_elim0_closedToFinZero {α : Type u'} (t : L.Term α) (ht : t.varSet = ∅) :
    (closedToFinZero t ht).relabel Fin.elim0 = t := by
  induction t with
  | var a =>
      exfalso
      have ha : a ∈ (Term.var a : L.Term α).varSet := by simp [Term.varSet_var]
      rw [ht] at ha
      exact ha
  | func f ts ih =>
      simp only [closedToFinZero, Term.relabel]
      exact congrArg (Term.func f) (funext fun i ↦ ih i _)

/-- Every nontrivial identity over an arbitrary variable type `α` entailed by a term idempotent
variety has both sides term idempotents. -/
theorem IsTermIdempotentVariety.entails {V : L.Variety} (hV : IsTermIdempotentVariety V)
    {α : Type u'} {p q : L.Term α} (hne : p ≠ q) (hpq : V.Entails p q) :
    V.IsTermIdempotent p ∧ V.IsTermIdempotent q := by
  classical
  let S : Finset α := p.varFinset ∪ q.varFinset
  by_cases hS : S.Nonempty
  · let n := S.card
    let e : S ≃ Fin n := S.equivFin
    let i₀ : Fin n := ⟨0, Finset.card_pos.mpr hS⟩
    let g : α → Fin n := fun a ↦ if ha : a ∈ S then e ⟨a, ha⟩ else i₀
    let h : Fin n → α := fun i ↦ (e.symm i).1
    have hp_id : (p.relabel g).relabel h = p :=
      relabel_relabel_id_of p fun a ha ↦ by
        have haS : a ∈ S := Finset.mem_union_left _ (by
          rw [← Finset.mem_coe, Term.coe_varFinset]; exact ha)
        simp [g, h, haS]
    have hq_id : (q.relabel g).relabel h = q :=
      relabel_relabel_id_of q fun a ha ↦ by
        have haS : a ∈ S := Finset.mem_union_right _ (by
          rw [← Finset.mem_coe, Term.coe_varFinset]; exact ha)
        simp [g, h, haS]
    have hne' : p.relabel g ≠ q.relabel g := fun hEq ↦
      hne (by rw [← hp_id, ← hq_id, hEq])
    have ⟨hp', hq'⟩ := (isTermIdempotentVariety_iff.mp hV) (p.relabel g) (q.relabel g)
      hne' (hpq.relabel g)
    exact ⟨hp_id ▸ hp'.relabel h, hq_id ▸ hq'.relabel h⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hS
    have hp_empty : p.varSet = ∅ := by rw [← Term.coe_varFinset, hS.1, Finset.coe_empty]
    have hq_empty : q.varSet = ∅ := by rw [← Term.coe_varFinset, hS.2, Finset.coe_empty]
    let σ : α → L.Term (Fin 0) := fun _ ↦ closedToFinZero p hp_empty
    have hp_id : (p.subst σ).relabel Fin.elim0 = p := by
      rw [subst_closedToFinZero p hp_empty σ, relabel_elim0_closedToFinZero]
    have hq_id : (q.subst σ).relabel Fin.elim0 = q := by
      rw [subst_closedToFinZero q hq_empty σ, relabel_elim0_closedToFinZero]
    have hne' : p.subst σ ≠ q.subst σ := fun hEq ↦
      hne (by rw [← hp_id, ← hq_id, hEq])
    have ⟨hp', hq'⟩ := (isTermIdempotentVariety_iff.mp hV) (p.subst σ) (q.subst σ)
      hne' (hpq.subst σ)
    exact ⟨hp_id ▸ hp'.relabel Fin.elim0, hq_id ▸ hq'.relabel Fin.elim0⟩

/-- Every idempotent variety is term idempotent (`Maltsev_II.tex:200`). -/
theorem isTermIdempotentVariety_of_isIdempotent {V : L.Variety} (hV : V.IsIdempotent) :
    IsTermIdempotentVariety V :=
  fun p q _ _ ↦ ⟨hV.isTermIdempotent p, hV.isTermIdempotent q⟩

end TermIdempotentDef

/-! ### Variable Predicate Helper -/

section IsVarTerm

variable {L : Language.{u, v}}

/-- Decidable syntactic predicate deciding whether an `L`-term is a single variable. -/
@[expose] def isVarTerm {α : Type u'} : L.Term α → Bool
  | Term.var _ => true
  | Term.func _ _ => false

/-- `isVarTerm (Term.var a)` is `true`. -/
@[simp] theorem isVarTerm_var {α : Type u'} (a : α) :
    isVarTerm (Term.var a : L.Term α) = true := rfl

/-- `isVarTerm (Term.func f ts)` is `false`. -/
@[simp] theorem isVarTerm_func {α : Type u'} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) :
    isVarTerm (Term.func f ts : L.Term α) = false := rfl

/-- A term `t` has `isVarTerm t = false` iff it is not equal to any `Term.var a`. -/
theorem isVarTerm_eq_false_iff {α : Type u'} (t : L.Term α) :
    isVarTerm t = false ↔ ∀ a : α, t ≠ Term.var a := by
  cases t with
  | var a => simp
  | func f ts => simp

end IsVarTerm

private lemma sigma_eq_unpack {L : Language.{u, v}} {n₁ n₂ : ℕ}
    {s₁ t₁ : L.Term (Fin n₁)} {s₂ t₂ : L.Term (Fin n₂)}
    (h : (⟨n₁, s₁, t₁⟩ : L.FinEquation) = ⟨n₂, s₂, t₂⟩) :
    n₁ = n₂ ∧ HEq s₁ s₂ ∧ HEq t₁ t₂ := by
  rw [Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, hp⟩
  rw [heq_iff_eq, Prod.mk.injEq] at hp
  exact ⟨rfl, heq_of_eq hp.1, heq_of_eq hp.2⟩

@[simp] private lemma isVarTerm_binMul {α : Type u'} (t₁ t₂ : binLanguage.Term α) :
    isVarTerm (binMulTerm t₁ t₂) = false := rfl

@[simp] private lemma binMulTerm_subst {α β : Type*} (t₁ t₂ : binLanguage.Term α)
    (σ : α → binLanguage.Term β) :
    (binMulTerm t₁ t₂).subst σ = binMulTerm (t₁.subst σ) (t₂.subst σ) :=
  congrArg (Term.func binOp) (funext fun i ↦ by fin_cases i <;> rfl)

/-! ### Example `Ex:cs`: Constant Semigroups $\mathcal{CS}$ -/

section ExampleCS

/-- The variety $\mathcal{CS}$ of constant semigroups (`Ex:cs`, `Maltsev_II.tex:203-205`),
defined by `x₀ * x₁ = x₂ * x₃`. -/
def csVariety : binLanguage.Variety :=
  ⟨{⟨4, binMulTerm (Term.var 0) (Term.var 1), binMulTerm (Term.var 2) (Term.var 3)⟩}⟩

/-- Syntactic characterization of identities entailed by `csVariety`: `p ≈ q` holds in
`csVariety` iff `p = q` or neither `p` nor `q` is a variable. -/
theorem csVariety_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    csVariety.Entails p q ↔ p = q ∨ (isVarTerm p = false ∧ isVarTerm q = false) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Variety.entails_iff] at h
    induction h with
    | of_mem he σ =>
        rw [csVariety, Set.mem_singleton_iff] at he
        rcases sigma_eq_unpack he with ⟨rfl, hs, ht⟩
        cases eq_of_heq hs
        cases eq_of_heq ht
        right
        simp only [binMulTerm_subst, isVarTerm_binMul, and_self]
    | refl _ => left; rfl
    | symm _ ih =>
        rcases ih with rfl | ⟨h1, h2⟩
        · left; rfl
        · right; exact ⟨h2, h1⟩
    | trans _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨h1, h2⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨_, h4⟩
          · right; exact ⟨h1, h2⟩
          · right; exact ⟨h1, h4⟩
    | func f _ _ =>
        right; simp
  · rcases h with rfl | ⟨hp, hq⟩
    · exact Variety.Entails.refl csVariety p
    · cases p with
      | var _ => simp at hp
      | func fp ps =>
          cases q with
          | var _ => simp at hq
          | func fq qs =>
              rename_i np nq
              match np, fp, nq, fq with
              | 2, PUnit.unit, 2, PUnit.unit =>
                  have he : (⟨4, binMulTerm (Term.var 0) (Term.var 1),
                      binMulTerm (Term.var 2) (Term.var 3)⟩ : binLanguage.FinEquation) ∈
                      csVariety.equations := by rw [csVariety]; exact Set.mem_singleton _
                  let σ : Fin 4 → binLanguage.Term α := ![ps 0, ps 1, qs 0, qs 1]
                  have hsub := (Variety.entails_of_mem he).subst σ
                  have hp_eq : (binMulTerm (Term.var 0) (Term.var 1)).subst σ =
                      Term.func (PUnit.unit : binLanguage.Functions 2) ps := by
                    rw [binMulTerm_subst]
                    change Term.func binOp (Fin.cases (σ 0) (fun _ : Fin 1 ↦ σ 1)) =
                      Term.func (PUnit.unit : binLanguage.Functions 2) ps
                    congr 1; ext i; fin_cases i <;> rfl
                  have hq_eq : (binMulTerm (Term.var 2) (Term.var 3)).subst σ =
                      Term.func (PUnit.unit : binLanguage.Functions 2) qs := by
                    rw [binMulTerm_subst]
                    change Term.func binOp (Fin.cases (σ 2) (fun _ : Fin 1 ↦ σ 3)) =
                      Term.func (PUnit.unit : binLanguage.Functions 2) qs
                    congr 1; ext i; fin_cases i <;> rfl
                  rw [hp_eq, hq_eq] at hsub
                  exact hsub

/-- Every non-variable term is a term idempotent of `csVariety`. -/
theorem csVariety_isTermIdempotent_of_not_var {α : Type u'} {p : binLanguage.Term α}
    (hp : isVarTerm p = false) : csVariety.IsTermIdempotent p := by
  rw [Variety.isTermIdempotent_iff]
  intro n f
  exact csVariety_entails_iff.mpr (Or.inr ⟨by simp, hp⟩)

/-- **Example `Ex:cs`**: `csVariety` is a term idempotent variety. -/
theorem csVariety_isTermIdempotentVariety : IsTermIdempotentVariety csVariety := by
  intro n p q hne h
  rcases csVariety_entails_iff.mp h with rfl | ⟨hp, hq⟩
  · exact absurd rfl hne
  · exact ⟨csVariety_isTermIdempotent_of_not_var hp, csVariety_isTermIdempotent_of_not_var hq⟩

/-- `csVariety` is not idempotent. -/
theorem csVariety_not_isIdempotent : ¬ csVariety.IsIdempotent := by
  intro h
  have h1 := (Variety.isIdempotent_iff.mp h) binOp
  rcases csVariety_entails_iff.mp h1 with heq | ⟨_, hvar⟩
  · cases heq
  · simp at hvar

/-- `csVariety` is nontrivial, witnessed by the 2-element constant semigroup `Fin 2`. -/
theorem csVariety_isNontrivial : csVariety.IsNontrivial := by
  let _inst : binLanguage.Structure (Fin 2) :=
    { funMap := fun _ _ ↦ 0
      RelMap := fun _ _ ↦ False }
  refine Variety.isNontrivial_of_model (M := Fin 2) fun e he ↦ ?_
  rw [csVariety, Set.mem_singleton_iff] at he
  subst he
  intro v
  rfl

end ExampleCS

/-! ### Example `Ex:ca`: Constant Algebras $\mathcal{C}_{\tau}$ -/

section ExampleCA

variable {L : Language.{u, v}}

/-- The variety $\mathcal{C}_\tau$ of constant algebras of language `L` (`Ex:ca`,
`Maltsev_II.tex:207-213`), defined by `ω(x₀,...,x_{n-1}) = φ(y₀,...,y_{m-1})` for all
function symbols `ω, φ`. -/
def constAlgVariety (L : Language.{u, v}) : L.Variety :=
  ⟨{e : L.FinEquation |
    ∃ (n m : ℕ) (f : L.Functions n) (g : L.Functions m),
      e = ⟨n + m,
        Term.func f (fun i ↦ Term.var ⟨i.1, by omega⟩),
        Term.func g (fun j ↦ Term.var ⟨n + j.1, by omega⟩)⟩}⟩

/-- Syntactic characterization of identities entailed by `constAlgVariety L`: `p ≈ q` holds in
`constAlgVariety L` iff `p = q` or neither `p` nor `q` is a variable. -/
theorem constAlgVariety_entails_iff {α : Type u'} {p q : L.Term α} :
    (constAlgVariety L).Entails p q ↔
      p = q ∨ (isVarTerm p = false ∧ isVarTerm q = false) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Variety.entails_iff] at h
    induction h with
    | of_mem he σ =>
        rw [constAlgVariety] at he
        rcases he with ⟨n, m, f, g, heq⟩
        rcases sigma_eq_unpack heq with ⟨rfl, hs, ht⟩
        cases eq_of_heq hs
        cases eq_of_heq ht
        right
        simp [Term.subst]
    | refl _ => left; rfl
    | symm _ ih =>
        rcases ih with rfl | ⟨h1, h2⟩
        · left; rfl
        · right; exact ⟨h2, h1⟩
    | trans _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨h1, h2⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨_, h4⟩
          · right; exact ⟨h1, h2⟩
          · right; exact ⟨h1, h4⟩
    | func f _ _ => right; simp
  · rcases h with rfl | ⟨hp, hq⟩
    · exact Variety.Entails.refl _ p
    · cases p with
      | var _ => simp at hp
      | func f ps =>
          cases q with
          | var _ => simp at hq
          | func g qs =>
              rename_i n m
              let ax : L.FinEquation :=
                ⟨n + m,
                  Term.func f (fun i ↦ Term.var ⟨i.1, by omega⟩),
                  Term.func g (fun j ↦ Term.var ⟨n + j.1, by omega⟩)⟩
              have he : ax ∈ (constAlgVariety L).equations := by
                rw [constAlgVariety]; exact ⟨n, m, f, g, rfl⟩
              let σ : Fin (n + m) → L.Term α := fun k ↦
                if hk : k.1 < n then ps ⟨k.1, hk⟩ else qs ⟨k.1 - n, by omega⟩
              have hsub := (Variety.entails_of_mem he).subst σ
              have hp_eq : (Term.func f fun i ↦ Term.var ⟨i.1, by omega⟩).subst σ =
                  Term.func f ps := by
                simp only [Term.subst]
                congr 1; ext i
                have hi : i.1 < n := i.isLt
                simp [σ, hi]
              have hq_eq : (Term.func g fun j ↦ Term.var ⟨n + j.1, by omega⟩).subst σ =
                  Term.func g qs := by
                simp only [Term.subst]
                congr 1; ext j
                have hnj : ¬ n + j.1 < n := by omega
                simp [σ, hnj]
              rw [hp_eq, hq_eq] at hsub
              exact hsub

/-- Every non-variable term is a term idempotent of `constAlgVariety L`. -/
theorem constAlgVariety_isTermIdempotent_of_not_var {α : Type u'} {p : L.Term α}
    (hp : isVarTerm p = false) : (constAlgVariety L).IsTermIdempotent p := by
  rw [Variety.isTermIdempotent_iff]
  intro n f
  exact constAlgVariety_entails_iff.mpr (Or.inr ⟨by simp, hp⟩)

/-- Every non-variable term is constant in `constAlgVariety L` (`Maltsev_II.tex:212`). -/
theorem constAlgVariety_isConstantTerm_of_not_var {α : Type u'} {p : L.Term α}
    (hp : isVarTerm p = false) : (constAlgVariety L).IsConstantTerm p := by
  rw [Variety.isConstantTerm_iff]
  refine constAlgVariety_entails_iff.mpr (Or.inr ⟨?_, ?_⟩)
  · cases p with | var _ => simp at hp | func f ts => simp [Term.relabel]
  · cases p with | var _ => simp at hp | func f ts => simp [Term.relabel]

/-- **Example `Ex:ca`**: `constAlgVariety L` is a term idempotent variety. -/
theorem constAlgVariety_isTermIdempotentVariety :
    IsTermIdempotentVariety (constAlgVariety L) := by
  intro n p q hne h
  rcases constAlgVariety_entails_iff.mp h with rfl | ⟨hp, hq⟩
  · exact absurd rfl hne
  · exact ⟨constAlgVariety_isTermIdempotent_of_not_var hp,
      constAlgVariety_isTermIdempotent_of_not_var hq⟩

/-- If `L` has at least one function symbol, `constAlgVariety L` is not idempotent. -/
theorem constAlgVariety_not_isIdempotent {n : ℕ} (f : L.Functions n) :
    ¬ (constAlgVariety L).IsIdempotent := by
  intro h
  have h1 := (Variety.isIdempotent_iff.mp h) f
  rcases constAlgVariety_entails_iff.mp h1 with heq | ⟨_, hvar⟩
  · cases heq
  · simp at hvar

/-- Over any language with no nullary function symbols, `constAlgVariety L` is nontrivial. -/
theorem constAlgVariety_isNontrivial [IsEmpty (L.Functions 0)] :
    (constAlgVariety L).IsNontrivial := by
  let _inst : L.Structure (ULift.{u} (Fin 2)) :=
    { funMap := fun _ _ ↦ ULift.up 0
      RelMap := fun _ _ ↦ False }
  refine Variety.isNontrivial_of_model (M := ULift.{u} (Fin 2)) fun e he ↦ ?_
  rw [constAlgVariety] at he
  rcases he with ⟨n, m, f, g, rfl⟩
  intro v
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact isEmptyElim f
  · rcases Nat.eq_zero_or_pos m with rfl | _
    · exact isEmptyElim g
    · rfl

/-- Over `binLanguage`, `constAlgVariety binLanguage` coincides equationally with `csVariety`. -/
theorem constAlgVariety_binLanguage_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    (constAlgVariety binLanguage).Entails p q ↔ csVariety.Entails p q := by
  rw [constAlgVariety_entails_iff, csVariety_entails_iff]

end ExampleCA

/-! ### Example `Ex:RS`: Rectangular Semigroups $\mathcal{RS}$ -/

section ExampleRS

/-- The variety $\mathcal{RS}$ of rectangular semigroups (`Ex:RS`, `Maltsev_II.tex:215-225`),
defined by `(x * y) * z = x * z` and `x * z = x * (y * z)`. -/
def rsVariety : binLanguage.Variety :=
  ⟨{⟨3, binMulTerm (binMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      binMulTerm (Term.var 0) (Term.var 2)⟩,
    ⟨3, binMulTerm (Term.var 0) (Term.var 2),
      binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2))⟩}⟩

/-- The subvariety of rectangular bands (`Ex:RS`), obtained by adjoining `x * x = x`. -/
def rbVariety : binLanguage.Variety :=
  ⟨insert ⟨1, binMulTerm (Term.var 0) (Term.var 0), Term.var 0⟩ rsVariety.equations⟩

/-- Definitional equality for `rbVariety`. -/
theorem rbVariety_def :
    rbVariety =
      ⟨insert ⟨1, binMulTerm (Term.var 0) (Term.var 0), Term.var 0⟩ rsVariety.equations⟩ := by
  rfl

/-- Membership characterization for the defining equations of `rbVariety`. -/
@[simp, grind =] theorem mem_rbVariety_equations_iff {e : binLanguage.FinEquation} :
    e ∈ rbVariety.equations ↔
      e = ⟨1, binMulTerm (Term.var 0) (Term.var 0), Term.var 0⟩ ∨
        e ∈ rsVariety.equations := by
  rw [rbVariety_def]; exact Iff.rfl

/-- Leftmost variable occurring in a `binLanguage` term. -/
@[expose] def leftLeaf {α : Type u'} : binLanguage.Term α → α
  | Term.var a => a
  | @Term.func _ _ n f ts =>
      match n, f with
      | 2, _ => leftLeaf (ts 0)

/-- Rightmost variable occurring in a `binLanguage` term. -/
@[expose] def rightLeaf {α : Type u'} : binLanguage.Term α → α
  | Term.var a => a
  | @Term.func _ _ n f ts =>
      match n, f with
      | 2, _ => rightLeaf (ts 1)

@[simp] theorem leftLeaf_var {α : Type u'} (a : α) :
    leftLeaf (Term.var a : binLanguage.Term α) = a := rfl

@[simp] theorem leftLeaf_binMul {α : Type u'} (t₁ t₂ : binLanguage.Term α) :
    leftLeaf (binMulTerm t₁ t₂) = leftLeaf t₁ := rfl

@[simp] theorem rightLeaf_var {α : Type u'} (a : α) :
    rightLeaf (Term.var a : binLanguage.Term α) = a := rfl

@[simp] theorem rightLeaf_binMul {α : Type u'} (t₁ t₂ : binLanguage.Term α) :
    rightLeaf (binMulTerm t₁ t₂) = rightLeaf t₂ := rfl

@[simp] private lemma leftLeaf_func {α : Type u'} (f : binLanguage.Functions 2)
    (ts : Fin 2 → binLanguage.Term α) :
    leftLeaf (Term.func f ts) = leftLeaf (ts 0) := by
  cases f; rfl

@[simp] private lemma rightLeaf_func {α : Type u'} (f : binLanguage.Functions 2)
    (ts : Fin 2 → binLanguage.Term α) :
    rightLeaf (Term.func f ts) = rightLeaf (ts 1) := by
  cases f; rfl

private lemma leftLeaf_subst {α β : Type*} (t : binLanguage.Term α)
    (σ : α → binLanguage.Term β) :
    leftLeaf (t.subst σ) = leftLeaf (σ (leftLeaf t)) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
      rename_i n
      match n, f with
      | 2, PUnit.unit =>
          simpa [Term.subst, leftLeaf] using ih 0

private lemma rightLeaf_subst {α β : Type*} (t : binLanguage.Term α)
    (σ : α → binLanguage.Term β) :
    rightLeaf (t.subst σ) = rightLeaf (σ (rightLeaf t)) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
      rename_i n
      match n, f with
      | 2, PUnit.unit =>
          simpa [Term.subst, rightLeaf] using ih 1

private lemma rsVariety_entails_binMul_leaves {α : Type u'} (t : binLanguage.Term α)
    (ht : isVarTerm t = false) :
    rsVariety.Entails t (binMulTerm (Term.var (leftLeaf t)) (Term.var (rightLeaf t))) := by
  induction t with
  | var a => simp at ht
  | func f ts ih =>
      rename_i n
      match n, f with
      | 2, PUnit.unit =>
          have hbin : Term.func (PUnit.unit : binLanguage.Functions 2) ts =
              binMulTerm (ts 0) (ts 1) := by
            congr 1; ext i; fin_cases i <;> rfl
          rw [hbin]
          have hmem1 : (⟨3, binMulTerm (binMulTerm (Term.var 0) (Term.var 1)) (Term.var 2),
              binMulTerm (Term.var 0) (Term.var 2)⟩ : binLanguage.FinEquation) ∈
              rsVariety.equations := by rw [rsVariety]; exact Set.mem_insert _ _
          have hmem2 : (⟨3, binMulTerm (Term.var 0) (Term.var 2),
              binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2))⟩ :
              binLanguage.FinEquation) ∈ rsVariety.equations := by
            rw [rsVariety]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
          have hax1 := Variety.entails_of_mem hmem1
          have hax2 := Variety.entails_of_mem hmem2
          have hstepL : ∀ a b c : binLanguage.Term α,
              rsVariety.Entails (binMulTerm (binMulTerm a b) c) (binMulTerm a c) := by
            intro a b c
            have hs := hax1.subst ![a, b, c]
            simpa [binMulTerm_subst] using hs
          have hstepR : ∀ a b c : binLanguage.Term α,
              rsVariety.Entails (binMulTerm a (binMulTerm b c)) (binMulTerm a c) := by
            intro a b c
            have hs := hax2.symm.subst ![a, b, c]
            simpa [binMulTerm_subst] using hs
          have hbinMap : ∀ {a₁ a₂ b₁ b₂ : binLanguage.Term α},
              rsVariety.Entails a₁ a₂ → rsVariety.Entails b₁ b₂ →
              rsVariety.Entails (binMulTerm a₁ b₁) (binMulTerm a₂ b₂) := fun ha hb ↦ by
            apply Variety.Entails.func binOp
            intro i; fin_cases i
            · exact ha
            · exact hb
          have hl : rsVariety.Entails (binMulTerm (ts 0) (ts 1))
              (binMulTerm (Term.var (leftLeaf (ts 0))) (ts 1)) := by
            cases h0 : ts 0 with
            | var a => exact Variety.Entails.refl _ _
            | func f0 ts0 =>
                have ht0 : isVarTerm (ts 0) = false := by rw [h0]; rfl
                have ih0 := ih 0 ht0
                rw [h0] at ih0
                exact (hbinMap ih0 (Variety.Entails.refl _ (ts 1))).trans (hstepL _ _ _)
          have hr : rsVariety.Entails (binMulTerm (Term.var (leftLeaf (ts 0))) (ts 1))
              (binMulTerm (Term.var (leftLeaf (ts 0))) (Term.var (rightLeaf (ts 1)))) := by
            cases h1 : ts 1 with
            | var b => exact Variety.Entails.refl _ _
            | func f1 ts1 =>
                have ht1 : isVarTerm (ts 1) = false := by rw [h1]; rfl
                have ih1 := ih 1 ht1
                rw [h1] at ih1
                exact (hbinMap (Variety.Entails.refl _ _) ih1).trans (hstepR _ _ _)
          simpa [leftLeaf, rightLeaf] using hl.trans hr

/-- Syntactic characterization of identities entailed by `rsVariety`: `p ≈ q` holds in
`rsVariety` iff `p = q` or both `p` and `q` are non-variable terms sharing their leftmost and
rightmost variables. -/
theorem rsVariety_entails_iff {α : Type u'} {p q : binLanguage.Term α} :
    rsVariety.Entails p q ↔
      p = q ∨ (isVarTerm p = false ∧ isVarTerm q = false ∧
        leftLeaf p = leftLeaf q ∧ rightLeaf p = rightLeaf q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Variety.entails_iff] at h
    induction h with
    | of_mem he σ =>
        rw [rsVariety] at he
        rcases he with he | he
        · rcases sigma_eq_unpack he with ⟨rfl, hs, ht⟩
          cases eq_of_heq hs
          cases eq_of_heq ht
          right
          simp only [binMulTerm_subst, leftLeaf_binMul, rightLeaf_binMul, isVarTerm_binMul]
          exact ⟨trivial, trivial, trivial, trivial⟩
        · rw [Set.mem_singleton_iff] at he
          rcases sigma_eq_unpack he with ⟨rfl, hs, ht⟩
          cases eq_of_heq hs
          cases eq_of_heq ht
          right
          simp only [binMulTerm_subst, leftLeaf_binMul, rightLeaf_binMul, isVarTerm_binMul]
          exact ⟨trivial, trivial, trivial, trivial⟩
    | refl _ => left; rfl
    | symm _ ih =>
        rcases ih with rfl | ⟨h1, h2, hl, hr⟩
        · left; rfl
        · right; exact ⟨h2, h1, hl.symm, hr.symm⟩
    | trans _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨h1, h2, hl₁, hr₁⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨_, h4, hl₂, hr₂⟩
          · right; exact ⟨h1, h2, hl₁, hr₁⟩
          · right; exact ⟨h1, h4, hl₁.trans hl₂, hr₁.trans hr₂⟩
    | func f hts ih =>
        rename_i n ts₁ ts₂
        rcases n with _ | _ | _ | _
        · exact Empty.elim f
        · exact Empty.elim f
        · have hleft : leftLeaf (Term.func f ts₁) = leftLeaf (Term.func f ts₂) := by
            rcases ih 0 with h0 | ⟨_, _, hl0, _⟩
            · simp [h0]
            · simp [hl0]
          have hright : rightLeaf (Term.func f ts₁) = rightLeaf (Term.func f ts₂) := by
            rcases ih 1 with h1 | ⟨_, _, _, hr1⟩
            · simp [h1]
            · simp [hr1]
          right; exact ⟨rfl, rfl, hleft, hright⟩
        · exact Empty.elim f
  · rcases h with rfl | ⟨hp, hq, hl, hr⟩
    · exact Variety.Entails.refl rsVariety p
    · have hp' := rsVariety_entails_binMul_leaves p hp
      have hq' := rsVariety_entails_binMul_leaves q hq
      rw [hl, hr] at hp'
      exact hp'.trans hq'.symm

/-- Every non-variable term is a term idempotent of `rsVariety`. -/
theorem rsVariety_isTermIdempotent_of_not_var {α : Type u'} {p : binLanguage.Term α}
    (hp : isVarTerm p = false) : rsVariety.IsTermIdempotent p := by
  rw [Variety.isTermIdempotent_iff]
  intro n f
  rcases n with _ | _ | _ | _
  · exact Empty.elim f
  · exact Empty.elim f
  · cases f
    refine rsVariety_entails_iff.mpr (Or.inr ⟨rfl, hp, ?_, ?_⟩) <;> rfl
  · exact Empty.elim f

/-- **Example `Ex:RS`**: `rsVariety` is a term idempotent variety. -/
theorem rsVariety_isTermIdempotentVariety : IsTermIdempotentVariety rsVariety := by
  intro n p q hne h
  rcases rsVariety_entails_iff.mp h with rfl | ⟨hp, hq, _, _⟩
  · exact absurd rfl hne
  · exact ⟨rsVariety_isTermIdempotent_of_not_var hp, rsVariety_isTermIdempotent_of_not_var hq⟩

/-- `rsVariety` is not idempotent. -/
theorem rsVariety_not_isIdempotent : ¬ rsVariety.IsIdempotent := by
  intro h
  have h1 := (Variety.isIdempotent_iff.mp h) binOp
  rcases rsVariety_entails_iff.mp h1 with heq | ⟨_, hvar, _, _⟩
  · cases heq
  · simp at hvar

/-- `rsVariety` is nontrivial, witnessed by the rectangular band structure on `Fin 2 × Fin 2`
(`(a₁, b₁) * (a₂, b₂) := (a₁, b₂)`). -/
theorem rsVariety_isNontrivial : rsVariety.IsNontrivial := by
  let _inst : binLanguage.Structure (Fin 2 × Fin 2) :=
    { funMap := fun {n} f x ↦ match n, f with | 2, _ => ((x 0).1, (x 1).2)
      RelMap := fun _ _ ↦ False }
  refine Variety.isNontrivial_of_model (M := Fin 2 × Fin 2) fun e he ↦ ?_
  rw [rsVariety] at he
  rcases he with rfl | he
  · intro v; rfl
  · rw [Set.mem_singleton_iff] at he
    subst he
    intro v; rfl

end ExampleRS

/-! ### Example `Ex:Un`: Monounary Varieties $\mathcal{U}_n$ -/

section ExampleUn

/-- Arity-indexed monounary signature with a single unary operation `UnaryOp.op`. -/
inductive UnaryOp : ℕ → Type
  /-- The unique unary function symbol. -/
  | op : UnaryOp 1

/-- The monounary algebraic language `unaryLanguage`. -/
@[expose] def unaryLanguage : Language.{0, 0} := ⟨UnaryOp, fun _ ↦ Empty⟩

instance instIsAlgebraicUnaryLanguage : unaryLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyUnaryZero : IsEmpty (unaryLanguage.Functions 0) :=
  ⟨fun f ↦ nomatch f⟩

/-- The unique unary operation symbol in `unaryLanguage`. -/
@[expose] def unaryOp : unaryLanguage.Functions 1 := UnaryOp.op

/-- Syntactic unary term application `f(t)` in `unaryLanguage`. -/
@[expose] def unaryApp {α : Type u'} (t : unaryLanguage.Term α) : unaryLanguage.Term α :=
  Term.func unaryOp ![t]

/-- Iterated unary term application `f^k(t)` in `unaryLanguage`. -/
@[expose] def iterUnary {α : Type u'} : ℕ → unaryLanguage.Term α → unaryLanguage.Term α
  | 0, t => t
  | k + 1, t => unaryApp (iterUnary k t)

@[simp] theorem iterUnary_zero {α : Type u'} (t : unaryLanguage.Term α) :
    iterUnary 0 t = t := rfl

@[simp] theorem iterUnary_succ {α : Type u'} (k : ℕ) (t : unaryLanguage.Term α) :
    iterUnary (k + 1) t = unaryApp (iterUnary k t) := rfl

private lemma iterUnary_add {α : Type u'} (m k : ℕ) (t : unaryLanguage.Term α) :
    iterUnary (m + k) t = iterUnary m (iterUnary k t) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

private lemma iterUnary_subst {α β : Type*} (k : ℕ) (t : unaryLanguage.Term α)
    (σ : α → unaryLanguage.Term β) :
    (iterUnary k t).subst σ = iterUnary k (t.subst σ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [iterUnary, unaryApp, unaryOp, Term.subst]
      congr 1; ext i; fin_cases i; exact ih

/-- Underlying variable of a term in `unaryLanguage`. -/
@[expose] def varOf {α : Type u'} : unaryLanguage.Term α → α
  | Term.var a => a
  | Term.func UnaryOp.op ts => varOf (ts 0)

/-- Number of unary applications in a term of `unaryLanguage`. -/
@[expose] def depthOf {α : Type u'} : unaryLanguage.Term α → ℕ
  | Term.var _ => 0
  | Term.func UnaryOp.op ts => depthOf (ts 0) + 1

private lemma iterUnary_depthOf_varOf {α : Type u'} (t : unaryLanguage.Term α) :
    iterUnary (depthOf t) (Term.var (varOf t)) = t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
      cases f
      have h1 : Term.func UnaryOp.op ts = unaryApp (ts 0) := by
        simp only [unaryApp, unaryOp]
        congr 1; ext i; fin_cases i; rfl
      rw [h1]
      change unaryApp (iterUnary (depthOf (ts 0)) (Term.var (varOf (ts 0)))) = unaryApp (ts 0)
      exact congrArg unaryApp (ih 0)

@[simp] private lemma depthOf_iterUnary {α : Type u'} (k : ℕ) (t : unaryLanguage.Term α) :
    depthOf (iterUnary k t) = depthOf t + k := by
  induction k with
  | zero => simp
  | succ k ih => simp [iterUnary, unaryApp, unaryOp, depthOf, ih, Nat.add_assoc]

@[simp] private lemma varOf_iterUnary {α : Type u'} (k : ℕ) (t : unaryLanguage.Term α) :
    varOf (iterUnary k t) = varOf t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterUnary, unaryApp, unaryOp, varOf, ih]

/-- The monounary variety $\mathcal{U}_n$ (`Ex:Un`, `Maltsev_II.tex:227-233`), defined by
`f^{n+1}(x) = f^n(x)`. -/
def monounaryVariety (n : ℕ) : unaryLanguage.Variety :=
  ⟨{⟨1, iterUnary (n + 1) (Term.var 0), iterUnary n (Term.var 0)⟩}⟩

/-- Every `m ≥ n` satisfies `monounaryVariety n ⊨ f^m(t) ≈ f^n(t)`. -/
theorem monounaryVariety_entails_iterUnary_ge {n m : ℕ} (hm : n ≤ m) {α : Type u'}
    (t : unaryLanguage.Term α) :
    (monounaryVariety n).Entails (iterUnary m t) (iterUnary n t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp [Variety.Entails.refl]
  | succ k ih =>
      have hmem : (⟨1, iterUnary (n + 1) (Term.var 0), iterUnary n (Term.var 0)⟩ :
          unaryLanguage.FinEquation) ∈ (monounaryVariety n).equations := by
        rw [monounaryVariety]; exact Set.mem_singleton _
      have hax := Variety.entails_of_mem hmem
      have hstep : (monounaryVariety n).Entails
          (iterUnary (n + k + 1) t) (iterUnary (n + k) t) := by
        have hs := hax.subst (fun _ ↦ iterUnary k t)
        rw [iterUnary_subst, iterUnary_subst] at hs
        change (monounaryVariety n).Entails (iterUnary (n + 1) (iterUnary k t))
          (iterUnary n (iterUnary k t)) at hs
        rw [← iterUnary_add, ← iterUnary_add, show n + 1 + k = n + k + 1 by omega] at hs
        exact hs
      exact hstep.trans ih

/-- Exact characterization of identities entailed by `monounaryVariety n`: `p ≈ q` holds in
`monounaryVariety n` iff `p = q`, or `varOf p = varOf q` with both depths `≥ n`. -/
theorem monounaryVariety_entails_iff {n : ℕ} {α : Type u'} {p q : unaryLanguage.Term α} :
    (monounaryVariety n).Entails p q ↔
      p = q ∨ (varOf p = varOf q ∧ n ≤ depthOf p ∧ n ≤ depthOf q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Variety.entails_iff] at h
    induction h with
    | of_mem he σ =>
        rw [monounaryVariety, Set.mem_singleton_iff] at he
        rcases sigma_eq_unpack he with ⟨rfl, hs, ht⟩
        cases eq_of_heq hs
        cases eq_of_heq ht
        right
        simp only [iterUnary_subst, varOf_iterUnary, depthOf_iterUnary]
        exact ⟨trivial, by omega, by omega⟩
    | refl _ => left; rfl
    | symm _ ih =>
        rcases ih with rfl | ⟨hv, h1, h2⟩
        · left; rfl
        · right; exact ⟨hv.symm, h2, h1⟩
    | trans _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨hv₁, h1, h2⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨hv₂, _, h4⟩
          · right; exact ⟨hv₁, h1, h2⟩
          · right; exact ⟨hv₁.trans hv₂, h1, h4⟩
    | func f hts ih =>
        cases f
        rcases ih 0 with h0 | ⟨hv, h1, h2⟩
        · left; congr 1; ext i; fin_cases i; exact h0
        · right; exact ⟨hv, by simp [depthOf]; omega, by simp [depthOf]; omega⟩
  · rcases h with rfl | ⟨hv, hp, hq⟩
    · exact Variety.Entails.refl _ p
    · have hp' : (monounaryVariety n).Entails p (iterUnary n (Term.var (varOf p))) := by
        simpa only [iterUnary_depthOf_varOf] using
          monounaryVariety_entails_iterUnary_ge hp (Term.var (varOf p))
      have hq' : (monounaryVariety n).Entails q (iterUnary n (Term.var (varOf q))) := by
        simpa only [iterUnary_depthOf_varOf] using
          monounaryVariety_entails_iterUnary_ge hq (Term.var (varOf q))
      rw [hv] at hp'
      exact hp'.trans hq'.symm

/-- **Example `Ex:Un`**: for every `n : ℕ`, `monounaryVariety n` is a term idempotent variety. -/
theorem monounaryVariety_isTermIdempotentVariety (n : ℕ) :
    IsTermIdempotentVariety (monounaryVariety n) := by
  intro m p q hne h
  rcases monounaryVariety_entails_iff.mp h with rfl | ⟨_, hp, hq⟩
  · exact absurd rfl hne
  · refine ⟨?_, ?_⟩ <;>
    · rw [Variety.isTermIdempotent_iff]
      intro k f
      cases f
      exact monounaryVariety_entails_iff.mpr (Or.inr ⟨rfl, by simp [depthOf]; omega, ‹_›⟩)

/-- `monounaryVariety 0` is idempotent. -/
theorem monounaryVariety_zero_isIdempotent : (monounaryVariety 0).IsIdempotent := by
  rw [Variety.isIdempotent_iff]
  intro k f
  cases f
  exact monounaryVariety_entails_iff.mpr (Or.inr ⟨rfl, by simp [depthOf], by simp [depthOf]⟩)

/-- In `monounaryVariety 1`, every non-variable term is a term idempotent. -/
theorem monounaryVariety_one_isTermIdempotent_of_not_var {α : Type u'}
    {t : unaryLanguage.Term α} (ht : isVarTerm t = false) :
    (monounaryVariety 1).IsTermIdempotent t := by
  have hd : 1 ≤ depthOf t := by
    cases t with
    | var _ => simp at ht
    | func f ts =>
        cases f
        simp [depthOf]
  rw [Variety.isTermIdempotent_iff]
  intro k f
  cases f
  exact monounaryVariety_entails_iff.mpr (Or.inr ⟨rfl, by simp [depthOf], hd⟩)

/-- For `n ≥ 2`, `f(x₀)` is not a term idempotent of `monounaryVariety n`. -/
theorem monounaryVariety_ge_two_not_isTermIdempotent_unaryApp {n : ℕ} (hn : 2 ≤ n) :
    ¬ (monounaryVariety n).IsTermIdempotent (unaryApp (Term.var (0 : Fin 1))) := by
  intro h
  have h1 := (Variety.isTermIdempotent_iff.mp h) unaryOp
  rcases monounaryVariety_entails_iff.mp h1 with heq | ⟨_, _, hd⟩
  · have := congrArg depthOf heq
    simp [unaryApp, unaryOp, depthOf] at this
  · simp [unaryApp, unaryOp, depthOf] at hd
    omega

end ExampleUn

/-! ### Propositions `P:regularization`, Strong Irregularity, `P:singleelement`, `C:onesubalg` -/

section Section3Propositions

variable {L : Language.{u, v}}

/-- **Proposition `P:regularization`**: if `L` is plural and `V` is a term idempotent variety,
then its regularization `V.regularization` is also term idempotent. -/
theorem isTermIdempotentVariety_regularization (hL : IsPlural L) {V : L.Variety}
    (hV : IsTermIdempotentVariety V) :
    IsTermIdempotentVariety V.regularization := by
  have hEmpty := hL.isEmpty_zero
  intro n u v hne huv
  have huvV : V.Entails u v := (Variety.regularization_entails_iff.mp huv).1
  obtain ⟨huV, hvV⟩ := hV u v hne huvV
  refine ⟨?_, ?_⟩
  · rw [Variety.isTermIdempotent_iff]
    intro k f
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hEmpty.elim f
    · refine Variety.regularization_entails_iff.mpr ⟨(Variety.isTermIdempotent_iff.mp huV) f, ?_⟩
      rw [isRegularEquation_iff, Term.varSet_func]
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨0, hk⟩, hx⟩⟩
  · rw [Variety.isTermIdempotent_iff]
    intro k f
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hEmpty.elim f
    · refine Variety.regularization_entails_iff.mpr ⟨(Variety.isTermIdempotent_iff.mp hvV) f, ?_⟩
      rw [isRegularEquation_iff, Term.varSet_func]
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨0, hk⟩, hx⟩⟩

/-- **Unlabelled Proposition (`Maltsev_II.tex:246-251`)**: every variety that is both term
idempotent and strongly irregular is idempotent. -/
theorem isIdempotent_of_isTermIdempotentVariety_of_isStronglyIrregular {V : L.Variety}
    (ht : IsTermIdempotentVariety V) (hs : V.IsStronglyIrregular) : V.IsIdempotent := by
  obtain ⟨t, _, h1, ht0⟩ := Variety.isStronglyIrregular_iff.mp hs
  have hne : t ≠ Term.var (0 : Fin 2) := by
    intro hEq
    rw [hEq, Term.varSet_var, Set.mem_singleton_iff] at h1
    exact absurd h1 (by decide)
  have hvar0 : V.IsTermIdempotent (Term.var (0 : Fin 2)) := (ht t (Term.var 0) hne ht0).2
  exact Variety.isIdempotent_iff_isTermIdempotent_var.mpr ⟨0, hvar0⟩

private lemma exists_rhoZero_ne_of_transGen {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) (hne : x ≠ y) : ∃ z, x ≠ z ∧ R x z := by
  revert hne
  refine Relation.TransGen.head_induction_on h (fun hr hxy ↦ ⟨_, hxy, hr⟩) ?_
  intro a b hr _ ih hay
  by_cases hab : a = b
  · subst hab; exact ih hay
  · exact ⟨b, hab, hr⟩

/-- Forward direction of **Proposition `P:singleelement`** (`Maltsev_II.tex:267-280`) in arbitrary
structure universe `w`: if `W` is term idempotent, then every non-idempotent class of
`W.replicaCong A` in `A / ϱ` is a singleton. -/
theorem IsTermIdempotentVariety.equivClass_eq_singleton_of_not_isIdempotentElem {W : L.Variety}
    (hW : IsTermIdempotentVariety W) (A : Type w) [L.Structure A] {a : A}
    (hnid : ¬ Language.IsIdempotentElem L ((W.replicaCong A).quotMk a)) :
    equivClass (W.replicaCong A) a = {a} := by
  ext b
  rw [Congruence.mem_equivClass_iff, Set.mem_singleton_iff]
  refine ⟨fun hba ↦ ?_, fun hba ↦ hba ▸ (W.replicaCong A).refl a⟩
  by_contra hne
  have hab : W.replicaCong A a b := (W.replicaCong A).symm hba
  rw [replicaCong_iff_transGen_rhoZero] at hab
  obtain ⟨c, hac, hrho⟩ := exists_rhoZero_ne_of_transGen hab (Ne.symm hne)
  rw [rhoZero_iff] at hrho
  rcases hrho with ⟨n, p, q, d, hpq, ha_eq, hc_eq⟩
  rw [ha_eq] at hac hnid
  have hpq_ne : p ≠ q := fun hEq ↦ hac (hc_eq ▸ congrArg (fun t ↦ t.realize d) hEq)
  have hp_idem : W.IsTermIdempotent p := (hW p q hpq_ne hpq).1
  have ha_quot_idem : Language.IsIdempotentElem L ((W.replicaCong A).quotMk (p.realize d)) := by
    have hqm : (W.replicaCong A).quotMk (p.realize d) =
        p.realize ((W.replicaCong A).quotMk ∘ d) :=
      (HomClass.realize_term (W.replicaCong A).quotMk).symm
    rw [hqm]
    exact hp_idem.isIdempotentElem_realize (W.replicaCong_models A) _
  exact absurd ha_quot_idem hnid

/-- **Proposition `P:singleelement`** (`Maltsev_II.tex:267-285`): `W` is term idempotent iff for
every `L`-structure `A` (in universe `max u w`), every congruence class `a / ϱ` of `W.replicaCong A`
that is not an idempotent of `A / ϱ` is a singleton. -/
theorem isTermIdempotentVariety_iff_forall_equivClass_singleton {W : L.Variety} :
    IsTermIdempotentVariety W ↔
      ∀ (A : Type (max u w)) [L.Structure A] (a : A),
        ¬ Language.IsIdempotentElem L ((W.replicaCong A).quotMk a) →
          equivClass (W.replicaCong A) a = {a} := by
  refine ⟨fun hW A _ a hnid ↦
      hW.equivClass_eq_singleton_of_not_isIdempotentElem A hnid,
    fun hAll n p q hne hpq ↦ ?_⟩
  let T := L.Term (Fin n)
  let U := ULift.{w} T
  let eU : U ≃[L] T := FirstOrder.Language.Equiv.ulift L T
  have h_quotMk_eq_U : W.replicaCong U (ULift.up p) (ULift.up q) := by
    rw [replicaCong_iff_transGen_rhoZero]
    exact Relation.TransGen.single (rhoZero_iff.mpr ⟨n, p, q, fun i ↦ ULift.up (Term.var i), hpq,
      by
        have hsym : (fun i : Fin n ↦ ULift.up (Term.var i)) = eU.symm.toHom ∘ Term.var := rfl
        rw [hsym, HomClass.realize_term eU.symm.toHom, Term.realize_var_id]
        rfl,
      by
        have hsym : (fun i : Fin n ↦ ULift.up (Term.var i)) = eU.symm.toHom ∘ Term.var := rfl
        rw [hsym, HomClass.realize_term eU.symm.toHom, Term.realize_var_id]
        rfl⟩)
  have hns : equivClass (W.replicaCong U) (ULift.up p) ≠ {ULift.up p} := by
    intro hEq
    have hmem : ULift.up q ∈ ({ULift.up p} : Set U) := by
      rw [← hEq, Congruence.mem_equivClass_iff]
      exact (W.replicaCong U).symm h_quotMk_eq_U
    rw [Set.mem_singleton_iff] at hmem
    exact hne (congrArg ULift.down hmem).symm
  have hidem_Up : Language.IsIdempotentElem L ((W.replicaCong U).quotMk (ULift.up p)) := by
    by_contra hnid
    exact hns (hAll U (ULift.up p) hnid)
  have hW_p : W.IsTermIdempotent p := by
    have hmod_free : W.Models (W.replicaCong T).Quotient := W.replicaCong_models T
    let ψ : U →[L] (W.replicaCong T).Quotient := (W.replicaCong T).quotMk.comp eU.toHom
    let qMap : (W.replicaCong U).Quotient →[L] (W.replicaCong T).Quotient :=
      (W.replicaCong U).lift ψ (Variety.replicaCong_le_ker hmod_free)
    have hidem_p : Language.IsIdempotentElem L ((W.replicaCong T).quotMk p) := by
      have hmap := hidem_Up.map qMap
      have hqp : qMap ((W.replicaCong U).quotMk (ULift.up p)) = (W.replicaCong T).quotMk p := rfl
      rwa [hqp] at hmap
    have hle' : W.replicaCong T ≤ derivesCongruence W.equations (Fin n) := by
      rw [Variety.replicaCong_le_iff]
      intro e he
      exact derivesCongruence_quotient_satisfies W.equations (Fin n) he
    rw [Variety.isTermIdempotent_iff]
    intro k f
    rw [Variety.entails_iff, ← derivesCongruence_rel]
    have hrel : W.replicaCong T (Term.func f fun _ ↦ p) p := by
      rw [← (W.replicaCong T).quotMk_eq_iff]
      change (W.replicaCong T).quotMk (Structure.funMap f fun _ ↦ p) =
        (W.replicaCong T).quotMk p
      rw [(W.replicaCong T).quotMk.map_fun]
      exact (Language.isIdempotentElem_iff.mp hidem_p) f
    exact hle' hrel
  exact ⟨hW_p, hW_p.of_entails hpq⟩

/-- **Corollary `C:onesubalg`**: if `W` is term idempotent and `A ∈ V ∘ W`, then every
congruence class of `W.replicaCong A` is either a subalgebra of `A` (which models `V`) or a
singleton. -/
theorem equivClass_isSubuniverse_or_singleton_of_mem_maltsevProduct {V W : L.Variety}
    (hW : IsTermIdempotentVariety W) {A : Bundled.{w} L.Structure}
    (hA : A ∈ Variety.maltsevProduct.{u, v, w} V W) (a : A) :
    (IsSubuniverse L A (equivClass (W.replicaCong A) a) ∧
      ∀ hsub : IsSubuniverse L A (equivClass (W.replicaCong A) a),
        V.Models hsub.substructure) ∨
      equivClass (W.replicaCong A) a = {a} := by
  by_cases hidem : Language.IsIdempotentElem L ((W.replicaCong A).quotMk a)
  · left
    have hsub := isSubuniverse_equivClass_iff_isIdempotentElem_quotMk.mpr hidem
    exact ⟨hsub, fun hsub' ↦ (Variety.mem_maltsevProduct_iff.mp hA) a hsub'⟩
  · right
    exact hW.equivClass_eq_singleton_of_not_isIdempotentElem A hidem

end Section3Propositions

/-! ### Counterexample (`Maltsev_II.tex:293`): Term Idempotent Basis vs Variety -/

section CounterexampleXXInv

/-- Arity-indexed signature for groups `(·, ⁻¹)` without nullary constants. -/
inductive GrpBinInvOp : ℕ → Type
  /-- Unary inverse operation symbol. -/
  | inv : GrpBinInvOp 1
  /-- Binary multiplication operation symbol. -/
  | mul : GrpBinInvOp 2

/-- Signature `(·, ⁻¹)` for groups without nullary constants (`Maltsev_II.tex:293,524`). -/
@[expose] def grpBinInvLanguage : Language.{0, 0} := ⟨GrpBinInvOp, fun _ ↦ Empty⟩

instance instIsAlgebraicGrpBinInv : grpBinInvLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyGrpBinInvZero : IsEmpty (grpBinInvLanguage.Functions 0) :=
  ⟨fun f ↦ nomatch f⟩

/-- Binary multiplication symbol in `grpBinInvLanguage`. -/
@[expose] def grpMulOp : grpBinInvLanguage.Functions 2 := GrpBinInvOp.mul

/-- Unary inverse symbol in `grpBinInvLanguage`. -/
@[expose] def grpInvOp : grpBinInvLanguage.Functions 1 := GrpBinInvOp.inv

/-- Syntactic binary product `t₁ * t₂` in `grpBinInvLanguage`. -/
@[expose] def grpMulTerm {α : Type u'} (t₁ t₂ : grpBinInvLanguage.Term α) :
    grpBinInvLanguage.Term α :=
  Term.func grpMulOp ![t₁, t₂]

/-- Syntactic unary inverse `t⁻¹` in `grpBinInvLanguage`. -/
@[expose] def grpInvTerm {α : Type u'} (t : grpBinInvLanguage.Term α) :
    grpBinInvLanguage.Term α :=
  Term.func grpInvOp ![t]

@[simp] private lemma grpMulTerm_subst {α β : Type*} (t₁ t₂ : grpBinInvLanguage.Term α)
    (σ : α → grpBinInvLanguage.Term β) :
    (grpMulTerm t₁ t₂).subst σ = grpMulTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [grpMulTerm, grpMulOp, Term.subst]
  congr 1; ext i; fin_cases i <;> rfl

@[simp] private lemma grpInvTerm_subst {α β : Type*} (t : grpBinInvLanguage.Term α)
    (σ : α → grpBinInvLanguage.Term β) :
    (grpInvTerm t).subst σ = grpInvTerm (t.subst σ) := by
  simp only [grpInvTerm, grpInvOp, Term.subst]
  congr 1; ext i; fin_cases i; rfl

@[simp] private lemma grpMulTerm_relabel {α β : Type*} (t₁ t₂ : grpBinInvLanguage.Term α)
    (g : α → β) :
    (grpMulTerm t₁ t₂).relabel g = grpMulTerm (t₁.relabel g) (t₂.relabel g) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, Term.relabel_eq_subst, grpMulTerm_subst]

@[simp] private lemma grpInvTerm_relabel {α β : Type*} (t : grpBinInvLanguage.Term α)
    (g : α → β) :
    (grpInvTerm t).relabel g = grpInvTerm (t.relabel g) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, grpInvTerm_subst]

/-- The variety generated by `{x * x⁻¹ = y * y⁻¹, (x * x⁻¹) * (x * x⁻¹) = x * x⁻¹,
(x * x⁻¹)⁻¹ = x * x⁻¹}` (`Maltsev_II.tex:293`): every defining axiom is term idempotent, yet it
entails `(x * x⁻¹) * z = (y * y⁻¹) * z` which is not term idempotent. -/
def xxInvVariety : grpBinInvLanguage.Variety :=
  ⟨{⟨2, grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)),
      grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))⟩,
    ⟨1, grpMulTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)))
        (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))),
      grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))⟩,
    ⟨1, grpInvTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))),
      grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))⟩}⟩

/-- Every defining axiom of `xxInvVariety` is a term idempotent equation of `xxInvVariety`. -/
theorem xxInvVariety_axioms_isTermIdempotent :
    ∀ e ∈ xxInvVariety.equations, IsTermIdempotentEquation xxInvVariety e.2.1 e.2.2 := by
  have hmem1 : (⟨2, grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)),
      grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))⟩ : grpBinInvLanguage.FinEquation) ∈
      xxInvVariety.equations := by rw [xxInvVariety]; exact Set.mem_insert _ _
  have hmem2 : (⟨1, grpMulTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)))
        (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))),
      grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))⟩ : grpBinInvLanguage.FinEquation) ∈
      xxInvVariety.equations := by
    rw [xxInvVariety]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hmem3 : (⟨1, grpInvTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))),
      grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))⟩ : grpBinInvLanguage.FinEquation) ∈
      xxInvVariety.equations := by
    rw [xxInvVariety]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hidem0 : xxInvVariety.IsTermIdempotent
      (grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0))) := by
    rw [Variety.isTermIdempotent_iff]
    intro k f
    cases f
    · have he := Variety.entails_of_mem hmem3
      change xxInvVariety.Entails
        (Term.func GrpBinInvOp.inv ![grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0))])
        (grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0))) at he
      convert he using 2
      ext i; fin_cases i; rfl
    · have he := Variety.entails_of_mem hmem2
      change xxInvVariety.Entails
        (Term.func GrpBinInvOp.mul ![grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0)),
          grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0))])
        (grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0))) at he
      convert he using 2
      ext i; fin_cases i <;> rfl
  have hidem_var : ∀ {n : ℕ} (i : Fin n),
      xxInvVariety.IsTermIdempotent
        (grpMulTerm (Term.var i) (grpInvTerm (Term.var i))) := by
    intro n i
    simpa [grpMulTerm_subst, grpInvTerm_subst] using hidem0.subst (fun _ ↦ Term.var i)
  have hne1 : grpMulTerm (Term.var (0 : Fin 2)) (grpInvTerm (Term.var 0)) ≠
      grpMulTerm (Term.var (1 : Fin 2)) (grpInvTerm (Term.var 1)) := by
    let _inst : grpBinInvLanguage.Structure (Fin 2) :=
      { funMap := fun f x ↦ match f with
          | GrpBinInvOp.inv => x 0
          | GrpBinInvOp.mul => x 0
        RelMap := fun _ _ ↦ False }
    intro h
    have hr := congrArg (Term.realize id) h
    change (0 : Fin 2) = 1 at hr
    exact absurd hr (by decide)
  have hne2 : grpMulTerm (grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0)))
        (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))) ≠
      grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0)) := by
    let _inst : grpBinInvLanguage.Structure ℕ :=
      { funMap := fun f x ↦ match f with
          | GrpBinInvOp.inv => x 0 + 1
          | GrpBinInvOp.mul => x 0 + x 1 + 1
        RelMap := fun _ _ ↦ False }
    intro h
    have hr := congrArg (Term.realize (fun _ ↦ 0)) h
    change (0 + (0 + 1) + 1) + (0 + (0 + 1) + 1) + 1 = (0 + (0 + 1) + 1) at hr
    omega
  have hne3 : grpInvTerm (grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0))) ≠
      grpMulTerm (Term.var (0 : Fin 1)) (grpInvTerm (Term.var 0)) := by
    intro h; cases h
  intro e he
  rw [xxInvVariety] at he
  rcases he with rfl | rfl | he
  · exact ⟨hne1, Variety.entails_of_mem hmem1, hidem_var (0 : Fin 2), hidem_var (1 : Fin 2)⟩
  · refine ⟨hne2, Variety.entails_of_mem hmem2, ?_, hidem_var (0 : Fin 1)⟩
    exact (hidem_var (0 : Fin 1)).of_entails (Variety.entails_of_mem hmem2).symm
  · rw [Set.mem_singleton_iff] at he
    subst he
    refine ⟨hne3, Variety.entails_of_mem hmem3, ?_, hidem_var (0 : Fin 1)⟩
    exact (hidem_var (0 : Fin 1)).of_entails (Variety.entails_of_mem hmem3).symm

/-- Despite every axiom in `xxInvVariety.equations` being term idempotent, `xxInvVariety`
entails `(x₀ * x₀⁻¹) * x₂ = (x₁ * x₁⁻¹) * x₂` which is nontrivial and not term idempotent
(`Maltsev_II.tex:293`). -/
theorem xxInvVariety_not_isTermIdempotentVariety :
    ∃ (p q : grpBinInvLanguage.Term (Fin 3)),
      p ≠ q ∧ xxInvVariety.Entails p q ∧ ¬ xxInvVariety.IsTermIdempotent p := by
  let p : grpBinInvLanguage.Term (Fin 3) :=
    grpMulTerm (grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0))) (Term.var 2)
  let q : grpBinInvLanguage.Term (Fin 3) :=
    grpMulTerm (grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))) (Term.var 2)
  have hmem1 : (⟨2, grpMulTerm (Term.var 0) (grpInvTerm (Term.var 0)),
      grpMulTerm (Term.var 1) (grpInvTerm (Term.var 1))⟩ : grpBinInvLanguage.FinEquation) ∈
      xxInvVariety.equations := by rw [xxInvVariety]; exact Set.mem_insert _ _
  have hax : xxInvVariety.Entails
      (grpMulTerm (Term.var (0 : Fin 3)) (grpInvTerm (Term.var 0)))
      (grpMulTerm (Term.var (1 : Fin 3)) (grpInvTerm (Term.var 1))) := by
    have h0 := (Variety.entails_of_mem hmem1).relabel (![0, 1] : Fin 2 → Fin 3)
    simpa [grpMulTerm_relabel, grpInvTerm_relabel] using h0
  have hent : xxInvVariety.Entails p q := by
    apply Variety.Entails.func grpMulOp
    intro i; fin_cases i
    · exact hax
    · exact Variety.Entails.refl _ _
  have hnot : ¬ xxInvVariety.IsTermIdempotent p := by
    let _inst : grpBinInvLanguage.Structure (ZMod 2) :=
      { funMap := fun f x ↦ match f with
          | GrpBinInvOp.inv => -(x 0)
          | GrpBinInvOp.mul => x 0 + x 1
        RelMap := fun _ _ ↦ False }
    have hmod : xxInvVariety.Models (ZMod 2) := by
      intro e he
      rw [xxInvVariety] at he
      rcases he with rfl | rfl | he
      · intro v
        change v 0 + -(v 0) = v 1 + -(v 1)
        exact (add_neg_cancel _).trans (add_neg_cancel _).symm
      · intro v
        change (v 0 + -(v 0)) + (v 0 + -(v 0)) = v 0 + -(v 0)
        rw [add_neg_cancel, add_zero]
      · rw [Set.mem_singleton_iff] at he
        subst he
        intro v
        change -(v 0 + -(v 0)) = v 0 + -(v 0)
        rw [add_neg_cancel, neg_zero]
    intro hidem
    have hsat := ((Variety.isTermIdempotent_iff.mp hidem) grpMulOp).satisfiesEquation hmod
    have hval := satisfiesEquation_iff.mp hsat ![0, 0, 1]
    change (((0 + -0) + (1 : ZMod 2)) + ((0 + -0) + 1)) = ((0 + -0) + 1) at hval
    exact absurd hval (by decide)
  have hne : p ≠ q := by
    let _inst : grpBinInvLanguage.Structure (Fin 3) :=
      { funMap := fun f x ↦ match f with
          | GrpBinInvOp.inv => x 0
          | GrpBinInvOp.mul => x 0
        RelMap := fun _ _ ↦ False }
    intro h
    have hr := congrArg (Term.realize id) h
    change (0 : Fin 3) = 1 at hr
    exact absurd hr (by decide)
  exact ⟨p, q, hne, hent, hnot⟩

end CounterexampleXXInv

end Papers.arxiv_2404_08843
