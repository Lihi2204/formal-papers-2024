module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoff Sutcliffe, Alexander Steen, Pascal
   Fontaine, Lydia Kondylidou, "The TPTP Format for Interpretations", arXiv:2406.06108,
   https://arxiv.org/abs/2406.06108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Skolem

/-!
# Countermodels and SZS `ModelExtending` (`MEX`)

This module formalizes the countermodel relation and the SZS Success Ontology value
`ModelExtending` (`MEX`) introduced in Geoff Sutcliffe, Alexander Steen, Pascal Fontaine,
and Lydia Kondylidou, *"The TPTP Format for Interpretations"* (`arXiv:2406.06108`,
Section 1 `main.tex:114-120`, Section 2.3 `main.tex:375-385`, and Section 2.4
`main.tex:391-410`), built directly on Mathlib's `FirstOrder.Language` carriers.

## Main definitions

- `Papers.arxiv_2406_06108.IsCountermodel`: a structure modeling axioms `Ax` while falsifying
  conjecture `C`.
- `Papers.arxiv_2406_06108.ModelExtending`: the SZS `MEX` relation between an `L`-theory `Ax`
  and an `L'`-theory `C` along a language map `φ : L →ᴸ L'`: both theories are satisfiable and
  every model of `C` restricts to a model of `Ax`.
- `Papers.arxiv_2406_06108.skolem1Axioms`: the Skolemization axioms over Mathlib's
  `FirstOrder.Language.skolem₁`.

## Main results

- `Papers.arxiv_2406_06108.isCountermodel_iff_model_union_not` and
  `not_models_iff_exists_countermodel`: countermodels of `(Ax, C)` are precisely models of
  `Ax ∪ {C.not}`, and non-entailment is equivalent to countermodel existence (`main.tex:114-120`,
  `393-394`).
- `Papers.arxiv_2406_06108.modelExtending_iff_entails`: `MEX` holds iff both `Ax` and `C` are
  satisfiable and `C` semantically entails `φ.onTheory Ax` (`main.tex:378-380`).
- `Papers.arxiv_2406_06108.modelExtending_add_consequences`: adding logical consequences to a
  satisfiable theory yields a `ModelExtending` transformation (`main.tex:384-385`).
- `Papers.arxiv_2406_06108.modelExtending_skolem1`: Skolemization of a satisfiable theory
  yields a `ModelExtending` transformation (`main.tex:384`).
- `Papers.arxiv_2406_06108.modelExtending_of_interp_entails`: any satisfiable
  interpretation-theory entailing `Φ` stands in the `MEX` relation with `Φ` (`main.tex:400-403`).
- `Papers.arxiv_2406_06108.szs_modelExtending_nonvacuity`: unconditional non-degenerate witness
  on a two-element binary-relation structure.
-/

public section

namespace Papers.arxiv_2406_06108

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section Countermodel

universe u v w

variable {L : Language.{u, v}}

/-- An `L`-structure `M` is a countermodel for conjecture `C` under axioms `Ax` if `M` models
`Ax` and falsifies `C` (`main.tex:116-120`). -/
def IsCountermodel (Ax : L.Theory) (C : L.Sentence) (M : Type w) [L.Structure M] : Prop :=
  M ⊨ Ax ∧ ¬ (M ⊨ C)

/-- A structure is a countermodel for `(Ax, C)` iff it models `Ax ∪ {C.not}`
(`main.tex:393-394`). -/
theorem isCountermodel_iff_model_union_not (Ax : L.Theory) (C : L.Sentence)
    (M : Type w) [L.Structure M] :
    IsCountermodel Ax C M ↔ M ⊨ (Ax ∪ {C.not}) := by
  rw [IsCountermodel, Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_not]

/-- A nonempty countermodel witnesses that `C` is not semantically entailed by `Ax`
(`main.tex:114-120`). -/
theorem not_models_of_isCountermodel {Ax : L.Theory} {C : L.Sentence}
    {M : Type w} [Nonempty M] [L.Structure M] (h : IsCountermodel Ax C M) :
    ¬ (Ax ⊨ᵇ C) := by
  have : M ⊨ Ax := h.1
  intro hent
  exact h.2 (hent.realize_sentence M)

/-- Non-entailment is equivalent to the existence of a nonempty countermodel (`main.tex:114-120`,
`main.tex:393-394`). -/
theorem not_models_iff_exists_countermodel (Ax : L.Theory) (C : L.Sentence) :
    ¬ (Ax ⊨ᵇ C) ↔
      ∃ (M : Type (max u v)) (_ : L.Structure M), Nonempty M ∧ IsCountermodel Ax C M := by
  rw [Theory.models_iff_not_satisfiable, not_not]
  constructor
  · rintro ⟨M⟩
    exact ⟨M, M.struc, inferInstance,
      (isCountermodel_iff_model_union_not Ax C M).2 M.is_model⟩
  · rintro ⟨M, _, _, hcm⟩
    have : M ⊨ (Ax ∪ {C.not}) := (isCountermodel_iff_model_union_not Ax C M).1 hcm
    exact Theory.Model.isSatisfiable M

end Countermodel

section ModelExtending

universe u v u' v' u'' v'' w

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- The SZS Success Ontology relation `ModelExtending` (`MEX`) (`main.tex:375-385`):
both `Ax` and `C` are satisfiable, and every model of `C` is a conservative expansion
(along `φ : L →ᴸ L'`) of a model of `Ax`. -/
def ModelExtending (φ : L →ᴸ L') (Ax : L.Theory) (C : L'.Theory) : Prop :=
  Ax.IsSatisfiable ∧ C.IsSatisfiable ∧
    ∀ M : Theory.ModelType.{u', v', max u' v'} C, @Theory.Model L M (φ.reduct M) Ax

/-- `ModelExtending φ Ax C` holds iff `Ax` and `C` are satisfiable and every axiom of `Ax`
(translated along `φ`) is semantically entailed by `C` (`main.tex:378-380`). -/
theorem modelExtending_iff_entails (φ : L →ᴸ L') (Ax : L.Theory) (C : L'.Theory) :
    ModelExtending φ Ax C ↔
      Ax.IsSatisfiable ∧ C.IsSatisfiable ∧ ∀ ψ ∈ Ax, C ⊨ᵇ φ.onSentence ψ := by
  constructor
  · rintro ⟨hAx, hC, hred⟩
    refine ⟨hAx, hC, fun ψ hψ => Theory.models_sentence_iff.2 fun M => ?_⟩
    let _ : L.Structure M := φ.reduct M
    have _ : M ⊨ Ax := hred M
    have _ : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
    exact (LHom.realize_onSentence M φ ψ).2 (Theory.realize_sentence_of_mem Ax hψ)
  · rintro ⟨hAx, hC, hent⟩
    refine ⟨hAx, hC, fun M => ?_⟩
    let _ : L.Structure M := φ.reduct M
    have _ : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
    exact (Theory.model_iff Ax).2 fun ψ hψ =>
      (LHom.realize_onSentence M φ ψ).1 ((Theory.models_sentence_iff.1 (hent ψ hψ)) M)

/-- Under `ModelExtending φ Ax C`, every nonempty `L'`-model `M` of `C` in any universe has its
`φ`-reduct modeling `Ax` ("all models of C are models of Ax", `main.tex:379-380`). -/
theorem ModelExtending.reduct_models {φ : L →ᴸ L'} {Ax : L.Theory} {C : L'.Theory}
    (h : ModelExtending φ Ax C) (M : Type w) [Nonempty M] [L'.Structure M] [M ⊨ C] :
    @Theory.Model L M (φ.reduct M) Ax := by
  have hent := (modelExtending_iff_entails φ Ax C).1 h
  let _ : L.Structure M := φ.reduct M
  have _ : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
  exact (Theory.model_iff Ax).2 fun ψ hψ =>
    (LHom.realize_onSentence M φ ψ).1 ((hent.2.2 ψ hψ).realize_sentence M)

/-- Under `ModelExtending φ Ax C`, every nonempty `L'`-model of `C` models `φ.onTheory Ax`. -/
theorem ModelExtending.models_onTheory {φ : L →ᴸ L'} {Ax : L.Theory} {C : L'.Theory}
    (h : ModelExtending φ Ax C) (M : Type w) [Nonempty M] [L'.Structure M] [M ⊨ C] :
    M ⊨ φ.onTheory Ax := by
  let _ : L.Structure M := φ.reduct M
  have _ : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
  have _ : M ⊨ Ax := h.reduct_models M
  exact (φ.onTheory_model Ax).2 inferInstance

/-- Reflexivity of `ModelExtending` for any satisfiable theory. -/
theorem ModelExtending.refl {Ax : L.Theory} (hAx : Ax.IsSatisfiable) :
    ModelExtending (LHom.id L) Ax Ax := by
  rw [modelExtending_iff_entails]
  refine ⟨hAx, hAx, fun ψ hψ => Theory.models_sentence_iff.2 fun M => ?_⟩
  exact (LHom.realize_onSentence M (LHom.id L) ψ).2 (Theory.realize_sentence_of_mem Ax hψ)

/-- Transitivity of `ModelExtending` along composed language maps. -/
theorem ModelExtending.comp {φ : L →ᴸ L'} {χ : L' →ᴸ L''}
    {Ax : L.Theory} {B : L'.Theory} {C : L''.Theory}
    (h₁ : ModelExtending φ Ax B) (h₂ : ModelExtending χ B C) :
    ModelExtending (χ.comp φ) Ax C := by
  rw [modelExtending_iff_entails]
  refine ⟨h₁.1, h₂.2.1, fun ψ hψ => Theory.models_sentence_iff.2 fun M => ?_⟩
  let _ : L'.Structure M := χ.reduct M
  have _ : M ⊨ B := h₂.reduct_models M
  have _ : χ.IsExpansionOn M := χ.isExpansionOn_reduct M
  let _ : L.Structure M := φ.reduct M
  have _ : M ⊨ Ax := h₁.reduct_models M
  have _ : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
  have _ : (χ.comp φ).IsExpansionOn M :=
    ⟨fun f x => by simp [LHom.comp, LHom.map_onFunction],
      fun R x => by simp [LHom.comp, LHom.map_onRelation]⟩
  exact (LHom.realize_onSentence M (χ.comp φ) ψ).2 (Theory.realize_sentence_of_mem Ax hψ)

/-- Adding logical consequences of a satisfiable theory yields a `ModelExtending` transformation
(`main.tex:384-385`). -/
theorem modelExtending_add_consequences {Ax Γ : L.Theory}
    (hAx : Ax.IsSatisfiable) (hΓ : ∀ γ ∈ Γ, Ax ⊨ᵇ γ) :
    ModelExtending (LHom.id L) Ax (Ax ∪ Γ) := by
  have hsat : (Ax ∪ Γ).IsSatisfiable := by
    obtain ⟨M⟩ := hAx
    have hMΓ : M ⊨ Γ := (Theory.model_iff Γ).2 fun γ hγ => (hΓ γ hγ).realize_sentence M
    have _ : M ⊨ Ax ∪ Γ := M.is_model.union hMΓ
    exact Theory.Model.isSatisfiable M
  rw [modelExtending_iff_entails]
  refine ⟨hAx, hsat, fun ψ hψ => Theory.models_sentence_iff.2 fun M => ?_⟩
  have hmem : ψ ∈ Ax ∪ Γ := Set.subset_union_left hψ
  exact (LHom.realize_onSentence M (LHom.id L) ψ).2 (Theory.realize_sentence_of_mem (Ax ∪ Γ) hmem)

/-- If a satisfiable interpretation-theory `I` over an expanded language entails every problem
sentence in `Φ`, then `ModelExtending φ Φ I` holds: the models of `I` are conservative extensions
of a subset of the models of `Φ` (`main.tex:400-403`). -/
theorem modelExtending_of_interp_entails {φ : L →ᴸ L'} {Φ : L.Theory} {I : L'.Theory}
    (hI : I.IsSatisfiable) (hent : ∀ ψ ∈ Φ, I ⊨ᵇ φ.onSentence ψ) :
    ModelExtending φ Φ I := by
  have hΦ : Φ.IsSatisfiable := by
    obtain ⟨M⟩ := hI
    let _ : L.Structure M := φ.reduct M
    have _ : φ.IsExpansionOn M := φ.isExpansionOn_reduct M
    have _ : M ⊨ Φ := (Theory.model_iff Φ).2 fun ψ hψ =>
      (LHom.realize_onSentence M φ ψ).1 ((hent ψ hψ).realize_sentence M)
    exact Theory.Model.isSatisfiable M
  exact (modelExtending_iff_entails φ Φ I).2 ⟨hΦ, hI, hent⟩

end ModelExtending

section Skolemization

universe u v w

variable (L : Language.{u, v})

/-- Substitution sending the last bound variable `Fin.last n` to the Skolem term
`f_ψ(x_0, ..., x_{n-1})` in `L.sum L.skolem₁`. -/
private def skolemSubst {n : ℕ} (ψ : L.BoundedFormula Empty (n + 1)) :
    Empty ⊕ Fin (n + 1) → (L.sum L.skolem₁).Term (Empty ⊕ Fin n)
  | Sum.inl e => Empty.elim e
  | Sum.inr i =>
    Fin.lastCases
      (Term.func (LHom.sumInr.onFunction ψ) (fun j => Term.var (Sum.inr j)))
      (fun j => Term.var (Sum.inr j))
      i

/-- The first-order Skolemization axiom for `ψ : L.BoundedFormula Empty (n + 1)`:
`∀ x_0 ... x_{n-1}, (∃ y, ψ(x, y)) → ψ(x, f_ψ(x))`. -/
noncomputable def skolem1Axiom {n : ℕ} (ψ : L.BoundedFormula Empty (n + 1)) :
    (L.sum L.skolem₁).Sentence :=
  let ψ' := (LHom.sumInl : L →ᴸ L.sum L.skolem₁).onBoundedFormula ψ
  (ψ'.ex.toFormula.imp (ψ'.toFormula.subst (skolemSubst L ψ))).iAlls (Fin n)

/-- The set of all first-order Skolemization axioms for `L` in `L.sum L.skolem₁`. -/
def skolem1Axioms : (L.sum L.skolem₁).Theory :=
  { φ | ∃ (n : ℕ) (ψ : L.BoundedFormula Empty (n + 1)), φ = skolem1Axiom L ψ }

/-- Realization characterization of a single Skolem axiom in any `L.sum L.skolem₁`-structure. -/
theorem realize_skolem1Axiom {M : Type w} [(L.sum L.skolem₁).Structure M]
    {n : ℕ} (ψ : L.BoundedFormula Empty (n + 1)) :
    M ⊨ skolem1Axiom L ψ ↔
      ∀ xs : Fin n → M,
        (∃ a : M, ((LHom.sumInl : L →ᴸ L.sum L.skolem₁).onBoundedFormula ψ).Realize
          default (Fin.snoc xs a)) →
        ((LHom.sumInl : L →ᴸ L.sum L.skolem₁).onBoundedFormula ψ).Realize default
          (Fin.snoc xs
            (funMap ((LHom.sumInr : L.skolem₁ →ᴸ L.sum L.skolem₁).onFunction ψ) xs)) := by
  let ψ' := (LHom.sumInl : L →ᴸ L.sum L.skolem₁).onBoundedFormula ψ
  change Formula.Realize
    ((ψ'.ex.toFormula.imp (ψ'.toFormula.subst (skolemSubst L ψ))).iAlls (Fin n)) default ↔ _
  rw [Formula.realize_iAlls]
  refine forall_congr' fun xs => ?_
  rw [Formula.realize_imp, BoundedFormula.realize_toFormula, BoundedFormula.realize_ex,
    Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
    BoundedFormula.realize_toFormula]
  have hsnoc :
      (fun i : Fin (n + 1) =>
        (skolemSubst L ψ (Sum.inr i)).realize (fun a => Sum.elim (default : Empty → M) xs a)) =
      Fin.snoc xs (funMap ((LHom.sumInr : L.skolem₁ →ᴸ L.sum L.skolem₁).onFunction ψ) xs) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [skolemSubst, Term.realize_func, Term.realize_var, Fin.snoc_last]
    · intro j
      simp [skolemSubst, Term.realize_var, Fin.snoc_castSucc]
  have hdef :
      (fun e : Empty =>
        (skolemSubst L ψ (Sum.inl e)).realize (fun a => Sum.elim (default : Empty → M) xs a)) =
      (default : Empty → M) := by
    funext e; exact Empty.elim e
  have hdef0 : ((fun a => Sum.elim (default : Empty → M) xs a) ∘ Sum.inl) =
      (default : Empty → M) := by
    funext e; exact Empty.elim e
  have hxs0 : ((fun a => Sum.elim (default : Empty → M) xs a) ∘ Sum.inr) = xs := by
    funext i; rfl
  simp only [hdef0, hxs0, Function.comp_def, hdef, hsnoc]
  rfl

/-- Any nonempty `L`-structure expanded with Mathlib's `L.skolem₁Structure` models
`skolem1Axioms L`. -/
theorem model_skolem1Axioms (M : Type w) [Nonempty M] [L.Structure M] :
    M ⊨ skolem1Axioms L := by
  refine (Theory.model_iff (skolem1Axioms L)).2 fun φ hφ => ?_
  rcases hφ with ⟨n, ψ, rfl⟩
  rw [realize_skolem1Axiom]
  intro xs ⟨a, ha⟩
  rw [LHom.realize_onBoundedFormula] at ha ⊢
  exact Classical.epsilon_spec (p := fun y => ψ.Realize default (Fin.snoc xs y)) ⟨a, ha⟩

/-- Skolemization of a satisfiable theory `Ax` via `L.skolem₁` is a `ModelExtending` (`MEX`)
transformation (`main.tex:384`). -/
theorem modelExtending_skolem1 {Ax : L.Theory} (hAx : Ax.IsSatisfiable) :
    ModelExtending (LHom.sumInl : L →ᴸ L.sum L.skolem₁) Ax
      ((LHom.sumInl : L →ᴸ L.sum L.skolem₁).onTheory Ax ∪ skolem1Axioms L) := by
  have hsat :
      ((LHom.sumInl : L →ᴸ L.sum L.skolem₁).onTheory Ax ∪ skolem1Axioms L).IsSatisfiable := by
    obtain ⟨M⟩ := hAx
    have hM1 : M ⊨ (LHom.sumInl : L →ᴸ L.sum L.skolem₁).onTheory Ax :=
      (LHom.onTheory_model _ _).2 M.is_model
    have hM2 : M ⊨ skolem1Axioms L := model_skolem1Axioms L M
    have _ : M ⊨ (LHom.sumInl : L →ᴸ L.sum L.skolem₁).onTheory Ax ∪ skolem1Axioms L :=
      hM1.union hM2
    exact Theory.Model.isSatisfiable M
  rw [modelExtending_iff_entails]
  refine ⟨hAx, hsat, fun ψ hψ => ?_⟩
  exact Theory.models_sentence_of_mem (Set.subset_union_left ⟨ψ, hψ, rfl⟩)

end Skolemization

section NonVacuity

private noncomputable def binRelLang : Language.{0, 0} where
  Functions := fun _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

private noncomputable def binRelSym : binRelLang.Relations 2 := ()

@[instance_reducible]
private noncomputable def twoElemReflexive : binRelLang.Structure Bool where
  funMap := fun f => Empty.elim f
  RelMap := fun {n} r v =>
    match n, r with
    | 2, () => v 0 = v 1

private noncomputable def reflAxiom : binRelLang.Sentence :=
  binRelSym.reflexive

private noncomputable def universalConj : binRelLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all (binRelSym.boundedFormula₂ (&0) (&1)))

/-- Unconditional non-degenerate witness on a two-element binary-relation structure:
`IsCountermodel`, `ModelExtending` (both by adding consequences and by `skolem1` Skolemization)
are jointly inhabited on a genuine nontrivial structure. -/
theorem szs_modelExtending_nonvacuity :
    ∃ (L : Language.{0, 0}) (_ : L.Structure Bool) (Ax : L.Theory) (C : L.Sentence),
      IsCountermodel Ax C Bool ∧
      ¬ (Ax ⊨ᵇ C) ∧
      ModelExtending (LHom.id L) Ax (Ax ∪ Ax) ∧
      ModelExtending (LHom.sumInl : L →ᴸ L.sum L.skolem₁) Ax
        ((LHom.sumInl : L →ᴸ L.sum L.skolem₁).onTheory Ax ∪ skolem1Axioms L) := by
  let _ : binRelLang.Structure Bool := twoElemReflexive
  have hmod : Bool ⊨ ({reflAxiom} : binRelLang.Theory) := by
    rw [Theory.model_singleton_iff, reflAxiom, Relations.realize_reflexive]
    exact ⟨fun _ => rfl⟩
  have hnot : ¬ (Bool ⊨ universalConj) := by
    intro h
    rw [universalConj, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at h
    have h1 := h false
    rw [BoundedFormula.realize_all] at h1
    have h2 := h1 true
    rw [BoundedFormula.realize_rel₂] at h2
    have h3 : RelMap binRelSym ![false, true] := by
      simpa [Fin.snoc] using h2
    exact Bool.false_ne_true h3
  have hsat : ({reflAxiom} : binRelLang.Theory).IsSatisfiable := Theory.Model.isSatisfiable Bool
  refine ⟨binRelLang, twoElemReflexive, {reflAxiom}, universalConj, ⟨hmod, hnot⟩,
    not_models_of_isCountermodel (M := Bool) ⟨hmod, hnot⟩, ?_,
    modelExtending_skolem1 binRelLang hsat⟩
  exact modelExtending_add_consequences hsat fun γ hγ => Theory.models_sentence_of_mem hγ

end NonVacuity

end Papers.arxiv_2406_06108
