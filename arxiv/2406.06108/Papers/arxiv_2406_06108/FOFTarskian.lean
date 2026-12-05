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

public import Papers.arxiv_2406_06108.SZSModelExtending

/-!
# Untyped Finite Tarskian Interpretations (FOF)

This module formalizes the TPTP format for untyped finite Tarskian interpretations (FOF)
from Geoff Sutcliffe, Alexander Steen, Pascal Fontaine, and Lydia Kondylidou,
*"The TPTP Format for Interpretations"* (`arXiv:2406.06108`, Section 2.4 `main.tex:420-510`,
Section 3.1 `main.tex:558-592`, Section 3.5 `main.tex:788-840`, and Section 3.6
`main.tex:842-852`).

## Main definitions

- `Papers.arxiv_2406_06108.fofDomainCoverage`: domain enumeration sentence
  `∀ X, ⋁_{d ∈ D} (X = c_d)`.
- `Papers.arxiv_2406_06108.fofDomainDistinctness`: `$distinct` theory `distinctConstantsTheory`.
- `Papers.arxiv_2406_06108.fofFunctionMappings`,
  `Papers.arxiv_2406_06108.fofPredicateMappings`: function equalities and predicate literals.
- `Papers.arxiv_2406_06108.fofInterpretationTheory`: complete FOF interpretation-formula theory.
- `Papers.arxiv_2406_06108.fofCoarseSentence`, `fofMediumTheory`, `fofFineTheory`: coarse-,
  medium-, and fine-grained TPTP representations (`main.tex:788-840`).

## Main results

- `Papers.arxiv_2406_06108.fofInterpretationTheory_equiv`: categoricity up to `L[[D]]`- and
  `L`-isomorphism.
- `Papers.arxiv_2406_06108.fofInterpretationTheory_isComplete`: completeness of FOF
  interpretation-formulae.
- `Papers.arxiv_2406_06108.fof_eval_proved_iff` and
  `Papers.arxiv_2406_06108.fof_eval_disproved_iff`: soundness and completeness of theorem-proving
  formula evaluation (`main.tex:436-444`).
- `Papers.arxiv_2406_06108.fof_verification_sound_and_complete`: soundness and completeness of
  AGMV-style model verification for FOF (`main.tex:491-496`).
- `Papers.arxiv_2406_06108.fof_coarse_iff_interpretationTheory`,
  `fof_medium_eq_interpretationTheory`, `fof_fine_eq_interpretationTheory`: equivalence across
  coarse, medium, and fine splitting (`main.tex:788-840`).
- `Papers.arxiv_2406_06108.fof_compaction_equiv`: equivalence of universally quantified
  compaction and explicit finite enumeration (`main.tex:842-852`).
- `Papers.arxiv_2406_06108.fof_grade_example_witness`: non-degenerate 4-element witness
  modeled on `main.tex:569-589`.
-/

public section

namespace Papers.arxiv_2406_06108

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section FOFDefs

universe u v w

variable (L : Language.{u, v}) (D : Type w)

/-- Domain coverage sentence `∀ X, ⋁_{d ∈ D} (X = c_d)` (`main.tex:566-569`). -/
noncomputable def fofDomainCoverage [Finite D] : L[[D]].Sentence :=
  BoundedFormula.all
    (BoundedFormula.iSup fun d : D =>
      (Term.var (Sum.inr (0 : Fin 1)) : L[[D]].Term (Empty ⊕ Fin 1)).bdEqual (L.con d).term)

/-- Domain distinctness theory (`$distinct`, `main.tex:570-575`). -/
def fofDomainDistinctness : L[[D]].Theory :=
  L.distinctConstantsTheory (Set.univ : Set D)

/-- Domain specification combining coverage and distinctness (`main.tex:564-576`). -/
noncomputable def fofDomainSpec [Finite D] : L[[D]].Theory :=
  {fofDomainCoverage L D} ∪ fofDomainDistinctness L D

/-- Function mapping equality `f(c_{a_1}, ..., c_{a_n}) = c_{f^D(a_1, ..., a_n)}`
(`main.tex:578-581`). -/
def fofFuncEq [L.Structure D] {n : ℕ} (f : L.Functions n) (a : Fin n → D) : L[[D]].Sentence :=
  (Term.func ((L.lhomWithConstants D).onFunction f)
    (fun i => (L.con (a i)).term)).equal (L.con (funMap f a)).term

/-- All function mapping equalities for a single function symbol `f` (fine-grained split,
`main.tex:816-829`). -/
def fofSingleFuncMapping [L.Structure D] {n : ℕ} (f : L.Functions n) : L[[D]].Theory :=
  { φ | ∃ a : Fin n → D, φ = fofFuncEq L D f a }

/-- Complete set of function mapping equalities (`main.tex:578-581`). -/
def fofFunctionMappings [L.Structure D] : L[[D]].Theory :=
  { φ | ∃ (n : ℕ) (f : L.Functions n) (a : Fin n → D), φ = fofFuncEq L D f a }

/-- Predicate mapping literal `R(c_{a_1}, ..., c_{a_n})` or `¬ R(c_{a_1}, ..., c_{a_n})`
(`main.tex:582-589`). -/
noncomputable def fofPredLit [L.Structure D] {n : ℕ} (R : L.Relations n) (a : Fin n → D) :
    L[[D]].Sentence :=
  let _ := Classical.dec (RelMap R a)
  let atom : L[[D]].Sentence :=
    ((L.lhomWithConstants D).onRelation R).formula (fun i => (L.con (a i)).term)
  if RelMap R a then atom else atom.not

/-- All predicate mapping literals for a single relation symbol `R` (fine-grained split,
`main.tex:816-829`). -/
def fofSinglePredMapping [L.Structure D] {n : ℕ} (R : L.Relations n) : L[[D]].Theory :=
  { φ | ∃ a : Fin n → D, φ = fofPredLit L D R a }

/-- Complete set of predicate mapping literals (`main.tex:582-589`). -/
def fofPredicateMappings [L.Structure D] : L[[D]].Theory :=
  { φ | ∃ (n : ℕ) (R : L.Relations n) (a : Fin n → D), φ = fofPredLit L D R a }

/-- Complete FOF Tarskian interpretation-formula theory (`main.tex:558-592`). -/
noncomputable def fofInterpretationTheory [Finite D] [L.Structure D] : L[[D]].Theory :=
  fofDomainSpec L D ∪ fofFunctionMappings L D ∪ fofPredicateMappings L D

/-- Medium-grained split separating `interpretation-domains` from `interpretation-mappings`
(`main.tex:798-814`). -/
noncomputable def fofMediumTheory [Finite D] [L.Structure D] : L[[D]].Theory :=
  fofDomainSpec L D ∪ (fofFunctionMappings L D ∪ fofPredicateMappings L D)

/-- Fine-grained split with one theory per symbol (`main.tex:816-830`). -/
noncomputable def fofFineTheory [Finite D] [L.Structure D] : L[[D]].Theory :=
  fofDomainSpec L D ∪
    (⋃ s : Σ n, L.Functions n, fofSingleFuncMapping L D s.2) ∪
    (⋃ s : Σ n, L.Relations n, fofSinglePredMapping L D s.2)

/-- Single-sentence distinctness conjunction for finite `D`. -/
noncomputable def fofDistinctSentence [Finite D] : L[[D]].Sentence :=
  Formula.iInf fun p : { p : D × D // p.1 ≠ p.2 } =>
    ((L.con p.1.1).term.equal (L.con p.1.2).term).not

/-- Single-sentence function mapping conjunction for a finite signature and finite `D`. -/
noncomputable def fofFuncsSentence [Finite D] [L.Structure D]
    [Finite (Σ n, L.Functions n)] : L[[D]].Sentence :=
  Formula.iInf fun s : Σ n, L.Functions n =>
    Formula.iInf fun a : Fin s.1 → D => fofFuncEq L D s.2 a

/-- Single-sentence predicate mapping conjunction for a finite signature and finite `D`. -/
noncomputable def fofPredsSentence [Finite D] [L.Structure D]
    [Finite (Σ n, L.Relations n)] : L[[D]].Sentence :=
  Formula.iInf fun s : Σ n, L.Relations n =>
    Formula.iInf fun a : Fin s.1 → D => fofPredLit L D s.2 a

/-- Coarse-grained single conjoined FOF interpretation-formula (`main.tex:516-525`,
`main.tex:558-592`). -/
noncomputable def fofCoarseSentence [Finite D] [L.Structure D]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] : L[[D]].Sentence :=
  fofDomainCoverage L D ⊓ fofDistinctSentence L D ⊓
    fofFuncsSentence L D ⊓ fofPredsSentence L D

end FOFDefs

section FOFSemantics

universe u v w w'

variable {L : Language.{u, v}} {D : Type w} {M : Type w'}

/-- Realization of `fofDomainCoverage`: domain constants surject onto `M`. -/
theorem realize_fofDomainCoverage [Finite D] [L[[D]].Structure M] :
    M ⊨ fofDomainCoverage L D ↔ Function.Surjective (fun d : D => (L.con d : M)) := by
  simp only [fofDomainCoverage, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual, Term.realize_var,
    Term.realize_constants, Sum.elim_inr]
  exact forall_congr' fun x => exists_congr fun d => eq_comm

/-- Realization of `fofDomainDistinctness`: domain constants inject into `M`. -/
theorem model_fofDomainDistinctness [L[[D]].Structure M] :
    M ⊨ fofDomainDistinctness L D ↔ Function.Injective (fun d : D => (L.con d : M)) := by
  rw [fofDomainDistinctness, L.model_distinctConstantsTheory, Set.injOn_univ]

/-- Realization of `fofDomainSpec`: domain constants form a bijection `D ≃ M`. -/
theorem model_fofDomainSpec [Finite D] [L[[D]].Structure M] :
    M ⊨ fofDomainSpec L D ↔ Function.Bijective (fun d : D => (L.con d : M)) := by
  rw [fofDomainSpec, Theory.model_union_iff, Theory.model_singleton_iff,
    realize_fofDomainCoverage, model_fofDomainDistinctness, Function.Bijective, and_comm]

/-- Realization of a single function mapping equality. -/
theorem realize_fofFuncEq [L.Structure D] [L[[D]].Structure M]
    {n : ℕ} (f : L.Functions n) (a : Fin n → D) :
    M ⊨ fofFuncEq L D f a ↔
      @funMap L[[D]] M _ n ((L.lhomWithConstants D).onFunction f)
        (fun i => (L.con (a i) : M)) = (L.con (funMap f a) : M) := by
  rw [fofFuncEq, Sentence.Realize, Formula.realize_equal, Term.realize_func,
    Term.realize_constants]
  simp only [Term.realize_constants]

/-- Realization of a single predicate mapping literal. -/
theorem realize_fofPredLit [L.Structure D] [L[[D]].Structure M]
    {n : ℕ} (R : L.Relations n) (a : Fin n → D) :
    M ⊨ fofPredLit L D R a ↔
      (@RelMap L[[D]] M _ n ((L.lhomWithConstants D).onRelation R)
        (fun i => (L.con (a i) : M)) ↔ RelMap R a) := by
  classical
  unfold fofPredLit
  by_cases hR : RelMap R a
  · simp only [hR, ↓reduceIte, iff_true]
    rw [Sentence.Realize, Formula.realize_rel]
    simp only [Term.realize_constants]
  · simp only [hR, ↓reduceIte, iff_false]
    rw [Sentence.Realize, Formula.realize_not, Formula.realize_rel]
    simp only [Term.realize_constants]

/-- Realization of all function mappings. -/
theorem model_fofFunctionMappings [L.Structure D] [L[[D]].Structure M] :
    M ⊨ fofFunctionMappings L D ↔
      ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → D),
        @funMap L[[D]] M _ n ((L.lhomWithConstants D).onFunction f)
          (fun i => (L.con (a i) : M)) = (L.con (funMap f a) : M) := by
  rw [Theory.model_iff]
  constructor
  · intro h n f a
    exact (realize_fofFuncEq f a).1 (h _ ⟨n, f, a, rfl⟩)
  · rintro h φ ⟨n, f, a, rfl⟩
    exact (realize_fofFuncEq f a).2 (h f a)

/-- Realization of all predicate mappings. -/
theorem model_fofPredicateMappings [L.Structure D] [L[[D]].Structure M] :
    M ⊨ fofPredicateMappings L D ↔
      ∀ {n : ℕ} (R : L.Relations n) (a : Fin n → D),
        @RelMap L[[D]] M _ n ((L.lhomWithConstants D).onRelation R)
          (fun i => (L.con (a i) : M)) ↔ RelMap R a := by
  rw [Theory.model_iff]
  constructor
  · intro h n R a
    exact (realize_fofPredLit R a).1 (h _ ⟨n, R, a, rfl⟩)
  · rintro h φ ⟨n, R, a, rfl⟩
    exact (realize_fofPredLit R a).2 (h R a)

/-- The canonical expansion of `D` to `L[[D]]` (where each constant `c_d` denotes `d`) models
`fofInterpretationTheory L D` (`main.tex:558-592`). -/
theorem fofInterpretationTheory_canonical_model [Finite D] [L.Structure D] :
    D ⊨ fofInterpretationTheory L D := by
  rw [fofInterpretationTheory, Theory.model_union_iff, Theory.model_union_iff,
    model_fofDomainSpec, model_fofFunctionMappings, model_fofPredicateMappings]
  have hcon : ∀ d : D, (L.con d : D) = d := fun _ => rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [hcon]
    exact Function.bijective_id
  · intro n f a
    simp only [hcon]
    exact (L.lhomWithConstants D).map_onFunction f a
  · intro n R a
    simp only [hcon]
    exact Iff.of_eq ((L.lhomWithConstants D).map_onRelation R a)

/-- Every finite nonempty `L`-structure produces a satisfiable FOF interpretation-formula theory
(Model Verification Step 3, `main.tex:475`). -/
theorem fofInterpretationTheory_isSatisfiable [Finite D] [Nonempty D] [L.Structure D] :
    (fofInterpretationTheory L D).IsSatisfiable := by
  have _ : D ⊨ fofInterpretationTheory L D := fofInterpretationTheory_canonical_model
  exact Theory.Model.isSatisfiable D

/-- Categoricity of FOF interpretation-formulae: every `L[[D]]`-model `M` of
`fofInterpretationTheory L D` is isomorphic to `D` as an `L[[D]]`-structure via `d ↦ c_d^M`. -/
noncomputable def fofInterpretationTheory_equiv_withConstants
    [Finite D] [L.Structure D] [L[[D]].Structure M]
    (hM : M ⊨ fofInterpretationTheory L D) :
    D ≃[L[[D]]] M := by
  rw [fofInterpretationTheory, Theory.model_union_iff, Theory.model_union_iff,
    model_fofDomainSpec, model_fofFunctionMappings, model_fofPredicateMappings] at hM
  rcases hM with ⟨⟨hbij, hfun⟩, hrel⟩
  let e : D ≃ M := Equiv.ofBijective (fun d : D => (L.con d : M)) hbij
  refine ⟨e, ?_, ?_⟩
  · intro n f x
    cases f with
    | inl f =>
      exact (hfun f x).symm
    | inr c =>
      cases n with
      | zero =>
        let d : D := c
        change (L.con d : M) = @funMap L[[D]] M _ 0 (Sum.inr d : L[[D]].Functions 0) (e ∘ x)
        rw [Unique.eq_default (e ∘ x)]
        rfl
      | succ n =>
        exact isEmptyElim c
  · intro n R x
    cases R with
    | inl R =>
      exact hrel R x
    | inr r =>
      exact isEmptyElim r

/-- Categoricity of the `L`-reduct: every `L[[D]]`-model `M` of `fofInterpretationTheory L D`
has its `L`-reduct isomorphic to `D` (`main.tex:494-496`). -/
noncomputable def fofInterpretationTheory_equiv
    [Finite D] [L.Structure D] [L[[D]].Structure M]
    (hM : M ⊨ fofInterpretationTheory L D) :
    @Language.Equiv L D M _ ((L.lhomWithConstants D).reduct M) := by
  let _ : L.Structure M := (L.lhomWithConstants D).reduct M
  have _ : (L.lhomWithConstants D).IsExpansionOn M := (L.lhomWithConstants D).isExpansionOn_reduct M
  let e := fofInterpretationTheory_equiv_withConstants hM
  refine ⟨e.toEquiv, ?_, ?_⟩
  · intro n f x
    have hf := e.map_fun' ((L.lhomWithConstants D).onFunction f) x
    simpa [lhomWithConstants] using hf
  · intro n R x
    have hR := e.map_rel' ((L.lhomWithConstants D).onRelation R) x
    simpa [lhomWithConstants] using hR

/-- `fofInterpretationTheory L D` is a complete first-order theory in `L[[D]]`. -/
theorem fofInterpretationTheory_isComplete [Finite D] [Nonempty D] [L.Structure D] :
    (fofInterpretationTheory L D).IsComplete := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨fofInterpretationTheory_isSatisfiable, fun M₁ M₂ => ?_⟩
  let e₁ : D ≃[L[[D]]] M₁ := fofInterpretationTheory_equiv_withConstants M₁.is_model
  let e₂ : D ≃[L[[D]]] M₂ := fofInterpretationTheory_equiv_withConstants M₂.is_model
  exact StrongHomClass.elementarilyEquivalent (e₂.comp e₁.symm)

/-- Soundness and completeness of formula evaluation via theorem proving for FOF Tarskian
interpretation-formulae: a sentence `ψ` is entailed by `fofInterpretationTheory L D` iff `ψ` is
true in `D` (`main.tex:436-439`). -/
theorem fof_eval_proved_iff [Finite D] [Nonempty D] [L.Structure D] (ψ : L.Sentence) :
    (fofInterpretationTheory L D ⊨ᵇ (L.lhomWithConstants D).onSentence ψ) ↔ D ⊨ ψ := by
  have hcomp : (fofInterpretationTheory L D).IsComplete := fofInterpretationTheory_isComplete
  have _ : D ⊨ fofInterpretationTheory L D := fofInterpretationTheory_canonical_model
  rw [← hcomp.realize_sentence_iff ((L.lhomWithConstants D).onSentence ψ) D]
  exact LHom.realize_onSentence D (L.lhomWithConstants D) ψ

/-- Soundness and completeness of formula refutation via theorem proving for FOF Tarskian
interpretation-formulae: `¬ ψ` is entailed by `fofInterpretationTheory L D` iff `ψ` is false in `D`
(`main.tex:440-441`). -/
theorem fof_eval_disproved_iff [Finite D] [Nonempty D] [L.Structure D] (ψ : L.Sentence) :
    (fofInterpretationTheory L D ⊨ᵇ ((L.lhomWithConstants D).onSentence ψ).not) ↔ ¬ (D ⊨ ψ) := by
  have hcomp : (fofInterpretationTheory L D).IsComplete := fofInterpretationTheory_isComplete
  rw [hcomp.models_not_iff, fof_eval_proved_iff]

/-- Soundness and completeness of AGMV-style model verification for FOF finite Tarskian
interpretations: proving all problem formulae `Φ` from `fofInterpretationTheory L D` is
equivalent to `D` being a model of `Φ` (`main.tex:491-496`). -/
theorem fof_verification_sound_and_complete [Finite D] [Nonempty D] [L.Structure D]
    (Φ : L.Theory) :
    (∀ φ ∈ Φ, fofInterpretationTheory L D ⊨ᵇ (L.lhomWithConstants D).onSentence φ) ↔ D ⊨ Φ := by
  rw [Theory.model_iff]
  exact forall₂_congr fun φ _ => fof_eval_proved_iff φ

/-- If `D` models `Φ`, then `fofInterpretationTheory L D` is a `ModelExtending` (`MEX`)
representation of `Φ` (`main.tex:400-403`). -/
theorem fof_interpretation_modelExtending [Finite D] [Nonempty D] [L.Structure D]
    {Φ : L.Theory} (hD : D ⊨ Φ) :
    ModelExtending (L.lhomWithConstants D) Φ (fofInterpretationTheory L D) :=
  modelExtending_of_interp_entails fofInterpretationTheory_isSatisfiable
    ((fof_verification_sound_and_complete Φ).2 hD)

end FOFSemantics

section FOFSplittingAndCompaction

universe u v w w'

variable {L : Language.{u, v}} {D : Type w} {M : Type w'}

/-- Medium-grained splitting yields the exact same theory as `fofInterpretationTheory`
(`main.tex:798-814`). -/
theorem fof_medium_eq_interpretationTheory [Finite D] [L.Structure D] :
    fofMediumTheory L D = fofInterpretationTheory L D := by
  simp [fofMediumTheory, fofInterpretationTheory, Set.union_assoc]

/-- Fine-grained per-symbol splitting yields the exact same theory as `fofInterpretationTheory`
(`main.tex:816-830`). -/
theorem fof_fine_eq_interpretationTheory [Finite D] [L.Structure D] :
    fofFineTheory L D = fofInterpretationTheory L D := by
  ext φ
  simp only [fofFineTheory, fofInterpretationTheory, Set.mem_union, Set.mem_iUnion,
    fofSingleFuncMapping, fofSinglePredMapping, fofFunctionMappings, fofPredicateMappings,
    Set.mem_ofPred_eq, Sigma.exists]

/-- Coarse-grained single conjoined interpretation-formula has the exact same models as
`fofInterpretationTheory L D` (`main.tex:516-525`, `main.tex:788-840`). -/
theorem fof_coarse_iff_interpretationTheory [Finite D] [L.Structure D]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    [L[[D]].Structure M] :
    M ⊨ fofCoarseSentence L D ↔ M ⊨ fofInterpretationTheory L D := by
  rw [fofCoarseSentence, Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf,
    fofInterpretationTheory, Theory.model_union_iff, Theory.model_union_iff,
    fofDomainSpec, Theory.model_union_iff, Theory.model_singleton_iff,
    model_fofDomainDistinctness, model_fofFunctionMappings, model_fofPredicateMappings]
  have hdist : M ⊨ fofDistinctSentence L D ↔
      Function.Injective (fun d : D => (L.con d : M)) := by
    simp only [fofDistinctSentence, Sentence.Realize, Formula.realize_iInf, Formula.realize_not,
      Formula.realize_equal, Term.realize_constants, Subtype.forall, Prod.forall]
    constructor
    · intro h d₁ d₂ heq
      by_contra hne
      exact h d₁ d₂ hne heq
    · intro hinj d₁ d₂ hne heq
      exact hne (hinj heq)
  have hfun : M ⊨ fofFuncsSentence L D ↔
      ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → D),
        @funMap L[[D]] M _ n ((L.lhomWithConstants D).onFunction f)
          (fun i => (L.con (a i) : M)) = (L.con (funMap f a) : M) := by
    simp only [fofFuncsSentence, Sentence.Realize, Formula.realize_iInf, Sigma.forall]
    exact forall₂_congr fun _ f => forall_congr' fun a => realize_fofFuncEq f a
  have hpred : M ⊨ fofPredsSentence L D ↔
      ∀ {n : ℕ} (R : L.Relations n) (a : Fin n → D),
        @RelMap L[[D]] M _ n ((L.lhomWithConstants D).onRelation R)
          (fun i => (L.con (a i) : M)) ↔ RelMap R a := by
    simp only [fofPredsSentence, Sentence.Realize, Formula.realize_iInf, Sigma.forall]
    exact forall₂_congr fun _ R => forall_congr' fun a => realize_fofPredLit R a
  rw [hdist, hfun, hpred, and_assoc]

/-- Substitution grounding a `k`-variable formula at a tuple of domain constants `a : Fin k → D`. -/
private def groundSubst {k : ℕ} (a : Fin k → D) : Empty ⊕ Fin k → L[[D]].Term Empty
  | Sum.inl e => Empty.elim e
  | Sum.inr i => (L.con (a i)).term

/-- Explicit finite enumeration of a `k`-ary property `ψ` over all tuples of domain constants. -/
noncomputable def fofEnumeratedMapping [Finite D] {k : ℕ}
    (ψ : L[[D]].BoundedFormula Empty k) : L[[D]].Sentence :=
  Formula.iInf fun a : Fin k → D => ψ.toFormula.subst (groundSubst a)

/-- Compaction by universal quantification (`main.tex:842-852`): in any structure satisfying
`fofDomainCoverage L D`, universally quantifying a `k`-ary mapping formula `ψ` is equivalent
to enumerating `ψ` over all `k`-tuples of domain constants. -/
theorem fof_compaction_equiv [Finite D] [L[[D]].Structure M]
    (hcov : M ⊨ fofDomainCoverage L D) {k : ℕ} (ψ : L[[D]].BoundedFormula Empty k) :
    M ⊨ ψ.alls ↔ M ⊨ fofEnumeratedMapping (L := L) (D := D) ψ := by
  have hsurj : Function.Surjective (fun d : D => (L.con d : M)) :=
    realize_fofDomainCoverage.1 hcov
  have henum : M ⊨ fofEnumeratedMapping (L := L) (D := D) ψ ↔
      ∀ a : Fin k → D, ψ.Realize default (fun i => (L.con (a i) : M)) := by
    rw [fofEnumeratedMapping, Sentence.Realize, Formula.realize_iInf]
    refine forall_congr' fun a => ?_
    rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
      BoundedFormula.realize_toFormula]
    have h1 : (fun e : Empty => (groundSubst (L := L) a (Sum.inl e)).realize default) =
        (default : Empty → M) := by
      funext e; exact Empty.elim e
    have h2 : (fun i : Fin k => (groundSubst (L := L) a (Sum.inr i)).realize default) =
        fun i => (L.con (a i) : M) := by
      funext i; simp [groundSubst, Term.realize_constants]
    simp only [Function.comp_def, h1, h2]
  rw [henum, Sentence.Realize, BoundedFormula.realize_alls]
  constructor
  · intro hall a
    exact hall (fun i => (L.con (a i) : M))
  · intro hground xs
    choose a ha using fun i => hsurj (xs i)
    have hxs : (fun i => (L.con (a i) : M)) = xs := funext ha
    simpa [hxs] using hground a

end FOFSplittingAndCompaction

section FOFWitness

/-- Domain elements for the FOF grading example (`main.tex:569-589`). -/
inductive FOFGradeDom : Type
  | a
  | f
  | john
  | gotA
  deriving DecidableEq

instance : Fintype FOFGradeDom where
  elems := {.a, .f, .john, .gotA}
  complete := fun x => by cases x <;> simp

instance : Nonempty FOFGradeDom := ⟨.john⟩

/-- Signature with unary `grade_of` and binary `created_equal` (`main.tex:581-589`). -/
@[expose] def fofGradeLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The 4-element FOF Tarskian structure from `main.tex:569-589`. -/
@[instance_reducible] def fofGradeStructure : fofGradeLang.Structure FOFGradeDom where
  funMap := fun {n} fn v =>
    match n, fn with
    | 1, () =>
      match v 0 with
      | .john => .f
      | .f => .a
      | .a => .a
      | .gotA => .a
  RelMap := fun {n} r v =>
    match n, r with
    | 2, () => (v 0 = .john ∧ v 1 = .gotA) ∨ v 0 = v 1

/-- Unconditional non-degenerate 4-element FOF witness modeled on `main.tex:569-589`:
the structure satisfies its full interpretation-formulae, entails true problem sentences,
refutes false ones, and yields a `ModelExtending` transformation. -/
theorem fof_grade_example_witness :
    let _ : fofGradeLang.Structure FOFGradeDom := fofGradeStructure
    let gradeOf : fofGradeLang.Functions 1 := ()
    let createdEq : fofGradeLang.Relations 2 := ()
    let exDiffGrade : fofGradeLang.Sentence :=
      BoundedFormula.ex
        (BoundedFormula.not
          ((Term.func gradeOf ![Term.var (Sum.inr 0)]).bdEqual (Term.var (Sum.inr 0))))
    let allCreatedEq : fofGradeLang.Sentence :=
      BoundedFormula.all (BoundedFormula.all (createdEq.boundedFormula₂ (&0) (&1)))
    FOFGradeDom ⊨ fofInterpretationTheory fofGradeLang FOFGradeDom ∧
      (fofInterpretationTheory fofGradeLang FOFGradeDom ⊨ᵇ
        (fofGradeLang.lhomWithConstants FOFGradeDom).onSentence exDiffGrade) ∧
      (fofInterpretationTheory fofGradeLang FOFGradeDom ⊨ᵇ
        ((fofGradeLang.lhomWithConstants FOFGradeDom).onSentence allCreatedEq).not) ∧
      ModelExtending (fofGradeLang.lhomWithConstants FOFGradeDom) {exDiffGrade}
        (fofInterpretationTheory fofGradeLang FOFGradeDom) := by
  let _ : fofGradeLang.Structure FOFGradeDom := fofGradeStructure
  let gradeOf : fofGradeLang.Functions 1 := ()
  let createdEq : fofGradeLang.Relations 2 := ()
  let exDiffGrade : fofGradeLang.Sentence :=
    BoundedFormula.ex
      (BoundedFormula.not
        ((Term.func gradeOf ![Term.var (Sum.inr 0)]).bdEqual (Term.var (Sum.inr 0))))
  let allCreatedEq : fofGradeLang.Sentence :=
    BoundedFormula.all (BoundedFormula.all (createdEq.boundedFormula₂ (&0) (&1)))
  have hex : FOFGradeDom ⊨ exDiffGrade := by
    simp only [exDiffGrade, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_func,
      Term.realize_var, Sum.elim_inr]
    refine ⟨.john, ?_⟩
    change FOFGradeDom.f ≠ FOFGradeDom.john
    decide
  have hnotall : ¬ (FOFGradeDom ⊨ allCreatedEq) := by
    intro h
    dsimp only [allCreatedEq] at h
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at h
    have h1 := h .a
    rw [BoundedFormula.realize_all] at h1
    have h2 := h1 .john
    rw [BoundedFormula.realize_rel₂] at h2
    have h3 : RelMap createdEq ![FOFGradeDom.a, FOFGradeDom.john] := by
      simpa [Fin.snoc] using h2
    change (FOFGradeDom.a = .john ∧ FOFGradeDom.john = .gotA) ∨
      FOFGradeDom.a = FOFGradeDom.john at h3
    rcases h3 with ⟨h3, _⟩ | h3 <;> cases h3
  refine ⟨fofInterpretationTheory_canonical_model,
    (fof_eval_proved_iff exDiffGrade).2 hex,
    (fof_eval_disproved_iff allCreatedEq).2 hnotall,
    fof_interpretation_modelExtending (Theory.model_singleton_iff.2 hex)⟩

end FOFWitness

end Papers.arxiv_2406_06108
