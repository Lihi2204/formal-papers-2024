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
# Herbrand Interpretations, HI-Formulae, and Saturations

This module formalizes Herbrand interpretations, HI-formulae, and saturations from
Geoff Sutcliffe, Alexander Steen, Pascal Fontaine, and Lydia Kondylidou,
*"The TPTP Format for Interpretations"* (`arXiv:2406.06108`, Section 2.2 `main.tex:273-309`,
Section 2.4.1 `main.tex:445-457`, and Section 3.7 `main.tex:854-869`).

## Main definitions

- `Papers.arxiv_2406_06108.HerbrandUniverse`: the ground term algebra `L.Term Empty`.
- `Papers.arxiv_2406_06108.IsHerbrandStructure`: a first-order structure over the Herbrand
  universe `HerbrandUniverse L` whose function symbols act as term constructors
  (`main.tex:273-276`).
- `Papers.arxiv_2406_06108.herbrandStructureOfPred`: constructs a Herbrand structure from any
  predicate assignment on the Herbrand base.
- `Papers.arxiv_2406_06108.HerbrandModels`: the set of Herbrand models induced by a set of
  HI-formulae (`main.tex:277`).
- `Papers.arxiv_2406_06108.IsSaturationOf`: a sound saturation extending a clause/formula set
  by entailed formulae (`main.tex:301-305`).

## Main results

- `Papers.arxiv_2406_06108.herbrand_realize_closedTerm`: every closed term denotes itself in a
  Herbrand interpretation.
- `Papers.arxiv_2406_06108.herbrandModels_empty`: the empty set of formulae induces all
  Herbrand interpretations (`main.tex:280-281`).
- `Papers.arxiv_2406_06108.herbrandModels_eq_of_isSaturationOf`: a saturation determines the
  exact same set of Herbrand models as the original formulae (`main.tex:304-305`).
- `Papers.arxiv_2406_06108.hi_eval_proved_true_in_all_herbrand` and
  `Papers.arxiv_2406_06108.hi_eval_disproved_false_in_some_herbrand`: soundness of
  theorem-proving evaluation for HI-formulae (`main.tex:451-454`).
- `Papers.arxiv_2406_06108.hi_disproved_without_herbrand_model_counterexample`: sharpness
  showing that under first-order equality, a satisfiable theory can lack Herbrand models, so the
  existential clause at `main.tex:453-454` requires `(HerbrandModels H).Nonempty`.
- `Papers.arxiv_2406_06108.herbrand_saturation_nonvacuity`: unconditional non-degenerate
  infinite Herbrand universe witness.
-/

public section

namespace Papers.arxiv_2406_06108

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section HerbrandDefs

universe u v

variable (L : Language.{u, v})

/-- The Herbrand universe of a first-order language `L`: the type of ground (closed) terms
`L.Term Empty` (`main.tex:274`). -/
abbrev HerbrandUniverse : Type u := L.Term Empty

/-- A Herbrand interpretation is a Tarskian structure whose domain is the Herbrand universe
`HerbrandUniverse L` and whose function symbols act as syntactic term constructors
(`main.tex:273-276`). -/
def IsHerbrandStructure (S : L.Structure (HerbrandUniverse L)) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → HerbrandUniverse L),
    @funMap L (HerbrandUniverse L) S n f ts = Term.func f ts

/-- Constructs a Herbrand interpretation directly from an assignment of predicates on the
Herbrand base (`main.tex:275-276`). -/
@[instance_reducible]
def herbrandStructureOfPred
    (P : ∀ {n : ℕ}, L.Relations n → (Fin n → HerbrandUniverse L) → Prop) :
    L.Structure (HerbrandUniverse L) where
  funMap := fun f ts => Term.func f ts
  RelMap := fun R ts => P R ts

/-- Any structure built via `herbrandStructureOfPred` is a Herbrand structure. -/
theorem isHerbrandStructure_ofPred
    (P : ∀ {n : ℕ}, L.Relations n → (Fin n → HerbrandUniverse L) → Prop) :
    IsHerbrandStructure L (herbrandStructureOfPred L P) :=
  fun _ _ => rfl

/-- The set of Herbrand models induced by a set of HI-formulae `T` (`main.tex:277`). -/
def HerbrandModels {L : Language.{u, v}} (T : L.Theory) :
    Set (L.Structure (HerbrandUniverse L)) :=
  { S | IsHerbrandStructure L S ∧ @Theory.Model L (HerbrandUniverse L) S T }

/-- A theory `S` is a (sound) saturation of `C` if it extends `C` and every formula in `S` is
semantically entailed by `C` (`main.tex:301-305`). -/
def IsSaturationOf {L : Language.{u, v}} (C S : L.Theory) : Prop :=
  C ⊆ S ∧ ∀ φ ∈ S, C ⊨ᵇ φ

end HerbrandDefs

section HerbrandTheorems

universe u v

variable {L : Language.{u, v}}

/-- In any Herbrand interpretation, every closed term evaluates to itself. -/
theorem herbrand_realize_closedTerm {S : L.Structure (HerbrandUniverse L)}
    (hH : IsHerbrandStructure L S) (t : HerbrandUniverse L) :
    @Term.realize L (HerbrandUniverse L) S Empty default t = t := by
  let _ : L.Structure (HerbrandUniverse L) := S
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rw [Term.realize_func, hH]
    congr 1
    funext i
    exact ih i

/-- An empty set of formulae induces all Herbrand interpretations (`main.tex:280-281`). -/
theorem herbrandModels_empty (L : Language.{u, v}) :
    HerbrandModels (∅ : L.Theory) = { S | IsHerbrandStructure L S } := by
  ext S
  simp only [HerbrandModels, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  let _ : L.Structure (HerbrandUniverse L) := S
  exact Language.model_empty

/-- Monotonicity: adding formulae shrinks the induced set of Herbrand models. -/
theorem herbrandModels_antitone {T₁ T₂ : L.Theory} (h : T₁ ⊆ T₂) :
    HerbrandModels T₂ ⊆ HerbrandModels T₁ := by
  rintro S ⟨hH, hM⟩
  let _ : L.Structure (HerbrandUniverse L) := S
  exact ⟨hH, hM.mono h⟩

/-- Every saturation `S` of `C` determines the exact same set of Herbrand models as `C`
(`main.tex:304-305`). -/
theorem herbrandModels_eq_of_isSaturationOf (hne : Nonempty (HerbrandUniverse L))
    {C S : L.Theory} (hsat : IsSaturationOf C S) :
    HerbrandModels S = HerbrandModels C := by
  refine Set.Subset.antisymm (herbrandModels_antitone hsat.1) ?_
  rintro M ⟨hH, hMC⟩
  let _ : L.Structure (HerbrandUniverse L) := M
  have _ : HerbrandUniverse L ⊨ C := hMC
  refine ⟨hH, (Theory.model_iff S).2 fun φ hφ => ?_⟩
  exact (hsat.2 φ hφ).realize_sentence (HerbrandUniverse L)

/-- Any saturation `S` of a satisfiable clause set `C` is a `ModelExtending` (`MEX`)
transformation (`main.tex:384-385`, `main.tex:304-305`). -/
theorem modelExtending_of_isSaturationOf {C S : L.Theory}
    (hC : C.IsSatisfiable) (hsat : IsSaturationOf C S) :
    ModelExtending (LHom.id L) C S := by
  have hS_eq : C ∪ S = S := Set.union_eq_right.2 hsat.1
  rw [← hS_eq]
  exact modelExtending_add_consequences hC hsat.2

/-- HI-formulae positive evaluation (`main.tex:451-452`): if `ψ` can be proved from HI-formulae
`H`, then `ψ` is true in all Herbrand interpretations determined by `H`. -/
theorem hi_eval_proved_true_in_all_herbrand (hne : Nonempty (HerbrandUniverse L))
    {H : L.Theory} {ψ : L.Sentence} (hprov : H ⊨ᵇ ψ) :
    ∀ S ∈ HerbrandModels H, @Sentence.Realize L (HerbrandUniverse L) S ψ := by
  rintro S ⟨_, hMH⟩
  let _ : L.Structure (HerbrandUniverse L) := S
  have _ : HerbrandUniverse L ⊨ H := hMH
  exact hprov.realize_sentence (HerbrandUniverse L)

/-- HI-formulae negative evaluation (universal form): if `¬ ψ` can be proved from `H`, then `ψ`
is false in every Herbrand interpretation determined by `H`. -/
theorem hi_eval_disproved_false_in_all_herbrand (hne : Nonempty (HerbrandUniverse L))
    {H : L.Theory} {ψ : L.Sentence} (hdis : H ⊨ᵇ ψ.not) :
    ∀ S ∈ HerbrandModels H, ¬ @Sentence.Realize L (HerbrandUniverse L) S ψ := by
  intro S hS
  let _ : L.Structure (HerbrandUniverse L) := S
  exact (Sentence.realize_not (HerbrandUniverse L)).1
    (hi_eval_proved_true_in_all_herbrand hne hdis S hS)

/-- HI-formulae negative evaluation (`main.tex:453-454`): if `H` determines at least one Herbrand
interpretation and `ψ` can be disproved from `H`, then `ψ` is false in some Herbrand
interpretation determined by `H`. -/
theorem hi_eval_disproved_false_in_some_herbrand (hneU : Nonempty (HerbrandUniverse L))
    {H : L.Theory} {ψ : L.Sentence}
    (hneM : (HerbrandModels H).Nonempty) (hdis : H ⊨ᵇ ψ.not) :
    ∃ S ∈ HerbrandModels H, ¬ @Sentence.Realize L (HerbrandUniverse L) S ψ := by
  obtain ⟨S, hS⟩ := hneM
  exact ⟨S, hS, hi_eval_disproved_false_in_all_herbrand hneU hdis S hS⟩

/-- Soundness of HI-formulae model verification (`main.tex:445-457`): if every problem sentence
in `Φ` is entailed by `H`, then every Herbrand model of `H` is a Herbrand model of `Φ`. -/
theorem hi_verification_sound (hne : Nonempty (HerbrandUniverse L)) {H Φ : L.Theory}
    (hent : ∀ φ ∈ Φ, H ⊨ᵇ φ) :
    HerbrandModels H ⊆ HerbrandModels Φ := by
  rintro S hS
  refine ⟨hS.1, ?_⟩
  let _ : L.Structure (HerbrandUniverse L) := S
  exact (Theory.model_iff Φ).2 fun φ hφ =>
    hi_eval_proved_true_in_all_herbrand hne (hent φ hφ) S hS

end HerbrandTheorems

section SharpnessAndWitness

/-- Language with a single constant symbol `c` (used to demonstrate equality-induced absence of
Herbrand models). -/
@[expose] def oneConstLang : Language.{0, 0} := Language.constantsOn Unit

private lemma oneConst_closedTerm_eq (t : HerbrandUniverse oneConstLang) :
    t = Term.func (L := oneConstLang) (l := 0) () finZeroElim := by
  cases t with
  | var e => exact Empty.elim e
  | func f ts =>
    rename_i n
    cases n with
    | zero =>
      cases f
      congr 1
      funext i
      exact i.elim0
    | succ n =>
      exact PEmpty.elim f

/-- Sharpness of the nonemptiness hypothesis `(HerbrandModels H).Nonempty` for `main.tex:453-454`:
under first-order logic with equality, there exists a satisfiable theory `H` over a language with
a nonempty Herbrand universe (`oneConstLang`) and a sentence `ψ` disproved from `H` (`H ⊨ᵇ ψ.not`)
such that `HerbrandModels H = ∅`, hence no Herbrand model of `H` falsifies `ψ`. -/
theorem hi_disproved_without_herbrand_model_counterexample :
    let c : oneConstLang.Constants := ()
    let allEqC : oneConstLang.Sentence :=
      BoundedFormula.all ((Term.var (Sum.inr (0 : Fin 1))).bdEqual c.term)
    let H : oneConstLang.Theory := {allEqC.not}
    Nonempty (HerbrandUniverse oneConstLang) ∧
      H.IsSatisfiable ∧
      (H ⊨ᵇ allEqC.not) ∧
      HerbrandModels H = ∅ ∧
      ¬ ∃ S ∈ HerbrandModels H,
          ¬ @Sentence.Realize oneConstLang (HerbrandUniverse oneConstLang) S allEqC := by
  let c : oneConstLang.Constants := ()
  let allEqC : oneConstLang.Sentence :=
    BoundedFormula.all ((Term.var (Sum.inr (0 : Fin 1))).bdEqual c.term)
  let H : oneConstLang.Theory := {allEqC.not}
  have hneTerm : Nonempty (HerbrandUniverse oneConstLang) := ⟨c.term⟩
  have hsat : H.IsSatisfiable := by
    let _ : oneConstLang.Structure Bool := constantsOn.structure fun _ => false
    have hmod : Bool ⊨ H := by
      rw [Theory.model_singleton_iff, Sentence.realize_not]
      intro hall
      have htrue := hall true
      simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Term.realize_constants,
        Sum.elim_inr] at htrue
      exact Bool.false_ne_true htrue.symm
    exact Theory.Model.isSatisfiable Bool
  have hdis : H ⊨ᵇ allEqC.not := Theory.models_sentence_of_mem (Set.mem_singleton _)
  have hempty : HerbrandModels H = ∅ := by
    ext S
    simp only [HerbrandModels, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hH hmod
    let _ : oneConstLang.Structure (HerbrandUniverse oneConstLang) := S
    have hnot : ¬ (HerbrandUniverse oneConstLang ⊨ allEqC) :=
      (Sentence.realize_not _).1 ((Theory.model_singleton_iff).1 hmod)
    apply hnot
    intro t
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Term.realize_constants,
      Sum.elim_inr]
    have ht := oneConst_closedTerm_eq t
    have hc :
        (c : HerbrandUniverse oneConstLang) =
          Term.func (L := oneConstLang) (l := 0) c finZeroElim := by
      refine (hH c default).trans ?_
      congr 1
    simpa [Fin.snoc] using ht.trans hc.symm
  refine ⟨hneTerm, hsat, hdis, hempty, ?_⟩
  rw [hempty]
  simp

/-- Language with a constant `zero`, unary function `succ`, and unary predicate `even`. -/
@[expose] def peanoHerbrandLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ => Empty
  Relations
    | 1 => Unit
    | _ => Empty

private def termDepth : HerbrandUniverse peanoHerbrandLang → ℕ
  | Term.var e => Empty.elim e
  | Term.func (l := 0) () _ => 0
  | Term.func (l := 1) () ts => termDepth (ts 0) + 1
  | Term.func (l := _ + 2) f _ => Empty.elim f

/-- Unconditional non-degenerate witness on an infinite Herbrand universe (`zero`, `succ`, `even`):
exhibits a Herbrand model, a strict saturation preserving `HerbrandModels`, and positive
HI-formula evaluation. -/
theorem herbrand_saturation_nonvacuity :
    let zero : peanoHerbrandLang.Constants := ()
    let succFn : peanoHerbrandLang.Functions 1 := ()
    let evenRel : peanoHerbrandLang.Relations 1 := ()
    let evenZero : peanoHerbrandLang.Sentence := evenRel.formula₁ zero.term
    let stepTerm : peanoHerbrandLang.Term (Empty ⊕ Fin 1) :=
      succFn.apply₁ (succFn.apply₁ (&0))
    let evenStep : peanoHerbrandLang.Sentence :=
      BoundedFormula.all
        ((evenRel.boundedFormula₁ (&0)).imp (evenRel.boundedFormula₁ stepTerm))
    let twoTerm : peanoHerbrandLang.Term Empty :=
      succFn.apply₁ (succFn.apply₁ zero.term)
    let evenTwo : peanoHerbrandLang.Sentence := evenRel.formula₁ twoTerm
    let C : peanoHerbrandLang.Theory := {evenZero, evenStep}
    let S : peanoHerbrandLang.Theory := {evenZero, evenStep, evenTwo}
    Nonempty (HerbrandUniverse peanoHerbrandLang) ∧
      IsSaturationOf C S ∧
      HerbrandModels S = HerbrandModels C ∧
      (HerbrandModels C).Nonempty ∧
      ∀ M ∈ HerbrandModels C,
        @Sentence.Realize peanoHerbrandLang (HerbrandUniverse peanoHerbrandLang) M evenTwo := by
  let zero : peanoHerbrandLang.Constants := ()
  let succFn : peanoHerbrandLang.Functions 1 := ()
  let evenRel : peanoHerbrandLang.Relations 1 := ()
  let evenZero : peanoHerbrandLang.Sentence := evenRel.formula₁ zero.term
  let stepTerm : peanoHerbrandLang.Term (Empty ⊕ Fin 1) :=
    succFn.apply₁ (succFn.apply₁ (&0))
  let evenStep : peanoHerbrandLang.Sentence :=
    BoundedFormula.all
      ((evenRel.boundedFormula₁ (&0)).imp (evenRel.boundedFormula₁ stepTerm))
  let twoTerm : peanoHerbrandLang.Term Empty :=
    succFn.apply₁ (succFn.apply₁ zero.term)
  let evenTwo : peanoHerbrandLang.Sentence := evenRel.formula₁ twoTerm
  let C : peanoHerbrandLang.Theory := {evenZero, evenStep}
  let S : peanoHerbrandLang.Theory := {evenZero, evenStep, evenTwo}
  have hne : Nonempty (HerbrandUniverse peanoHerbrandLang) := ⟨zero.term⟩
  have hentTwo : C ⊨ᵇ evenTwo := by
    rw [Theory.models_sentence_iff]
    intro M
    have h0 : M ⊨ evenZero := Theory.realize_sentence_of_mem C (by simp [C])
    have hstep : M ⊨ evenStep := Theory.realize_sentence_of_mem C (by simp [C])
    have h0' : RelMap evenRel ![(zero : M)] := by
      simpa [evenZero, Sentence.Realize, Formula.realize_rel₁, Term.realize_constants] using h0
    have hstep' := hstep (zero : M)
    dsimp only [stepTerm] at hstep'
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel₁,
      Term.realize_functions_apply₁] at hstep'
    have hvar : Term.realize (Sum.elim (default : Empty → M) (Fin.snoc default (zero : M)))
        ((&0 : peanoHerbrandLang.Term (Empty ⊕ Fin 1))) = (zero : M) := rfl
    rw [hvar] at hstep'
    have h2 : RelMap evenRel ![funMap succFn ![funMap succFn ![(zero : M)] ] ] := hstep' h0'
    simpa [evenTwo, twoTerm, Sentence.Realize, Formula.realize_rel₁,
      Term.realize_functions_apply₁, Term.realize_constants] using h2
  have hsat : IsSaturationOf C S := by
    refine ⟨?_, ?_⟩
    · intro φ hφ
      simp only [C, S, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ ⊢
      rcases hφ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · intro φ hφ
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact Theory.models_sentence_of_mem (by simp [C])
      · exact Theory.models_sentence_of_mem (by simp [C])
      · exact hentTwo
  have hMod : herbrandStructureOfPred peanoHerbrandLang
      (fun {n} r ts => match n, r with | 1, () => Even (termDepth (ts 0))) ∈
      HerbrandModels C := by
    refine ⟨isHerbrandStructure_ofPred _ _, ?_⟩
    let _ : peanoHerbrandLang.Structure (HerbrandUniverse peanoHerbrandLang) :=
      herbrandStructureOfPred peanoHerbrandLang
        (fun {n} r ts => match n, r with | 1, () => Even (termDepth (ts 0)))
    refine (Theory.model_iff C).2 fun φ hφ => ?_
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl
    · simp only [evenZero, Sentence.Realize, Formula.realize_rel₁, Term.realize_constants]
      change Even (termDepth (Term.func (L := peanoHerbrandLang) (l := 0) () default))
      exact ⟨0, rfl⟩
    · intro t ht
      dsimp only [stepTerm] at ht ⊢
      simp only [BoundedFormula.realize_rel₁, Term.realize_functions_apply₁] at ht ⊢
      change Even (termDepth t) at ht
      change Even (termDepth t + 1 + 1)
      rcases ht with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  refine ⟨hne, hsat, herbrandModels_eq_of_isSaturationOf hne hsat, ⟨_, hMod⟩,
    hi_eval_proved_true_in_all_herbrand hne hentTwo⟩

end SharpnessAndWitness

end Papers.arxiv_2406_06108
