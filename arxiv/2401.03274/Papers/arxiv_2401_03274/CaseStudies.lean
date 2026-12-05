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

public import Papers.arxiv_2401_03274.Defs

/-!
# Section 3 Case Studies: Definability and Consequence Properties of Three-Valued Logics

Formalizes the definability, expressive-incompleteness, paraconsistency, tautology-coincidence,
consequence-separation, and functional-completeness results in Section 3 (`CaseStudies.tex`) of
Greati, Greco, Marcelino, Palmigiano, and Rivieccio (`arXiv:2401.03274v1`), stated directly on
the canonical `logicMatrix` carriers from `Defs.lean`:

1. **`Ł3`** (`CaseStudies.tex`, lines 361–381): `lukOplus`, `lukOdot`,
   `lukOplus_and_lukOdot_identities`, `lukDisj_and_lukConj_interdefinable`,
   `lukImp_not_definable_in_negConjDisj`.
2. **`K`** (`CaseStudies.tex`, lines 411–417, 536–545): `skFragToSK`, `skFragToLuk`,
   `strongKleene_coincides_with_lukasiewicz_negConjDisj`, `kleeImp_eq_lukDisj_lukNeg`,
   `strongKleene_no_theorems`.
3. **`LP`, `LP^→`, and `PK`** (`CaseStudies.tex`, lines 564–736): `evalClassicalBool`,
   `classicalSetFmlaRel`, `lpToPwk`, `lp_tautologies_iff_classical`,
   `lpImp_tautologies_strict_subset_classical`, `pwk_tautologies_iff_classical`,
   `lp_materialImp_fails_modusPonens`, `lp_add_modusPonens_collapses_to_classical`,
   `lp_no_binary_deduction_connective`, `lpImp_modusPonens_and_deduction_not_explosive`,
   `pwk_restricted_modusPonens`, `lp_and_pwk_paraconsistent_and_incomparable`.
4. **`J3` vs. `Ł3`** (`CaseStudies.tex`, lines 1028–1069): `j3Or`, `j3ImpDerived`, `j3Iff`,
   `j3Consis`, `j3ConsisTerm`, `j3_derived_connectives_and_consistency`,
   `lukasiewicz_j3_interdefinable_and_distinct`.
5. **`G3` and `P3`** (`CaseStudies.tex`, lines 1105–1195):
   `godel_and_post_connective_identities`, `post_functionally_complete`.

## Source correspondence

- `CaseStudies.tex` (`arXiv:2401.03274v1`), lines 358–1229.

## Formalization notes

See `Papers/arxiv_2401_03274/README.md` (`## Formalization Notes`) and `Errata.lean` for
Pałasińska's `L8` (`CaseStudies.tex`, lines 1224–1228); none in lines 358–1223.
-/

public section

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Łukasiewicz Logic `Ł3` -/

/-- Łukasiewicz multiplicative disjunction `x ⊕ y := ¬_Ł3 x →_Ł3 y` (`CaseStudies.tex`,
lines 361–365). -/
def lukOplus (x y : Fin 3) : Fin 3 := lukImp (lukNeg x) y

@[simp, grind =]
theorem lukOplus_apply (x y : Fin 3) : lukOplus x y = lukImp (lukNeg x) y := by rfl

/-- Łukasiewicz multiplicative conjunction `x ⊙ y := ¬_Ł3 (x →_Ł3 ¬_Ł3 y)` (`CaseStudies.tex`,
lines 361–365). -/
def lukOdot (x y : Fin 3) : Fin 3 := lukNeg (lukImp x (lukNeg y))

@[simp, grind =]
theorem lukOdot_apply (x y : Fin 3) : lukOdot x y = lukNeg (lukImp x (lukNeg y)) := by rfl

/-- Interdefinability identities for `lukOplus` and `lukOdot`: `x →_Ł3 y = ¬x ⊕ y`,
`x ⊙ y = ¬(¬x ⊕ ¬y)`, and `x ⊕ y = ¬(¬x ⊙ ¬y)` (`CaseStudies.tex`, lines 361–365, 378). -/
theorem lukOplus_and_lukOdot_identities (x y : Fin 3) :
    lukImp x y = lukOplus (lukNeg x) y ∧
      lukOdot x y = lukNeg (lukOplus (lukNeg x) (lukNeg y)) ∧
      lukOplus x y = lukNeg (lukOdot (lukNeg x) (lukNeg y)) := by
  simp only [lukOplus_apply, lukOdot_apply, lukNeg_involutive, and_self]

/-- In `Ł3`, `φ ∨_max ψ = (φ →_Ł3 ψ) →_Ł3 ψ` and `φ ∧_min ψ = ¬_Ł3 (¬_Ł3 φ ∨_max ¬_Ł3 ψ)`
(`CaseStudies.tex`, lines 373–376). -/
theorem lukDisj_and_lukConj_interdefinable (x y : Fin 3) :
    lukDisj x y = lukImp (lukImp x y) y ∧
      lukConj x y = lukNeg (lukDisj (lukNeg x) (lukNeg y)) := by
  fin_cases x <;> fin_cases y <;> decide

/-- Łukasiewicz implication `→_Ł3` is not definable by any term over `{¬_Ł3, ∧_min, ∨_max}`
(`CaseStudies.tex`, lines 376–381): `{valHalf}` is a subuniverse of `{¬_Ł3, ∧_min, ∨_max}`, whereas
`lukImp valHalf valHalf = valOne ≠ valHalf`. -/
theorem lukImp_not_definable_in_negConjDisj :
    ¬ ∃ φ : (logicLanguage .skNegConjDisj).Term (Fin 2),
      ∀ x y : Fin 3, φ.realize ![x, y] = lukImp x y := by
  have hclosed : ∀ ψ : (logicLanguage .skNegConjDisj).Term (Fin 2),
      ψ.realize ![valHalf, valHalf] = valHalf := by
    intro ψ
    induction ψ with
    | var i => fin_cases i <;> rfl
    | @func n f ts ih =>
      match n, f with
      | 1, f => rw [realize_func_unary, ih 0]; rcases f with ⟨s, hs⟩
                cases s with | neg => rfl | diam => nomatch hs
      | 2, f => rw [realize_func_binary, ih 0, ih 1]; rcases f with ⟨s, hs⟩
                cases s with | conj | disj => rfl | imp | bullet => nomatch hs
      | 0, e | _ + 3, e => nomatch e
  rintro ⟨φ, hφ⟩
  have h1 := hclosed φ; rw [hφ valHalf valHalf] at h1; exact absurd h1 (by decide)

/-! ### Strong Kleene Logic `K` -/

/-- Strong Kleene implication coincides with material implication `¬_Ł3 x ∨_max y`
(`CaseStudies.tex`, lines 536–539). -/
theorem kleeImp_eq_lukDisj_lukNeg (x y : Fin 3) :
    kleeImp x y = lukDisj (lukNeg x) y := rfl

/-- Strong Kleene logic `K` has no theorems (`∅ ⊬_K φ` for every formula `φ`;
`CaseStudies.tex`, line 545). -/
theorem strongKleene_no_theorems {P : Type*} (φ : (logicLanguage .strongKleene).Term P) :
    ¬ (logicMatrix .strongKleene).setFmlaRel P ∅ φ := by
  have hhalf : ∀ ψ : (logicLanguage .strongKleene).Term P,
      ψ.realize (fun _ ↦ valHalf) = valHalf := by
    intro ψ
    induction ψ with
    | var _ => rfl
    | @func n f ts ih =>
      match n, f with
      | 1, f => rw [realize_func_unary, ih 0]; rcases f with ⟨s, hs⟩
                cases s with | neg => rfl | diam => nomatch hs
      | 2, f => rw [realize_func_binary, ih 0, ih 1]; rcases f with ⟨s, hs⟩
                cases s with | conj | disj | imp => rfl | bullet => nomatch hs
      | 0, e | _ + 3, e => nomatch e
  intro hrel
  have hD := hrel (fun _ ↦ valHalf) (by simp)
  rw [hhalf φ, logicMatrix_designated, logicDesignated_strongKleene, mem_desOne_iff] at hD
  exact absurd hD (by decide)

private def embedTerm {tag₁ tag₂ : ThreeValLogicTag}
    (hu : ∀ s, hasUnarySym tag₁ s = true → hasUnarySym tag₂ s = true)
    (hb : ∀ s, hasBinarySym tag₁ s = true → hasBinarySym tag₂ s = true)
    {P : Type*} : (logicLanguage tag₁).Term P → (logicLanguage tag₂).Term P
  | .var p => .var p
  | .func (l := 1) ⟨s, hs⟩ ts => .func (l := 1) ⟨s, hu s hs⟩ fun i ↦ embedTerm hu hb (ts i)
  | .func (l := 2) ⟨s, hs⟩ ts => .func (l := 2) ⟨s, hb s hs⟩ fun i ↦ embedTerm hu hb (ts i)
  | .func (l := 0) e _ | .func (l := _ + 3) e _ => nomatch e

private theorem realize_embedTerm {tag₁ tag₂ : ThreeValLogicTag}
    (hu : ∀ s, hasUnarySym tag₁ s = true → hasUnarySym tag₂ s = true)
    (hb : ∀ s, hasBinarySym tag₁ s = true → hasBinarySym tag₂ s = true)
    (heu : ∀ s, hasUnarySym tag₁ s = true → evalUnarySym tag₂ s = evalUnarySym tag₁ s)
    (heb : ∀ s, hasBinarySym tag₁ s = true → evalBinarySym tag₂ s = evalBinarySym tag₁ s)
    {P : Type*} (φ : (logicLanguage tag₁).Term P) (v : P → Fin 3) :
    (embedTerm hu hb φ).realize v = φ.realize v := by
  induction φ with
  | var _ => rfl
  | @func n f ts ih =>
    match n, f with
    | 1, f =>
      rw [realize_func_unary]; rcases f with ⟨s, hs⟩
      change evalUnarySym tag₂ s ((embedTerm hu hb (ts 0)).realize v) = _
      rw [ih 0, heu s hs]
    | 2, f =>
      rw [realize_func_binary]; rcases f with ⟨s, hs⟩
      change evalBinarySym tag₂ s ((embedTerm hu hb (ts 0)).realize v)
        ((embedTerm hu hb (ts 1)).realize v) = _
      rw [ih 0, ih 1, heb s hs]
    | 0, e | _ + 3, e => nomatch e

private theorem embedTerm_mkUnaryTerm {tag₁ tag₂ : ThreeValLogicTag}
    (hu : ∀ s, hasUnarySym tag₁ s = true → hasUnarySym tag₂ s = true)
    (hb : ∀ s, hasBinarySym tag₁ s = true → hasBinarySym tag₂ s = true)
    {P : Type*} (s : UnarySym) (hs : hasUnarySym tag₁ s = true)
    (t : (logicLanguage tag₁).Term P) :
    embedTerm hu hb (mkUnaryTerm s hs t) = mkUnaryTerm s (hu s hs) (embedTerm hu hb t) := by
  change Term.func _ _ = Term.func _ _; congr 1; funext i; fin_cases i; rfl

private theorem embedTerm_mkBinaryTerm {tag₁ tag₂ : ThreeValLogicTag}
    (hu : ∀ s, hasUnarySym tag₁ s = true → hasUnarySym tag₂ s = true)
    (hb : ∀ s, hasBinarySym tag₁ s = true → hasBinarySym tag₂ s = true)
    {P : Type*} (s : BinarySym) (hs : hasBinarySym tag₁ s = true)
    (t₁ t₂ : (logicLanguage tag₁).Term P) :
    embedTerm hu hb (mkBinaryTerm s hs t₁ t₂) =
      mkBinaryTerm s (hb s hs) (embedTerm hu hb t₁) (embedTerm hu hb t₂) := by
  change Term.func _ _ = Term.func _ _; congr 1; funext i; fin_cases i <;> rfl

/-- Canonical signature inclusion of `{¬, ∧, ∨}` into Strong Kleene logic `K`
(`CaseStudies.tex`, lines 411–417). -/
def skFragToSK {P : Type*} :
    (logicLanguage .skNegConjDisj).Term P → (logicLanguage .strongKleene).Term P :=
  embedTerm (fun s ↦ by cases s <;> decide) (fun s ↦ by cases s <;> decide)
@[simp, grind =] theorem skFragToSK_var {P : Type*} (p : P) :
    skFragToSK (.var p) = (.var p : (logicLanguage .strongKleene).Term P) := by rfl
@[simp, grind =] theorem skFragToSK_mkUnaryTerm {P : Type*} (s : UnarySym)
    (hs : hasUnarySym .skNegConjDisj s = true) (t : (logicLanguage .skNegConjDisj).Term P) :
    skFragToSK (mkUnaryTerm s hs t) =
      mkUnaryTerm (tag := .strongKleene) s (by revert hs; cases s <;> decide)
        (skFragToSK t) := embedTerm_mkUnaryTerm _ _ s hs t
@[simp, grind =] theorem skFragToSK_mkBinaryTerm {P : Type*} (s : BinarySym)
    (hs : hasBinarySym .skNegConjDisj s = true) (t₁ t₂ : (logicLanguage .skNegConjDisj).Term P) :
    skFragToSK (mkBinaryTerm s hs t₁ t₂) =
      mkBinaryTerm (tag := .strongKleene) s (by revert hs; cases s <;> decide)
        (skFragToSK t₁) (skFragToSK t₂) := embedTerm_mkBinaryTerm _ _ s hs t₁ t₂
@[simp, grind =] theorem realize_skFragToSK {P : Type*}
    (φ : (logicLanguage .skNegConjDisj).Term P) (v : P → Fin 3) :
    (skFragToSK φ).realize v = φ.realize v :=
  realize_embedTerm _ _ (fun s _ ↦ by cases s <;> rfl) (fun s _ ↦ by cases s <;> rfl) φ v

/-- Canonical signature inclusion of `{¬, ∧, ∨}` into Łukasiewicz logic `Ł3`
(`CaseStudies.tex`, lines 411–417). -/
def skFragToLuk {P : Type*} :
    (logicLanguage .skNegConjDisj).Term P → (logicLanguage .lukasiewicz).Term P :=
  embedTerm (fun s ↦ by cases s <;> decide) (fun s ↦ by cases s <;> decide)
@[simp, grind =] theorem skFragToLuk_var {P : Type*} (p : P) :
    skFragToLuk (.var p) = (.var p : (logicLanguage .lukasiewicz).Term P) := by rfl
@[simp, grind =] theorem skFragToLuk_mkUnaryTerm {P : Type*} (s : UnarySym)
    (hs : hasUnarySym .skNegConjDisj s = true) (t : (logicLanguage .skNegConjDisj).Term P) :
    skFragToLuk (mkUnaryTerm s hs t) =
      mkUnaryTerm (tag := .lukasiewicz) s (by revert hs; cases s <;> decide)
        (skFragToLuk t) := embedTerm_mkUnaryTerm _ _ s hs t
@[simp, grind =] theorem skFragToLuk_mkBinaryTerm {P : Type*} (s : BinarySym)
    (hs : hasBinarySym .skNegConjDisj s = true) (t₁ t₂ : (logicLanguage .skNegConjDisj).Term P) :
    skFragToLuk (mkBinaryTerm s hs t₁ t₂) =
      mkBinaryTerm (tag := .lukasiewicz) s (by revert hs; cases s <;> decide)
        (skFragToLuk t₁) (skFragToLuk t₂) := embedTerm_mkBinaryTerm _ _ s hs t₁ t₂
@[simp, grind =] theorem realize_skFragToLuk {P : Type*}
    (φ : (logicLanguage .skNegConjDisj).Term P) (v : P → Fin 3) :
    (skFragToLuk φ).realize v = φ.realize v :=
  realize_embedTerm _ _ (fun s _ ↦ by cases s <;> rfl)
    (fun s hs ↦ by cases s <;> first | rfl | exact absurd hs (by decide)) φ v

/-- Strong Kleene logic `K` coincides with the `{¬, ∧, ∨}`-fragment of Łukasiewicz logic `Ł3` in
connective realizations, designated sets, term valuations, $\textsc{Set-Set}$ consequence, and
$\textsc{Set-Fmla}$ consequence (`CaseStudies.tex`, lines 411–417). -/
theorem strongKleene_coincides_with_lukasiewicz_negConjDisj {P : Type*} :
    evalUnarySym .strongKleene .neg = evalUnarySym .lukasiewicz .neg ∧
      evalBinarySym .strongKleene .conj = evalBinarySym .lukasiewicz .conj ∧
      evalBinarySym .strongKleene .disj = evalBinarySym .lukasiewicz .disj ∧
      (logicMatrix .strongKleene).designated = (logicMatrix .lukasiewicz).designated ∧
      (∀ (φ : (logicLanguage .skNegConjDisj).Term P) (v : P → Fin 3),
        (skFragToSK φ).realize v = (skFragToLuk φ).realize v) ∧
      (∀ (Γ Δ : Set ((logicLanguage .skNegConjDisj).Term P)),
        ((logicMatrix .strongKleene).setSetRel P (skFragToSK '' Γ) (skFragToSK '' Δ) ↔
          (logicMatrix .lukasiewicz).setSetRel P (skFragToLuk '' Γ) (skFragToLuk '' Δ)) ∧
        ((logicMatrix .strongKleene).setSetRel P (skFragToSK '' Γ) (skFragToSK '' Δ) ↔
          (logicMatrix .skNegConjDisj).setSetRel P Γ Δ)) ∧
      (∀ (Γ : Set ((logicLanguage .skNegConjDisj).Term P))
          (φ : (logicLanguage .skNegConjDisj).Term P),
        ((logicMatrix .strongKleene).setFmlaRel P (skFragToSK '' Γ) (skFragToSK φ) ↔
          (logicMatrix .lukasiewicz).setFmlaRel P (skFragToLuk '' Γ) (skFragToLuk φ)) ∧
        ((logicMatrix .strongKleene).setFmlaRel P (skFragToSK '' Γ) (skFragToSK φ) ↔
          (logicMatrix .skNegConjDisj).setFmlaRel P Γ φ)) := by
  refine ⟨rfl, rfl, rfl, by simp, fun φ v ↦ by simp, fun Γ Δ ↦ ?_, fun Γ φ ↦ ?_⟩
  · simp only [LogicalMatrix.setSetRel_iff, logicMatrix_designated, logicDesignated_strongKleene,
      logicDesignated_lukasiewicz, logicDesignated_skNegConjDisj, Set.forall_mem_image,
      Set.exists_mem_image, realize_skFragToSK, realize_skFragToLuk, and_self]
  · simp only [LogicalMatrix.setFmlaRel_iff, logicMatrix_designated, logicDesignated_strongKleene,
      logicDesignated_lukasiewicz, logicDesignated_skNegConjDisj, Set.forall_mem_image,
      realize_skFragToSK, realize_skFragToLuk, and_self]

/-! ### Classical Boolean Semantics, `LP`, `LP^→`, and `PK` -/

/-- Canonical classical Boolean evaluation on any signature `logicLanguage tag` contained in
`{¬, ∧, ∨, →}` (i.e. with neither `◇` nor `•`; `CaseStudies.tex`, lines 604–700). -/
def evalClassicalBool {tag : ThreeValLogicTag} {P : Type*} (w : P → Bool)
    (φ : (logicLanguage tag).Term P)
    (hnd : hasUnarySym tag .diam = false := by decide)
    (hnb : hasBinarySym tag .bullet = false := by decide) : Bool :=
  match φ with
  | .var p => w p
  | .func (l := 1) ⟨.neg, _⟩ ts => !(evalClassicalBool w (ts 0) hnd hnb)
  | .func (l := 1) ⟨.diam, hs⟩ _ => absurd hs (by rw [hnd]; decide)
  | .func (l := 2) ⟨.conj, _⟩ ts =>
    evalClassicalBool w (ts 0) hnd hnb && evalClassicalBool w (ts 1) hnd hnb
  | .func (l := 2) ⟨.disj, _⟩ ts =>
    evalClassicalBool w (ts 0) hnd hnb || evalClassicalBool w (ts 1) hnd hnb
  | .func (l := 2) ⟨.imp, _⟩ ts =>
    !(evalClassicalBool w (ts 0) hnd hnb) || evalClassicalBool w (ts 1) hnd hnb
  | .func (l := 2) ⟨.bullet, hs⟩ _ => absurd hs (by rw [hnb]; decide)
  | .func (l := 0) e _ | .func (l := _ + 3) e _ => nomatch e

@[simp, grind =] theorem evalClassicalBool_var {tag : ThreeValLogicTag} {P : Type*}
    (w : P → Bool) (p : P) (hnd : hasUnarySym tag .diam = false)
    (hnb : hasBinarySym tag .bullet = false) :
    evalClassicalBool w (.var p) hnd hnb = w p := by rfl
@[simp, grind =] theorem evalClassicalBool_mkUnaryTerm_neg {tag : ThreeValLogicTag} {P : Type*}
    (hn : hasUnarySym tag .neg = true) (w : P → Bool) (t : (logicLanguage tag).Term P)
    (hnd : hasUnarySym tag .diam = false) (hnb : hasBinarySym tag .bullet = false) :
    evalClassicalBool w (mkUnaryTerm .neg hn t) hnd hnb =
      !(evalClassicalBool w t hnd hnb) := by rfl
@[simp, grind =] theorem evalClassicalBool_mkBinaryTerm_conj {tag : ThreeValLogicTag} {P : Type*}
    (hc : hasBinarySym tag .conj = true) (w : P → Bool) (t₁ t₂ : (logicLanguage tag).Term P)
    (hnd : hasUnarySym tag .diam = false) (hnb : hasBinarySym tag .bullet = false) :
    evalClassicalBool w (mkBinaryTerm .conj hc t₁ t₂) hnd hnb =
      (evalClassicalBool w t₁ hnd hnb && evalClassicalBool w t₂ hnd hnb) := by rfl
@[simp, grind =] theorem evalClassicalBool_mkBinaryTerm_disj {tag : ThreeValLogicTag} {P : Type*}
    (hd : hasBinarySym tag .disj = true) (w : P → Bool) (t₁ t₂ : (logicLanguage tag).Term P)
    (hnd : hasUnarySym tag .diam = false) (hnb : hasBinarySym tag .bullet = false) :
    evalClassicalBool w (mkBinaryTerm .disj hd t₁ t₂) hnd hnb =
      (evalClassicalBool w t₁ hnd hnb || evalClassicalBool w t₂ hnd hnb) := by rfl
@[simp, grind =] theorem evalClassicalBool_mkBinaryTerm_imp {tag : ThreeValLogicTag} {P : Type*}
    (hi : hasBinarySym tag .imp = true) (w : P → Bool) (t₁ t₂ : (logicLanguage tag).Term P)
    (hnd : hasUnarySym tag .diam = false) (hnb : hasBinarySym tag .bullet = false) :
    evalClassicalBool w (mkBinaryTerm .imp hi t₁ t₂) hnd hnb =
      (!(evalClassicalBool w t₁ hnd hnb) || evalClassicalBool w t₂ hnd hnb) := by rfl

/-- Classical two-valued $\textsc{Set-Fmla}$ consequence on `logicLanguage tag` for signatures
contained in `{¬, ∧, ∨, →}`. -/
def classicalSetFmlaRel {tag : ThreeValLogicTag} {P : Type*}
    (Γ : Set ((logicLanguage tag).Term P)) (φ : (logicLanguage tag).Term P)
    (hnd : hasUnarySym tag .diam = false := by decide)
    (hnb : hasBinarySym tag .bullet = false := by decide) : Prop :=
  ∀ w : P → Bool, (∀ γ ∈ Γ, evalClassicalBool w γ hnd hnb = true) →
    evalClassicalBool w φ hnd hnb = true
@[simp, grind =] theorem classicalSetFmlaRel_iff {tag : ThreeValLogicTag} {P : Type*}
    {Γ : Set ((logicLanguage tag).Term P)} {φ : (logicLanguage tag).Term P}
    (hnd : hasUnarySym tag .diam = false) (hnb : hasBinarySym tag .bullet = false) :
    classicalSetFmlaRel Γ φ hnd hnb ↔
      ∀ w : P → Bool, (∀ γ ∈ Γ, evalClassicalBool w γ hnd hnb = true) →
        evalClassicalBool w φ hnd hnb = true := Iff.rfl

/-- Canonical signature inclusion from `logicLanguage .lp` (`{¬, ∧, ∨}`) into
`logicLanguage .pwk` (`{¬, ∧, ∨, →}`). -/
def lpToPwk {P : Type*} : (logicLanguage .lp).Term P → (logicLanguage .pwk).Term P :=
  embedTerm (fun s ↦ by cases s <;> decide) (fun s ↦ by cases s <;> decide)
@[simp, grind =] theorem lpToPwk_var {P : Type*} (p : P) :
    lpToPwk (.var p) = (.var p : (logicLanguage .pwk).Term P) := by rfl
@[simp, grind =] theorem lpToPwk_mkUnaryTerm {P : Type*} (s : UnarySym)
    (hs : hasUnarySym .lp s = true) (t : (logicLanguage .lp).Term P) :
    lpToPwk (mkUnaryTerm s hs t) =
      mkUnaryTerm (tag := .pwk) s (by revert hs; cases s <;> decide) (lpToPwk t) :=
  embedTerm_mkUnaryTerm _ _ s hs t
@[simp, grind =] theorem lpToPwk_mkBinaryTerm {P : Type*} (s : BinarySym)
    (hs : hasBinarySym .lp s = true) (t₁ t₂ : (logicLanguage .lp).Term P) :
    lpToPwk (mkBinaryTerm s hs t₁ t₂) =
      mkBinaryTerm (tag := .pwk) s (by revert hs; cases s <;> decide)
        (lpToPwk t₁) (lpToPwk t₂) := embedTerm_mkBinaryTerm _ _ s hs t₁ t₂

private theorem evalLpNeg (x) : evalUnarySym .lp .neg x = lukNeg x := rfl
private theorem evalLpConj (x y) : evalBinarySym .lp .conj x y = lukConj x y := rfl
private theorem evalLpDisj (x y) : evalBinarySym .lp .disj x y = lukDisj x y := rfl
private theorem evalLpImpNeg (x) : evalUnarySym .lpImp .neg x = lukNeg x := rfl
private theorem evalLpImpConj (x y) : evalBinarySym .lpImp .conj x y = lukConj x y := rfl
private theorem evalLpImpImp (x y) : evalBinarySym .lpImp .imp x y = lpImp x y := rfl
private theorem evalPwkNeg (x) : evalUnarySym .pwk .neg x = lukNeg x := rfl
private theorem evalPwkConj (x y) : evalBinarySym .pwk .conj x y = bkConj x y := rfl
private theorem evalPwkDisj (x y) : evalBinarySym .pwk .disj x y = bkDisj x y := rfl
private theorem evalPwkImp (x y) : evalBinarySym .pwk .imp x y = bkImp x y := rfl

private def boolToFin3 (b : Bool) : Fin 3 := if b then valOne else valZero
private theorem boolToFin3_mem_desTwo_iff (b : Bool) : boolToFin3 b ∈ desTwo ↔ b = true := by
  rw [mem_desTwo_iff]; cases b <;> decide

private theorem realize_boolToFin3_of_classical {tag : ThreeValLogicTag}
    (hnd : hasUnarySym tag .diam = false) (hnb : hasBinarySym tag .bullet = false)
    (hneg : ∀ b, evalUnarySym tag .neg (boolToFin3 b) = boolToFin3 (!b))
    (hconj : ∀ b₁ b₂,
      evalBinarySym tag .conj (boolToFin3 b₁) (boolToFin3 b₂) = boolToFin3 (b₁ && b₂))
    (hdisj : ∀ b₁ b₂,
      evalBinarySym tag .disj (boolToFin3 b₁) (boolToFin3 b₂) = boolToFin3 (b₁ || b₂))
    (himp : ∀ b₁ b₂,
      evalBinarySym tag .imp (boolToFin3 b₁) (boolToFin3 b₂) = boolToFin3 (!b₁ || b₂))
    {P : Type*} (w : P → Bool) (φ : (logicLanguage tag).Term P) :
    φ.realize (fun p ↦ boolToFin3 (w p)) = boolToFin3 (evalClassicalBool w φ hnd hnb) := by
  induction φ with
  | var _ => rfl
  | @func n f ts ih =>
    match n, f with
    | 1, f => rw [realize_func_unary, ih 0]; rcases f with ⟨s, hs⟩
              cases s with | neg => exact hneg _ | diam => exact absurd hs (by rw [hnd]; decide)
    | 2, f => rw [realize_func_binary, ih 0, ih 1]; rcases f with ⟨s, hs⟩
              cases s with
              | conj => exact hconj _ _ | disj => exact hdisj _ _ | imp => exact himp _ _
              | bullet => exact absurd hs (by rw [hnb]; decide)
    | 0, e | _ + 3, e => nomatch e

private def lpBoolRel : Bool → Fin 3 → Bool
  | true, x => x == valHalf || x == valOne
  | false, x => x == valZero || x == valHalf

private theorem lpBoolRel_eval {P : Type*} (v : P → Fin 3) (ψ : (logicLanguage .lp).Term P) :
    lpBoolRel (evalClassicalBool (fun p ↦ decide (v p = valOne)) ψ) (ψ.realize v) = true := by
  have hneg : ∀ b x, lpBoolRel b x = true → lpBoolRel (!b) (lukNeg x) = true := by decide
  have hconj : ∀ b₀ b₁ x₀ x₁, lpBoolRel b₀ x₀ = true → lpBoolRel b₁ x₁ = true →
      lpBoolRel (b₀ && b₁) (lukConj x₀ x₁) = true := by decide
  have hdisj : ∀ b₀ b₁ x₀ x₁, lpBoolRel b₀ x₀ = true → lpBoolRel b₁ x₁ = true →
      lpBoolRel (b₀ || b₁) (lukDisj x₀ x₁) = true := by decide
  induction ψ with
  | var p =>
    have hv : ∀ x : Fin 3, lpBoolRel (decide (x = valOne)) x = true := by decide
    exact hv (v p)
  | @func n f ts ih =>
    match n, f with
    | 1, f => rw [realize_func_unary]; rcases f with ⟨s, hs⟩
              cases s with | neg => exact hneg _ _ (ih 0) | diam => nomatch hs
    | 2, f => rw [realize_func_binary]; rcases f with ⟨s, hs⟩
              cases s with
              | conj => exact hconj _ _ _ _ (ih 0) (ih 1)
              | disj => exact hdisj _ _ _ _ (ih 0) (ih 1)
              | imp | bullet => nomatch hs
    | 0, e | _ + 3, e => nomatch e

/-- The tautologies of `LP` coincide with the tautologies of classical logic
(`CaseStudies.tex`, lines 604–605). -/
theorem lp_tautologies_iff_classical {P : Type*} (φ : (logicLanguage .lp).Term P) :
    (logicMatrix .lp).setFmlaRel P ∅ φ ↔ ∀ w : P → Bool, evalClassicalBool w φ = true := by
  constructor
  · intro hlp w
    have hD := hlp (fun p ↦ boolToFin3 (w p)) (by simp)
    rw [realize_boolToFin3_of_classical (tag := .lp) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), logicMatrix_designated, logicDesignated_lp] at hD
    exact (boolToFin3_mem_desTwo_iff _).mp hD
  · intro hcl v _
    have hrel := lpBoolRel_eval v φ
    rw [hcl _, logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff] at *
    have hfin : ∀ x : Fin 3, lpBoolRel true x = true → x = valHalf ∨ x = valOne := by decide
    exact hfin _ hrel

/-- Every tautology of `LP^→` (`logicMatrix .lpImp`) is a classical Boolean tautology, and the
inclusion is strict: the classical tautology `p → (¬p → q)` fails in `LP^→` at `v(p) = u, v(q) = f`
(`CaseStudies.tex`, lines 621–636). -/
theorem lpImp_tautologies_strict_subset_classical {P : Type*} :
    (∀ φ : (logicLanguage .lpImp).Term P,
      (logicMatrix .lpImp).setFmlaRel P ∅ φ → ∀ w : P → Bool, evalClassicalBool w φ = true) ∧
      ∃ φ : (logicLanguage .lpImp).Term (Fin 2),
        (∀ w : Fin 2 → Bool, evalClassicalBool w φ = true) ∧
          ¬ (logicMatrix .lpImp).setFmlaRel (Fin 2) ∅ φ := by
  constructor
  · intro φ hlp w
    have hD := hlp (fun p ↦ boolToFin3 (w p)) (by simp)
    rw [realize_boolToFin3_of_classical (tag := .lpImp) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), logicMatrix_designated, logicDesignated_lpImp] at hD
    exact (boolToFin3_mem_desTwo_iff _).mp hD
  · let p : (logicLanguage .lpImp).Term (Fin 2) := Term.var 0
    let q : (logicLanguage .lpImp).Term (Fin 2) := Term.var 1
    let np := mkUnaryTerm (tag := .lpImp) .neg (by decide) p
    let φ := mkBinaryTerm (tag := .lpImp) .imp (by decide) p
      (mkBinaryTerm (tag := .lpImp) .imp (by decide) np q)
    refine ⟨φ, fun w ↦ ?_, fun h ↦ ?_⟩
    · simp only [φ, np, p, q, evalClassicalBool_mkBinaryTerm_imp, evalClassicalBool_mkUnaryTerm_neg,
        evalClassicalBool_var]; cases w 0 <;> cases w 1 <;> rfl
    · have hD := h ![valHalf, valZero] (by simp)
      simp only [φ, np, p, q, logicMatrix_designated, logicDesignated_lpImp, mem_desTwo_iff] at hD
      exact absurd hD (by decide)

private theorem pwk_infect {P : Type*} (v : P → Fin 3) (ψ : (logicLanguage .pwk).Term P) :
    (∃ p ∈ ψ.vars, v p = valHalf) → ψ.realize v = valHalf := by
  induction ψ with
  | var p => rintro ⟨q, hq, hvq⟩; rw [Term.vars_var, Set.mem_singleton_iff] at hq; exact hq ▸ hvq
  | @func n f ts ih =>
    rintro ⟨q, hq, hvq⟩
    rw [Term.vars_func, Set.mem_iUnion] at hq; rcases hq with ⟨i, hi⟩
    match n, f with
    | 1, f => rw [realize_func_unary]; rcases f with ⟨s, hs⟩
              cases s with | neg => fin_cases i; rw [ih 0 ⟨q, hi, hvq⟩]; rfl | diam => nomatch hs
    | 2, f =>
      rw [realize_func_binary]; rcases f with ⟨s, hs⟩
      cases s with
      | conj => fin_cases i <;> (first | rw [ih 0 ⟨q, hi, hvq⟩] | rw [ih 1 ⟨q, hi, hvq⟩]) <;>
                simp [evalPwkConj, bkConj_apply, valHalf_eq]
      | disj => fin_cases i <;> (first | rw [ih 0 ⟨q, hi, hvq⟩] | rw [ih 1 ⟨q, hi, hvq⟩]) <;>
                simp [evalPwkDisj, bkDisj_apply, valHalf_eq]
      | imp => fin_cases i <;> (first | rw [ih 0 ⟨q, hi, hvq⟩] | rw [ih 1 ⟨q, hi, hvq⟩]) <;>
               simp [evalPwkImp, bkImp_apply, valHalf_eq]
      | bullet => nomatch hs
    | 0, e | _ + 3, e => nomatch e

private theorem pwk_nohalf {P : Type*} (v : P → Fin 3) (ψ : (logicLanguage .pwk).Term P) :
    (∀ p ∈ ψ.vars, v p ≠ valHalf) →
    ψ.realize v = boolToFin3 (evalClassicalBool (fun p ↦ decide (v p = valOne)) ψ) := by
  have hneg : ∀ b, lukNeg (boolToFin3 b) = boolToFin3 (!b) := by decide
  have hconj : ∀ b₀ b₁, bkConj (boolToFin3 b₀) (boolToFin3 b₁) = boolToFin3 (b₀ && b₁) := by decide
  have hdisj : ∀ b₀ b₁, bkDisj (boolToFin3 b₀) (boolToFin3 b₁) = boolToFin3 (b₀ || b₁) := by decide
  have himp : ∀ b₀ b₁, bkImp (boolToFin3 b₀) (boolToFin3 b₁) = boolToFin3 (!b₀ || b₁) := by decide
  induction ψ with
  | var p =>
    intro hp; have hv : ∀ x : Fin 3, x ≠ valHalf → x = boolToFin3 (decide (x = valOne)) := by decide
    exact hv (v p) (hp p (by simp [Term.vars_var]))
  | @func n f ts ih =>
    intro hp
    have hc : ∀ i, ∀ q ∈ (ts i).vars, v q ≠ valHalf :=
      fun i q hq ↦ hp q (by rw [Term.vars_func]; exact Set.mem_iUnion.mpr ⟨i, hq⟩)
    match n, f with
    | 1, f => rw [realize_func_unary, ih 0 (hc 0)]; rcases f with ⟨s, hs⟩
              cases s with | neg => exact hneg _ | diam => nomatch hs
    | 2, f => rw [realize_func_binary, ih 0 (hc 0), ih 1 (hc 1)]; rcases f with ⟨s, hs⟩
              cases s with
              | conj => exact hconj _ _ | disj => exact hdisj _ _ | imp => exact himp _ _
              | bullet => nomatch hs
    | 0, e | _ + 3, e => nomatch e

/-- The tautologies of full Paraconsistent Weak Kleene `PK` (`logicMatrix .pwk`, over
`{¬, ∧, ∨, →_BK}`) coincide with classical Boolean tautologies
(`CaseStudies.tex`, lines 695–699). -/
theorem pwk_tautologies_iff_classical {P : Type*} (φ : (logicLanguage .pwk).Term P) :
    (logicMatrix .pwk).setFmlaRel P ∅ φ ↔ ∀ w : P → Bool, evalClassicalBool w φ = true := by
  constructor
  · intro hpk w
    have hD := hpk (fun p ↦ boolToFin3 (w p)) (by simp)
    rw [realize_boolToFin3_of_classical (tag := .pwk) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), logicMatrix_designated, logicDesignated_pwk] at hD
    exact (boolToFin3_mem_desTwo_iff _).mp hD
  · intro hcl v _
    rw [logicMatrix_designated, logicDesignated_pwk]
    by_cases hex : ∃ p ∈ φ.vars, v p = valHalf
    · rw [pwk_infect v φ hex, mem_desTwo_iff]; left; rfl
    · push Not at hex; rw [pwk_nohalf v φ hex, hcl _]
      exact (boolToFin3_mem_desTwo_iff true).mpr rfl

/-- Material implication `¬p ∨ q` in `LP` fails Modus Ponens (`CaseStudies.tex`,
lines 621–626). -/
theorem lp_materialImp_fails_modusPonens {P : Type*} {p q : P} (hpq : p ≠ q) :
    let φ : (logicLanguage .lp).Term P := Term.var p
    let ψ : (logicLanguage .lp).Term P := Term.var q
    let matImp := mkBinaryTerm (tag := .lp) .disj (by decide)
      (mkUnaryTerm (tag := .lp) .neg (by decide) φ) ψ
    ¬ (logicMatrix .lp).setFmlaRel P {φ, matImp} ψ := by
  classical
  intro φ ψ matImp hmp
  let v : P → Fin 3 := fun r ↦ if r = p then valHalf else valZero
  have hD := hmp v (fun γ hγ ↦ by
    rw [logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff]
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · left; simp [φ, v]
    · rw [Set.mem_singleton_iff.mp hγ']; left
      simp [matImp, φ, ψ, v, hpq.symm, evalLpDisj, evalLpNeg, valHalf_eq, valZero_eq])
  rw [logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff] at hD
  simp only [ψ, Term.realize_var, v, hpq.symm, ↓reduceIte] at hD; exact absurd hD (by decide)

private def lpConjList {P : Type*} (a : (logicLanguage .lp).Term P) :
    List ((logicLanguage .lp).Term P) → (logicLanguage .lp).Term P
  | [] => a
  | b :: bs => mkBinaryTerm (tag := .lp) .conj (by decide) a (lpConjList b bs)

private theorem lpConjList_mem_desTwo {P : Type*} (v : P → Fin 3) :
    ∀ (bs : List ((logicLanguage .lp).Term P)) (a : (logicLanguage .lp).Term P),
      a.realize v ∈ desTwo → (∀ b ∈ bs, b.realize v ∈ desTwo) →
        (lpConjList a bs).realize v ∈ desTwo
  | [], _, ha, _ => ha
  | b :: bs, a, ha, hbs => by
    have htail := lpConjList_mem_desTwo v bs b (hbs b List.mem_cons_self)
      (fun c hc ↦ hbs c (List.mem_cons_of_mem b hc))
    have hmin : ∀ x y : Fin 3, (x = valHalf ∨ x = valOne) → (y = valHalf ∨ y = valOne) →
        lukConj x y = valHalf ∨ lukConj x y = valOne := by decide
    simp only [lpConjList, realize_mkBinaryTerm, evalLpConj, mem_desTwo_iff] at ha htail ⊢
    exact hmin _ _ ha htail

private theorem evalClassicalBool_lpConjList {P : Type*} (w : P → Bool) :
    ∀ (bs : List ((logicLanguage .lp).Term P)) (a : (logicLanguage .lp).Term P),
      evalClassicalBool w (lpConjList a bs) = true ↔
        evalClassicalBool w a = true ∧ ∀ b ∈ bs, evalClassicalBool w b = true
  | [], a => by simp [lpConjList]
  | b :: bs, a => by
    simp only [lpConjList, evalClassicalBool_mkBinaryTerm_conj, Bool.and_eq_true,
      evalClassicalBool_lpConjList w bs b, List.forall_mem_cons]

/-- Adding Modus Ponens for material implication `¬φ ∨ ψ` to `LP` collapses the consequence
relation to classical logic (in particular validating ECQ `{φ, ¬φ} ⊢ ψ`;
`CaseStudies.tex`, lines 625–626). -/
theorem lp_add_modusPonens_collapses_to_classical {P : Type*}
    (Q : SetFmlaRelation (logicLanguage .lp) P) [IsSetFmlaLogic Q]
    (hLP : ∀ Γ φ, (logicMatrix .lp).setFmlaRel P Γ φ → Q Γ φ)
    (hMP : ∀ Γ φ ψ, Q Γ φ →
      Q Γ (mkBinaryTerm (tag := .lp) .disj (by decide)
        (mkUnaryTerm (tag := .lp) .neg (by decide) φ) ψ) → Q Γ ψ) :
    (∀ (Γ : Set ((logicLanguage .lp).Term P)) (φ : (logicLanguage .lp).Term P),
      classicalSetFmlaRel Γ φ → Q Γ φ) ∧
      (∀ (φ ψ : (logicLanguage .lp).Term P),
        Q {φ, mkUnaryTerm (tag := .lp) .neg (by decide) φ} ψ) := by
  have hcl : ∀ (Γ : Set ((logicLanguage .lp).Term P)) (φ : (logicLanguage .lp).Term P),
      classicalSetFmlaRel Γ φ → Q Γ φ := by
    intro Γ φ hΓφ
    let instBool : (logicLanguage .lp).Structure Bool :=
      { funMap {n} f args := match n, f with
          | 1, ⟨.neg, _⟩ => !(args 0) | 1, ⟨.diam, hs⟩ => nomatch hs
          | 2, ⟨.conj, _⟩ => args 0 && args 1 | 2, ⟨.disj, _⟩ => args 0 || args 1
          | 2, ⟨.imp, hs⟩ | 2, ⟨.bullet, hs⟩ => nomatch hs | 0, e | _ + 3, e => nomatch e
        RelMap {_} r _ := Empty.elim r }
    have hreal : ∀ (w : P → Bool) (χ : (logicLanguage .lp).Term P),
        @Term.realize (logicLanguage .lp) Bool instBool P w χ = evalClassicalBool w χ := by
      intro w χ
      induction χ with
      | var _ => rfl
      | @func n f ts ih =>
        match n, f with
        | 1, ⟨.neg, _⟩ => exact congrArg Bool.not (ih 0) | 1, ⟨.diam, hs⟩ => nomatch hs
        | 2, ⟨.conj, _⟩ => exact congrArg₂ Bool.and (ih 0) (ih 1)
        | 2, ⟨.disj, _⟩ => exact congrArg₂ Bool.or (ih 0) (ih 1)
        | 2, ⟨.imp, hs⟩ | 2, ⟨.bullet, hs⟩ => nomatch hs | 0, e | _ + 3, e => nomatch e
    let Mcl : @LogicalMatrix (logicLanguage .lp) Bool instBool inferInstance := ⟨{true}⟩
    have hMcl : Mcl.setFmlaRel P Γ φ := fun w hw ↦ by
      have hw' : ∀ γ ∈ Γ, evalClassicalBool w γ = true := fun γ hγ ↦ by
        simpa only [Mcl, Set.mem_singleton_iff, hreal] using hw γ hγ
      simpa only [Mcl, Set.mem_singleton_iff, hreal] using hΓφ w hw'
    rcases (Mcl.isSetFmlaLogic_setFmlaRel (P := P)).finitary hMcl with ⟨Γ₀, hΓ₀sub, hΓ₀⟩
    have hΓ₀cl : classicalSetFmlaRel (↑Γ₀ : Set _) φ := fun w hw ↦ by
      simpa only [Mcl, Set.mem_singleton_iff, hreal] using hΓ₀ w fun γ hγ ↦ by
        simpa only [Mcl, Set.mem_singleton_iff, hreal] using hw γ hγ
    cases hlist : Γ₀.toList with
    | nil =>
      have htaut : ∀ w : P → Bool, evalClassicalBool w φ = true := fun w ↦ hΓ₀cl w fun γ hγ ↦ by
        have hmem := Finset.mem_toList.mpr hγ; rw [hlist] at hmem; exact absurd hmem (by simp)
      exact IsSetFmlaLogic.mono (hLP ∅ φ ((lp_tautologies_iff_classical φ).mpr htaut))
        (Set.empty_subset Γ)
    | cons a bs =>
      let C := lpConjList a bs
      have hQC : Q Γ C := hLP Γ C fun v hv ↦ by
        rw [logicMatrix_designated, logicDesignated_lp]
        refine lpConjList_mem_desTwo v bs a ?_ (fun b hb ↦ ?_)
        · simpa only [logicMatrix_designated, logicDesignated_lp] using
            hv a (hΓ₀sub (Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self)))
        · simpa only [logicMatrix_designated, logicDesignated_lp] using
            hv b (hΓ₀sub (Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_of_mem a hb)))
      let matImp := mkBinaryTerm (tag := .lp) .disj (by decide)
        (mkUnaryTerm (tag := .lp) .neg (by decide) C) φ
      have hImp_taut : ∀ w : P → Bool, evalClassicalBool w matImp = true := fun w ↦ by
        simp only [matImp, evalClassicalBool_mkBinaryTerm_disj, evalClassicalBool_mkUnaryTerm_neg]
        cases hCw : evalClassicalBool w C
        · simp
        · have ⟨ha, hbs⟩ := (evalClassicalBool_lpConjList w bs a).mp hCw
          have hφw : evalClassicalBool w φ = true := hΓ₀cl w fun γ hγ ↦ by
            have hmem := Finset.mem_toList.mpr hγ; rw [hlist, List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact ha
            · exact hbs γ hmem'
          simp [hφw]
      exact hMP Γ C φ hQC (IsSetFmlaLogic.mono
        (hLP ∅ matImp ((lp_tautologies_iff_classical matImp).mpr hImp_taut)) (Set.empty_subset Γ))
  refine ⟨hcl, fun φ ψ ↦ hcl _ ψ fun w hw ↦ ?_⟩
  have h1 := hw φ (Set.mem_insert _ _)
  have h2 := hw (mkUnaryTerm (tag := .lp) .neg (by decide) φ)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [evalClassicalBool_mkUnaryTerm_neg, h1] at h2; exact absurd h2 (by decide)

private def infoLe (a b : Fin 3) : Prop := a = b ∨ b = valHalf

private theorem realize_lp_infoLe_mono {α : Type*} {v₁ v₂ : α → Fin 3}
    (hv : ∀ a, infoLe (v₁ a) (v₂ a)) (t : (logicLanguage .lp).Term α) :
    infoLe (t.realize v₁) (t.realize v₂) := by
  have hneg : ∀ x y, infoLe x y → infoLe (lukNeg x) (lukNeg y) := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> simp [infoLe, valHalf_eq]
  have hconj : ∀ x₀ y₀ x₁ y₁, infoLe x₀ y₀ → infoLe x₁ y₁ →
      infoLe (lukConj x₀ x₁) (lukConj y₀ y₁) := fun x₀ y₀ x₁ y₁ ↦ by
    fin_cases x₀ <;> fin_cases y₀ <;> fin_cases x₁ <;> fin_cases y₁ <;> simp [infoLe, valHalf_eq]
  have hdisj : ∀ x₀ y₀ x₁ y₁, infoLe x₀ y₀ → infoLe x₁ y₁ →
      infoLe (lukDisj x₀ x₁) (lukDisj y₀ y₁) := fun x₀ y₀ x₁ y₁ ↦ by
    fin_cases x₀ <;> fin_cases y₀ <;> fin_cases x₁ <;> fin_cases y₁ <;> simp [infoLe, valHalf_eq]
  induction t with
  | var a => exact hv a
  | @func n f ts ih =>
    match n, f with
    | 1, f => rw [realize_func_unary, realize_func_unary]; rcases f with ⟨s, hs⟩
              cases s with | neg => exact hneg _ _ (ih 0) | diam => nomatch hs
    | 2, f => rw [realize_func_binary, realize_func_binary]; rcases f with ⟨s, hs⟩
              cases s with
              | conj => exact hconj _ _ _ _ (ih 0) (ih 1)
              | disj => exact hdisj _ _ _ _ (ih 0) (ih 1)
              | imp | bullet => nomatch hs
    | 0, e | _ + 3, e => nomatch e

/-- No binary connective definable in `LP` satisfies the Deduction Theorem
(Arieli–Avron–Zamansky, Prop. 8; `CaseStudies.tex`, lines 626–629). -/
theorem lp_no_binary_deduction_connective {P : Type*} {p q : P} (hpq : p ≠ q)
    (I : (logicLanguage .lp).Term (Fin 2)) :
    ¬ HasDedProp I ((logicMatrix .lp).setFmlaRel P) := by
  classical
  intro hded
  let vp : (logicLanguage .lp).Term P := Term.var p
  let vq : (logicLanguage .lp).Term P := Term.var q
  have hIpp : (logicMatrix .lp).setFmlaRel P ∅ (I.applyBin vp vp) :=
    ((hasDedProp_iff I _).mp hded ∅ vp vp).mp (fun v hv ↦ hv vp (Set.mem_insert vp ∅))
  have h00 : I.realize ![valZero, valZero] ∈ desTwo := by
    have hD := hIpp (fun _ ↦ valZero) (by simp)
    rw [Term.realize_applyBin, logicMatrix_designated, logicDesignated_lp] at hD
    have hvec : ![vp.realize (fun _ ↦ valZero), vp.realize (fun _ ↦ valZero)] =
        ![valZero, valZero] := by funext i; fin_cases i <;> rfl
    rwa [hvec] at hD
  have h10 : I.realize ![valHalf, valZero] ∈ desTwo := by
    have hmono : infoLe (I.realize ![valZero, valZero]) (I.realize ![valHalf, valZero]) :=
      realize_lp_infoLe_mono (fun i ↦ by fin_cases i <;> simp [infoLe]) I
    rw [mem_desTwo_iff] at h00 ⊢
    rcases hmono with heq | hhalf
    · rwa [← heq]
    · exact Or.inl hhalf
  have hmp : (logicMatrix .lp).setFmlaRel P (insert vp {I.applyBin vp vq}) vq :=
    ((hasDedProp_iff I _).mp hded {I.applyBin vp vq} vp vq).mpr
      (fun v hv ↦ hv _ (Set.mem_singleton _))
  let v : P → Fin 3 := fun r ↦ if r = p then valHalf else valZero
  have hD := hmp v (fun γ hγ ↦ by
    rw [logicMatrix_designated, logicDesignated_lp]
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · simp [vp, v, mem_desTwo_iff]
    · rw [Set.mem_singleton_iff.mp hγ', Term.realize_applyBin]
      have hvec : ![vp.realize v, vq.realize v] = ![valHalf, valZero] := by
        funext i; fin_cases i <;> simp [vp, vq, v, hpq.symm]
      rwa [hvec])
  rw [logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff] at hD
  simp only [vq, Term.realize_var, v, hpq.symm, ↓reduceIte] at hD; exact absurd hD (by decide)

/-- In `LP^→` (`logicMatrix .lpImp`), primitive implication satisfies Modus Ponens and the
Deduction Theorem, yet the logic remains paraconsistent (`p ∧ ¬p ⊬ q`; `CaseStudies.tex`,
lines 629–636). -/
theorem lpImp_modusPonens_and_deduction_not_explosive {P : Type*} {p q : P} (hpq : p ≠ q) :
    (∀ φ ψ : (logicLanguage .lpImp).Term P,
      (logicMatrix .lpImp).setFmlaRel P
        {φ, mkBinaryTerm (tag := .lpImp) .imp (by decide) φ ψ} ψ) ∧
      HasDedProp (mkBinaryTerm (tag := .lpImp) .imp (by decide) (.var 0) (.var 1))
        ((logicMatrix .lpImp).setFmlaRel P) ∧
      ¬ (logicMatrix .lpImp).setFmlaRel P
        {mkBinaryTerm (tag := .lpImp) .conj (by decide) (.var p)
          (mkUnaryTerm (tag := .lpImp) .neg (by decide) (.var p))}
        (.var q) := by
  classical
  have hmpVal : ∀ x y : Fin 3, (x = valHalf ∨ x = valOne) →
      (lpImp x y = valHalf ∨ lpImp x y = valOne) → (y = valHalf ∨ y = valOne) := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ v hv
    have hφ := hv φ (Set.mem_insert _ _)
    have himp := hv (mkBinaryTerm (tag := .lpImp) .imp (by decide) φ ψ)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [logicMatrix_designated, logicDesignated_lpImp, mem_desTwo_iff,
      realize_mkBinaryTerm, evalLpImpImp] at hφ himp ⊢
    exact hmpVal _ _ hφ himp
  · rw [hasDedProp_iff]; intro Γ φ ψ
    constructor
    · intro h v hv
      simp only [Term.realize_applyBin, realize_mkBinaryTerm, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        logicMatrix_designated, logicDesignated_lpImp, evalLpImpImp, lpImp_apply]
      by_cases h0 : φ.realize v = 0
      · simp only [h0, ↓reduceIte, mem_desTwo_iff]; right; rfl
      · simp only [h0, ↓reduceIte]
        simpa only [logicMatrix_designated, logicDesignated_lpImp] using
          h v fun γ hγ ↦ by
            rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
            · rw [logicMatrix_designated, logicDesignated_lpImp, mem_desTwo_iff]
              have hne : ∀ x : Fin 3, x ≠ 0 → x = valHalf ∨ x = valOne := by decide
              exact hne _ h0
            · exact hv γ hγ'
    · intro h v hv
      have hφ := hv φ (Set.mem_insert _ _)
      have himp := h v fun γ hγ ↦ hv γ (Set.mem_insert_of_mem _ hγ)
      simp only [Term.realize_applyBin, realize_mkBinaryTerm, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        logicMatrix_designated, logicDesignated_lpImp, mem_desTwo_iff, evalLpImpImp] at hφ himp ⊢
      exact hmpVal _ _ hφ himp
  · intro hexp
    let v : P → Fin 3 := fun r ↦ if r = p then valHalf else valZero
    have hD := hexp v fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ, logicMatrix_designated, logicDesignated_lpImp,
        mem_desTwo_iff]; simp [v, evalLpImpConj, evalLpImpNeg, valHalf_eq]
    rw [logicMatrix_designated, logicDesignated_lpImp, mem_desTwo_iff] at hD
    simp only [Term.realize_var, v, hpq.symm, ↓reduceIte] at hD; exact absurd hD (by decide)

/-- Paraconsistent Weak Kleene `PK` (`logicMatrix .pwk`) validates restricted Modus Ponens
`{φ, φ →_BK ψ} ⊢ ψ` whenever `φ.vars ⊆ ψ.vars`, and refutes unrestricted Modus Ponens for distinct
variables `p ≠ q` (`CaseStudies.tex`, lines 703–715). -/
theorem pwk_restricted_modusPonens {P : Type*} {p q : P} (hpq : p ≠ q) :
    (∀ (φ ψ : (logicLanguage .pwk).Term P), φ.vars ⊆ ψ.vars →
      (logicMatrix .pwk).setFmlaRel P
        {φ, mkBinaryTerm (tag := .pwk) .imp (by decide) φ ψ} ψ) ∧
      ¬ (logicMatrix .pwk).setFmlaRel P
        {.var p, mkBinaryTerm (tag := .pwk) .imp (by decide) (.var p) (.var q)} (.var q) := by
  classical
  constructor
  · intro φ ψ hsub v hv
    rw [logicMatrix_designated, logicDesignated_pwk]
    by_cases hex : ∃ r ∈ ψ.vars, v r = valHalf
    · rw [pwk_infect v ψ hex, mem_desTwo_iff]; left; rfl
    · push Not at hex
      have hexφ : ∀ r ∈ φ.vars, v r ≠ valHalf := fun r hr ↦ hex r (hsub hr)
      have hφ := hv φ (Set.mem_insert _ _)
      have himp := hv (mkBinaryTerm (tag := .pwk) .imp (by decide) φ ψ)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simp only [logicMatrix_designated, logicDesignated_pwk, realize_mkBinaryTerm,
        evalPwkImp] at hφ himp
      rw [pwk_nohalf v φ hexφ] at hφ himp; rw [pwk_nohalf v ψ hex] at himp ⊢
      rw [boolToFin3_mem_desTwo_iff] at hφ ⊢; rw [hφ, mem_desTwo_iff] at himp
      have hfin : ∀ b : Bool, (bkImp (boolToFin3 true) (boolToFin3 b) = valHalf ∨
          bkImp (boolToFin3 true) (boolToFin3 b) = valOne) → b = true := by decide
      exact hfin _ himp
  · intro hmp
    let v : P → Fin 3 := fun r ↦ if r = p then valHalf else valZero
    have hD := hmp v fun γ hγ ↦ by
      rw [logicMatrix_designated, logicDesignated_pwk, mem_desTwo_iff]
      rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
      · left; simp [v]
      · rw [Set.mem_singleton_iff.mp hγ']; left
        simp [v, hpq.symm, evalPwkImp, bkImp_apply, valHalf_eq]
    rw [logicMatrix_designated, logicDesignated_pwk, mem_desTwo_iff] at hD
    simp only [Term.realize_var, v, hpq.symm, ↓reduceIte] at hD; exact absurd hD (by decide)

/-- `LP` and `PK` (on canonical `logicMatrix .lp` and `logicMatrix .pwk` via `lpToPwk`) are both
paraconsistent (`p ∧ ¬p ⊬ q`) and mutually incomparable as $\textsc{Set-Fmla}$ consequence
relations (`p ∧ ¬p ⊢_PK p ∧ q` fails in `LP`, whereas `p ∧ q ⊢_LP p` fails in `PK`;
`CaseStudies.tex`, lines 564–575, 722–736). -/
theorem lp_and_pwk_paraconsistent_and_incomparable :
    let p : (logicLanguage .lp).Term (Fin 2) := Term.var 0
    let q : (logicLanguage .lp).Term (Fin 2) := Term.var 1
    let np := mkUnaryTerm (tag := .lp) .neg (by decide) p
    let p_and_np := mkBinaryTerm (tag := .lp) .conj (by decide) p np
    let p_and_q := mkBinaryTerm (tag := .lp) .conj (by decide) p q
    ¬ (logicMatrix .lp).setFmlaRel (Fin 2) {p_and_np} q ∧
      ¬ (logicMatrix .pwk).setFmlaRel (Fin 2) {lpToPwk p_and_np} (lpToPwk q) ∧
      ((logicMatrix .pwk).setFmlaRel (Fin 2) {lpToPwk p_and_np} (lpToPwk p_and_q) ∧
        ¬ (logicMatrix .lp).setFmlaRel (Fin 2) {p_and_np} p_and_q) ∧
      ((logicMatrix .lp).setFmlaRel (Fin 2) {p_and_q} p ∧
        ¬ (logicMatrix .pwk).setFmlaRel (Fin 2) {lpToPwk p_and_q} (lpToPwk p)) := by
  intro p q np p_and_np p_and_q
  have hlp_pnp : ∀ γ ∈ ({p_and_np} : Set _),
      γ.realize ![valHalf, valZero] ∈ (logicMatrix .lp).designated := fun γ hγ ↦ by
    rw [Set.mem_singleton_iff.mp hγ]
    simp only [p_and_np, np, p, logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff]
    decide
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    have hD := h ![valHalf, valZero] hlp_pnp
    simp only [q, logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff,
      Term.realize_var] at hD; exact absurd hD (by decide)
  · intro h
    have hD := h ![valHalf, valZero] fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ]
      simp only [p_and_np, np, p, logicMatrix_designated, logicDesignated_pwk, mem_desTwo_iff,
        lpToPwk_mkBinaryTerm, lpToPwk_mkUnaryTerm, lpToPwk_var]; decide
    simp only [q, logicMatrix_designated, logicDesignated_pwk, mem_desTwo_iff, lpToPwk_var,
      Term.realize_var] at hD; exact absurd hD (by decide)
  · intro v hv
    have hpnp := hv _ (Set.mem_singleton _)
    simp only [p_and_np, p_and_q, np, p, q, logicMatrix_designated, logicDesignated_pwk,
      mem_desTwo_iff, lpToPwk_mkBinaryTerm, lpToPwk_mkUnaryTerm, lpToPwk_var,
      realize_mkBinaryTerm, realize_mkUnaryTerm, Term.realize_var,
      evalPwkConj, evalPwkNeg] at hpnp ⊢
    have hhalf : ∀ x : Fin 3,
        (bkConj x (lukNeg x) = valHalf ∨ bkConj x (lukNeg x) = valOne) → x = valHalf := by decide
    rw [hhalf _ hpnp]; left; simp [bkConj_apply, valHalf_eq]
  · intro h
    have hD := h ![valHalf, valZero] hlp_pnp
    simp only [p_and_q, p, q, logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff] at hD
    exact absurd hD (by decide)
  · intro v hv
    have hpq := hv _ (Set.mem_singleton _)
    simp only [p_and_q, p, q, logicMatrix_designated, logicDesignated_lp, mem_desTwo_iff,
      realize_mkBinaryTerm, Term.realize_var, evalLpConj] at hpq ⊢
    have hproj : ∀ x y : Fin 3, (lukConj x y = valHalf ∨ lukConj x y = valOne) →
        (x = valHalf ∨ x = valOne) := by decide
    exact hproj _ _ hpq
  · intro h
    have hD := h ![valZero, valHalf] fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ]
      simp only [p_and_q, p, q, logicMatrix_designated, logicDesignated_pwk, mem_desTwo_iff,
        lpToPwk_mkBinaryTerm, lpToPwk_var]; decide
    simp only [p, logicMatrix_designated, logicDesignated_pwk, mem_desTwo_iff, lpToPwk_var,
      Term.realize_var] at hD; exact absurd hD (by decide)

/-! ### Da Costa–D'Ottaviano Logic `J3` vs. `Ł3` -/

/-- Derived disjunction `x ∨ y := ¬(¬x ∧ ¬y)` in `J3` (`CaseStudies.tex`, line 1029). -/
def j3Or (x y : Fin 3) : Fin 3 := lukNeg (lukConj (lukNeg x) (lukNeg y))
@[simp, grind =] theorem j3Or_apply (x y : Fin 3) :
    j3Or x y = lukNeg (lukConj (lukNeg x) (lukNeg y)) := by rfl

/-- Derived implication `x → y := ¬◇x ∨ y` in `J3` (`CaseStudies.tex`, line 1030). -/
def j3ImpDerived (x y : Fin 3) : Fin 3 := j3Or (lukNeg (setteNeg x)) y
@[simp, grind =] theorem j3ImpDerived_apply (x y : Fin 3) :
    j3ImpDerived x y = j3Or (lukNeg (setteNeg x)) y := by rfl

/-- Derived biconditional `x ↔ y := (x → y) ∧ (y → x)` in `J3` (`CaseStudies.tex`, line 1031). -/
def j3Iff (x y : Fin 3) : Fin 3 := lukConj (j3ImpDerived x y) (j3ImpDerived y x)
@[simp, grind =] theorem j3Iff_apply (x y : Fin 3) :
    j3Iff x y = lukConj (j3ImpDerived x y) (j3ImpDerived y x) := by rfl

/-- Derived consistency operator `∘ x := ¬(◇x ∧ ◇¬x)` in `J3` (`CaseStudies.tex`, line 1032). -/
def j3Consis (x : Fin 3) : Fin 3 := lukNeg (lukConj (setteNeg x) (setteNeg (lukNeg x)))
@[simp, grind =] theorem j3Consis_apply (x : Fin 3) :
    j3Consis x = lukNeg (lukConj (setteNeg x) (setteNeg (lukNeg x))) := by rfl

/-- Term-level consistency operator `∘ φ := ¬(◇φ ∧ ◇¬φ)` in `logicLanguage .j3`
(`CaseStudies.tex`, lines 1032–1036). -/
def j3ConsisTerm {P : Type*} (φ : (logicLanguage .j3).Term P) : (logicLanguage .j3).Term P :=
  mkUnaryTerm (tag := .j3) .neg (by decide)
    (mkBinaryTerm (tag := .j3) .conj (by decide)
      (mkUnaryTerm (tag := .j3) .diam (by decide) φ)
      (mkUnaryTerm (tag := .j3) .diam (by decide) (mkUnaryTerm (tag := .j3) .neg (by decide) φ)))
@[simp, grind =] theorem realize_j3ConsisTerm {P : Type*}
    (φ : (logicLanguage .j3).Term P) (v : P → Fin 3) :
    (j3ConsisTerm φ).realize v = j3Consis (φ.realize v) := by rfl

/-- In `J3`, `j3Or`, `j3ImpDerived`, and `j3Iff` recover `∨_max`, `→_J3`, and
`(x →_J3 y) ∧ (y →_J3 x)`, and `∘` is a consistency operator: `∘ x` is designated (and equals `t`)
iff `x ∈ {f, t}` (`CaseStudies.tex`, lines 1028–1036). -/
theorem j3_derived_connectives_and_consistency {P : Type*} :
    (∀ x y : Fin 3, j3Or x y = lukDisj x y) ∧
      (∀ x y : Fin 3, j3ImpDerived x y = j3Imp x y) ∧
      (∀ x y : Fin 3, j3Iff x y = lukConj (j3Imp x y) (j3Imp y x)) ∧
      (∀ x : Fin 3,
        (j3Consis x ∈ desTwo ↔ (x = valZero ∨ x = valOne)) ∧
          (j3Consis x ∈ desTwo ↔ j3Consis x = valOne)) ∧
      (∀ (φ : (logicLanguage .j3).Term P) (v : P → Fin 3),
        ((j3ConsisTerm φ).realize v ∈ (logicMatrix .j3).designated ↔
            (φ.realize v = valZero ∨ φ.realize v = valOne)) ∧
          ((j3ConsisTerm φ).realize v ∈ (logicMatrix .j3).designated ↔
            (j3ConsisTerm φ).realize v = valOne)) := by
  have hcons : ∀ x : Fin 3,
      (j3Consis x ∈ desTwo ↔ (x = valZero ∨ x = valOne)) ∧
        (j3Consis x ∈ desTwo ↔ j3Consis x = valOne) := fun x ↦ by
    simp only [mem_desTwo_iff, j3Consis_apply]; fin_cases x <;> decide
  refine ⟨fun x y ↦ by simp only [j3Or_apply]; fin_cases x <;> fin_cases y <;> rfl,
    fun x y ↦ by simp only [j3ImpDerived_apply, j3Or_apply]; fin_cases x <;> fin_cases y <;> rfl,
    fun x y ↦ by simp only [j3Iff_apply, j3ImpDerived_apply, j3Or_apply]
                 fin_cases x <;> fin_cases y <;> rfl,
    hcons, fun φ v ↦ ?_⟩
  simpa only [realize_j3ConsisTerm, logicMatrix_designated, logicDesignated_j3] using
    hcons (φ.realize v)

/-- Mutual definability between `Ł3` and `J3` connectives (`◇x = ¬x →_Ł3 x` and
`x →_Ł3 y = (◇¬x ∨ y) ∧ (¬x ∨ ◇y)`) together with consequence separation (`p ⊢_Ł3 ¬◇¬p` fails in
`J3`, while `∅ ⊢_J3 p ∨ ¬p` fails in `Ł3`; `CaseStudies.tex`, lines 1040–1069). -/
theorem lukasiewicz_j3_interdefinable_and_distinct :
    (∀ x : Fin 3, setteNeg x = lukImp (lukNeg x) x) ∧
    (∀ x y : Fin 3,
      lukImp x y =
        lukConj (lukDisj (setteNeg (lukNeg x)) y) (lukDisj (lukNeg x) (setteNeg y))) ∧
    (let p : (logicLanguage .j3).Term Unit := Term.var ()
     let np := mkUnaryTerm (tag := .j3) .neg (by decide) p
     let dnp := mkUnaryTerm (tag := .j3) .diam (by decide) np
     let ndnp := mkUnaryTerm (tag := .j3) .neg (by decide) dnp
     let p_or_np := mkBinaryTerm (tag := .j3) .disj (by decide) p np
     (∀ v : Unit → Fin 3, v () ∈ desOne → ndnp.realize v ∈ desOne) ∧
       ¬ (logicMatrix .j3).setFmlaRel Unit {p} ndnp ∧
       (logicMatrix .j3).setFmlaRel Unit ∅ p_or_np ∧
       ¬ (∀ v : Unit → Fin 3, p_or_np.realize v ∈ desOne)) := by
  refine ⟨fun x ↦ by fin_cases x <;> rfl, fun x y ↦ by fin_cases x <;> fin_cases y <;> rfl, ?_⟩
  refine ⟨fun v hv ↦ ?_, fun h ↦ ?_, fun v _ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_desOne_iff] at hv ⊢; change lukNeg (setteNeg (lukNeg (v ()))) = valOne; rw [hv]; rfl
  · have hD := h (fun _ ↦ valHalf) fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ]
      simp only [logicMatrix_designated, logicDesignated_j3, mem_desTwo_iff]; decide
    simp only [logicMatrix_designated, logicDesignated_j3, mem_desTwo_iff] at hD
    exact absurd hD (by decide)
  · simp only [logicMatrix_designated, logicDesignated_j3, mem_desTwo_iff]
    have hem : ∀ x : Fin 3, lukDisj x (lukNeg x) = valHalf ∨ lukDisj x (lukNeg x) = valOne := by
      decide
    exact hem (v ())
  · have hD := h (fun _ ↦ valHalf); rw [mem_desOne_iff] at hD; exact absurd hD (by decide)

/-! ### Gödel Logic `G3` and Post Logic `P3` -/

/-- Gödel negation satisfies `¬_G3 x = x →_G3 0`, and Post's cyclic negation has order 3 and
generates all three truth constants from `{¬_P3, ∧_min, ∨_max}` (`CaseStudies.tex`, lines
1105–1195). -/
theorem godel_and_post_connective_identities (x : Fin 3) :
    godelNeg x = godelImp x 0 ∧
      postNeg (postNeg (postNeg x)) = x ∧
      lukDisj x (lukDisj (postNeg x) (postNeg (postNeg x))) = valOne ∧
      lukConj x (lukConj (postNeg x) (postNeg (postNeg x))) = valZero := by
  fin_cases x <;> decide

private theorem evalPostNeg (x) : evalUnarySym .post .neg x = postNeg x := rfl
private theorem evalPostConj (x y) : evalBinarySym .post .conj x y = lukConj x y := rfl
private theorem evalPostDisj (x y) : evalBinarySym .post .disj x y = lukDisj x y := rfl

private def postNegT {k : ℕ} (t : (logicLanguage .post).Term (Fin k)) :
    (logicLanguage .post).Term (Fin k) := mkUnaryTerm (tag := .post) .neg (by decide) t

private def postTop {k : ℕ} (hk : 0 < k) : (logicLanguage .post).Term (Fin k) :=
  let x : (logicLanguage .post).Term (Fin k) := Term.var ⟨0, hk⟩
  mkBinaryTerm (tag := .post) .disj (by decide) x
    (mkBinaryTerm (tag := .post) .disj (by decide) (postNegT x) (postNegT (postNegT x)))
private theorem realize_postTop {k : ℕ} (hk : 0 < k) (v : Fin k → Fin 3) :
    (postTop hk).realize v = valOne := by
  simp only [postTop, postNegT, realize_mkBinaryTerm, realize_mkUnaryTerm, Term.realize_var,
    evalPostDisj, evalPostNeg]
  exact (godel_and_post_connective_identities (v ⟨0, hk⟩)).2.2.1

private def postConst {k : ℕ} (hk : 0 < k) : Fin 3 → (logicLanguage .post).Term (Fin k)
  | 2 => postTop hk
  | 1 => postNegT (postTop hk)
  | 0 => postNegT (postNegT (postTop hk))
private theorem realize_postConst {k : ℕ} (hk : 0 < k) (c : Fin 3) (v : Fin k → Fin 3) :
    (postConst hk c).realize v = c := by
  fin_cases c <;> simp [postConst, postNegT, realize_mkUnaryTerm, evalPostNeg, realize_postTop]

private def postIndZero {k : ℕ} (t : (logicLanguage .post).Term (Fin k)) :
    (logicLanguage .post).Term (Fin k) :=
  postNegT (postNegT (mkBinaryTerm (tag := .post) .disj (by decide) t (postNegT (postNegT t))))
private theorem realize_postIndZero {k : ℕ} (t : (logicLanguage .post).Term (Fin k))
    (v : Fin k → Fin 3) : (postIndZero t).realize v = if t.realize v = 0 then 2 else 0 := by
  simp only [postIndZero, postNegT, realize_mkUnaryTerm, realize_mkBinaryTerm,
    evalPostNeg, evalPostDisj]
  have h : ∀ x : Fin 3, postNeg (postNeg (lukDisj x (postNeg (postNeg x)))) =
      if x = 0 then 2 else 0 := by decide
  exact h (t.realize v)

private def postInd {k : ℕ} (i : Fin k) : Fin 3 → (logicLanguage .post).Term (Fin k)
  | 0 => postIndZero (Term.var i)
  | 1 => postIndZero (postNegT (Term.var i))
  | 2 => postIndZero (postNegT (postNegT (Term.var i)))
private theorem realize_postInd {k : ℕ} (i : Fin k) (c : Fin 3) (v : Fin k → Fin 3) :
    (postInd i c).realize v = if v i = c then 2 else 0 := by
  have h1 : ∀ x : Fin 3, postNeg x = 0 ↔ x = 1 := by decide
  have h2 : ∀ x : Fin 3, postNeg (postNeg x) = 0 ↔ x = 2 := by decide
  match c with
  | 0 => exact realize_postIndZero (Term.var i) v
  | 1 => simp only [postInd, realize_postIndZero, postNegT, realize_mkUnaryTerm,
           Term.realize_var, evalPostNeg, h1]
  | 2 => simp only [postInd, realize_postIndZero, postNegT, realize_mkUnaryTerm,
           Term.realize_var, evalPostNeg, h2]

private def foldPostConj {k : ℕ} (hk : 0 < k) :
    List ((logicLanguage .post).Term (Fin k)) → (logicLanguage .post).Term (Fin k)
  | [] => postConst hk 2
  | t :: ts => mkBinaryTerm (tag := .post) .conj (by decide) t (foldPostConj hk ts)
private theorem realize_foldPostConj_two {k : ℕ} (hk : 0 < k) (v : Fin k → Fin 3) :
    ∀ l : List ((logicLanguage .post).Term (Fin k)),
      (∀ t ∈ l, t.realize v = 2) → (foldPostConj hk l).realize v = 2
  | [], _ => realize_postConst hk 2 v
  | t :: ts, h => by
    simp only [foldPostConj, realize_mkBinaryTerm, evalPostConj, lukConj_apply,
      h t List.mem_cons_self,
      realize_foldPostConj_two hk v ts fun s hs ↦ h s (List.mem_cons_of_mem t hs)]; rfl
private theorem realize_foldPostConj_zero {k : ℕ} (hk : 0 < k) (v : Fin k → Fin 3) :
    ∀ l : List ((logicLanguage .post).Term (Fin k)),
      (∃ t ∈ l, t.realize v = 0) → (foldPostConj hk l).realize v = 0
  | [], ⟨_, h, _⟩ => nomatch h
  | t :: ts, ⟨s, hs, hs0⟩ => by
    simp only [foldPostConj, realize_mkBinaryTerm, evalPostConj, lukConj_apply]
    rcases List.mem_cons.mp hs with rfl | hs'
    · rw [hs0]; exact min_eq_left (Fin.zero_le _)
    · rw [realize_foldPostConj_zero hk v ts ⟨s, hs', hs0⟩]; exact min_eq_right (Fin.zero_le _)

private def postTupleInd {k : ℕ} (hk : 0 < k) (a : Fin k → Fin 3) :
    (logicLanguage .post).Term (Fin k) :=
  foldPostConj hk ((List.finRange k).map fun i ↦ postInd i (a i))
private theorem realize_postTupleInd {k : ℕ} (hk : 0 < k) (a v : Fin k → Fin 3) :
    (postTupleInd hk a).realize v = if v = a then 2 else 0 := by
  by_cases hva : v = a
  · simp only [hva, ↓reduceIte]
    refine realize_foldPostConj_two hk a _ fun t ht ↦ ?_
    rcases List.mem_map.mp ht with ⟨i, _, rfl⟩; simp [realize_postInd]
  · simp only [hva, ↓reduceIte]
    have hex : ∃ i : Fin k, v i ≠ a i := by by_contra h; push Not at h; exact hva (funext h)
    rcases hex with ⟨i, hi⟩
    refine realize_foldPostConj_zero hk v _ ⟨postInd i (a i),
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, by simp [realize_postInd, hi]⟩

private def foldPostDisj {k : ℕ} (hk : 0 < k) :
    List ((logicLanguage .post).Term (Fin k)) → (logicLanguage .post).Term (Fin k)
  | [] => postConst hk 0
  | t :: ts => mkBinaryTerm (tag := .post) .disj (by decide) t (foldPostDisj hk ts)
private theorem realize_foldPostDisj_le {k : ℕ} (hk : 0 < k) (v : Fin k → Fin 3) (c : Fin 3) :
    ∀ l : List ((logicLanguage .post).Term (Fin k)),
      (∀ t ∈ l, t.realize v ≤ c) → (foldPostDisj hk l).realize v ≤ c
  | [], _ => by rw [foldPostDisj, realize_postConst]; exact Fin.zero_le c
  | t :: ts, h => by
    simp only [foldPostDisj, realize_mkBinaryTerm, evalPostDisj, lukDisj_apply]
    exact max_le (h t List.mem_cons_self)
      (realize_foldPostDisj_le hk v c ts fun s hs ↦ h s (List.mem_cons_of_mem t hs))
private theorem le_realize_foldPostDisj {k : ℕ} (hk : 0 < k) (v : Fin k → Fin 3) (c : Fin 3) :
    ∀ l : List ((logicLanguage .post).Term (Fin k)),
      (∃ t ∈ l, c ≤ t.realize v) → c ≤ (foldPostDisj hk l).realize v
  | [], ⟨_, h, _⟩ => nomatch h
  | t :: ts, ⟨s, hs, hsc⟩ => by
    simp only [foldPostDisj, realize_mkBinaryTerm, evalPostDisj, lukDisj_apply]
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact le_max_of_le_left hsc
    · exact le_max_of_le_right (le_realize_foldPostDisj hk v c ts ⟨s, hs', hsc⟩)

/-- Full `k`-ary functional completeness of Post's three-valued logic `P3` (`{¬_P3, ∧_min, ∨_max}`):
every operation `f : (Fin k → Fin 3) → Fin 3` of positive arity `k > 0` is realized by a term in
`(logicLanguage .post).Term (Fin k)` (`CaseStudies.tex`, line 1168). The condition `0 < k` is
necessary because `logicLanguage .post` has no nullary constants, so `Term (Fin 0)` is empty. -/
theorem post_functionally_complete {k : ℕ} (hk : 0 < k) (f : (Fin k → Fin 3) → Fin 3) :
    ∃ φ : (logicLanguage .post).Term (Fin k), ∀ v : Fin k → Fin 3, φ.realize v = f v := by
  classical
  let terms : List ((logicLanguage .post).Term (Fin k)) :=
    (Finset.univ : Finset (Fin k → Fin 3)).toList.map fun a ↦
      mkBinaryTerm (tag := .post) .conj (by decide) (postConst hk (f a)) (postTupleInd hk a)
  refine ⟨foldPostDisj hk terms, fun v ↦ le_antisymm ?_ ?_⟩
  · refine realize_foldPostDisj_le hk v (f v) terms fun t ht ↦ ?_
    rcases List.mem_map.mp ht with ⟨a, _, rfl⟩
    simp only [realize_mkBinaryTerm, evalPostConj, lukConj_apply,
      realize_postConst, realize_postTupleInd]
    by_cases hva : v = a
    · simp only [hva, ↓reduceIte]; exact min_le_left _ _
    · simp only [hva, ↓reduceIte, min_eq_right (Fin.zero_le _)]; exact Fin.zero_le _
  · refine le_realize_foldPostDisj hk v (f v) terms
      ⟨mkBinaryTerm (tag := .post) .conj (by decide) (postConst hk (f v)) (postTupleInd hk v),
        List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩, ?_⟩
    simp only [realize_mkBinaryTerm, evalPostConj, lukConj_apply,
      realize_postConst, realize_postTupleInd, ↓reduceIte]
    have hle : ∀ x : Fin 3, x ≤ 2 := by decide
    exact le_min le_rfl (hle (f v))

end Papers.arxiv_2401_03274
