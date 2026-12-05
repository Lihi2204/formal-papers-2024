module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Engström, "Generalized quantifiers
   using team semantics", arXiv:2404.17295, https://arxiv.org/abs/2404.17295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula

/-!
# Maximal Team Logic (`mt`-Logic) Syntax, Semantics, Locality, and Equivalences

Syntax (`MtFormula`) and maximal team semantics (`MtModels`, `MtModelsSentence`) for `mt`-logic
from Section 2.1–2.2 of Engström's *"Generalized quantifiers using team semantics"*
(`quantifiers_by_teams_arxiv.tex`), together with:

1. Arity-increasing quantifier characterizations (`mtModels_ex_iff_extendRel`,
   `mtModels_all_iff_extendRel`).
2. Conservativity over untangled first-order formulas (`mtModels_ofFOFormula_iff`,
   `mtModels_iff_denot_of_isFirstOrder`).
3. Weak locality (`mtModels_iff_teamEx_and_teamAll`, `mtModels_all_iff_teamEx`), sharp
   multi-variable repairs (`mtModels_allList_of_mtModels_teamExList`,
   `mtModels_allList_iff_teamExList_of_length_le_one`,
   `mtModels_allList_iff_teamExList_of_subsingleton`,
   `exists_teamAllList_eq_teamExList_iff_mtModels_teamExList`), and the explicit
   counterexample (`exists_not_mtModels_allList_iff_teamExList`) showing that iterated `allList`
   equivalence fails for two or more variables on nontrivial structures.
4. Model-existence for `NoExtAnd`/`IsFirstOrder` formulas (`exists_mtModels_of_noExtAnd`,
   `exists_mtModels_of_isFirstOrder`) and the external-conjunction counterexample
   (`not_exists_mtModels_extAnd`).
5. The top formula `topFormula`, its characterization (`mtModels_topFormula_iff`), and the
   flatness-emulating representation for all first-order formulas
   (`mtModels_ofFOFormula_and_topFormula_iff`).

## Source correspondence

- `quantifiers_by_teams_arxiv.tex` Section 2.1 (lines 420–625): `MtFormula`, `MtModels`,
  arity-increasing characterizations, repaired `\label{lem2}`, and `extAnd`-free
  team existence.
- `quantifiers_by_teams_arxiv.tex` Section 2.2 (lines 627–664): `topFormula`, and the general
  observation on `topFormula`.
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w u' v

@[expose] public section

/-- Formulas of maximal team logic (`mt`-logic) in negation normal form over language `L` and
variable carrier `V`, extending first-order connectives (`and` `⩟`, `or` `⩣`) with external
conjunction (`extAnd` `∧`) and disjunction (`extOr` `∨`). -/
inductive MtFormula (L : Language.{u, w}) (V : Type u') : Type max u w u' where
  /-- First-order literal (`At` or `¬ At`). -/
  | lit (ℓ : Literal L V) : MtFormula L V
  /-- Internal (multiplicative/tensor) conjunction `φ ⩟ ψ`. -/
  | and (φ ψ : MtFormula L V) : MtFormula L V
  /-- Internal (split/tensor) disjunction `φ ⩣ ψ`. -/
  | or (φ ψ : MtFormula L V) : MtFormula L V
  /-- External (classical/additive) conjunction `φ ∧ ψ`. -/
  | extAnd (φ ψ : MtFormula L V) : MtFormula L V
  /-- External (intuitionistic/additive) disjunction `φ ∨ ψ`. -/
  | extOr (φ ψ : MtFormula L V) : MtFormula L V
  /-- Existential quantification `∃ x φ`. -/
  | ex (x : V) (φ : MtFormula L V) : MtFormula L V
  /-- Universal quantification `∀ x φ`. -/
  | all (x : V) (φ : MtFormula L V) : MtFormula L V

variable {L : Language.{u, w}} {V : Type u'} {M : Type v}

/-- Free variables `fv(φ)` of an `mt`-logic formula. -/
def MtFormula.fv [DecidableEq V] : MtFormula L V → Finset V
  | .lit ℓ => ℓ.fv
  | .and φ ψ | .or φ ψ | .extAnd φ ψ | .extOr φ ψ => φ.fv ∪ ψ.fv
  | .ex x φ | .all x φ => φ.fv.erase x

/-- Bound variables `bv(φ)` of an `mt`-logic formula. -/
def MtFormula.bv [DecidableEq V] : MtFormula L V → Finset V
  | .lit _ => ∅
  | .and φ ψ | .or φ ψ | .extAnd φ ψ | .extOr φ ψ => φ.bv ∪ ψ.bv
  | .ex x φ | .all x φ => insert x φ.bv

/-- All occurring variables (free and bound) of an `mt`-logic formula. -/
def MtFormula.vars [DecidableEq V] : MtFormula L V → Finset V
  | .lit ℓ => ℓ.fv
  | .and φ ψ | .or φ ψ | .extAnd φ ψ | .extOr φ ψ => φ.vars ∪ ψ.vars
  | .ex x φ | .all x φ => insert x φ.vars

/-- An `mt`-logic formula is first-order when it contains neither `extAnd` nor `extOr`. -/
def MtFormula.IsFirstOrder : MtFormula L V → Prop
  | .lit _ => True
  | .and φ ψ | .or φ ψ => φ.IsFirstOrder ∧ ψ.IsFirstOrder
  | .extAnd _ _ | .extOr _ _ => False
  | .ex _ φ | .all _ φ => φ.IsFirstOrder

/-- An `mt`-logic formula contains no external conjunction `extAnd`. -/
def MtFormula.NoExtAnd : MtFormula L V → Prop
  | .lit _ => True
  | .and φ ψ | .or φ ψ | .extOr φ ψ => φ.NoExtAnd ∧ ψ.NoExtAnd
  | .extAnd _ _ => False
  | .ex _ φ | .all _ φ => φ.NoExtAnd

/-- No quantifier `Qx` appears inside the scope of another quantifier `Q'x`. -/
def MtFormula.NoNestedRebinding [DecidableEq V] : MtFormula L V → Prop
  | .lit _ => True
  | .and φ ψ | .or φ ψ | .extAnd φ ψ | .extOr φ ψ =>
      φ.NoNestedRebinding ∧ ψ.NoNestedRebinding
  | .ex x φ | .all x φ => x ∉ φ.bv ∧ φ.NoNestedRebinding

/-- An `mt`-logic formula is untangled if it has no nested rebinding of the same bound variable
and no variable is both free and bound. -/
def MtFormula.Untangled [DecidableEq V] (φ : MtFormula L V) : Prop :=
  φ.NoNestedRebinding ∧ Disjoint φ.fv φ.bv

/-- Embedding of an NNF first-order formula `FOFormula L V` into `MtFormula L V`. -/
def MtFormula.ofFOFormula : FOFormula L V → MtFormula L V
  | .lit ℓ => .lit ℓ
  | .and φ ψ => .and (ofFOFormula φ) (ofFOFormula ψ)
  | .or φ ψ => .or (ofFOFormula φ) (ofFOFormula ψ)
  | .ex x φ => .ex x (ofFOFormula φ)
  | .all x φ => .all x (ofFOFormula φ)

/-- Partial conversion from an `MtFormula L V` back to `FOFormula L V` when first-order. -/
def MtFormula.toFOFormula : MtFormula L V → Option (FOFormula L V)
  | .lit ℓ => some (.lit ℓ)
  | .and φ ψ => Option.map₂ FOFormula.and φ.toFOFormula ψ.toFOFormula
  | .or φ ψ => Option.map₂ FOFormula.or φ.toFOFormula ψ.toFOFormula
  | .extAnd _ _ | .extOr _ _ => none
  | .ex x φ => φ.toFOFormula.map (.ex x)
  | .all x φ => φ.toFOFormula.map (.all x)

/-- Iterated universal quantification `∀ w₁ ... ∀ wₖ φ` over a list of variables. -/
def MtFormula.allList (ws : List V) (φ : MtFormula L V) : MtFormula L V :=
  ws.foldr MtFormula.all φ

/-- Iterated existential quantification `∃ w₁ ... ∃ wₖ φ` over a list of variables. -/
def MtFormula.exList (ws : List V) (φ : MtFormula L V) : MtFormula L V :=
  ws.foldr MtFormula.ex φ

/-- Maximal team satisfaction relation `M, X ⊨_mt φ`. -/
def MtModels [L.Structure M] [Nonempty M] [DecidableEq V] (X : DomTeam V M) :
    MtFormula L V → Prop
  | .lit ℓ => ∀ s, HasDom s X.dom → (s ∈ X ↔ ℓ.Realize (toTotal s))
  | .and φ ψ => ∃ Y Z : DomTeam V M, X.IsInter Y Z ∧ MtModels Y φ ∧ MtModels Z ψ
  | .or φ ψ => ∃ Y Z : DomTeam V M, X.IsUnion Y Z ∧ MtModels Y φ ∧ MtModels Z ψ
  | .extAnd φ ψ => MtModels X φ ∧ MtModels X ψ
  | .extOr φ ψ => MtModels X φ ∨ MtModels X ψ
  | .ex x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamEx x = X.teamEx x ∧ MtModels Y φ
  | .all x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamAll x = X.teamEx x ∧ MtModels Y φ

/-- Sentence satisfaction `M ⊨_mt σ`, evaluated on the singleton empty-domain team `{ε}`. -/
def MtModelsSentence [L.Structure M] [Nonempty M] [DecidableEq V] (σ : MtFormula L V) : Prop :=
  MtModels (DomTeam.singletonEmpty : DomTeam V M) σ

/-- The top-like `mt`-logic formula `⊤_{ws} = ∃ ws (w₀ = w₀ ∨ w₀ ≠ w₀)`. -/
def topFormula (w₀ : V) (ws : List V) : MtFormula L V :=
  MtFormula.exList ws
    (.extOr (.lit (.pos (.eq (.var w₀) (.var w₀)))) (.lit (.neg (.eq (.var w₀) (.var w₀)))))

end

public section

variable {L : Language.{u, w}} {V : Type u'} {M : Type v}

lemma topFormula_def (w₀ : V) (ws : List V) :
    topFormula (L := L) w₀ ws =
      MtFormula.exList ws
        (.extOr (.lit (.pos (.eq (.var w₀) (.var w₀))))
          (.lit (.neg (.eq (.var w₀) (.var w₀))))) := rfl

private lemma varFinset_var [DecidableEq V] (v : V) :
    (Term.var v : L.Term V).varFinset = {v} := rfl

private lemma atom_fv_eq [DecidableEq V] (t₁ t₂ : L.Term V) :
    (Atom.eq t₁ t₂).fv = t₁.varFinset ∪ t₂.varFinset := rfl

namespace MtFormula

section SyntaxAndConversionAPI

variable [DecidableEq V]

@[simp] lemma fv_lit (ℓ : Literal L V) : (lit ℓ).fv = ℓ.fv := rfl
@[simp] lemma fv_and (φ ψ : MtFormula L V) : (φ.and ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma fv_or (φ ψ : MtFormula L V) : (φ.or ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma fv_extAnd (φ ψ : MtFormula L V) : (φ.extAnd ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma fv_extOr (φ ψ : MtFormula L V) : (φ.extOr ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma fv_ex (x : V) (φ : MtFormula L V) : (φ.ex x).fv = φ.fv.erase x := rfl
@[simp] lemma fv_all (x : V) (φ : MtFormula L V) : (φ.all x).fv = φ.fv.erase x := rfl

@[simp] lemma bv_lit (ℓ : Literal L V) : (lit ℓ).bv = ∅ := rfl
@[simp] lemma bv_and (φ ψ : MtFormula L V) : (φ.and ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma bv_or (φ ψ : MtFormula L V) : (φ.or ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma bv_extAnd (φ ψ : MtFormula L V) : (φ.extAnd ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma bv_extOr (φ ψ : MtFormula L V) : (φ.extOr ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma bv_ex (x : V) (φ : MtFormula L V) : (φ.ex x).bv = insert x φ.bv := rfl
@[simp] lemma bv_all (x : V) (φ : MtFormula L V) : (φ.all x).bv = insert x φ.bv := rfl

@[simp] lemma vars_lit (ℓ : Literal L V) : (lit ℓ).vars = ℓ.fv := rfl
@[simp] lemma vars_and (φ ψ : MtFormula L V) : (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp] lemma vars_or (φ ψ : MtFormula L V) : (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp] lemma vars_extAnd (φ ψ : MtFormula L V) : (φ.extAnd ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp] lemma vars_extOr (φ ψ : MtFormula L V) : (φ.extOr ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp] lemma vars_ex (x : V) (φ : MtFormula L V) : (φ.ex x).vars = insert x φ.vars := rfl
@[simp] lemma vars_all (x : V) (φ : MtFormula L V) : (φ.all x).vars = insert x φ.vars := rfl

lemma vars_eq_fv_union_bv (φ : MtFormula L V) : φ.vars = φ.fv ∪ φ.bv := by
  induction φ with
  | lit _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | extAnd _ _ ih₁ ih₂ | extOr _ _ ih₁ ih₂ =>
    ext v; simp [ih₁, ih₂]; tauto
  | ex x _ ih | all x _ ih => ext v; by_cases hv : v = x <;> simp [ih, hv]

@[simp] lemma noNestedRebinding_lit (ℓ : Literal L V) :
    (lit ℓ).NoNestedRebinding ↔ True := Iff.rfl
@[simp] lemma noNestedRebinding_and (φ ψ : MtFormula L V) :
    (φ.and ψ).NoNestedRebinding ↔ φ.NoNestedRebinding ∧ ψ.NoNestedRebinding := Iff.rfl
@[simp] lemma noNestedRebinding_or (φ ψ : MtFormula L V) :
    (φ.or ψ).NoNestedRebinding ↔ φ.NoNestedRebinding ∧ ψ.NoNestedRebinding := Iff.rfl
@[simp] lemma noNestedRebinding_extAnd (φ ψ : MtFormula L V) :
    (φ.extAnd ψ).NoNestedRebinding ↔ φ.NoNestedRebinding ∧ ψ.NoNestedRebinding := Iff.rfl
@[simp] lemma noNestedRebinding_extOr (φ ψ : MtFormula L V) :
    (φ.extOr ψ).NoNestedRebinding ↔ φ.NoNestedRebinding ∧ ψ.NoNestedRebinding := Iff.rfl
@[simp] lemma noNestedRebinding_ex (x : V) (φ : MtFormula L V) :
    (φ.ex x).NoNestedRebinding ↔ x ∉ φ.bv ∧ φ.NoNestedRebinding := Iff.rfl
@[simp] lemma noNestedRebinding_all (x : V) (φ : MtFormula L V) :
    (φ.all x).NoNestedRebinding ↔ x ∉ φ.bv ∧ φ.NoNestedRebinding := Iff.rfl

lemma untangled_def (φ : MtFormula L V) :
    φ.Untangled = (φ.NoNestedRebinding ∧ Disjoint φ.fv φ.bv) := rfl
lemma untangled_iff (φ : MtFormula L V) :
    φ.Untangled ↔ φ.NoNestedRebinding ∧ Disjoint φ.fv φ.bv := Iff.rfl

@[simp] lemma ofFOFormula_fv (φ : FOFormula L V) : (ofFOFormula φ).fv = φ.fv := by
  induction φ <;> simp_all [ofFOFormula]
@[simp] lemma ofFOFormula_bv (φ : FOFormula L V) : (ofFOFormula φ).bv = φ.bv := by
  induction φ <;> simp_all [ofFOFormula]

@[simp] lemma ofFOFormula_noNestedRebinding (φ : FOFormula L V) :
    (ofFOFormula φ).NoNestedRebinding ↔ φ.NoNestedRebinding := by
  induction φ with
  | lit _ => exact Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | ex _ _ ih | all _ _ ih => exact and_congr (by simp) ih

@[simp] lemma ofFOFormula_untangled (φ : FOFormula L V) :
    (ofFOFormula φ).Untangled ↔ φ.Untangled :=
  and_congr (ofFOFormula_noNestedRebinding φ) (by simp)

@[simp] lemma fv_allList (ws : List V) (φ : MtFormula L V) :
    (allList ws φ).fv = φ.fv \ ws.toFinset := by
  induction ws with | nil => simp [allList] | cons w _ ih =>
    change (allList _ φ).fv.erase w = _; rw [ih]; ext v; simp [and_left_comm]

@[simp] lemma fv_exList (ws : List V) (φ : MtFormula L V) :
    (exList ws φ).fv = φ.fv \ ws.toFinset := by
  induction ws with | nil => simp [exList] | cons w _ ih =>
    change (exList _ φ).fv.erase w = _; rw [ih]; ext v; simp [and_left_comm]

@[simp] lemma bv_allList (ws : List V) (φ : MtFormula L V) :
    (allList ws φ).bv = ws.toFinset ∪ φ.bv := by
  induction ws with | nil => simp [allList] | cons w _ ih =>
    rw [List.toFinset_cons, Finset.insert_union]; exact congrArg (insert w) ih

@[simp] lemma bv_exList (ws : List V) (φ : MtFormula L V) :
    (exList ws φ).bv = ws.toFinset ∪ φ.bv := by
  induction ws with | nil => simp [exList] | cons w _ ih =>
    rw [List.toFinset_cons, Finset.insert_union]; exact congrArg (insert w) ih

end SyntaxAndConversionAPI

section ConversionAndSemanticsAPI

@[simp] lemma isFirstOrder_lit (ℓ : Literal L V) : (lit ℓ).IsFirstOrder ↔ True := Iff.rfl
@[simp] lemma isFirstOrder_and (φ ψ : MtFormula L V) :
    (φ.and ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := Iff.rfl
@[simp] lemma isFirstOrder_or (φ ψ : MtFormula L V) :
    (φ.or ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := Iff.rfl
@[simp] lemma isFirstOrder_extAnd (φ ψ : MtFormula L V) :
    (φ.extAnd ψ).IsFirstOrder ↔ False := Iff.rfl
@[simp] lemma isFirstOrder_extOr (φ ψ : MtFormula L V) :
    (φ.extOr ψ).IsFirstOrder ↔ False := Iff.rfl
@[simp] lemma isFirstOrder_ex (x : V) (φ : MtFormula L V) :
    (φ.ex x).IsFirstOrder ↔ φ.IsFirstOrder := Iff.rfl
@[simp] lemma isFirstOrder_all (x : V) (φ : MtFormula L V) :
    (φ.all x).IsFirstOrder ↔ φ.IsFirstOrder := Iff.rfl

@[simp] lemma noExtAnd_lit (ℓ : Literal L V) : (lit ℓ).NoExtAnd ↔ True := Iff.rfl
@[simp] lemma noExtAnd_and (φ ψ : MtFormula L V) :
    (φ.and ψ).NoExtAnd ↔ φ.NoExtAnd ∧ ψ.NoExtAnd := Iff.rfl
@[simp] lemma noExtAnd_or (φ ψ : MtFormula L V) :
    (φ.or ψ).NoExtAnd ↔ φ.NoExtAnd ∧ ψ.NoExtAnd := Iff.rfl
@[simp] lemma noExtAnd_extAnd (φ ψ : MtFormula L V) : (φ.extAnd ψ).NoExtAnd ↔ False := Iff.rfl
@[simp] lemma noExtAnd_extOr (φ ψ : MtFormula L V) :
    (φ.extOr ψ).NoExtAnd ↔ φ.NoExtAnd ∧ ψ.NoExtAnd := Iff.rfl
@[simp] lemma noExtAnd_ex (x : V) (φ : MtFormula L V) : (φ.ex x).NoExtAnd ↔ φ.NoExtAnd := Iff.rfl
@[simp] lemma noExtAnd_all (x : V) (φ : MtFormula L V) :
    (φ.all x).NoExtAnd ↔ φ.NoExtAnd := Iff.rfl

lemma IsFirstOrder.noExtAnd {φ : MtFormula L V} (h : φ.IsFirstOrder) : φ.NoExtAnd := by
  induction φ <;> simp_all

@[simp] lemma ofFOFormula_lit (ℓ : Literal L V) : ofFOFormula (.lit ℓ) = .lit ℓ := rfl
@[simp] lemma ofFOFormula_and (φ ψ : FOFormula L V) :
    ofFOFormula (.and φ ψ) = .and (ofFOFormula φ) (ofFOFormula ψ) := rfl
@[simp] lemma ofFOFormula_or (φ ψ : FOFormula L V) :
    ofFOFormula (.or φ ψ) = .or (ofFOFormula φ) (ofFOFormula ψ) := rfl
@[simp] lemma ofFOFormula_ex (x : V) (φ : FOFormula L V) :
    ofFOFormula (.ex x φ) = .ex x (ofFOFormula φ) := rfl
@[simp] lemma ofFOFormula_all (x : V) (φ : FOFormula L V) :
    ofFOFormula (.all x φ) = .all x (ofFOFormula φ) := rfl
@[simp] lemma ofFOFormula_isFirstOrder (φ : FOFormula L V) : (ofFOFormula φ).IsFirstOrder := by
  induction φ <;> simp_all [ofFOFormula]
@[simp] lemma toFOFormula_ofFOFormula (φ : FOFormula L V) :
    (ofFOFormula φ).toFOFormula = some φ := by induction φ <;> simp_all [ofFOFormula, toFOFormula]

lemma ofFOFormula_eq_of_toFOFormula_eq_some {φ : MtFormula L V} {ψ : FOFormula L V}
    (h : φ.toFOFormula = some ψ) : ofFOFormula ψ = φ := by
  induction φ generalizing ψ with
  | lit _ => simp only [toFOFormula, Option.some.injEq] at h; subst h; rfl
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    cases h₁ : φ₁.toFOFormula <;> cases h₂ : φ₂.toFOFormula <;>
      simp_all [toFOFormula, Option.map₂]; subst h; simp [ih₁, ih₂]
  | extAnd _ _ | extOr _ _ => simp [toFOFormula] at h
  | ex _ φ ih | all _ φ ih =>
    cases h₁ : φ.toFOFormula <;> simp_all [toFOFormula]; subst h; simp [ih]

lemma isFirstOrder_iff_isSome_toFOFormula (φ : MtFormula L V) :
    φ.IsFirstOrder ↔ φ.toFOFormula.isSome := by
  induction φ with
  | lit _ => simp [toFOFormula]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    cases h₁ : φ₁.toFOFormula <;> cases h₂ : φ₂.toFOFormula <;>
      simp_all [toFOFormula, Option.map₂]
  | extAnd _ _ | extOr _ _ => simp [toFOFormula]
  | ex _ φ ih | all _ φ ih => cases h₁ : φ.toFOFormula <;> simp_all [toFOFormula]

lemma exists_ofFOFormula_of_isFirstOrder {φ : MtFormula L V} (h : φ.IsFirstOrder) :
    ∃ ψ : FOFormula L V, ofFOFormula ψ = φ := by
  obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.mp ((isFirstOrder_iff_isSome_toFOFormula φ).mp h)
  exact ⟨ψ, ofFOFormula_eq_of_toFOFormula_eq_some hψ⟩

@[simp] lemma allList_nil (φ : MtFormula L V) : allList [] φ = φ := rfl
@[simp] lemma allList_cons (w : V) (ws : List V) (φ : MtFormula L V) :
    allList (w :: ws) φ = .all w (allList ws φ) := rfl
lemma allList_def (ws : List V) (φ : MtFormula L V) : allList ws φ = ws.foldr all φ := rfl
@[simp] lemma exList_nil (φ : MtFormula L V) : exList [] φ = φ := rfl
@[simp] lemma exList_cons (w : V) (ws : List V) (φ : MtFormula L V) :
    exList (w :: ws) φ = .ex w (exList ws φ) := rfl
lemma exList_def (ws : List V) (φ : MtFormula L V) : exList ws φ = ws.foldr ex φ := rfl

end ConversionAndSemanticsAPI

end MtFormula

@[simp] lemma topFormula_fv [DecidableEq V] {w₀ : V} {ws : List V} (hw₀ : w₀ ∈ ws) :
    (topFormula (L := L) w₀ ws).fv = ∅ := by
  simp only [topFormula_def, MtFormula.fv_exList, MtFormula.fv_extOr, MtFormula.fv_lit,
    Literal.fv_pos, Literal.fv_neg, atom_fv_eq, varFinset_var, Finset.union_self]
  ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset,
    Finset.notMem_empty, iff_false, not_and, Decidable.not_not]
  rintro rfl; exact hw₀

section SemanticsAPI

variable [L.Structure M] [Nonempty M] [DecidableEq V]

@[simp] lemma mtModels_lit (X : DomTeam V M) (ℓ : Literal L V) :
    MtModels X (.lit ℓ) ↔ ∀ s, HasDom s X.dom → (s ∈ X ↔ ℓ.Realize (toTotal s)) := Iff.rfl
@[simp] lemma mtModels_and (X : DomTeam V M) (φ ψ : MtFormula L V) :
    MtModels X (.and φ ψ) ↔
      ∃ Y Z : DomTeam V M, X.IsInter Y Z ∧ MtModels Y φ ∧ MtModels Z ψ := Iff.rfl
@[simp] lemma mtModels_or (X : DomTeam V M) (φ ψ : MtFormula L V) :
    MtModels X (.or φ ψ) ↔
      ∃ Y Z : DomTeam V M, X.IsUnion Y Z ∧ MtModels Y φ ∧ MtModels Z ψ := Iff.rfl
@[simp] lemma mtModels_extAnd (X : DomTeam V M) (φ ψ : MtFormula L V) :
    MtModels X (.extAnd φ ψ) ↔ MtModels X φ ∧ MtModels X ψ := Iff.rfl
@[simp] lemma mtModels_extOr (X : DomTeam V M) (φ ψ : MtFormula L V) :
    MtModels X (.extOr φ ψ) ↔ MtModels X φ ∨ MtModels X ψ := Iff.rfl
@[simp] lemma mtModels_ex (X : DomTeam V M) (x : V) (φ : MtFormula L V) :
    MtModels X (.ex x φ) ↔
      ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamEx x = X.teamEx x ∧ MtModels Y φ := Iff.rfl
@[simp] lemma mtModels_all (X : DomTeam V M) (x : V) (φ : MtFormula L V) :
    MtModels X (.all x φ) ↔
      ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamAll x = X.teamEx x ∧ MtModels Y φ := Iff.rfl
lemma mtModelsSentence_def (σ : MtFormula L V) :
    MtModelsSentence (M := M) σ = MtModels (DomTeam.singletonEmpty : DomTeam V M) σ := rfl
@[simp] lemma mtModelsSentence_iff (σ : MtFormula L V) :
    MtModelsSentence (M := M) σ ↔ MtModels (DomTeam.singletonEmpty : DomTeam V M) σ := Iff.rfl

end SemanticsAPI

section PrivateHelpers

private lemma eq_none_of_notMem_dom {s : V → Option M} {d : Finset V} {x : V}
    (hs : HasDom s d) (hx : x ∉ d) : s x = none :=
  Option.not_isSome_iff_eq_none.mp (mt (hs x).mp hx)

private lemma hasDom_restrictAssign_erase [DecidableEq V] {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) (x : V) : HasDom (restrictAssign s (d.erase x)) (d.erase x) := fun y ↦ by
  by_cases hy : y ∈ d.erase x
  · simp [restrictAssign_apply, hy, (hs y).mpr (Finset.erase_subset _ _ hy)]
  · simp [restrictAssign_apply, hy]

private lemma hasDom_update_erase [DecidableEq V] {s : V → Option M} {d : Finset V} {x : V}
    (hx : x ∈ d) (hs : HasDom s (d.erase x)) (a : M) :
    HasDom (Function.update s x (some a)) d := fun y ↦ by
  by_cases hy : y = x <;> [ (subst hy; simp [hx]); simp [hs y, Finset.mem_erase, hy] ]

private lemma hasDom_update_insert [DecidableEq V] {s : V → Option M} {d : Finset V} {x : V}
    (hs : HasDom s d) (a : M) : HasDom (Function.update s x (some a)) (insert x d) := fun y ↦ by
  by_cases hy : y = x <;> [ (subst hy; simp); simp [hy, hs y] ]

private lemma dom_eq_insert_of_erase_eq [DecidableEq V] {d₁ d₂ : Finset V} {x : V}
    (hx : x ∈ d₁) (heq : d₁.erase x = d₂.erase x) : d₁ = insert x d₂ := by
  ext y; by_cases hy : y = x; · subst hy; simp [hx]
  have hmem : y ∈ d₁.erase x ↔ y ∈ d₂.erase x := by rw [heq]
  simpa [Finset.mem_erase, Finset.mem_insert, hy] using hmem

private lemma update_eq_update_of_notMem [DecidableEq V] {s s' : V → Option M} {d : Finset V}
    {x : V} {a b : M} (hx : x ∉ d) (hs : HasDom s d) (hs' : HasDom s' d)
    (h : Function.update s x (some a) = Function.update s' x (some b)) : s = s' ∧ a = b := by
  refine ⟨funext fun y ↦ ?_, by simpa using congrFun h x⟩
  by_cases hy : y = x
  · subst hy; rw [eq_none_of_notMem_dom hs hx, eq_none_of_notMem_dom hs' hx]
  · simpa [Function.update_of_ne hy] using congrFun h y

private lemma eq_update_restrictAssign_of_update_eq [DecidableEq V] {s t : V → Option M}
    {d : Finset V} {x y : V} {a b : M} (hxy : x ≠ y)
    (ht : HasDom t (insert x (d.erase y))) (hs : HasDom s d)
    (heq : Function.update t y (some b) = Function.update s x (some a)) :
    t = Function.update (restrictAssign s (d.erase y)) x (some a) := funext fun z ↦ by
  by_cases hzx : z = x
  · subst hzx; have h := congrFun heq z
    rw [Function.update_of_ne hxy, Function.update_self] at h; simp [h]
  · rw [Function.update_of_ne hzx]; by_cases hzy : z = y
    · subst hzy; rw [eq_none_of_notMem_dom ht (by simp [hxy.symm]),
        eq_none_of_notMem_dom (hasDom_restrictAssign_erase hs z) (by simp)]
    · have h := congrFun heq z; rw [Function.update_of_ne hzy, Function.update_of_ne hzx] at h
      rw [h, restrictAssign_apply]; split_ifs with hzd; · rfl
      exact eq_none_of_notMem_dom hs (by simpa [Finset.mem_erase, hzy] using hzd)

private lemma mem_teamEx_restrict [DecidableEq V] {X : DomTeam V M} {x : V} (hx : x ∈ X.dom)
    {s : V → Option M} (hs : s ∈ X) :
    ∃ a : M, restrictAssign s (X.dom.erase x) ∈ X.teamEx x ∧
      Function.update (restrictAssign s (X.dom.erase x)) x (some a) = s := by
  obtain ⟨a, ha⟩ := update_erase_restore (X.mem_dom s hs) hx
  exact ⟨a, (DomTeam.mem_teamEx_iff_of_mem hx).mpr
    ⟨hasDom_restrictAssign_erase (X.mem_dom s hs) x, a, ha.symm ▸ hs⟩, ha⟩

private lemma DomTeam.teamEx_comm [DecidableEq V] (x y : V) (X : DomTeam V M) :
    (X.teamEx x).teamEx y = (X.teamEx y).teamEx x := by
  by_cases hxy : x = y; · subst hxy; rfl
  by_cases hx : x ∈ X.dom <;> by_cases hy : y ∈ X.dom
  · refine DomTeam.ext (by simp [Finset.erase_right_comm]) fun s ↦ ?_
    simp only [DomTeam.mem_teamEx_iff_of_mem (by simp [Finset.mem_erase, Ne.symm hxy, hy] :
        y ∈ (X.teamEx x).dom),
      DomTeam.mem_teamEx_iff_of_mem (by simp [Finset.mem_erase, hxy, hx] : x ∈ (X.teamEx y).dom),
      DomTeam.mem_teamEx_iff_of_mem hx, DomTeam.mem_teamEx_iff_of_mem hy,
      DomTeam.teamEx_dom, Finset.erase_right_comm]
    exact ⟨fun ⟨hd, b, _, a, ha⟩ ↦ ⟨hd, a, hasDom_update_erase (by simp [hxy, hx])
        (by simpa [Finset.erase_right_comm] using hd) a, b, by rwa [Function.update_comm hxy]⟩,
      fun ⟨hd, a, _, b, hb⟩ ↦ ⟨hd, b, hasDom_update_erase (by simp [Ne.symm hxy, hy]) hd b,
        a, by rwa [Function.update_comm (Ne.symm hxy)]⟩⟩
  all_goals simp [DomTeam.teamEx_of_notMem, hx, hy]

private lemma DomTeam.teamAll_comm [DecidableEq V] (x y : V) (X : DomTeam V M) :
    (X.teamAll x).teamAll y = (X.teamAll y).teamAll x := by
  by_cases hxy : x = y; · subst hxy; rfl
  by_cases hx : x ∈ X.dom <;> by_cases hy : y ∈ X.dom
  · refine DomTeam.ext (by simp [Finset.erase_right_comm]) fun s ↦ ?_
    simp only [DomTeam.mem_teamAll_iff_of_mem (by simp [Finset.mem_erase, Ne.symm hxy, hy] :
        y ∈ (X.teamAll x).dom),
      DomTeam.mem_teamAll_iff_of_mem (by simp [Finset.mem_erase, hxy, hx] :
        x ∈ (X.teamAll y).dom),
      DomTeam.mem_teamAll_iff_of_mem hx, DomTeam.mem_teamAll_iff_of_mem hy,
      DomTeam.teamAll_dom, Finset.erase_right_comm]
    exact ⟨fun ⟨hd, hb⟩ ↦ ⟨hd, fun a ↦ ⟨hasDom_update_erase (by simp [hxy, hx])
        (by simpa [Finset.erase_right_comm] using hd) a,
        fun b ↦ by rw [Function.update_comm hxy]; exact (hb b).2 a⟩⟩,
      fun ⟨hd, ha⟩ ↦ ⟨hd, fun b ↦ ⟨hasDom_update_erase (by simp [Ne.symm hxy, hy]) hd b,
        fun a ↦ by rw [Function.update_comm (Ne.symm hxy)]; exact (ha a).2 b⟩⟩⟩
  all_goals simp [DomTeam.teamAll_of_notMem, hx, hy]

private lemma DomTeam.teamAll_teamEx_subset_teamEx_teamAll [DecidableEq V] {x y : V}
    {X : DomTeam V M} (hxy : x ≠ y) (hx : x ∈ X.dom) (hy : y ∈ X.dom) :
    (X.teamAll x).teamEx y ⊆ (X.teamEx y).teamAll x := by
  refine ⟨by simp [Finset.erase_right_comm], fun s hs ↦ ?_⟩
  rcases (DomTeam.mem_teamEx_iff_of_mem (by simp [Finset.mem_erase, Ne.symm hxy, hy] :
    y ∈ (X.teamAll x).dom)).mp hs with ⟨hd, b, hb⟩
  rw [DomTeam.mem_teamAll_iff_of_mem hx] at hb
  rw [DomTeam.mem_teamAll_iff_of_mem (by simp [Finset.mem_erase, hxy, hx] : x ∈ (X.teamEx y).dom)]
  refine ⟨by simpa [Finset.erase_right_comm] using hd, fun a ↦ ?_⟩
  rw [DomTeam.mem_teamEx_iff_of_mem hy]
  exact ⟨hasDom_update_erase (by simp [hxy, hx]) (by simpa [Finset.erase_right_comm] using hd) a,
    b, by rw [Function.update_comm hxy]; exact hb.2 a⟩

private lemma DomTeam.teamEx_extendUniv_of_ne [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (Y : DomTeam V M) : (Y.extendUniv x).teamEx y = (Y.teamEx y).extendUniv x := by
  by_cases hy : y ∈ Y.dom
  · refine DomTeam.ext (by simp [Finset.erase_insert_of_ne hxy]) fun t ↦ ?_
    simp only [DomTeam.mem_teamEx_iff_of_mem (by simp [hy] : y ∈ (Y.extendUniv x).dom),
      DomTeam.mem_extendUniv_iff, DomTeam.mem_teamEx_iff_of_mem hy, DomTeam.extendUniv_dom,
      Finset.erase_insert_of_ne hxy]
    constructor
    · rintro ⟨hd, b, s, hs, a, htb⟩; obtain ⟨c, hc⟩ := update_erase_restore (Y.mem_dom s hs) hy
      exact ⟨restrictAssign s (Y.dom.erase y),
        ⟨hasDom_restrictAssign_erase (Y.mem_dom s hs) y, c, hc.symm ▸ hs⟩, a,
        eq_update_restrictAssign_of_update_eq hxy
          (Finset.erase_insert_of_ne hxy ▸ hd) (Y.mem_dom s hs) htb⟩
    · rintro ⟨r, ⟨hdr, b, hb⟩, a, rfl⟩
      exact ⟨hasDom_update_insert hdr a, b, Function.update r y (some b), hb, a,
        Function.update_comm hxy (some a) (some b) r⟩
  · rw [DomTeam.teamEx_of_notMem (by simp [Ne.symm hxy, hy]), DomTeam.teamEx_of_notMem hy]

private lemma restrictAssign_insert_eq [DecidableEq V] {t : V → Option M} {x : V} {A : Finset V}
    {a : M} (ht : HasDom t (insert x A)) (ha : t x = some a) :
    HasDom (restrictAssign t A) A ∧ t = Function.update (restrictAssign t A) x (some a) :=
  ⟨fun z ↦ by
     by_cases hz : z ∈ A; · simp [hz, (ht z).mpr (Finset.mem_insert_of_mem hz)]
     simp [hz],
   funext fun z ↦ by
     by_cases hzx : z = x; · subst hzx; simp [ha]
     by_cases hz : z ∈ A; · simp [hzx, hz]
     have htz : t z = none := eq_none_of_notMem_dom ht (by simp [hzx, hz])
     simp [hzx, hz, htz]⟩

private lemma DomTeam.teamAll_extendUniv_of_ne [DecidableEq V] {x y : V} (hxy : x ≠ y)
    {Y : DomTeam V M} (hx : x ∉ Y.dom) (hy : y ∈ Y.dom) :
    (Y.extendUniv x).teamAll y = (Y.teamAll y).extendUniv x := by
  have hy' : y ∈ (Y.extendUniv x).dom := by simp [hy]
  refine DomTeam.ext (by simp [Finset.erase_insert_of_ne hxy]) fun t ↦ ?_
  simp only [DomTeam.mem_teamAll_iff_of_mem hy', DomTeam.mem_extendUniv_iff,
    DomTeam.mem_teamAll_iff_of_mem hy, DomTeam.extendUniv_dom, Finset.erase_insert_of_ne hxy]
  constructor
  · rintro ⟨hd, hall⟩
    have hd' : HasDom t (insert x (Y.dom.erase y)) := Finset.erase_insert_of_ne hxy ▸ hd
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hd' x).mpr (by simp))
    let r := restrictAssign t (Y.dom.erase y)
    obtain ⟨hdr, htr⟩ := restrictAssign_insert_eq hd' ha
    refine ⟨r, ⟨hdr, fun b ↦ ?_⟩, a, htr⟩; obtain ⟨s, hs, _, hsb⟩ := hall b
    rw [htr, Function.update_comm hxy (some a) (some b) r] at hsb
    rwa [(update_eq_update_of_notMem hx (hasDom_update_erase hy hdr b) (Y.mem_dom s hs) hsb).1]
  · rintro ⟨r, ⟨hdr, hall⟩, a, rfl⟩
    exact ⟨hasDom_update_insert hdr a, fun b ↦ ⟨Function.update r y (some b), hall b, a,
      Function.update_comm hxy (some a) (some b) r⟩⟩

private lemma DomTeam.extendUniv_teamEx_eq_self [DecidableEq V] {x : V} {X : DomTeam V M}
    (hx : x ∈ X.dom) (heq : X.teamAll x = X.teamEx x) : (X.teamEx x).extendUniv x = X := by
  rw [DomTeam.extendUniv_teamEx]; refine DomTeam.ext (by simp [hx]) fun s ↦ ?_
  simp only [DomTeam.mem_extendUniv_iff]; constructor
  · rintro ⟨t, ht, a, rfl⟩; obtain ⟨_, hr, _⟩ := mem_teamEx_restrict hx ht
    have hr_all : restrictAssign t (X.dom.erase x) ∈ X.teamAll x := heq ▸ hr
    rw [DomTeam.mem_teamAll_iff_of_mem hx] at hr_all
    have hcon : Function.update t x (some a) =
        Function.update (restrictAssign t (X.dom.erase x)) x (some a) := funext fun z ↦ by
      by_cases hzx : z = x; · subst hzx; simp
      rw [Function.update_of_ne hzx, Function.update_of_ne hzx, restrictAssign_apply]
      split_ifs with hzd; · rfl
      exact eq_none_of_notMem_dom (X.mem_dom t ht) (by simpa [Finset.mem_erase, hzx] using hzd)
    rw [hcon]; exact hr_all.2 a
  · intro hs; obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((X.mem_dom s hs x).mpr hx)
    exact ⟨s, hs, a, funext fun z ↦ by by_cases hzx : z = x <;> simp [hzx, ha]⟩

private lemma DomTeam.teamExList_dom_eq_sdiff [DecidableEq V] (ws : List V) (X : DomTeam V M) :
    (X.teamExList ws).dom = X.dom \ ws.toFinset := by
  induction ws with | nil => simp | cons w _ ih =>
    rw [DomTeam.teamExList_cons, DomTeam.teamEx_dom, ih, List.toFinset_cons]
    ext v; by_cases hv : v = w <;> simp [hv]

private lemma DomTeam.teamAllList_dom_eq_sdiff [DecidableEq V] (ws : List V) (X : DomTeam V M) :
    (X.teamAllList ws).dom = X.dom \ ws.toFinset := by
  induction ws with | nil => simp | cons w _ ih =>
    rw [DomTeam.teamAllList_cons, DomTeam.teamAll_dom, ih, List.toFinset_cons]
    ext v; by_cases hv : v = w <;> simp [hv]

private lemma DomTeam.teamExList_teamEx_comm [DecidableEq V] (ws : List V) (x : V)
    (X : DomTeam V M) : (X.teamExList ws).teamEx x = (X.teamEx x).teamExList ws := by
  induction ws generalizing X with | nil => simp | cons _ _ ih =>
    simp only [DomTeam.teamExList_cons]; rw [DomTeam.teamEx_comm, ih]

private lemma DomTeam.extendUniv_teamExList [DecidableEq V] {ws : List V} {x : V}
    (hx : x ∉ ws) (X : DomTeam V M) :
    (X.extendUniv x).teamExList ws = (X.teamExList ws).extendUniv x := by
  induction ws with | nil => simp | cons _ _ ih =>
    rw [List.mem_cons, not_or] at hx
    simp only [DomTeam.teamExList_cons]; rw [ih hx.2, DomTeam.teamEx_extendUniv_of_ne hx.1]

private lemma DomTeam.extendUniv_teamAllList [DecidableEq V] {ws : List V} {x : V}
    (hx : x ∉ ws) {X : DomTeam V M} (hxX : x ∉ X.dom) (hws : ∀ w ∈ ws, w ∈ X.dom) :
    (X.extendUniv x).teamAllList ws = (X.teamAllList ws).extendUniv x := by
  induction ws with | nil => simp | cons w ws ih =>
    rw [List.mem_cons, not_or] at hx; simp only [DomTeam.teamAllList_cons]
    rw [ih hx.2 (fun u hu ↦ hws u (by simp [hu]))]
    by_cases hwws : w ∈ ws
    · have hnotin : w ∉ (X.teamAllList ws).dom := by
        rw [DomTeam.teamAllList_dom_eq_sdiff]; simp [hwws]
      rw [DomTeam.teamAll_of_notMem
          (by simpa [DomTeam.extendUniv_dom, Ne.symm hx.1] using hnotin),
        DomTeam.teamAll_of_notMem hnotin]
    · exact DomTeam.teamAll_extendUniv_of_ne hx.1
        (by rw [DomTeam.teamAllList_dom_eq_sdiff]; simp [hxX])
        (by rw [DomTeam.teamAllList_dom_eq_sdiff]; simp [hws w (by simp), hwws])

private lemma DomTeam.teamExList_extendUniv_teamEx_of_mem [DecidableEq V] [Nonempty M]
    {w : V} {ws : List V} (hw : w ∈ ws) (X : DomTeam V M) :
    ((X.teamEx w).extendUniv w).teamExList ws = X.teamExList (w :: ws) := by
  induction ws with | nil => simp at hw | cons u us ih =>
    simp only [DomTeam.teamExList_cons]
    rcases List.mem_cons.mp hw with rfl | hus
    · rw [DomTeam.teamExList_teamEx_comm, DomTeam.teamEx_extendUniv,
        DomTeam.teamEx_of_notMem (show w ∉ (X.teamEx w).dom by simp),
        ← DomTeam.teamExList_teamEx_comm,
        DomTeam.teamEx_of_notMem (show w ∉ ((X.teamExList us).teamEx w).dom by simp)]
    · rw [ih hus]; simp only [DomTeam.teamExList_cons]; rw [DomTeam.teamEx_comm]

private lemma DomTeam.teamEx_full [DecidableEq V] [Nonempty M] (x : V) (d : Finset V) :
    (DomTeam.full d : DomTeam V M).teamEx x = DomTeam.full (d.erase x) := by
  refine DomTeam.ext (by simp) fun s ↦ ?_
  by_cases hx : x ∈ d
  · rw [DomTeam.mem_teamEx_iff_of_mem (by simpa using hx)]
    simp only [DomTeam.full_dom, DomTeam.mem_full_iff]
    exact ⟨fun ⟨hd, _⟩ ↦ hd, fun hd ↦ ⟨hd, Classical.arbitrary M, hasDom_update_erase hx hd _⟩⟩
  · rw [DomTeam.teamEx_of_notMem (by simpa using hx), Finset.erase_eq_self.mpr hx]

private lemma DomTeam.extendUniv_full [DecidableEq V] (x : V) (d : Finset V) :
    (DomTeam.full d : DomTeam V M).extendUniv x = DomTeam.full (insert x d) := by
  refine DomTeam.ext (by simp) fun t ↦ ?_
  simp only [DomTeam.mem_extendUniv_iff, DomTeam.mem_full_iff]
  refine ⟨fun ⟨_, hs, _, h⟩ ↦ h ▸ hasDom_update_insert hs _, fun ht ↦ ?_⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((ht x).mpr (Finset.mem_insert_self _ _))
  obtain ⟨hdr, htr⟩ := restrictAssign_insert_eq ht ha
  exact ⟨restrictAssign t d, hdr, a, htr⟩

private lemma toTotal_restrictAssign_erase [Nonempty M] [DecidableEq V] (s : V → Option M)
    (d : Finset V) {x y : V} (hyx : y ≠ x) (hs : HasDom s d) :
    toTotal (restrictAssign s (d.erase x)) y = toTotal s y := by
  by_cases hyd : y ∈ d <;> simp [toTotal_apply, restrictAssign_apply, hyx, hyd,
    eq_none_of_notMem_dom hs]

private lemma DomTeam.sub_of_teamEx_eq_of_subsingleton [Subsingleton M]
    [DecidableEq V] {x : V} {Y X : DomTeam V M} (hxY : x ∈ Y.dom) (hxX : x ∈ X.dom)
    (hdom : Y.dom = X.dom) (heq : Y.teamEx x = X.teamEx x) : Y ⊆ X := ⟨hdom, fun s hs ↦ by
  obtain ⟨a, htY, ha⟩ := mem_teamEx_restrict hxY hs
  have htX : restrictAssign s (Y.dom.erase x) ∈ X.teamEx x := heq ▸ htY
  rw [DomTeam.mem_teamEx_iff_of_mem hxX] at htX
  rcases htX with ⟨_, b, hb⟩; rwa [← ha, Subsingleton.elim a b]⟩

private lemma DomTeam.eq_of_teamEx_eq_of_subsingleton [Subsingleton M]
    [DecidableEq V] {x : V} {Y X : DomTeam V M} (hxY : x ∈ Y.dom) (hxX : x ∈ X.dom)
    (heq : Y.teamEx x = X.teamEx x) : Y = X :=
  have hdom : Y.dom = X.dom :=
    (dom_eq_insert_of_erase_eq hxY (by simpa using congrArg DomTeam.dom heq)).trans
      (Finset.insert_erase hxX)
  subset_domTeam_antisymm (DomTeam.sub_of_teamEx_eq_of_subsingleton hxY hxX hdom heq)
    (DomTeam.sub_of_teamEx_eq_of_subsingleton hxX hxY hdom.symm heq.symm)

private lemma DomTeam.extendUnivList_props [DecidableEq V] [Nonempty M]
    {ws : List V} (hnodup : ws.Nodup) {Z : DomTeam V M} (hnot : ∀ w ∈ ws, w ∉ Z.dom) :
    (Z.extendUnivList ws).teamExList ws = Z ∧ (Z.extendUnivList ws).teamAllList ws = Z ∧
      (∀ w ∈ ws, w ∈ (Z.extendUnivList ws).dom) ∧
      (Z.extendUnivList ws).dom = ws.toFinset ∪ Z.dom := by
  induction ws with | nil => simp | cons w ws ih =>
    rw [List.nodup_cons] at hnodup; obtain ⟨hw_not, hws⟩ := hnodup
    obtain ⟨ih_ex, ih_all, ih_mem, ih_dom⟩ := ih hws (fun u hu ↦ hnot u (by simp [hu]))
    have hw_not_ext : w ∉ (Z.extendUnivList ws).dom := by rw [ih_dom]; simp [hw_not, hnot w]
    refine ⟨?_, ?_, fun u hu ↦ ?_, by rw [DomTeam.extendUnivList_cons, DomTeam.extendUniv_dom,
      ih_dom, List.toFinset_cons, Finset.insert_union]⟩
    · simp only [DomTeam.extendUnivList_cons, DomTeam.teamExList_cons]
      rw [DomTeam.extendUniv_teamExList hw_not, ih_ex, DomTeam.teamEx_extendUniv,
        DomTeam.teamEx_of_notMem (hnot w (by simp))]
    · simp only [DomTeam.extendUnivList_cons, DomTeam.teamAllList_cons]
      rw [DomTeam.extendUniv_teamAllList hw_not hw_not_ext ih_mem, ih_all,
        DomTeam.teamAll_extendUniv, DomTeam.teamEx_of_notMem (hnot w (by simp))]
    · rcases List.mem_cons.mp hu with rfl | hus
      · simp
      · rw [DomTeam.extendUnivList_cons, DomTeam.extendUniv_dom]
        exact Finset.mem_insert_of_mem (ih_mem u hus)

private lemma DomTeam.nonempty_teamExList [DecidableEq V] (ws : List V) {X : DomTeam V M}
    (hne : X.carrier.Nonempty) : (X.teamExList ws).carrier.Nonempty := by
  induction ws with | nil => exact hne | cons w ws ih =>
    obtain ⟨u, hu⟩ := ih; simp only [DomTeam.teamExList_cons]
    by_cases hw : w ∈ (X.teamExList ws).dom
    · obtain ⟨_, hmem, _⟩ := mem_teamEx_restrict hw hu; exact ⟨_, hmem⟩
    · exact ⟨u, by rw [DomTeam.teamEx_of_notMem hw]; exact hu⟩

private lemma untangled_quant [DecidableEq V] {x : V} {φ : FOFormula L V} {d : Finset V}
    (hx_bv : x ∉ φ.bv) (hfv : φ.fv.erase x ⊆ d) (hdisj : Disjoint d (insert x φ.bv))
    (hnr : φ.NoNestedRebinding) (hun : Disjoint (φ.fv.erase x) (insert x φ.bv)) :
    φ.Untangled ∧ φ.fv ⊆ insert x d ∧ Disjoint (insert x d) φ.bv := by
  refine ⟨⟨hnr, Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hun
    (Finset.mem_erase.mpr ⟨fun h ↦ hx_bv (h ▸ hv₂), hv₁⟩) (Finset.mem_insert_of_mem hv₂)⟩,
    fun v hv ↦ by by_cases hvx : v = x <;> [simp [hvx];
      exact Finset.mem_insert_of_mem (hfv (Finset.mem_erase.mpr ⟨hvx, hv⟩))],
    Finset.disjoint_insert_left.mpr ⟨hx_bv, hdisj.mono_right (Finset.subset_insert _ _)⟩⟩

private lemma fv_subset_insert_of_erase [DecidableEq V] {s d : Finset V} {x : V}
    (h : s.erase x ⊆ d) : s ⊆ insert x d := fun v hv ↦ by
  by_cases hvx : v = x <;> [simp [hvx];
    exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hvx, hv⟩))]

private lemma isBin_teamEx_of_teamAll [Nonempty M] [DecidableEq V] {op : Prop → Prop → Prop}
    (hop : ∀ {p q p' q' : Prop}, (p → p') → (q → q') → op p q → op p' q')
    (hopAll : ∀ {p q : M → Prop}, op (∀ b, p b) (∀ b, q b) → ∀ b, op (p b) (q b))
    (hopDom : ∀ {p q r : Prop}, (p → r) → (q → r) → op p q → r)
    {X Y Z : DomTeam V M} {x : V} (hx : x ∈ X.dom) (hYd : Y.dom = X.dom) (hZd : Z.dom = X.dom)
    (hYZ : ∀ s, s ∈ X ↔ op (s ∈ Y) (s ∈ Z))
    (hYall : Y.teamAll x = Y.teamEx x) (hZall : Z.teamAll x = Z.teamEx x) :
    (∀ s, s ∈ X.teamEx x ↔ op (s ∈ Y.teamEx x) (s ∈ Z.teamEx x)) ∧ X.teamAll x = X.teamEx x := by
  have hxY : x ∈ Y.dom := hYd ▸ hx; have hxZ : x ∈ Z.dom := hZd ▸ hx
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩,
    subset_domTeam_antisymm (DomTeam.teamAll_subset_teamEx x X) ⟨by simp, fun s hs ↦ ?_⟩⟩
  · rcases (DomTeam.mem_teamEx_iff_of_mem hx).mp hs with ⟨hds, a, ha⟩
    exact hop (fun h ↦ (DomTeam.mem_teamEx_iff_of_mem hxY).mpr ⟨hYd ▸ hds, a, h⟩)
      (fun h ↦ (DomTeam.mem_teamEx_iff_of_mem hxZ).mpr ⟨hZd ▸ hds, a, h⟩) ((hYZ _).mp ha)
  · have hds : HasDom s (X.dom.erase x) := hopDom
      (fun h ↦ by have hd := (Y.teamEx x).mem_dom s h; rwa [DomTeam.teamEx_dom, hYd] at hd)
      (fun h ↦ by have hd := (Z.teamEx x).mem_dom s h; rwa [DomTeam.teamEx_dom, hZd] at hd) hs
    exact (DomTeam.mem_teamEx_iff_of_mem hx).mpr ⟨hds, Classical.arbitrary M, (hYZ _).mpr <|
      hopAll (hop (fun h ↦ ((DomTeam.mem_teamAll_iff_of_mem hxY).mp (hYall ▸ h)).2)
        (fun h ↦ ((DomTeam.mem_teamAll_iff_of_mem hxZ).mp (hZall ▸ h)).2) hs) _⟩
  · rcases (DomTeam.mem_teamEx_iff_of_mem hx).mp hs with ⟨hds, a, ha⟩
    have h1 := hop
      (fun h ↦ ((DomTeam.mem_teamAll_iff_of_mem hxY).mp
        (hYall ▸ (DomTeam.mem_teamEx_iff_of_mem hxY).mpr ⟨hYd ▸ hds, a, h⟩)).2)
      (fun h ↦ ((DomTeam.mem_teamAll_iff_of_mem hxZ).mp
        (hZall ▸ (DomTeam.mem_teamEx_iff_of_mem hxZ).mpr ⟨hZd ▸ hds, a, h⟩)).2) ((hYZ _).mp ha)
    exact (DomTeam.mem_teamAll_iff_of_mem hx).mpr ⟨hds, fun b ↦ (hYZ _).mpr (hopAll h1 b)⟩

private lemma isInter_teamEx_of_teamAll [Nonempty M] [DecidableEq V] {X Y Z : DomTeam V M} {x : V}
    (hx : x ∈ X.dom) (hYZ : X.IsInter Y Z) (hYall : Y.teamAll x = Y.teamEx x)
    (hZall : Z.teamAll x = Z.teamEx x) :
    (X.teamEx x).IsInter (Y.teamEx x) (Z.teamEx x) ∧ X.teamAll x = X.teamEx x :=
  let ⟨h1, h2⟩ := isBin_teamEx_of_teamAll And.imp (fun h b ↦ ⟨h.1 b, h.2 b⟩) (fun f _ h ↦ f h.1)
    hx hYZ.1 hYZ.2.1 hYZ.2.2 hYall hZall
  ⟨⟨by simp [hYZ.1], by simp [hYZ.2.1], h1⟩, h2⟩

private lemma isUnion_teamEx_of_teamAll [Nonempty M] [DecidableEq V] {X Y Z : DomTeam V M} {x : V}
    (hx : x ∈ X.dom) (hYZ : X.IsUnion Y Z) (hYall : Y.teamAll x = Y.teamEx x)
    (hZall : Z.teamAll x = Z.teamEx x) :
    (X.teamEx x).IsUnion (Y.teamEx x) (Z.teamEx x) ∧ X.teamAll x = X.teamEx x :=
  let ⟨h1, h2⟩ := isBin_teamEx_of_teamAll Or.imp (fun h b ↦ h.imp (· b) (· b))
    (fun f g h ↦ h.elim f g) hx hYZ.1 hYZ.2.1 hYZ.2.2 hYall hZall
  ⟨⟨by simp [hYZ.1], by simp [hYZ.2.1], h1⟩, h2⟩

private lemma isInter_extendUniv_of_teamAll [DecidableEq V] {X Y Z : DomTeam V M}
    {x : V} (hx : x ∈ X.dom) (hYZ : (X.teamEx x).IsInter Y Z) (hall : X.teamAll x = X.teamEx x) :
    (Y.extendUniv x).dom = X.dom ∧ (Z.extendUniv x).dom = X.dom ∧
      X.IsInter (Y.extendUniv x) (Z.extendUniv x) := by
  rcases hYZ with ⟨hYd, hZd, hYZ⟩
  have hY : (Y.extendUniv x).dom = X.dom := by simp [hYd, Finset.insert_erase hx]
  have hZ : (Z.extendUniv x).dom = X.dom := by simp [hZd, Finset.insert_erase hx]
  refine ⟨hY, hZ, hY, hZ, fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨a, htX, ha⟩ := mem_teamEx_restrict hx hs; have ht := (hYZ _).mp htX
    exact ⟨⟨_, ht.1, a, ha.symm⟩, ⟨_, ht.2, a, ha.symm⟩⟩
  · rintro ⟨⟨t, htY, a, rfl⟩, ⟨t', ht'Z, _, hupd⟩⟩
    rcases update_eq_update_of_notMem (by simp [hYd]) (Y.mem_dom t htY)
      (hYd.symm ▸ hZd ▸ Z.mem_dom t' ht'Z) hupd with ⟨rfl, _⟩
    exact ((DomTeam.mem_teamAll_iff_of_mem hx).mp (hall ▸ (hYZ t).mpr ⟨htY, ht'Z⟩)).2 a

private lemma isUnion_extendUniv_of_teamAll [DecidableEq V] {X Y Z : DomTeam V M}
    {x : V} (hx : x ∈ X.dom) (hYZ : (X.teamEx x).IsUnion Y Z) (hall : X.teamAll x = X.teamEx x) :
    (Y.extendUniv x).dom = X.dom ∧ (Z.extendUniv x).dom = X.dom ∧
      X.IsUnion (Y.extendUniv x) (Z.extendUniv x) := by
  rcases hYZ with ⟨hYd, hZd, hYZ⟩
  have hY : (Y.extendUniv x).dom = X.dom := by simp [hYd, Finset.insert_erase hx]
  have hZ : (Z.extendUniv x).dom = X.dom := by simp [hZd, Finset.insert_erase hx]
  refine ⟨hY, hZ, hY, hZ, fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨a, htX, ha⟩ := mem_teamEx_restrict hx hs
    exact (hYZ _).mp htX |>.elim (fun h ↦ Or.inl ⟨_, h, a, ha.symm⟩)
      (fun h ↦ Or.inr ⟨_, h, a, ha.symm⟩)
  · rintro (⟨t, htY, a, rfl⟩ | ⟨t, htZ, a, rfl⟩)
    · exact ((DomTeam.mem_teamAll_iff_of_mem hx).mp (hall ▸ (hYZ t).mpr (Or.inl htY))).2 a
    · exact ((DomTeam.mem_teamAll_iff_of_mem hx).mp (hall ▸ (hYZ t).mpr (Or.inr htZ))).2 a

end PrivateHelpers

section MainResults

variable [L.Structure M] [Nonempty M] [DecidableEq V]

/-- Arity-increasing existential quantifier characterization (`quantifiers_by_teams_arxiv.tex`,
Section 2.1 Proposition): `X ⊨_mt ∃ x φ` iff there exists a nonempty-valued set function
`F : ∃ x X → P(M) \ {∅}` such that `(∃ x X)[F/x] ⊨_mt φ`. -/
theorem mtModels_ex_iff_extendRel (X : DomTeam V M) (x : V) (φ : MtFormula L V) :
    MtModels X (φ.ex x) ↔
      ∃ F : (V → Option M) → Set M,
        (∀ s ∈ X.teamEx x, (F s).Nonempty) ∧ MtModels ((X.teamEx x).extendRel x F) φ := by
  constructor
  · rintro ⟨Y, hxY, hYeq, hY⟩
    let F : (V → Option M) → Set M := fun s ↦ { a : M | Function.update s x (some a) ∈ Y }
    have hdomY := dom_eq_insert_of_erase_eq hxY (by simpa using congrArg DomTeam.dom hYeq)
    have hZeq : (X.teamEx x).extendRel x F = Y := DomTeam.ext (by simp [hdomY]) fun t ↦ by
      simp only [DomTeam.mem_extendRel_iff]
      refine ⟨fun ⟨_, _, _, ha, hupd⟩ ↦ hupd ▸ ha, fun ht ↦ ?_⟩
      obtain ⟨a, hsY, ha⟩ := mem_teamEx_restrict hxY ht
      exact ⟨_, hYeq ▸ hsY, a, show Function.update _ x (some a) ∈ Y from ha.symm ▸ ht, ha.symm⟩
    refine ⟨F, fun s hs ↦ ?_, hZeq ▸ hY⟩
    rw [← hYeq, DomTeam.mem_teamEx_iff_of_mem hxY] at hs; exact hs.2
  · rintro ⟨F, hFne, hmod⟩
    let Y := (X.teamEx x).extendRel x F; have hxY : x ∈ Y.dom := by simp [Y]
    refine ⟨Y, hxY, DomTeam.ext (by simp [Y]) fun s ↦ ?_, hmod⟩
    rw [DomTeam.mem_teamEx_iff_of_mem hxY]
    refine ⟨fun ⟨hds, _, s', hs', _, _, hupd⟩ ↦ ?_, fun hs ↦ let ⟨a, ha⟩ := hFne s hs
      ⟨by simpa [Y] using (X.teamEx x).mem_dom s hs, a, s, hs, a, ha, rfl⟩⟩
    rcases update_eq_update_of_notMem (by simp : x ∉ (X.teamEx x).dom)
      (by simpa [Y] using hds) ((X.teamEx x).mem_dom s' hs') hupd with ⟨rfl, _⟩; exact hs'

/-- Arity-increasing universal quantifier characterization (`quantifiers_by_teams_arxiv.tex`,
Section 2.1 Proposition): `X ⊨_mt ∀ x φ` iff there exists `F : (∃ x X)^c → P(M) \ {M}` such that
`(∃ x X)[M/x] ∪ (∃ x X)^c[F/x] ⊨_mt φ`. -/
theorem mtModels_all_iff_extendRel (X : DomTeam V M) (x : V) (φ : MtFormula L V) :
    MtModels X (φ.all x) ↔
      ∃ F : (V → Option M) → Set M,
        (∀ s ∈ (X.teamEx x).compl, F s ≠ Set.univ) ∧
          MtModels (DomTeam.union ((X.teamEx x).extendUniv x)
            ((X.teamEx x).compl.extendRel x F) (by simp)) φ := by
  constructor
  · rintro ⟨Y, hxY, hYeq, hY⟩
    let F : (V → Option M) → Set M := fun s ↦ { a : M | Function.update s x (some a) ∈ Y }
    have hdom : Y.dom.erase x = X.dom.erase x := by simpa using congrArg DomTeam.dom hYeq
    have hZeq : DomTeam.union ((X.teamEx x).extendUniv x)
        ((X.teamEx x).compl.extendRel x F) (by simp) = Y := by
      refine DomTeam.ext (by simp [dom_eq_insert_of_erase_eq hxY hdom]) fun t ↦ ?_
      simp only [DomTeam.mem_union_iff, DomTeam.mem_extendUniv_iff, DomTeam.mem_extendRel_iff]
      constructor
      · rintro (⟨s, hs, a, rfl⟩ | ⟨_, _, _, ha, rfl⟩)
        · rw [← hYeq, DomTeam.mem_teamAll_iff_of_mem hxY] at hs; exact hs.2 a
        · exact ha
      · intro ht; obtain ⟨a, ha⟩ := update_erase_restore (Y.mem_dom t ht) hxY
        let s := restrictAssign t (Y.dom.erase x)
        have hds : HasDom s (X.teamEx x).dom := by
          simpa [s, hdom] using hasDom_restrictAssign_erase (Y.mem_dom t ht) x
        by_cases hs : s ∈ X.teamEx x
        · exact Or.inl ⟨s, hs, a, ha.symm⟩
        · exact Or.inr ⟨s, (DomTeam.mem_compl_iff).mpr ⟨hds, hs⟩, a,
            show Function.update s x (some a) ∈ Y from ha.symm ▸ ht, ha.symm⟩
    refine ⟨F, fun s hs hEq ↦ ?_, hZeq ▸ hY⟩
    rw [DomTeam.mem_compl_iff, DomTeam.teamEx_dom] at hs
    exact hs.2 (hYeq ▸ (DomTeam.mem_teamAll_iff_of_mem hxY).mpr
      ⟨hdom ▸ hs.1, fun a ↦ (Set.eq_univ_iff_forall.mp hEq) a⟩)
  · rintro ⟨F, hFuniv, hmod⟩
    let Z := DomTeam.union ((X.teamEx x).extendUniv x)
      ((X.teamEx x).compl.extendRel x F) (by simp)
    have hxZ : x ∈ Z.dom := by simp [Z]
    refine ⟨Z, hxZ, DomTeam.ext (by simp [Z]) fun s ↦ ?_, hmod⟩
    rw [DomTeam.mem_teamAll_iff_of_mem hxZ]
    refine ⟨fun ⟨hds, hall⟩ ↦ ?_, fun hs ↦ ⟨by simpa [Z] using (X.teamEx x).mem_dom s hs,
      fun a ↦ Or.inl ⟨s, hs, a, rfl⟩⟩⟩
    by_contra hsNot
    obtain ⟨a, ha⟩ : ∃ a : M, a ∉ F s := by
      by_contra hnone; push Not at hnone
      exact hFuniv s ((DomTeam.mem_compl_iff).mpr ⟨by simpa [Z] using hds, hsNot⟩)
        (Set.eq_univ_of_forall hnone)
    rcases hall a with ⟨s', hs', _, hupd⟩ | ⟨s', hs', b, hb, hupd⟩
    · rcases update_eq_update_of_notMem (by simp) (by simpa [Z] using hds)
        ((X.teamEx x).mem_dom s' hs') hupd with ⟨rfl, _⟩; exact hsNot hs'
    · rcases update_eq_update_of_notMem (by simp) (by simpa [Z] using hds)
        ((X.teamEx x).compl.mem_dom s' hs') hupd with ⟨rfl, rfl⟩; exact ha hb

private lemma mtModels_ofFOFormula_bin {φ ψ : FOFormula L V} {X den : DomTeam V M}
    {comb : DomTeam V M → DomTeam V M → Prop} {op : Prop → Prop → Prop}
    (hcomb : ∀ {Y Z}, comb Y Z ↔
      Y.dom = X.dom ∧ Z.dom = X.dom ∧ ∀ s, s ∈ X ↔ op (s ∈ Y) (s ∈ Z))
    (hden : den.dom = X.dom ∧
      ∀ s, s ∈ den ↔ op (s ∈ φ.denot (M := M) X.dom) (s ∈ ψ.denot (M := M) X.dom))
    (hY : ∀ {Y : DomTeam V M}, Y.dom = X.dom → (MtModels Y (.ofFOFormula φ) ↔ Y = φ.denot Y.dom))
    (hZ : ∀ {Z : DomTeam V M},
      Z.dom = X.dom → (MtModels Z (.ofFOFormula ψ) ↔ Z = ψ.denot Z.dom)) :
    (∃ Y Z : DomTeam V M, comb Y Z ∧ MtModels Y (.ofFOFormula φ) ∧ MtModels Z (.ofFOFormula ψ)) ↔
      X = den := by
  constructor
  · rintro ⟨Y, Z, hYZ, hMY, hMZ⟩; rcases hcomb.mp hYZ with ⟨hYd, hZd, hs⟩
    have hYeq : Y = φ.denot X.dom := hYd ▸ (hY hYd).mp hMY
    have hZeq : Z = ψ.denot X.dom := hZd ▸ (hZ hZd).mp hMZ
    exact DomTeam.ext hden.1.symm fun s ↦ by rw [hs s, hYeq, hZeq, hden.2]
  · intro hX
    refine ⟨φ.denot X.dom, ψ.denot X.dom,
      hcomb.mpr ⟨rfl, rfl, fun s ↦ by (conv_lhs => rw [hX]); exact hden.2 s⟩,
      (@hY (φ.denot X.dom) rfl).mpr rfl, (@hZ (ψ.denot X.dom) rfl).mpr rfl⟩

/-- `quantifiers_by_teams_arxiv.tex` Proposition `\label{lem1}`: an untangled first-order formula
with `fv(φ) ⊆ dom(X)` and `dom(X) ∩ bv(φ) = ∅` is satisfied by `X` in `mt`-logic iff `X` equals
the semantic denotation `⟦φ⟧_{dom(X)}^M`. -/
theorem mtModels_ofFOFormula_iff {φ : FOFormula L V} {X : DomTeam V M} (hunt : φ.Untangled)
    (hfv : φ.fv ⊆ X.dom) (hdisj : Disjoint X.dom φ.bv) :
    MtModels X (.ofFOFormula φ) ↔ X = φ.denot X.dom := by
  induction φ generalizing X with
  | lit ℓ =>
    simp only [MtFormula.ofFOFormula_lit, mtModels_lit]
    exact ⟨fun h ↦ DomTeam.ext rfl fun s ↦
        ⟨fun hs ↦ ⟨X.mem_dom s hs, (h s (X.mem_dom s hs)).mp hs⟩, fun ⟨hd, r⟩ ↦ (h s hd).mpr r⟩,
      fun hX s hds ↦ by rw [hX]; exact ⟨fun hs ↦ hs.2, fun hr ↦ ⟨hds, hr⟩⟩⟩
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    have h₁ : ∀ {Y : DomTeam V M}, Y.dom = X.dom →
        (MtModels Y (.ofFOFormula φ) ↔ Y = φ.denot Y.dom) := fun hYd ↦
      @ih₁ _ ⟨hunt.1.1, hunt.2.mono Finset.subset_union_left Finset.subset_union_left⟩
        (hYd ▸ Finset.Subset.trans Finset.subset_union_left hfv)
        (hYd ▸ hdisj.mono_right Finset.subset_union_left)
    have h₂ : ∀ {Z : DomTeam V M}, Z.dom = X.dom →
        (MtModels Z (.ofFOFormula ψ) ↔ Z = ψ.denot Z.dom) := fun hZd ↦
      @ih₂ _ ⟨hunt.1.2, hunt.2.mono Finset.subset_union_right Finset.subset_union_right⟩
        (hZd ▸ Finset.Subset.trans Finset.subset_union_right hfv)
        (hZd ▸ hdisj.mono_right Finset.subset_union_right)
    first
    | exact mtModels_ofFOFormula_bin (fun {Y Z} ↦ Iff.rfl)
        ⟨rfl, fun s ↦ by simp only [FOFormula.mem_denot_iff, FOFormula.realize_and]; tauto⟩ h₁ h₂
    | exact mtModels_ofFOFormula_bin (fun {Y Z} ↦ Iff.rfl)
        ⟨rfl, fun s ↦ by simp only [FOFormula.mem_denot_iff, FOFormula.realize_or]; tauto⟩ h₁ h₂
  | ex x φ ih | all x φ ih =>
    have hxX : x ∉ X.dom := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self _ _)
    obtain ⟨hunt', hfv', hdisjIns⟩ := untangled_quant hunt.1.1 hfv hdisj hunt.1.2 hunt.2
    simp only [MtFormula.ofFOFormula_ex, MtFormula.ofFOFormula_all, mtModels_ex, mtModels_all,
      DomTeam.teamEx_of_notMem hxX]; constructor
    · rintro ⟨Y, hxY, hYop, hY⟩
      have hdom := congrArg DomTeam.dom hYop
      simp only [DomTeam.teamEx_dom, DomTeam.teamAll_dom] at hdom
      have hYdom :=
        dom_eq_insert_of_erase_eq hxY (hdom.trans (Finset.erase_eq_self.mpr hxX).symm)
      have hYeq := (ih hunt' (hYdom ▸ hfv') (hYdom ▸ hdisjIns)).mp hY
      first
      | conv_lhs => rw [← hYop, hYeq, hYdom, teamEx_denot hfv' x, Finset.erase_insert hxX]
      | conv_lhs => rw [← hYop, hYeq, hYdom, teamAll_denot hfv' x, Finset.erase_insert hxX]
    · intro hX; refine ⟨φ.denot (insert x X.dom), by simp, ?_, (ih hunt' hfv' hdisjIns).mpr rfl⟩
      first
      | rw [teamEx_denot hfv' x, Finset.erase_insert hxX, ← hX]
      | rw [teamAll_denot hfv' x, Finset.erase_insert hxX, ← hX]

/-- Corollary of `mtModels_ofFOFormula_iff` directly for first-order `MtFormula`s. -/
theorem mtModels_iff_denot_of_isFirstOrder {φ : MtFormula L V} {X : DomTeam V M}
    (hfo : φ.IsFirstOrder) (hunt : φ.Untangled) (hfv : φ.fv ⊆ X.dom)
    (hdisj : Disjoint X.dom φ.bv) :
    ∃ ψ : FOFormula L V, MtFormula.ofFOFormula ψ = φ ∧ (MtModels X φ ↔ X = ψ.denot X.dom) := by
  obtain ⟨ψ, rfl⟩ := MtFormula.exists_ofFOFormula_of_isFirstOrder hfo
  exact ⟨ψ, rfl, mtModels_ofFOFormula_iff ((MtFormula.ofFOFormula_untangled ψ).mp hunt)
    ((MtFormula.ofFOFormula_fv ψ).symm ▸ hfv) ((MtFormula.ofFOFormula_bv ψ).symm ▸ hdisj)⟩

private lemma mtModels_extendUniv_of_ih {φ : MtFormula L V} {Y : DomTeam V M} {x : V}
    (hxnot : x ∉ Y.dom) (hxfv : x ∉ φ.fv) (hxbv : x ∉ φ.bv)
    (hdisj : Disjoint (Y.extendUniv x).dom φ.bv) (hnr : φ.NoNestedRebinding)
    (ih : ∀ {Z : DomTeam V M}, x ∈ Z.dom → x ∉ φ.fv → x ∉ φ.bv → Disjoint Z.dom φ.bv →
      φ.NoNestedRebinding → (MtModels Z φ ↔ MtModels (Z.teamEx x) φ ∧ Z.teamAll x = Z.teamEx x))
    (hY : MtModels Y φ) : MtModels (Y.extendUniv x) φ :=
  (ih (by simp) hxfv hxbv hdisj hnr).mpr
    ⟨by rwa [DomTeam.teamEx_extendUniv, DomTeam.teamEx_of_notMem hxnot], by simp⟩

/-- Repaired Proposition `\label{lem2}` (single-variable weak locality): if `x ∈ dom(X)`,
`x ∉ fv(φ)`, `x ∉ bv(φ)`, `Disjoint dom(X) bv(φ)`, and `φ.NoNestedRebinding`, then
`X ⊨_mt φ` iff `∃ x X ⊨_mt φ` and `∀ x X = ∃ x X`. -/
theorem mtModels_iff_teamEx_and_teamAll {φ : MtFormula L V} {X : DomTeam V M} {x : V}
    (hx : x ∈ X.dom) (hxfv : x ∉ φ.fv) (hxbv : x ∉ φ.bv) (hdisj : Disjoint X.dom φ.bv)
    (hnr : φ.NoNestedRebinding) :
    MtModels X φ ↔ MtModels (X.teamEx x) φ ∧ X.teamAll x = X.teamEx x := by
  induction φ generalizing X with
  | lit ℓ =>
    simp only [MtFormula.fv_lit] at hxfv; simp only [mtModels_lit]
    have hupd : ∀ (t : V → Option M) (a : M),
        ℓ.Realize (toTotal (Function.update t x (some a))) ↔ ℓ.Realize (toTotal t) := fun t a ↦
      Literal.realize_congr fun y hy ↦ by
        rw [toTotal_update, Function.update_of_ne (fun h : y = x ↦ hxfv (h ▸ hy))]
    constructor
    · intro hX; refine ⟨fun t hdt ↦ ?_, subset_domTeam_antisymm
        (DomTeam.teamAll_subset_teamEx x X) ⟨by simp, fun t ht ↦ ?_⟩⟩
      · have hdt' : HasDom t (X.dom.erase x) := by simpa using hdt
        rw [DomTeam.mem_teamEx_iff_of_mem hx]
        exact ⟨fun ⟨_, a, ha⟩ ↦ (hupd t a).mp ((hX _ (hasDom_update_erase hx hdt' a)).mp ha),
          fun hr ↦ ⟨hdt', Classical.arbitrary M,
            (hX _ (hasDom_update_erase hx hdt' _)).mpr ((hupd t _).mpr hr)⟩⟩
      · rcases (DomTeam.mem_teamEx_iff_of_mem hx).mp ht with ⟨hdt, a, ha⟩
        exact (DomTeam.mem_teamAll_iff_of_mem hx).mpr ⟨hdt, fun b ↦
          (hX _ (hasDom_update_erase hx hdt b)).mpr
            ((hupd t b).mpr ((hupd t a).mp ((hX _ (hasDom_update_erase hx hdt a)).mp ha)))⟩
    · rintro ⟨hex, hall⟩ s hds
      let t := restrictAssign s (X.dom.erase x); have hdt := hasDom_restrictAssign_erase hds x
      obtain ⟨a, ha⟩ := update_erase_restore hds hx
      have hts : ℓ.Realize (toTotal t) ↔ ℓ.Realize (toTotal s) := Literal.realize_congr fun _ hy ↦
        toTotal_restrictAssign_erase s X.dom (fun h ↦ hxfv (h ▸ hy)) hds
      refine ⟨fun hs ↦ hts.mp ((hex t (by simpa [t] using hdt)).mp
        ((DomTeam.mem_teamEx_iff_of_mem hx).mpr ⟨hdt, a, ha.symm ▸ hs⟩)), fun hr ↦ ?_⟩
      have ht := (hex t (by simpa [t] using hdt)).mpr (hts.mpr hr)
      rw [← hall, DomTeam.mem_teamAll_iff_of_mem hx] at ht; exact ha ▸ ht.2 a
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    simp only [MtFormula.fv_and, MtFormula.fv_or, MtFormula.bv_and, MtFormula.bv_or,
      Finset.mem_union, not_or, Finset.disjoint_union_right] at hxfv hxbv hdisj
    simp only [mtModels_and, mtModels_or]; constructor
    · rintro ⟨Y, Z, hYZ, hY, hZ⟩
      obtain ⟨hYex, hYall⟩ := (ih₁ (hYZ.1 ▸ hx) hxfv.1 hxbv.1 (hYZ.1 ▸ hdisj.1) hnr.1).mp hY
      obtain ⟨hZex, hZall⟩ := (ih₂ (hYZ.2.1 ▸ hx) hxfv.2 hxbv.2 (hYZ.2.1 ▸ hdisj.2) hnr.2).mp hZ
      first
      | exact let ⟨hI, hall⟩ := isInter_teamEx_of_teamAll hx hYZ hYall hZall
          ⟨⟨Y.teamEx x, Z.teamEx x, hI, hYex, hZex⟩, hall⟩
      | exact let ⟨hU, hall⟩ := isUnion_teamEx_of_teamAll hx hYZ hYall hZall
          ⟨⟨Y.teamEx x, Z.teamEx x, hU, hYex, hZex⟩, hall⟩
    · rintro ⟨⟨Y, Z, hYZ, hY, hZ⟩, hall⟩
      have mkY (hYd : (Y.extendUniv x).dom = X.dom) :=
        mtModels_extendUniv_of_ih (by simp [hYZ.1]) hxfv.1 hxbv.1 (hYd ▸ hdisj.1) hnr.1 ih₁ hY
      have mkZ (hZd : (Z.extendUniv x).dom = X.dom) :=
        mtModels_extendUniv_of_ih (by simp [hYZ.2.1]) hxfv.2 hxbv.2 (hZd ▸ hdisj.2) hnr.2 ih₂ hZ
      first
      | exact let ⟨hYd, hZd, hI⟩ := isInter_extendUniv_of_teamAll hx hYZ hall
          ⟨Y.extendUniv x, Z.extendUniv x, hI, mkY hYd, mkZ hZd⟩
      | exact let ⟨hYd, hZd, hU⟩ := isUnion_extendUniv_of_teamAll hx hYZ hall
          ⟨Y.extendUniv x, Z.extendUniv x, hU, mkY hYd, mkZ hZd⟩
  | extAnd φ ψ ih₁ ih₂ | extOr φ ψ ih₁ ih₂ =>
    simp only [MtFormula.fv_extAnd, MtFormula.fv_extOr, MtFormula.bv_extAnd, MtFormula.bv_extOr,
      Finset.mem_union, not_or, Finset.disjoint_union_right] at hxfv hxbv hdisj
    have h₁ := ih₁ hx hxfv.1 hxbv.1 hdisj.1 hnr.1
    have h₂ := ih₂ hx hxfv.2 hxbv.2 hdisj.2 hnr.2
    simp only [mtModels_extAnd, mtModels_extOr, h₁, h₂]; tauto
  | ex y φ ih | all y φ ih =>
    simp only [MtFormula.fv_ex, MtFormula.bv_ex, MtFormula.fv_all, MtFormula.bv_all,
      Finset.mem_insert, not_or, Finset.mem_erase, not_and, Finset.disjoint_insert_right]
      at hxfv hxbv hdisj
    simp only [mtModels_ex, mtModels_all, DomTeam.teamEx_of_notMem hdisj.1,
      DomTeam.teamEx_of_notMem (show y ∉ (X.teamEx x).dom by simp [hdisj.1])]; constructor
    · rintro ⟨Y, hyY, hYop, hY⟩
      have hdom := congrArg DomTeam.dom hYop; simp only [DomTeam.teamEx_dom,
        DomTeam.teamAll_dom] at hdom
      have hYdom :=
        dom_eq_insert_of_erase_eq hyY (hdom.trans (Finset.erase_eq_self.mpr hdisj.1).symm)
      have hxY : x ∈ Y.dom := hYdom ▸ Finset.mem_insert_of_mem hx
      obtain ⟨hYex, hYall⟩ := (ih hxY (hxfv hxbv.1) hxbv.2
        (hYdom ▸ Finset.disjoint_insert_left.mpr ⟨hnr.1, hdisj.2⟩) hnr.2).mp hY
      first
      | (refine ⟨⟨Y.teamEx x, by simp [hYdom, Ne.symm hxbv.1], by rw [DomTeam.teamEx_comm, hYop],
           hYex⟩, subset_domTeam_antisymm (DomTeam.teamAll_subset_teamEx x X) ?_⟩
         rw [← hYop, DomTeam.teamEx_comm, ← hYall]
         exact DomTeam.teamAll_teamEx_subset_teamEx_teamAll hxbv.1 hxY hyY)
      | (have h₁ : X.teamEx x ⊆ (Y.teamEx x).teamAll y := by
           rw [← hYop]
           exact DomTeam.teamAll_teamEx_subset_teamEx_teamAll (Ne.symm hxbv.1) hyY hxY
         have h₂ : (Y.teamEx x).teamAll y ⊆ X.teamAll x := by
           rw [← hYall, DomTeam.teamAll_comm, hYop]; exact subset_domTeam_refl _
         exact ⟨⟨Y.teamEx x, by simp [hYdom, Ne.symm hxbv.1], subset_domTeam_antisymm
           (subset_domTeam_trans h₂ (DomTeam.teamAll_subset_teamEx x X)) h₁, hYex⟩,
           subset_domTeam_antisymm (DomTeam.teamAll_subset_teamEx x X)
             (subset_domTeam_trans h₁ h₂)⟩)
    · rintro ⟨⟨Y, hyY, hYop, hY⟩, hall⟩
      have hdom := congrArg DomTeam.dom hYop; simp only [DomTeam.teamEx_dom,
        DomTeam.teamAll_dom, DomTeam.teamEx_dom] at hdom
      have hYdom := dom_eq_insert_of_erase_eq hyY (hdom.trans
        (Finset.erase_eq_self.mpr (fun h ↦ hdisj.1 (Finset.mem_of_mem_erase h))).symm)
      have hY'dom : (Y.extendUniv x).dom = insert y X.dom := by
        simp [hYdom, Finset.insert_comm x y, Finset.insert_erase hx]
      refine ⟨Y.extendUniv x, by rw [hY'dom]; simp, ?_, mtModels_extendUniv_of_ih
        (by simp [hYdom, hxbv.1]) (hxfv hxbv.1) hxbv.2
        (hY'dom ▸ Finset.disjoint_insert_left.mpr ⟨hnr.1, hdisj.2⟩) hnr.2 ih hY⟩
      first
      | rw [DomTeam.teamEx_extendUniv_of_ne hxbv.1 Y, hYop,
          DomTeam.extendUniv_teamEx_eq_self hx hall]
      | rw [DomTeam.teamAll_extendUniv_of_ne hxbv.1 (by simp [hYdom, hxbv.1]) hyY, hYop,
          DomTeam.extendUniv_teamEx_eq_self hx hall]

/-- Single-variable universal elimination corollary of `mtModels_iff_teamEx_and_teamAll`:
if `x ∈ dom(X)`, `x ∉ fv(φ)`, `x ∉ bv(φ)`, `Disjoint dom(X) bv(φ)`, and `φ.NoNestedRebinding`,
then `X ⊨_mt ∀ x φ` iff `∃ x X ⊨_mt φ`. -/
theorem mtModels_all_iff_teamEx {φ : MtFormula L V} {X : DomTeam V M} {x : V}
    (hx : x ∈ X.dom) (hxfv : x ∉ φ.fv) (hxbv : x ∉ φ.bv) (hdisj : Disjoint X.dom φ.bv)
    (hnr : φ.NoNestedRebinding) : MtModels X (.all x φ) ↔ MtModels (X.teamEx x) φ := by
  constructor
  · rintro ⟨Y, hxY, hYall, hY⟩
    have hYdom := (dom_eq_insert_of_erase_eq hxY
      (by simpa using congrArg DomTeam.dom hYall)).trans (Finset.insert_erase hx)
    have h := (mtModels_iff_teamEx_and_teamAll hxY hxfv hxbv (hYdom ▸ hdisj) hnr).mp hY
    rw [← hYall, h.2]; exact h.1
  · intro h; let Y := (X.teamEx x).extendUniv x
    exact ⟨Y, by simp [Y], by rw [DomTeam.teamAll_extendUniv, DomTeam.teamEx_of_notMem (by simp)],
      (mtModels_iff_teamEx_and_teamAll (by simp [Y]) hxfv hxbv
        (by simpa [Y, hx] using hdisj) hnr).mpr
        ⟨by rwa [DomTeam.teamEx_extendUniv, DomTeam.teamEx_of_notMem (by simp)], by simp [Y]⟩⟩

/-- Valid backward direction of the multi-variable `also` clause of Proposition `\label{lem2}`:
if `∃ ws X ⊨_mt φ` then `X ⊨_mt ∀ ws φ`. -/
theorem mtModels_allList_of_mtModels_teamExList {φ : MtFormula L V} {X : DomTeam V M}
    {ws : List V} (hnodup : ws.Nodup)
    (hws : ∀ w ∈ ws, w ∈ X.dom ∧ w ∉ φ.fv ∧ w ∉ φ.bv)
    (hdisj : Disjoint X.dom φ.bv) (hnr : φ.NoNestedRebinding)
    (h : MtModels (X.teamExList ws) φ) : MtModels X (MtFormula.allList ws φ) := by
  induction ws generalizing X with
  | nil => simpa using h
  | cons w ws ih =>
    rw [List.nodup_cons] at hnodup; obtain ⟨hw_not, hws'⟩ := hnodup
    have hw := hws w (by simp); let Y := (X.teamEx w).extendUniv w
    have hYdom : Y.dom = X.dom := by simp [Y, hw.1]
    have hZsub : (((X.teamExList ws).teamEx w).extendUniv w).dom ⊆ X.dom := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | huZ; · exact hw.1
      simp only [DomTeam.teamEx_dom, DomTeam.teamExList_dom_eq_sdiff] at huZ
      exact (Finset.mem_sdiff.mp (Finset.erase_subset _ _ huZ)).1
    have hmodZ : MtModels (((X.teamExList ws).teamEx w).extendUniv w) φ :=
      (mtModels_iff_teamEx_and_teamAll (by simp) hw.2.1 hw.2.2
        (Finset.disjoint_of_subset_left hZsub hdisj) hnr).mpr
        ⟨by rw [DomTeam.teamEx_extendUniv, DomTeam.teamEx_of_notMem (by simp)]
            simpa using h, by simp⟩
    refine ⟨Y, by simp [Y],
      by rw [DomTeam.teamAll_extendUniv, DomTeam.teamEx_of_notMem (by simp)],
      ih hws' (fun u hu ↦ ⟨hYdom ▸ (hws u (by simp [hu])).1, (hws u (by simp [hu])).2⟩)
        (hYdom ▸ hdisj) ?_⟩
    simpa only [Y, DomTeam.extendUniv_teamExList hw_not, DomTeam.teamExList_teamEx_comm]
      using hmodZ

/-- Multi-variable `also` clause of Proposition `\label{lem2}` holds when `ws.length ≤ 1`. -/
theorem mtModels_allList_iff_teamExList_of_length_le_one {φ : MtFormula L V} {X : DomTeam V M}
    {ws : List V} (hlen : ws.length ≤ 1)
    (hws : ∀ w ∈ ws, w ∈ X.dom ∧ w ∉ φ.fv ∧ w ∉ φ.bv)
    (hdisj : Disjoint X.dom φ.bv) (hnr : φ.NoNestedRebinding) :
    MtModels X (MtFormula.allList ws φ) ↔ MtModels (X.teamExList ws) φ := by
  rcases ws with _ | ⟨w, _ | _⟩
  · simp
  · have hw := hws w (by simp); simpa using mtModels_all_iff_teamEx hw.1 hw.2.1 hw.2.2 hdisj hnr
  · simp at hlen

/-- Multi-variable `also` clause of Proposition `\label{lem2}` holds over any subsingleton
structure (`|M| = 1`). -/
theorem mtModels_allList_iff_teamExList_of_subsingleton [Subsingleton M]
    {φ : MtFormula L V} {X : DomTeam V M} {ws : List V} (hnodup : ws.Nodup)
    (hws : ∀ w ∈ ws, w ∈ X.dom ∧ w ∉ φ.fv ∧ w ∉ φ.bv)
    (hdisj : Disjoint X.dom φ.bv) (hnr : φ.NoNestedRebinding) :
    MtModels X (MtFormula.allList ws φ) ↔ MtModels (X.teamExList ws) φ := by
  refine ⟨fun h ↦ ?_, mtModels_allList_of_mtModels_teamExList hnodup hws hdisj hnr⟩
  induction ws generalizing X with
  | nil => simpa using h
  | cons w ws ih =>
    rw [List.nodup_cons] at hnodup; obtain ⟨hw_not, hws'⟩ := hnodup
    have hw := hws w (by simp); rcases h with ⟨Y, hwY, hYall, hY⟩
    have hYall_ex : Y.teamAll w = Y.teamEx w :=
      subset_domTeam_antisymm (DomTeam.teamAll_subset_teamEx w Y) ⟨by simp, fun s hs ↦ by
        rcases (DomTeam.mem_teamEx_iff_of_mem hwY).mp hs with ⟨hds, a, _⟩
        exact (DomTeam.mem_teamAll_iff_of_mem hwY).mpr
          ⟨hds, fun b ↦ by rwa [Subsingleton.elim b a]⟩⟩
    have hYX := DomTeam.eq_of_teamEx_eq_of_subsingleton hwY hw.1 (hYall_ex.symm.trans hYall)
    subst hYX
    exact ((mtModels_iff_teamEx_and_teamAll
      (by rw [DomTeam.teamExList_dom_eq_sdiff]; simp [hw.1, hw_not]) hw.2.1 hw.2.2
      (by rw [DomTeam.teamExList_dom_eq_sdiff]
          exact Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hnr).mp
      (ih hws' (fun u hu ↦ hws u (by simp [hu])) hdisj hY)).1

private lemma mtModels_teamExList_and_teamAllList_of_mtModels {φ : MtFormula L V}
    {Y : DomTeam V M} {ws : List V} (hnodup : ws.Nodup)
    (hws : ∀ w ∈ ws, w ∈ Y.dom ∧ w ∉ φ.fv ∧ w ∉ φ.bv)
    (hdisj : Disjoint Y.dom φ.bv) (hnr : φ.NoNestedRebinding) (hY : MtModels Y φ) :
    MtModels (Y.teamExList ws) φ ∧ Y.teamAllList ws = Y.teamExList ws := by
  induction ws with | nil => exact ⟨hY, rfl⟩ | cons w ws ih =>
    rw [List.nodup_cons] at hnodup; obtain ⟨hw_not, hws'⟩ := hnodup; have hw := hws w (by simp)
    obtain ⟨ih₁, ih₂⟩ := ih hws' (fun u hu ↦ hws u (by simp [hu]))
    obtain ⟨hmod, hall⟩ := (mtModels_iff_teamEx_and_teamAll
      (by rw [DomTeam.teamExList_dom_eq_sdiff]; simp [hw.1, hw_not]) hw.2.1 hw.2.2
      (by rw [DomTeam.teamExList_dom_eq_sdiff]
          exact Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hnr).mp ih₁
    exact ⟨hmod, by rw [DomTeam.teamAllList_cons, DomTeam.teamExList_cons, ih₂, hall]⟩

private lemma mtModels_extendUnivList {φ : MtFormula L V} {d : Finset V}
    {ws : List V} (hnodup : ws.Nodup) {Z : DomTeam V M} (hnot : ∀ w ∈ ws, w ∉ Z.dom)
    (hws : ∀ w ∈ ws, w ∈ d ∧ w ∉ φ.fv ∧ w ∉ φ.bv) (hZsub : Z.dom ⊆ d)
    (hdisj : Disjoint d φ.bv) (hnr : φ.NoNestedRebinding) (h : MtModels Z φ) :
    MtModels (Z.extendUnivList ws) φ := by
  induction ws with | nil => exact h | cons w ws ih =>
    rw [List.nodup_cons] at hnodup; obtain ⟨hw_not, hws'⟩ := hnodup; have hw := hws w (by simp)
    have hnot' : ∀ u ∈ ws, u ∉ Z.dom := fun u hu ↦ hnot u (by simp [hu])
    have hWmod := ih hws' hnot' (fun u hu ↦ hws u (by simp [hu]))
    have hprops := (DomTeam.extendUnivList_props hws' hnot').2.2.2
    have hWsub : ((Z.extendUnivList ws).extendUniv w).dom ⊆ d := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | huW; · exact hw.1
      rw [hprops] at huW; rcases Finset.mem_union.mp huW with huw | huZ
      · exact (hws u (List.mem_cons_of_mem w (List.mem_toFinset.mp huw))).1
      · exact hZsub huZ
    exact (mtModels_iff_teamEx_and_teamAll (by simp) hw.2.1 hw.2.2
      (Finset.disjoint_of_subset_left hWsub hdisj) hnr).mpr
      ⟨by rw [DomTeam.teamEx_extendUniv,
            DomTeam.teamEx_of_notMem (by rw [hprops]; simp [hw_not, hnot w])]
          exact hWmod, by simp⟩

/-- Sharp block-quantifier repair of Proposition `\label{lem2}` (`also` part): matching the
simultaneous block quantifier proof, `∃ ws X ⊨_mt φ` iff there exists `Y` with `ws ⊆ dom(Y)`,
`∀ ws Y = ∃ ws X`, and `Y ⊨_mt φ`. -/
theorem exists_teamAllList_eq_teamExList_iff_mtModels_teamExList {φ : MtFormula L V}
    {X : DomTeam V M} {ws : List V} (hnodup : ws.Nodup)
    (hws : ∀ w ∈ ws, w ∈ X.dom ∧ w ∉ φ.fv ∧ w ∉ φ.bv)
    (hdisj : Disjoint X.dom φ.bv) (hnr : φ.NoNestedRebinding) :
    (∃ Y : DomTeam V M,
      (∀ w ∈ ws, w ∈ Y.dom) ∧ Y.teamAllList ws = X.teamExList ws ∧ MtModels Y φ) ↔
      MtModels (X.teamExList ws) φ := by
  constructor
  · rintro ⟨Y, hwsY, hYall, hY⟩
    have hdom := congrArg DomTeam.dom hYall
    rw [DomTeam.teamAllList_dom_eq_sdiff, DomTeam.teamExList_dom_eq_sdiff] at hdom
    have hYdom : Y.dom = X.dom := Finset.ext fun v ↦ by
      by_cases hv : v ∈ ws
      · exact ⟨fun _ ↦ (hws v hv).1, fun _ ↦ hwsY v hv⟩
      · simpa [Finset.mem_sdiff, hv] using congrArg (v ∈ ·) hdom
    obtain ⟨hmod, hall⟩ := mtModels_teamExList_and_teamAllList_of_mtModels hnodup
      (fun w hw ↦ ⟨hwsY w hw, (hws w hw).2⟩) (hYdom ▸ hdisj) hnr hY
    rwa [← hall, hYall] at hmod
  · intro h; let Z := X.teamExList ws
    have hnot : ∀ w ∈ ws, w ∉ Z.dom := fun w hw ↦ by
      dsimp [Z]; rw [DomTeam.teamExList_dom_eq_sdiff]; simp [hw]
    obtain ⟨_, hall, hmem, _⟩ := DomTeam.extendUnivList_props hnodup hnot
    exact ⟨Z.extendUnivList ws, hmem, hall, mtModels_extendUnivList hnodup hnot hws
      (by dsimp [Z]; rw [DomTeam.teamExList_dom_eq_sdiff]; exact Finset.sdiff_subset) hdisj hnr h⟩

/-- Counterexample refuting the forward implication of Proposition `\label{lem2}` (`also` part)
for iterated universal quantifiers `allList ws φ` when `ws.length ≥ 2` on any nontrivial
structure `M`. -/
theorem exists_not_mtModels_allList_iff_teamExList [Nontrivial M] {w₀ w₁ u : V}
    (h₀₁ : w₀ ≠ w₁) (h₀u : w₀ ≠ u) (h₁u : w₁ ≠ u) :
    ∃ (X : DomTeam V M) (φ : MtFormula L V),
      [w₀, w₁].Nodup ∧ (∀ w ∈ [w₀, w₁], w ∈ X.dom ∧ w ∉ φ.fv ∧ w ∉ φ.bv) ∧
      Disjoint X.dom φ.bv ∧ φ.NoNestedRebinding ∧
      MtModels X (MtFormula.allList [w₀, w₁] φ) ∧ ¬ MtModels (X.teamExList [w₀, w₁]) φ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M; let d : Finset V := {w₀, w₁, u}
  let s₀ : V → Option M := fun v ↦ if v ∈ d then some a else none
  let X : DomTeam V M :=
    { dom := d, carrier := {s₀}
      mem_dom := fun s hs v ↦ by simp [Set.mem_singleton_iff.mp hs, s₀] }
  let φ : MtFormula L V := .lit (.pos (.eq (.var u) (.var u)))
  let Y₁ : DomTeam V M :=
    { dom := d
      carrier := { t | HasDom t d ∧ ((t u = some a ∧ t w₁ = some a) ∨
        (t u ≠ some a ∧ ((t w₀ ≠ some b ∧ t w₁ = some a) ∨ (t w₀ = some b ∧ t w₁ = some b)))) }
      mem_dom := fun _ ht ↦ ht.1 }
  have hY₁all : Y₁.teamAll w₀ = X.teamEx w₀ := by
    refine DomTeam.ext (by simp [Y₁, X]) fun t ↦ ?_
    rw [DomTeam.mem_teamAll_iff_of_mem (by simp [Y₁, d]),
      DomTeam.mem_teamEx_iff_of_mem (by simp [X, d] : w₀ ∈ X.dom)]; constructor
    · rintro ⟨hdt, hall⟩; have haa := hall a; have hbb := hall b
      simp only [Y₁, mem_domTeam_iff, Set.mem_ofPred_eq, Function.update_self,
        Function.update_of_ne h₀u.symm, Function.update_of_ne h₀₁.symm] at haa hbb
      have htu : t u = some a := by
        by_contra hne; rcases haa.2 with ⟨h1, _⟩ | ⟨_, ⟨_, hw1⟩ | ⟨hba, _⟩⟩
        · exact hne h1
        · rcases hbb.2 with ⟨h1, _⟩ | ⟨_, ⟨hbb', _⟩ | ⟨_, hbb'⟩⟩ <;> simp_all
        · exact hab (Option.some.inj hba)
      have htw₁ : t w₁ = some a := haa.2.elim And.right (fun h ↦ absurd htu h.1)
      refine ⟨hdt, a, Set.mem_singleton_iff.mpr (funext fun v ↦ ?_)⟩
      by_cases hv₀ : v = w₀; · subst hv₀; simp [s₀, d]
      by_cases hv₁ : v = w₁; · subst hv₁; simp [Function.update_of_ne hv₀, s₀, d, htw₁]
      by_cases hvu : v = u; · subst hvu; simp [Function.update_of_ne hv₀, s₀, d, htu]
      rw [Function.update_of_ne hv₀, eq_none_of_notMem_dom hdt (by simp [Y₁, d, hv₀, hv₁, hvu])]
      simp [s₀, d, hv₀, hv₁, hvu]
    · rintro ⟨hdt, _, hc⟩; have hcs := congrFun (Set.mem_singleton_iff.mp hc)
      refine ⟨hdt, fun m ↦ ⟨hasDom_update_erase (by simp [Y₁, d] : w₀ ∈ Y₁.dom) hdt m, Or.inl
        ⟨by simpa [Function.update_of_ne h₀u.symm, s₀, d] using hcs u,
         by simpa [Function.update_of_ne h₀₁.symm, s₀, d] using hcs w₁⟩⟩⟩
  let Y₂ : DomTeam V M := DomTeam.full d; have hw₁d : w₁ ∈ d := by simp [d]
  have hY₂all : Y₂.teamAll w₁ = Y₁.teamEx w₁ := by
    refine DomTeam.ext (by simp [Y₂, Y₁]) fun t ↦ ?_
    rw [DomTeam.mem_teamAll_iff_of_mem (by simp [Y₂, d]),
      DomTeam.mem_teamEx_iff_of_mem (by simp [Y₁, d])]; constructor
    · rintro ⟨hdt, _⟩; have hdt' : HasDom t (d.erase w₁) := by simpa [Y₂] using hdt
      have hupd : ∀ m, HasDom (Function.update t w₁ (some m)) d := hasDom_update_erase hw₁d hdt'
      refine ⟨by simpa [Y₁] using hdt', ?_⟩
      by_cases htu : t u = some a
      · exact ⟨a, hupd a, Or.inl ⟨by simpa [Function.update_of_ne h₁u.symm] using htu, by simp⟩⟩
      · have htu' : Function.update t w₁ (some a) u ≠ some a := by
          simpa [Function.update_of_ne h₁u.symm] using htu
        by_cases htw₀ : t w₀ = some b
        · exact ⟨b, hupd b, Or.inr ⟨by simpa [Function.update_of_ne h₁u.symm] using htu,
            Or.inr ⟨by simpa [Function.update_of_ne h₀₁] using htw₀, by simp⟩⟩⟩
        · exact ⟨a, hupd a, Or.inr
            ⟨htu', Or.inl ⟨by simpa [Function.update_of_ne h₀₁] using htw₀, by simp⟩⟩⟩
    · rintro ⟨hdt, _, _⟩; exact ⟨by simpa [Y₁, Y₂] using hdt,
        fun m ↦ hasDom_update_erase hw₁d (by simpa [Y₁] using hdt) m⟩
  have hY₂mod : MtModels Y₂ φ := fun _ hds ↦ ⟨fun _ ↦ by simp, fun _ ↦ hds⟩
  have hnot_ex : ¬ MtModels (X.teamExList [w₀, w₁]) φ := fun hmod ↦ by
    let t : V → Option M := fun v ↦ if v = u then some b else none
    have hdt : HasDom t (X.teamExList [w₀, w₁]).dom := fun v ↦ by
      rw [DomTeam.teamExList_dom_eq_sdiff]; by_cases hvu : v = u
      · subst hvu; simp [X, d, t, h₀u.symm, h₁u.symm]
      · by_cases hv₀ : v = w₀ <;> by_cases hv₁ : v = w₁ <;>
          simp [X, d, t, hvu, hv₀, hv₁, h₀u, h₁u]
    have ht_mem := (hmod t hdt).mpr rfl
    simp only [DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.mem_teamEx_iff_of_mem (by simp [X, d] : w₁ ∈ X.dom),
      DomTeam.mem_teamEx_iff_of_mem (by simp [X, d, h₀₁] : w₀ ∈ (X.teamEx w₁).dom)] at ht_mem
    rcases ht_mem with ⟨_, _, _, _, hc⟩; have huEq := congrFun (Set.mem_singleton_iff.mp hc) u
    simp [h₁u.symm, h₀u.symm, t, s₀, d] at huEq; exact hab huEq.symm
  exact ⟨X, φ, by simp [h₀₁], fun w hw ↦ by rcases List.mem_cons.mp hw with rfl | hw <;>
    simp_all [X, d, φ, atom_fv_eq], by simp [φ], by simp [φ],
    ⟨Y₁, by simp [Y₁, d], hY₁all, ⟨Y₂, by simp [Y₂, d], hY₂all, hY₂mod⟩⟩, hnot_ex⟩

/-- Observation (Section 2.1): every `extAnd`-free formula `φ` is satisfied by some team on any
prescribed finite domain `d`. -/
theorem exists_mtModels_of_noExtAnd {φ : MtFormula L V} (hno : φ.NoExtAnd) (d : Finset V) :
    ∃ X : DomTeam V M, X.dom = d ∧ MtModels X φ := by
  induction φ generalizing d with
  | lit ℓ => exact ⟨(FOFormula.lit ℓ).denot d, rfl, fun _ hds ↦ ⟨fun h ↦ h.2, fun r ↦ ⟨hds, r⟩⟩⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    obtain ⟨Y, hYd, hY⟩ := ih₁ hno.1 d; obtain ⟨Z, hZd, hZ⟩ := ih₂ hno.2 d
    first
    | exact ⟨DomTeam.inter Y Z (hYd.trans hZd.symm), hYd, Y, Z,
        by simpa [hYd] using DomTeam.isInter_inter (hYd.trans hZd.symm), hY, hZ⟩
    | exact ⟨DomTeam.union Y Z (hYd.trans hZd.symm), hYd, Y, Z,
        by simpa [hYd] using DomTeam.isUnion_union (hYd.trans hZd.symm), hY, hZ⟩
  | extAnd _ _ => exact False.elim hno
  | extOr _ _ ih₁ _ => obtain ⟨X, hXd, hX⟩ := ih₁ hno.1 d; exact ⟨X, hXd, Or.inl hX⟩
  | ex x _ ih =>
    obtain ⟨Y, hYd, hY⟩ := ih hno (insert x d); have hxY : x ∈ Y.dom := by simp [hYd]
    by_cases hxd : x ∈ d
    · exact ⟨Y, by simpa [Finset.insert_eq_of_mem hxd] using hYd, Y, hxY, rfl, hY⟩
    · exact ⟨Y.teamEx x, by simp [hYd, Finset.erase_insert hxd], Y, hxY,
        by rw [DomTeam.teamEx_of_notMem (show x ∉ (Y.teamEx x).dom by simp)], hY⟩
  | all x _ ih =>
    obtain ⟨Y, hYd, hY⟩ := ih hno (insert x d); have hxY : x ∈ Y.dom := by simp [hYd]
    by_cases hxd : x ∈ d
    · exact ⟨(Y.teamAll x).extendUniv x, by simp [hYd, Finset.insert_erase hxd], Y, hxY,
        by rw [DomTeam.teamEx_extendUniv, DomTeam.teamEx_of_notMem (by simp)], hY⟩
    · exact ⟨Y.teamAll x, by simp [hYd, Finset.erase_insert hxd], Y, hxY,
        by rw [DomTeam.teamEx_of_notMem (by simp [hYd, hxd])], hY⟩

/-- Corollary: every first-order `MtFormula` is satisfied by some team on any finite domain. -/
theorem exists_mtModels_of_isFirstOrder {φ : MtFormula L V} (hfo : φ.IsFirstOrder)
    (d : Finset V) : ∃ X : DomTeam V M, X.dom = d ∧ MtModels X φ :=
  exists_mtModels_of_noExtAnd hfo.noExtAnd d

/-- Counterexample refuting the unrestricted existence observation
(`quantifiers_by_teams_arxiv.tex`, Section 2.1): `(x = x) ∧ (x ≠ x)` using external conjunction
`extAnd` is satisfied by no team `X` on any domain. -/
theorem not_exists_mtModels_extAnd (x : V) (X : DomTeam V M) :
    ¬ MtModels X (MtFormula.extAnd (L := L)
      (.lit (.pos (.eq (.var x) (.var x)))) (.lit (.neg (.eq (.var x) (.var x))))) := by
  rintro ⟨hpos, hneg⟩
  let s : V → Option M := fun v ↦ if v ∈ X.dom then some (Classical.arbitrary M) else none
  have hds : HasDom s X.dom := fun v ↦ by by_cases hv : v ∈ X.dom <;> simp [s, hv]
  exact ((hneg s hds).mp ((hpos s hds).mpr rfl)) rfl

/-- Observation (Section 2.2): `X ⊨_mt ⊤_{ws}` iff `X = ∅` or `∃ ws X` is the full team on
`dom(X) \ ws` (holding unconditionally, hence in particular when `w₀ ∈ ws` and `ws ⊆ dom(X)`). -/
theorem mtModels_topFormula_iff (w₀ : V) (ws : List V) (X : DomTeam V M) :
    MtModels X (topFormula (L := L) w₀ ws) ↔
      X.carrier = ∅ ∨ X.teamExList ws = DomTeam.full (X.dom \ ws.toFinset) := by
  induction ws generalizing X with
  | nil =>
    simp only [topFormula_def, MtFormula.exList_nil, mtModels_extOr, mtModels_lit,
      Literal.realize_pos, Literal.realize_neg, Atom.realize_eq, Term.realize_var,
      not_true_eq_false, iff_true, iff_false, DomTeam.teamExList_nil, List.toFinset_nil,
      Finset.sdiff_empty, Set.eq_empty_iff_forall_notMem]
    exact ⟨fun h ↦ h.elim (fun hf ↦ Or.inr (DomTeam.ext rfl fun s ↦ ⟨X.mem_dom s, hf s⟩))
        (fun he ↦ Or.inl fun s hs ↦ he s (X.mem_dom s hs) hs), fun h ↦ h.elim
        (fun he ↦ Or.inr fun s _ hs ↦ he s hs) (fun hf ↦ Or.inl fun s hds ↦ hf ▸ hds)⟩
  | cons w ws ih =>
    simp only [topFormula_def, MtFormula.exList_cons] at ih ⊢; constructor
    · rintro ⟨Y, hwY, hYex, hY⟩; rcases (ih Y).mp hY with hempty | hfull
      · left; refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
        obtain ⟨t, ht⟩ := DomTeam.nonempty_teamExList [w] ⟨s, hs⟩
        simp only [DomTeam.teamExList_cons, DomTeam.teamExList_nil] at ht
        rcases (DomTeam.mem_teamEx_iff_of_mem hwY).mp (hYex ▸ ht) with ⟨_, _, ha⟩
        exact Set.eq_empty_iff_forall_notMem.mp hempty _ ha
      · right
        have hdom_sdiff : (Y.dom \ ws.toFinset).erase w = X.dom \ (w :: ws).toFinset := by
          have hmem := Finset.ext_iff.mp (by simpa using congrArg DomTeam.dom hYex :
            Y.dom.erase w = X.dom.erase w)
          ext v; simp only [Finset.mem_erase, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons,
            not_or] at hmem ⊢; specialize hmem v; tauto
        rw [DomTeam.teamExList_cons, DomTeam.teamExList_teamEx_comm, ← hYex,
          ← DomTeam.teamExList_teamEx_comm, hfull, DomTeam.teamEx_full, hdom_sdiff]
    · rintro (hempty | hfull)
      · refine ⟨DomTeam.empty (insert w X.dom), by simp, DomTeam.ext (by simp) fun s ↦ ?_,
          (ih _).mpr (Or.inl rfl)⟩
        rw [DomTeam.mem_teamEx_iff_of_mem (by simp : w ∈ (DomTeam.empty (insert w X.dom)).dom)]
        refine ⟨by rintro ⟨_, _, h⟩; exact False.elim h, fun hs ↦ False.elim ?_⟩
        by_cases hwx : w ∈ X.dom
        · exact Set.eq_empty_iff_forall_notMem.mp hempty _
            ((DomTeam.mem_teamEx_iff_of_mem hwx).mp hs).2.choose_spec
        · exact Set.eq_empty_iff_forall_notMem.mp hempty _ (DomTeam.teamEx_of_notMem hwx ▸ hs)
      · let Y := (X.teamEx w).extendUniv w
        refine ⟨Y, by simp [Y],
          by rw [DomTeam.teamEx_extendUniv, DomTeam.teamEx_of_notMem (by simp)],
          (ih Y).mpr (Or.inr ?_)⟩
        by_cases hwws : w ∈ ws
        · dsimp only [Y]; rw [DomTeam.teamExList_extendUniv_teamEx_of_mem hwws, hfull,
            show Y.dom \ ws.toFinset = X.dom \ (w :: ws).toFinset from
              (by ext v; by_cases hv : v = w <;> simp [Y, hv, hwws])]
        · simp only [DomTeam.teamExList_cons] at hfull; dsimp only [Y]
          rw [DomTeam.extendUniv_teamExList hwws, ← DomTeam.teamExList_teamEx_comm, hfull,
            DomTeam.extendUniv_full, show Y.dom \ ws.toFinset =
              insert w (X.dom \ (w :: ws).toFinset) from
              (by ext v; by_cases hv : v = w <;> simp [Y, hv, hwws])]

private lemma denot_teamEx_eq_of_mem {ψ : FOFormula L V} {d : Finset V} {x : V}
    (hx : x ∈ d) (hnot : x ∉ ψ.fv) :
    (ψ.denot (M := M) d).teamEx x = ψ.denot (M := M) (d.erase x) := by
  refine DomTeam.ext (by simp) fun s ↦ ?_
  rw [DomTeam.mem_teamEx_iff_of_mem (by simpa using hx)]
  simp only [FOFormula.denot_dom, FOFormula.mem_denot_iff]
  have hcongr : ∀ a : M, ψ.Realize (toTotal (Function.update s x (some a))) ↔
      ψ.Realize (toTotal s) := fun a ↦ FOFormula.realize_congr fun y hy ↦ by
    rw [toTotal_update, Function.update_of_ne (fun h : y = x ↦ hnot (h ▸ hy))]
  exact ⟨fun ⟨hds, a, _, hr⟩ ↦ ⟨hds, (hcongr a).mp hr⟩,
    fun ⟨hds, hr⟩ ↦ ⟨hds, Classical.arbitrary M, hasDom_update_erase hx hds _, (hcongr _).mpr hr⟩⟩

/-- Every denotation `⟦ψ⟧_d^M` satisfies `ψ` in `mt`-logic, for arbitrary (even tangled)
first-order formulas `ψ`. -/
theorem denot_mtModels_ofFOFormula {ψ : FOFormula L V} {d : Finset V} (hfv : ψ.fv ⊆ d) :
    MtModels (ψ.denot (M := M) d) (.ofFOFormula ψ) := by
  induction ψ generalizing d with
  | lit ℓ => intro s hds; exact ⟨fun hs ↦ hs.2, fun hr ↦ ⟨hds, hr⟩⟩
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨φ₁.denot d, φ₂.denot d, ⟨rfl, rfl, fun s ↦ ?_⟩,
      ih₁ (Finset.Subset.trans Finset.subset_union_left hfv),
      ih₂ (Finset.Subset.trans Finset.subset_union_right hfv)⟩
    simp only [FOFormula.mem_denot_iff, FOFormula.realize_and, FOFormula.realize_or]; tauto
  | ex x φ ih | all x φ ih =>
    have hfv' : φ.fv ⊆ insert x d := fv_subset_insert_of_erase hfv
    refine ⟨φ.denot (insert x d), by simp, ?_, ih hfv'⟩
    first | rw [teamEx_denot hfv' x] | rw [teamAll_denot hfv' x]
    by_cases hxd : x ∈ d
    · rw [Finset.insert_eq_of_mem hxd, denot_teamEx_eq_of_mem hxd (by simp)]
    · rw [Finset.erase_insert hxd, DomTeam.teamEx_of_notMem (by simp [hxd])]

private lemma subset_denot_quant_step {ψ : FOFormula L V} {Y : DomTeam V M} {x : V}
    (hxnot : x ∉ ψ.fv) (hsub : Y.teamEx x ⊆ ψ.denot (Y.dom.erase x)) : Y ⊆ ψ.denot Y.dom := by
  refine ⟨rfl, fun s hs ↦ ⟨Y.mem_dom s hs, ?_⟩⟩
  by_cases hxY : x ∈ Y.dom
  · obtain ⟨_, htY, _⟩ := mem_teamEx_restrict hxY hs
    exact (FOFormula.realize_congr fun y hy ↦ toTotal_restrictAssign_erase s Y.dom
      (fun h : y = x ↦ hxnot (h ▸ hy)) (Y.mem_dom s hs)).mp (hsub.2 _ htY).2
  · rw [DomTeam.teamEx_of_notMem hxY, Finset.erase_eq_self.mpr hxY] at hsub; exact (hsub.2 s hs).2

/-- Every team satisfying `φ` in `mt`-logic is a subteam of `⟦φ⟧_{dom(Y)}^M`, for arbitrary
(even tangled) first-order formulas `φ`. -/
theorem subset_denot_of_mtModels_ofFOFormula {ψ : FOFormula L V} {Y : DomTeam V M}
    (hfv : ψ.fv ⊆ Y.dom) (hmod : MtModels Y (.ofFOFormula ψ)) : Y ⊆ ψ.denot Y.dom := by
  induction ψ generalizing Y with
  | lit ℓ => exact ⟨rfl, fun s hs ↦ ⟨Y.mem_dom s hs, (hmod s (Y.mem_dom s hs)).mp hs⟩⟩
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    rcases hmod with ⟨Y₁, Y₂, ⟨h₁d, h₂d, hYZ⟩, hY₁, hY₂⟩
    have h₁ := ih₁ (h₁d ▸ Finset.Subset.trans Finset.subset_union_left hfv) hY₁
    have h₂ := ih₂ (h₂d ▸ Finset.Subset.trans Finset.subset_union_right hfv) hY₂
    first
    | exact ⟨rfl, fun s hs ↦ ⟨Y.mem_dom s hs,
        (h₁.2 s ((hYZ s).mp hs).1).2, (h₂.2 s ((hYZ s).mp hs).2).2⟩⟩
    | exact ⟨rfl, fun s hs ↦ ⟨Y.mem_dom s hs,
        ((hYZ s).mp hs).elim (fun h ↦ Or.inl (h₁.2 s h).2) (fun h ↦ Or.inr (h₂.2 s h).2)⟩⟩
  | ex x φ ih | all x φ ih =>
    rcases hmod with ⟨Z, hxZ, hZop, hZ⟩
    have hZdom := dom_eq_insert_of_erase_eq hxZ (by simpa using congrArg DomTeam.dom hZop)
    have hfv' : φ.fv ⊆ Z.dom := hZdom ▸ fv_subset_insert_of_erase hfv
    first
    | (have hsub := DomTeam.teamEx_mono (x := x) (ih hfv' hZ)
       rw [hZop, teamEx_denot hfv' x, hZdom, Finset.erase_insert_eq_erase] at hsub
       exact subset_denot_quant_step (by simp) hsub)
    | (have hsub := DomTeam.teamAll_mono (x := x) (ih hfv' hZ)
       rw [hZop, teamAll_denot hfv' x, hZdom, Finset.erase_insert_eq_erase] at hsub
       exact subset_denot_quant_step (by simp) hsub)

/-- `quantifiers_by_teams_arxiv.tex` Proposition `\label{eq_literal}`: for every (even tangled)
first-order formula `ψ` with `fv(ψ) ⊆ dom(X)` and `ws.toFinset = dom(X)`,
`X ⊨_mt ψ ⩟ ⊤_{ws}` iff `X ⊆ ⟦ψ⟧_{dom(X)}^M` (and when `w₀ ∈ ws`, `topFormula_fv` gives
`(topFormula w₀ ws).fv = ∅`). -/
theorem mtModels_ofFOFormula_and_topFormula_iff {ψ : FOFormula L V} {X : DomTeam V M}
    (w₀ : V) {ws : List V} (hfv : ψ.fv ⊆ X.dom) (hws : ws.toFinset = X.dom) :
    MtModels X ((MtFormula.ofFOFormula ψ).and (topFormula w₀ ws)) ↔ X ⊆ ψ.denot X.dom := by
  constructor
  · rintro ⟨Y, _, ⟨hYd, _, hYZ⟩, hY, _⟩
    exact ⟨rfl, fun s hs ↦ hYd ▸ (subset_denot_of_mtModels_ofFOFormula (hYd ▸ hfv) hY).2 s
      ((hYZ s).mp hs).1⟩
  · intro hsub
    refine ⟨ψ.denot X.dom, X, ⟨rfl, rfl, fun s ↦ ⟨fun hs ↦ ⟨hsub.2 s hs, hs⟩, And.right⟩⟩,
      denot_mtModels_ofFOFormula hfv, (mtModels_topFormula_iff w₀ ws X).mpr ?_⟩
    rcases Set.eq_empty_or_nonempty X.carrier with hempty | hne; · exact Or.inl hempty
    right; obtain ⟨u, hu⟩ := DomTeam.nonempty_teamExList ws hne
    have hdom : X.dom \ ws.toFinset = ∅ := by simp [hws]
    have hdt : (X.teamExList ws).dom = ∅ := by rw [DomTeam.teamExList_dom_eq_sdiff, hdom]
    refine DomTeam.ext (by rw [hdt, hdom, DomTeam.full_dom]) fun t ↦ ?_
    rw [hdom]; refine ⟨fun ht ↦ hdt ▸ (X.teamExList ws).mem_dom t ht, fun hdt' ↦ ?_⟩
    rwa [show t = u from funext fun v ↦ by
      have hdu : HasDom u ∅ := hdt ▸ (X.teamExList ws).mem_dom u hu
      rw [eq_none_of_notMem_dom hdt' (by simp), eq_none_of_notMem_dom hdu (by simp)] ]

end MainResults

end

end Papers.arxiv_2404_17295
