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

public import PaperLib.ModelTheory.Semantics.Locality
public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2404_17295.Teams

/-!
# First-Order Formulas in NNF, Denotations, and Team Quantifiers

Negation-normal-form first-order syntax (`Atom`, `Literal`, `FOFormula`), translation to
Mathlib's `FirstOrder.Language.Formula`, free-variable locality using
`PaperLib.ModelTheory.Semantics.Locality`, semantic denotations
$\llbracket \varphi \rrbracket_d^{\mathbb{M}}$, and the Section 1.1 Lemma
(`teamEx_denot`, `teamAll_denot`).

## Main declarations

- `Atom`, `Literal`, `FOFormula`: NNF syntax over `FirstOrder.Language`.
- `FOFormula.fv`, `FOFormula.bv`, `FOFormula.NoNestedRebinding`, `FOFormula.Untangled`.
- `FOFormula.toFormula`, `FOFormula.Realize`, `FOFormula.realize_iff_toFormula`,
  `FOFormula.realize_congr`, `FOFormula.denot`.
- `teamEx_denot`, `teamAll_denot`: commutativity of team quantifiers with denotations
  (`quantifiers_by_teams_arxiv.tex` Lemma, lines 243–248).

## Source correspondence

- `quantifiers_by_teams_arxiv.tex` Section 1.1 (lines 175–252): NNF literals/formulas, denotations
  $\llbracket \varphi \rrbracket_{\bar y}^{\mathbb{M}}$, and Lemma (lines 243–248).
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w u' v

@[expose] public section

/-- Atomic first-order formulas over language `L` and variable carrier `V`. -/
inductive Atom (L : Language.{u, w}) (V : Type u') : Type max u w u' where
  /-- Equality `t₁ = t₂`. -/
  | eq (t₁ t₂ : L.Term V) : Atom L V
  /-- Relation application `R(ts)`. -/
  | rel {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term V) : Atom L V

/-- First-order literals (atomic formulas and negated atomic formulas). -/
inductive Literal (L : Language.{u, w}) (V : Type u') : Type max u w u' where
  /-- Positive atomic formula `At`. -/
  | pos (a : Atom L V) : Literal L V
  /-- Negated atomic formula `¬ At`. -/
  | neg (a : Atom L V) : Literal L V

/-- First-order formulas in negation normal form over language `L` and variable type `V`. -/
inductive FOFormula (L : Language.{u, w}) (V : Type u') : Type max u w u' where
  /-- First-order literal (`At` or `¬ At`). -/
  | lit (ℓ : Literal L V) : FOFormula L V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FOFormula L V) : FOFormula L V
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FOFormula L V) : FOFormula L V
  /-- Existential quantification `∃ x φ`. -/
  | ex (x : V) (φ : FOFormula L V) : FOFormula L V
  /-- Universal quantification `∀ x φ`. -/
  | all (x : V) (φ : FOFormula L V) : FOFormula L V

end

public section

variable {L : Language.{u, w}} {V : Type u'} {M : Type v}

/-- Free variables of an atomic formula. -/
@[expose] def Atom.fv [DecidableEq V] : Atom L V → Finset V
  | .eq t₁ t₂ => t₁.varFinset ∪ t₂.varFinset
  | .rel _ ts => Finset.univ.biUnion fun i ↦ (ts i).varFinset

/-- Free variables of a literal. -/
@[expose] def Literal.fv [DecidableEq V] : Literal L V → Finset V
  | .pos a | .neg a => a.fv

@[simp] lemma Literal.fv_pos [DecidableEq V] (a : Atom L V) :
    (Literal.pos a).fv = a.fv := rfl
@[simp] lemma Literal.fv_neg [DecidableEq V] (a : Atom L V) :
    (Literal.neg a).fv = a.fv := rfl

/-- Free variables `fv(φ)` of an NNF first-order formula. -/
@[expose] def FOFormula.fv [DecidableEq V] : FOFormula L V → Finset V
  | .lit ℓ => ℓ.fv
  | .and φ ψ | .or φ ψ => φ.fv ∪ ψ.fv
  | .ex x φ | .all x φ => φ.fv.erase x

/-- Bound variables `bv(φ)` of an NNF first-order formula. -/
@[expose] def FOFormula.bv [DecidableEq V] : FOFormula L V → Finset V
  | .lit _ => ∅
  | .and φ ψ | .or φ ψ => φ.bv ∪ ψ.bv
  | .ex x φ | .all x φ => insert x φ.bv

@[simp] lemma FOFormula.fv_lit [DecidableEq V] (ℓ : Literal L V) :
    (FOFormula.lit ℓ).fv = ℓ.fv := rfl
@[simp] lemma FOFormula.fv_and [DecidableEq V] (φ ψ : FOFormula L V) :
    (FOFormula.and φ ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma FOFormula.fv_or [DecidableEq V] (φ ψ : FOFormula L V) :
    (FOFormula.or φ ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp] lemma FOFormula.fv_ex [DecidableEq V] (x : V) (φ : FOFormula L V) :
    (FOFormula.ex x φ).fv = φ.fv.erase x := rfl
@[simp] lemma FOFormula.fv_all [DecidableEq V] (x : V) (φ : FOFormula L V) :
    (FOFormula.all x φ).fv = φ.fv.erase x := rfl

@[simp] lemma FOFormula.bv_lit [DecidableEq V] (ℓ : Literal L V) :
    (FOFormula.lit ℓ).bv = ∅ := rfl
@[simp] lemma FOFormula.bv_and [DecidableEq V] (φ ψ : FOFormula L V) :
    (FOFormula.and φ ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma FOFormula.bv_or [DecidableEq V] (φ ψ : FOFormula L V) :
    (FOFormula.or φ ψ).bv = φ.bv ∪ ψ.bv := rfl
@[simp] lemma FOFormula.bv_ex [DecidableEq V] (x : V) (φ : FOFormula L V) :
    (FOFormula.ex x φ).bv = insert x φ.bv := rfl
@[simp] lemma FOFormula.bv_all [DecidableEq V] (x : V) (φ : FOFormula L V) :
    (FOFormula.all x φ).bv = insert x φ.bv := rfl

/-- No quantifier `Qx` appears inside the scope of another quantifier `Q'x`. -/
@[expose] def FOFormula.NoNestedRebinding [DecidableEq V] : FOFormula L V → Prop
  | .lit _ => True
  | .and φ ψ | .or φ ψ => φ.NoNestedRebinding ∧ ψ.NoNestedRebinding
  | .ex x φ | .all x φ => x ∉ φ.bv ∧ φ.NoNestedRebinding

/-- Untangled first-order formula (Section 2.1, lines 512–514): no nested rebinding of the same
bound variable and no variable is both free and bound. -/
@[expose] def FOFormula.Untangled [DecidableEq V] (φ : FOFormula L V) : Prop :=
  φ.NoNestedRebinding ∧ Disjoint φ.fv φ.bv

/-- Translation of an `Atom L V` to Mathlib's `L.Formula V`. -/
@[expose] def Atom.toFormula : Atom L V → L.Formula V
  | .eq t₁ t₂ => t₁.equal t₂
  | .rel R ts => R.formula ts

/-- Translation of a `Literal L V` to Mathlib's `L.Formula V`. -/
@[expose] def Literal.toFormula : Literal L V → L.Formula V
  | .pos a => a.toFormula
  | .neg a => ∼a.toFormula

/-- Translation of an NNF first-order formula `FOFormula L V` to Mathlib's `L.Formula V`
using explicit variable binding (`BoundedFormula.relabel` + `BoundedFormula.ex`/`all`). -/
@[expose] noncomputable def FOFormula.toFormula [DecidableEq V] : FOFormula L V → L.Formula V
  | .lit ℓ => ℓ.toFormula
  | .and φ ψ => φ.toFormula ⊓ ψ.toFormula
  | .or φ ψ => φ.toFormula ⊔ ψ.toFormula
  | .ex x φ =>
      (BoundedFormula.relabel
        (fun y ↦ if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) φ.toFormula).ex
  | .all x φ =>
      (BoundedFormula.relabel
        (fun y ↦ if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) φ.toFormula).all

/-- Standard Tarskian realization of an `Atom L V` in `[L.Structure M]`. -/
@[expose] def Atom.Realize [L.Structure M] (s : V → M) : Atom L V → Prop
  | .eq t₁ t₂ => t₁.realize s = t₂.realize s
  | .rel R ts => Structure.RelMap R (fun i ↦ (ts i).realize s)

@[simp] lemma Atom.realize_eq [L.Structure M] (s : V → M) (t₁ t₂ : L.Term V) :
    (Atom.eq t₁ t₂).Realize s ↔ t₁.realize s = t₂.realize s := Iff.rfl
@[simp] lemma Atom.realize_rel [L.Structure M] (s : V → M) {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term V) :
    (Atom.rel R ts).Realize s ↔ Structure.RelMap R (fun i ↦ (ts i).realize s) := Iff.rfl

/-- Standard Tarskian realization of a `Literal L V` in `[L.Structure M]`. -/
@[expose] def Literal.Realize [L.Structure M] (s : V → M) : Literal L V → Prop
  | .pos a => a.Realize s
  | .neg a => ¬ a.Realize s

@[simp] lemma Literal.realize_pos [L.Structure M] (s : V → M) (a : Atom L V) :
    (Literal.pos a).Realize s ↔ a.Realize s := Iff.rfl
@[simp] lemma Literal.realize_neg [L.Structure M] (s : V → M) (a : Atom L V) :
    (Literal.neg a).Realize s ↔ ¬ a.Realize s := Iff.rfl

/-- Standard Tarskian realization of an `FOFormula L V` in `[L.Structure M]`. -/
@[expose] def FOFormula.Realize [L.Structure M] [DecidableEq V] (s : V → M) :
    FOFormula L V → Prop
  | .lit ℓ => ℓ.Realize s
  | .and φ ψ => φ.Realize s ∧ ψ.Realize s
  | .or φ ψ => φ.Realize s ∨ ψ.Realize s
  | .ex x φ => ∃ a : M, φ.Realize (Function.update s x a)
  | .all x φ => ∀ a : M, φ.Realize (Function.update s x a)

@[simp] lemma FOFormula.realize_lit [L.Structure M] [DecidableEq V] (s : V → M)
    (ℓ : Literal L V) : (FOFormula.lit ℓ).Realize s ↔ ℓ.Realize s := Iff.rfl
@[simp] lemma FOFormula.realize_and [L.Structure M] [DecidableEq V] (s : V → M)
    (φ ψ : FOFormula L V) :
    (FOFormula.and φ ψ).Realize s ↔ φ.Realize s ∧ ψ.Realize s := Iff.rfl
@[simp] lemma FOFormula.realize_or [L.Structure M] [DecidableEq V] (s : V → M)
    (φ ψ : FOFormula L V) :
    (FOFormula.or φ ψ).Realize s ↔ φ.Realize s ∨ ψ.Realize s := Iff.rfl
@[simp] lemma FOFormula.realize_ex [L.Structure M] [DecidableEq V] (s : V → M) (x : V)
    (φ : FOFormula L V) :
    (FOFormula.ex x φ).Realize s ↔ ∃ a : M, φ.Realize (Function.update s x a) := Iff.rfl
@[simp] lemma FOFormula.realize_all [L.Structure M] [DecidableEq V] (s : V → M) (x : V)
    (φ : FOFormula L V) :
    (FOFormula.all x φ).Realize s ↔ ∀ a : M, φ.Realize (Function.update s x a) := Iff.rfl

theorem Atom.realize_iff_toFormula [L.Structure M] (s : V → M) (a : Atom L V) :
    a.Realize s ↔ a.toFormula.Realize s := by
  cases a with
  | eq t₁ t₂ => simp [Atom.toFormula, Term.equal, Formula.Realize]
  | rel R ts => simp [Atom.toFormula, Relations.formula, Formula.Realize]

theorem Literal.realize_iff_toFormula [L.Structure M] (s : V → M) (ℓ : Literal L V) :
    ℓ.Realize s ↔ ℓ.toFormula.Realize s := by
  cases ℓ with
  | pos a => exact a.realize_iff_toFormula s
  | neg a => simp [Literal.toFormula, Formula.Realize, a.realize_iff_toFormula]

private lemma update_eq_elim_relabel [DecidableEq V] (s : V → M) (x : V) (a : M) :
    Function.update s x a =
      Sum.elim s (Fin.snoc (default : Fin 0 → M) a ∘ Fin.castAdd 0) ∘
        fun y ↦ if y = x then Sum.inr (0 : Fin 1) else Sum.inl y := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [Fin.snoc]
  · simp [hy]

theorem FOFormula.realize_iff_toFormula [L.Structure M] [DecidableEq V] (s : V → M)
    (φ : FOFormula L V) : φ.Realize s ↔ φ.toFormula.Realize s := by
  induction φ generalizing s with
  | lit ℓ => exact ℓ.realize_iff_toFormula s
  | and φ ψ ih₁ ih₂ => simp [FOFormula.toFormula, Formula.Realize, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [FOFormula.toFormula, Formula.Realize, ih₁, ih₂]
  | ex x φ ih =>
    simp only [FOFormula.realize_ex, FOFormula.toFormula, Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_relabel]
    refine exists_congr fun a ↦ (ih _).trans (iff_of_eq (congr
      (congrArg (BoundedFormula.Realize φ.toFormula) (update_eq_elim_relabel s x a))
      (Subsingleton.elim _ _)))
  | all x φ ih =>
    simp only [FOFormula.realize_all, FOFormula.toFormula, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_relabel]
    refine forall_congr' fun a ↦ (ih _).trans (iff_of_eq (congr
      (congrArg (BoundedFormula.Realize φ.toFormula) (update_eq_elim_relabel s x a))
      (Subsingleton.elim _ _)))

lemma Atom.realize_congr [L.Structure M] [DecidableEq V] {a : Atom L V} {s s' : V → M}
    (h : ∀ x ∈ a.fv, s x = s' x) : a.Realize s ↔ a.Realize s' := by
  cases a with
  | eq t₁ t₂ =>
    have h₁ : t₁.realize s = t₁.realize s' :=
      Term.realize_congr_varSet (L := L) fun x hx ↦
        h x (Finset.mem_union.mpr (Or.inl (Finset.mem_coe.mp (Term.coe_varFinset t₁ ▸ hx))))
    have h₂ : t₂.realize s = t₂.realize s' :=
      Term.realize_congr_varSet (L := L) fun x hx ↦
        h x (Finset.mem_union.mpr (Or.inr (Finset.mem_coe.mp (Term.coe_varFinset t₂ ▸ hx))))
    simp [h₁, h₂]
  | rel R ts =>
    have hts : (fun i ↦ (ts i).realize s) = (fun i ↦ (ts i).realize s') := by
      funext i
      exact Term.realize_congr_varSet (L := L) fun x hx ↦ h x (by
        simp only [Atom.fv, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, Finset.mem_coe.mp (Term.coe_varFinset (ts i) ▸ hx)⟩)
    simp [hts]

lemma Literal.realize_congr [L.Structure M] [DecidableEq V] {ℓ : Literal L V} {s s' : V → M}
    (h : ∀ x ∈ ℓ.fv, s x = s' x) : ℓ.Realize s ↔ ℓ.Realize s' := by
  cases ℓ with
  | pos a => exact Atom.realize_congr h
  | neg a => exact not_congr (Atom.realize_congr h)

theorem FOFormula.realize_congr [L.Structure M] [DecidableEq V] {φ : FOFormula L V} {s s' : V → M}
    (h : ∀ x ∈ φ.fv, s x = s' x) : φ.Realize s ↔ φ.Realize s' := by
  induction φ generalizing s s' with
  | lit ℓ => exact Literal.realize_congr h
  | and φ ψ ih₁ ih₂ =>
    exact and_congr
      (ih₁ fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (ih₂ fun x hx ↦ h x (Finset.mem_union_right _ hx))
  | or φ ψ ih₁ ih₂ =>
    exact or_congr
      (ih₁ fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (ih₂ fun x hx ↦ h x (Finset.mem_union_right _ hx))
  | ex x φ ih =>
    refine exists_congr fun a ↦ ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | all x φ ih =>
    refine forall_congr' fun a ↦ ih fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)

/-- The semantic denotation `⟦φ⟧_d^M` of a first-order formula `φ` over variable domain `d`. -/
@[expose] noncomputable def FOFormula.denot [L.Structure M] [Nonempty M] [DecidableEq V]
    (φ : FOFormula L V) (d : Finset V) : DomTeam V M where
  dom := d
  carrier := { s | HasDom s d ∧ φ.Realize (toTotal s) }
  mem_dom _ hs := hs.1

@[simp]
lemma FOFormula.denot_dom [L.Structure M] [Nonempty M] [DecidableEq V]
    (φ : FOFormula L V) (d : Finset V) : (φ.denot (M := M) d).dom = d := rfl

@[simp]
lemma FOFormula.mem_denot_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    {φ : FOFormula L V} {d : Finset V} {s : V → Option M} :
    s ∈ φ.denot (M := M) d ↔ HasDom s d ∧ φ.Realize (toTotal s) := Iff.rfl

private lemma hasDom_update_of_erase [DecidableEq V] {s : V → Option M} {d : Finset V} {x : V}
    (hx : x ∈ d) (hs : HasDom s (d.erase x)) (a : M) :
    HasDom (Function.update s x (some a)) d := by
  intro y
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [hs y, Finset.mem_erase, hy]

private lemma realize_iff_realize_update_of_notMem [L.Structure M] [DecidableEq V]
    {φ : FOFormula L V} {x : V} (hfx : x ∉ φ.fv) (s : V → M) (a : M) :
    φ.Realize s ↔ φ.Realize (Function.update s x a) :=
  FOFormula.realize_congr fun y hy ↦ by
    have hyx : y ≠ x := fun heq ↦ hfx (heq ▸ hy)
    simp [Function.update_of_ne hyx]

/-- `quantifiers_by_teams_arxiv.tex` Lemma (lines 243–248), existential case:
for any first-order formula `φ` with `fv(φ) ⊆ d`, `∃ x ⟦φ⟧_d^M = ⟦∃ x φ⟧_{d \ {x}}^M`. -/
theorem teamEx_denot [L.Structure M] [Nonempty M] [DecidableEq V]
    {φ : FOFormula L V} {d : Finset V} (hfv : φ.fv ⊆ d) (x : V) :
    (φ.denot (M := M) d).teamEx x = (FOFormula.ex x φ).denot (M := M) (d.erase x) := by
  ext s
  · simp
  · by_cases hx : x ∈ d
    · have hmem : x ∈ (φ.denot (M := M) d).dom := hx
      simp only [DomTeam.mem_teamEx_iff_of_mem hmem, FOFormula.denot_dom,
        FOFormula.mem_denot_iff, FOFormula.realize_ex, toTotal_update]
      constructor
      · rintro ⟨hd, a, _, hreal⟩
        exact ⟨hd, a, hreal⟩
      · rintro ⟨hd, a, hreal⟩
        exact ⟨hd, a, hasDom_update_of_erase hx hd a, hreal⟩
    · have hfx : x ∉ φ.fv := fun hmem ↦ hx (hfv hmem)
      have hnot : x ∉ (φ.denot (M := M) d).dom := hx
      rw [Finset.erase_eq_self.mpr hx]
      simp only [DomTeam.teamEx_of_notMem hnot, FOFormula.mem_denot_iff, FOFormula.realize_ex]
      refine and_congr Iff.rfl ⟨fun h ↦ ⟨Classical.arbitrary M, ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
      · exact (realize_iff_realize_update_of_notMem hfx _ _).mp h
      · exact (realize_iff_realize_update_of_notMem hfx _ _).mpr ha

/-- `quantifiers_by_teams_arxiv.tex` Lemma (lines 243–248), universal case:
for any first-order formula `φ` with `fv(φ) ⊆ d`, `∀ x ⟦φ⟧_d^M = ⟦∀ x φ⟧_{d \ {x}}^M`. -/
theorem teamAll_denot [L.Structure M] [Nonempty M] [DecidableEq V]
    {φ : FOFormula L V} {d : Finset V} (hfv : φ.fv ⊆ d) (x : V) :
    (φ.denot (M := M) d).teamAll x = (FOFormula.all x φ).denot (M := M) (d.erase x) := by
  ext s
  · simp
  · by_cases hx : x ∈ d
    · have hmem : x ∈ (φ.denot (M := M) d).dom := hx
      simp only [DomTeam.mem_teamAll_iff_of_mem hmem, FOFormula.denot_dom,
        FOFormula.mem_denot_iff, FOFormula.realize_all, toTotal_update]
      constructor
      · rintro ⟨hd, ha⟩
        exact ⟨hd, fun a ↦ (ha a).2⟩
      · rintro ⟨hd, ha⟩
        exact ⟨hd, fun a ↦ ⟨hasDom_update_of_erase hx hd a, ha a⟩⟩
    · have hfx : x ∉ φ.fv := fun hmem ↦ hx (hfv hmem)
      have hnot : x ∉ (φ.denot (M := M) d).dom := hx
      rw [Finset.erase_eq_self.mpr hx]
      simp only [DomTeam.teamAll_of_notMem hnot, FOFormula.mem_denot_iff, FOFormula.realize_all]
      refine and_congr Iff.rfl ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
      · exact (realize_iff_realize_update_of_notMem hfx _ _).mp h
      · exact (realize_iff_realize_update_of_notMem hfx _ (Classical.arbitrary M)).mpr
          (h (Classical.arbitrary M))

/-- Relabeling variables in an `Atom`. -/
@[expose] def Atom.relabel {V' : Type*} (f : V → V') : Atom L V → Atom L V'
  | .eq t₁ t₂ => .eq (t₁.relabel f) (t₂.relabel f)
  | .rel R ts => .rel R (fun i ↦ (ts i).relabel f)

/-- Relabeling variables in a `Literal`. -/
@[expose] def Literal.relabel {V' : Type*} (f : V → V') : Literal L V → Literal L V'
  | .pos a => .pos (a.relabel f)
  | .neg a => .neg (a.relabel f)

/-- Relabeling variables in an `FOFormula`. -/
@[expose] def FOFormula.relabel {V' : Type*} (f : V → V') : FOFormula L V → FOFormula L V'
  | .lit ℓ => .lit (ℓ.relabel f)
  | .and φ ψ => .and (φ.relabel f) (ψ.relabel f)
  | .or φ ψ => .or (φ.relabel f) (ψ.relabel f)
  | .ex x φ => .ex (f x) (φ.relabel f)
  | .all x φ => .all (f x) (φ.relabel f)

lemma Atom.realize_relabel {V' : Type*} [L.Structure M] (f : V → V') (s : V' → M)
    (a : Atom L V) : (a.relabel f).Realize s ↔ a.Realize (s ∘ f) := by
  cases a with
  | eq t₁ t₂ => simp [Atom.relabel, Term.realize_relabel]
  | rel R ts => simp [Atom.relabel, Term.realize_relabel]

lemma Literal.realize_relabel {V' : Type*} [L.Structure M] (f : V → V') (s : V' → M)
    (ℓ : Literal L V) : (ℓ.relabel f).Realize s ↔ ℓ.Realize (s ∘ f) := by
  cases ℓ with
  | pos a => exact a.realize_relabel f s
  | neg a => exact not_congr (a.realize_relabel f s)

private lemma update_comp_inj {V' : Type*} [DecidableEq V] [DecidableEq V'] {f : V → V'}
    (hf : Function.Injective f) (s : V' → M) (x : V) (a : M) :
    Function.update s (f x) a ∘ f = Function.update (s ∘ f) x a := by
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · have hfy : f y ≠ f x := fun h ↦ hy (hf h)
    simp [hy, hfy]

theorem FOFormula.realize_relabel_inj {V' : Type*} [L.Structure M] [DecidableEq V] [DecidableEq V']
    {f : V → V'} (hf : Function.Injective f) (s : V' → M) (φ : FOFormula L V) :
    (φ.relabel f).Realize s ↔ φ.Realize (s ∘ f) := by
  induction φ generalizing s with
  | lit ℓ => exact ℓ.realize_relabel f s
  | and φ ψ ih₁ ih₂ => simp [FOFormula.relabel, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [FOFormula.relabel, ih₁, ih₂]
  | ex x φ ih =>
    simp only [FOFormula.relabel, FOFormula.realize_ex]
    exact exists_congr fun a ↦ (ih _).trans (iff_of_eq (congrArg
      (fun g ↦ φ.Realize g) (update_comp_inj hf s x a)))
  | all x φ ih =>
    simp only [FOFormula.relabel, FOFormula.realize_all]
    exact forall_congr' fun a ↦ (ih _).trans (iff_of_eq (congrArg
      (fun g ↦ φ.Realize g) (update_comp_inj hf s x a)))

end

end Papers.arxiv_2404_17295
