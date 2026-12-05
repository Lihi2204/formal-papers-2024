module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adonai Schlup Sant'Anna, "Nobody needs
   equations", arXiv:2410.19976, https://arxiv.org/abs/2410.19976. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.VonNeumannModels

/-!
# Equation-Free Syntax, Similarity, and Axioms of $\mathrm{ZF}$ and $Z\Phi$

This module formalizes under standard Lean axioms the syntactic and axiomatic foundations of
Adonai Schlup Sant'Anna's *"Nobody needs equations"* (`arXiv:2410.19976`), comparing first-order
Zermelo–Fraenkel set theory $\mathrm{ZF}$ (primitive $\in$ and $=$) against the equation-free
first-order theory $Z\Phi$ (primitive $\in$ alone, without equations or Extensionality).

1. **Equation-free syntax and pure membership semantics**: `IsEqFree`, `ZPhiBoundedFormula`
   (`ZPhiFormula`, `ZPhiSentence`), `ZPhiBoundedFormula.Realize`, `range_toSetFormula`,
   `realize_comp_iff_of_surjective`, and `not_exists_zphiFormula_realize_iff_eq`.
2. **Membership similarity $\cong$ and equality elimination**: `Similar`, `equivalence_similar`,
   `zphiSimilar`, `zphiNotSimilar`, `elimEq`, and `realize_elimEq_iff_of_extensional`.
3. **Proper axioms and closed theories**: `ZFAxiom`, `IsZFModelStructure`, `zfTheory`, `ZPhiAxiom`,
   `IsZPhiModel`, `zphiTheory`, isomorphism invariance, and `VonNeumannModels` bridges.
4. **Substitutivity of $\Leftrightarrow$**: `ZPhiSemEquiv`, `ZPhiLogicalEquiv`, `ZPhiContext`, and
   `zphiContext_plug_iff_of_iff`.
5. **Literal quantifier placements**: `LiteralZF1Extensionality`, `LiteralZF8Replacement`, and
   `LiteralZPhi8Replacement` with set-theoretic disproofs.

## Main declarations

- `Papers.arxiv_2410_19976.IsEqFree`, `Papers.arxiv_2410_19976.ZPhiBoundedFormula`,
  `Papers.arxiv_2410_19976.range_toSetFormula`,
  `Papers.arxiv_2410_19976.not_exists_zphiFormula_realize_iff_eq`
- `Papers.arxiv_2410_19976.Similar`, `Papers.arxiv_2410_19976.elimEq`,
  `Papers.arxiv_2410_19976.realize_elimEq_iff_of_extensional`
- `Papers.arxiv_2410_19976.ZFAxiom`, `Papers.arxiv_2410_19976.IsZFModelStructure`,
  `Papers.arxiv_2410_19976.zfTheory`, `Papers.arxiv_2410_19976.ZPhiAxiom`,
  `Papers.arxiv_2410_19976.IsZPhiModel`, `Papers.arxiv_2410_19976.zphiTheory`
- `Papers.arxiv_2410_19976.isZFModelStructure_zfSet`,
  `Papers.arxiv_2410_19976.isZFModelStructure_toSubstructure_iff`,
  `Papers.arxiv_2410_19976.isZFModelStructure_vonNeumann_univ`
- `Papers.arxiv_2410_19976.ZPhiContext`, `Papers.arxiv_2410_19976.zphiContext_plug_iff_of_iff`
- `Papers.arxiv_2410_19976.LiteralZF1Extensionality`,
  `Papers.arxiv_2410_19976.LiteralZF8Replacement`,
  `Papers.arxiv_2410_19976.LiteralZPhi8Replacement`

## Source correspondence

- Sections 1, 2, and 4 of `main.tex`: `IsEqFree`,
  `ZPhiBoundedFormula`, `ZFAxiom`, `zfTheory`, `ZPhiAxiom`, `zphiTheory`, `elimEq`.
- Section 5 (line 266): `ZPhiSemEquiv`, `ZPhiContext`, `zphiContext_plug_iff_of_iff`.
- Section 6, Definition 3 (`\label{defineconga}`, lines 278–288): `Similar`, `equivalence_similar`.

## Formalization Notes

In `arXiv:2410.19976v1`, two displayed formulas in Section 2 carry minor quantifier
typos relative to Jech (*Set Theory*, 2003) and the author's surrounding prose:

1. **Lines 88 and 218 (`ZF1`)**:
   $\forall x\forall y\forall z((z\in x\Leftrightarrow z\in y)\Rightarrow x=y)$
   (`LiteralZF1Extensionality`) fails in `ZFSet` and collapses Pairing + Union + Separation models
   to a subsingleton (`subsingleton_of_literalZF1Extensionality`).
2. **Line 152 (`ZF8`)**: $\exists! y\,\mathcal{F}(x,y)$ written as
   $\exists y\exists z((\mathcal{F}(x,y)\wedge\mathcal{F}(x,z))\Rightarrow y=z)$ holds vacuously
   via $y=z$ (`LiteralZF8Replacement`, `LiteralZPhi8Replacement`), contradicting Russell separation.
-/

@[expose] public section

namespace Papers.arxiv_2410_19976

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### 1. Equation-free syntax of $Z\Phi$ versus first-order syntax of $\mathrm{ZF}$ -/

/-- Binary membership relation induced by a `Language.setTheory.Structure` on `U`. -/
abbrev structMemRel (U : Type w) [Language.setTheory.Structure U] (a b : U) : Prop :=
  Structure.RelMap Language.setTheory.memSymb ![a, b]
/-- On `ZFSet.{u}`, `structMemRel` is set membership `∈`. -/
@[grind =]
theorem structMemRel_zfSet (a b : ZFSet.{u}) : structMemRel ZFSet.{u} a b ↔ a ∈ b := Iff.rfl
/-- On any `Language.setTheory`-substructure of `ZFSet.{u}`, `structMemRel` is ambient `∈`. -/
@[grind =]
theorem structMemRel_substructure {S : Language.setTheory.Substructure ZFSet.{u}} (a b : S) :
    structMemRel S a b ↔ a.1 ∈ b.1 := Iff.rfl

/-- Bounded formulas of `Language.setTheory` containing zero occurrences of `.equal` (equations). -/
inductive IsEqFree {α : Type u} : ∀ {n : ℕ}, Language.setTheory.BoundedFormula α n → Prop
  /-- Falsum contains no equations. -/
  | falsum {n : ℕ} : IsEqFree (.falsum : Language.setTheory.BoundedFormula α n)
  /-- Atomic membership `t₁ ∈ t₂` contains no equations. -/
  | mem {n : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin n)) :
      IsEqFree (Language.setTheory.memSymb.boundedFormula₂ t₁ t₂)
  /-- Implication preserves absence of equations. -/
  | imp {n : ℕ} {φ₁ φ₂ : Language.setTheory.BoundedFormula α n} :
      IsEqFree φ₁ → IsEqFree φ₂ → IsEqFree (φ₁.imp φ₂)
  /-- Universal quantification preserves absence of equations. -/
  | all {n : ℕ} {φ : Language.setTheory.BoundedFormula α (n + 1)} :
      IsEqFree φ → IsEqFree φ.all

/-- An atomic equation `t₁.bdEqual t₂` in `Language.setTheory` is never equation-free. -/
theorem not_isEqFree_bdEqual {α : Type u} {n : ℕ}
    (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin n)) : ¬ IsEqFree (t₁.bdEqual t₂) := by rintro ⟨⟩
/-- An atomic `.equal t₁ t₂` formula in `Language.setTheory` is never equation-free. -/
@[simp]
theorem not_isEqFree_equal {α : Type u} {n : ℕ}
    (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin n)) : ¬ IsEqFree (.equal t₁ t₂) :=
  not_isEqFree_bdEqual t₁ t₂

/-- Every relational atomic formula in `Language.setTheory` is equation-free. -/
theorem isEqFree_rel {α : Type u} {n l : ℕ} (R : Language.setTheory.Relations l)
    (ts : Fin l → Language.setTheory.Term (α ⊕ Fin n)) : IsEqFree (.rel R ts) := by
  match l, R with
  | 2, .mem =>
      have hts : (![ts 0, ts 1] : Fin 2 → Language.setTheory.Term (α ⊕ Fin n)) = ts := by
        ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
      simpa [Relations.boundedFormula₂, Relations.boundedFormula, hts] using
        IsEqFree.mem (ts 0) (ts 1)

/-- Dedicated equation-free inductive syntax of bounded formulas of $Z\Phi$, built solely from
falsum, atomic membership between variables, implication, and universal quantification. -/
inductive ZPhiBoundedFormula (α : Type u) : ℕ → Type u
  /-- Falsum (`⊥`). -/
  | falsum {n : ℕ} : ZPhiBoundedFormula α n
  /-- Atomic membership `v₁ ∈ v₂` between free or bound variables. -/
  | mem {n : ℕ} (v₁ v₂ : α ⊕ Fin n) : ZPhiBoundedFormula α n
  /-- Implication `φ₁ → φ₂`. -/
  | imp {n : ℕ} (φ₁ φ₂ : ZPhiBoundedFormula α n) : ZPhiBoundedFormula α n
  /-- Universal quantification over `Fin.last n`. -/
  | all {n : ℕ} (φ : ZPhiBoundedFormula α (n + 1)) : ZPhiBoundedFormula α n

/-- $Z\Phi$-formulas with free variables in `α` and zero bound variables in scope. -/
abbrev ZPhiFormula (α : Type u) : Type u := ZPhiBoundedFormula α 0
/-- Closed $Z\Phi$-sentences with no free or bound variables in scope. -/
abbrev ZPhiSentence : Type := ZPhiFormula Empty

namespace ZPhiBoundedFormula

section Connectives
variable {α : Type u} {n : ℕ}
/-- Negation `¬ φ` in $Z\Phi$, defined as `φ → ⊥`. -/
def not (φ : ZPhiBoundedFormula α n) : ZPhiBoundedFormula α n := φ.imp .falsum
/-- Unfolding equation for `ZPhiBoundedFormula.not`. -/
theorem not_def (φ : ZPhiBoundedFormula α n) : φ.not = φ.imp .falsum := rfl
/-- Verum `⊤` in $Z\Phi$, defined as `¬ ⊥`. -/
def top : ZPhiBoundedFormula α n := (.falsum : ZPhiBoundedFormula α n).not
/-- Unfolding equation for `ZPhiBoundedFormula.top`. -/
theorem top_def : (top : ZPhiBoundedFormula α n) = (.falsum : ZPhiBoundedFormula α n).not := rfl
/-- Conjunction `φ₁ ∧ φ₂` in $Z\Phi$. -/
def inf (φ₁ φ₂ : ZPhiBoundedFormula α n) : ZPhiBoundedFormula α n := (φ₁.imp φ₂.not).not
/-- Unfolding equation for `ZPhiBoundedFormula.inf`. -/
theorem inf_def (φ₁ φ₂ : ZPhiBoundedFormula α n) : φ₁.inf φ₂ = (φ₁.imp φ₂.not).not := rfl
/-- Disjunction `φ₁ ∨ φ₂` in $Z\Phi$. -/
def sup (φ₁ φ₂ : ZPhiBoundedFormula α n) : ZPhiBoundedFormula α n := φ₁.not.imp φ₂
/-- Unfolding equation for `ZPhiBoundedFormula.sup`. -/
theorem sup_def (φ₁ φ₂ : ZPhiBoundedFormula α n) : φ₁.sup φ₂ = φ₁.not.imp φ₂ := rfl
/-- Biconditional `φ₁ ↔ φ₂` in $Z\Phi$. -/
def iff (φ₁ φ₂ : ZPhiBoundedFormula α n) : ZPhiBoundedFormula α n := (φ₁.imp φ₂).inf (φ₂.imp φ₁)
/-- Unfolding equation for `ZPhiBoundedFormula.iff`. -/
theorem iff_def (φ₁ φ₂ : ZPhiBoundedFormula α n) : φ₁.iff φ₂ = (φ₁.imp φ₂).inf (φ₂.imp φ₁) := rfl
/-- Existential quantification `∃ x, φ` in $Z\Phi$, defined as `¬ ∀ x, ¬ φ`. -/
def ex (φ : ZPhiBoundedFormula α (n + 1)) : ZPhiBoundedFormula α n := φ.not.all.not
/-- Unfolding equation for `ZPhiBoundedFormula.ex`. -/
theorem ex_def (φ : ZPhiBoundedFormula α (n + 1)) : φ.ex = φ.not.all.not := rfl
end Connectives

/-- Iterated universal closure over all `n` bound variables of a `ZPhiBoundedFormula`. -/
def alls {α : Type u} : ∀ {n : ℕ}, ZPhiBoundedFormula α n → ZPhiFormula α
  | 0, φ => φ | _ + 1, φ => φ.all.alls

/-- Pure membership semantics for `ZPhiBoundedFormula`, using only `memRel : U → U → Prop` and
never mentioning equality on `U`. -/
def Realize {U : Type w} (memRel : U → U → Prop) {α : Type u} :
    ∀ {n : ℕ}, ZPhiBoundedFormula α n → (α → U) → (Fin n → U) → Prop
  | _, .falsum, _, _ => False
  | _, .mem v₁ v₂, v, xs => memRel (Sum.elim v xs v₁) (Sum.elim v xs v₂)
  | _, .imp φ₁ φ₂, v, xs => Realize memRel φ₁ v xs → Realize memRel φ₂ v xs
  | _, .all φ, v, xs => ∀ x : U, Realize memRel φ v (Fin.snoc xs x)

section RealizeSimp
variable {U : Type w} (memRel : U → U → Prop) {α : Type u} {n : ℕ}
variable (φ₁ φ₂ : ZPhiBoundedFormula α n) (θ : ZPhiBoundedFormula α (n + 1))
variable (v : α → U) (xs : Fin n → U)
/-- Realization of `.falsum` is `False`. -/
@[simp, grind =]
theorem realize_falsum : (falsum : ZPhiBoundedFormula α n).Realize memRel v xs ↔ False := Iff.rfl
/-- Realization of `.mem v₁ v₂` evaluates `memRel` on the assigned variables. -/
@[simp, grind =]
theorem realize_mem (v₁ v₂ : α ⊕ Fin n) :
    (mem v₁ v₂).Realize memRel v xs ↔ memRel (Sum.elim v xs v₁) (Sum.elim v xs v₂) := Iff.rfl
/-- Realization of `.imp φ₁ φ₂` is implication. -/
@[simp, grind =]
theorem realize_imp :
    (φ₁.imp φ₂).Realize memRel v xs ↔ φ₁.Realize memRel v xs → φ₂.Realize memRel v xs := Iff.rfl
/-- Realization of `.all θ` universally quantifies over `U` via `Fin.snoc`. -/
@[simp, grind =]
theorem realize_all : θ.all.Realize memRel v xs ↔ ∀ x : U, θ.Realize memRel v (Fin.snoc xs x) :=
  Iff.rfl
/-- Realization of `.not φ₁` is negation. -/
@[simp, grind =]
theorem realize_not : φ₁.not.Realize memRel v xs ↔ ¬ φ₁.Realize memRel v xs := Iff.rfl
/-- Realization of `.top` is `True`. -/
@[simp, grind =]
theorem realize_top : (top : ZPhiBoundedFormula α n).Realize memRel v xs ↔ True := by simp [top]
/-- Realization of `.inf φ₁ φ₂` is conjunction. -/
@[simp, grind =]
theorem realize_inf :
    (φ₁.inf φ₂).Realize memRel v xs ↔ φ₁.Realize memRel v xs ∧ φ₂.Realize memRel v xs := by
  classical simp [inf]
/-- Realization of `.sup φ₁ φ₂` is disjunction. -/
@[simp, grind =]
theorem realize_sup :
    (φ₁.sup φ₂).Realize memRel v xs ↔ φ₁.Realize memRel v xs ∨ φ₂.Realize memRel v xs := by
  classical simp [sup, Classical.or_iff_not_imp_left]
/-- Realization of `.iff φ₁ φ₂` is logical equivalence. -/
@[simp, grind =]
theorem realize_iff :
    (φ₁.iff φ₂).Realize memRel v xs ↔ (φ₁.Realize memRel v xs ↔ φ₂.Realize memRel v xs) := by
  simp [ZPhiBoundedFormula.iff, iff_iff_implies_and_implies]
/-- Realization of `.ex θ` is existential quantification over `U`. -/
@[simp, grind =]
theorem realize_ex : θ.ex.Realize memRel v xs ↔ ∃ x : U, θ.Realize memRel v (Fin.snoc xs x) := by
  classical simp [ex]
end RealizeSimp

/-- Syntactic embedding of `ZPhiBoundedFormula` into `Language.setTheory.BoundedFormula`. -/
def toSetFormula {α : Type u} :
    ∀ {n : ℕ}, ZPhiBoundedFormula α n → Language.setTheory.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .mem v₁ v₂ => Language.setTheory.memSymb.boundedFormula₂ (.var v₁) (.var v₂)
  | _, .imp φ₁ φ₂ => (toSetFormula φ₁).imp (toSetFormula φ₂)
  | _, .all φ => (toSetFormula φ).all

end ZPhiBoundedFormula

/-- Pure membership realization of a `ZPhiFormula` with free-variable assignment `v : α → U`. -/
nonrec def ZPhiFormula.Realize {U : Type w} (memRel : U → U → Prop) {α : Type u}
    (ψ : ZPhiFormula α) (v : α → U) : Prop := ψ.Realize memRel v default
/-- Unfolding equation for `ZPhiFormula.Realize`. -/
theorem ZPhiFormula.realize_def {U : Type w} (memRel : U → U → Prop) {α : Type u}
    (ψ : ZPhiFormula α) (v : α → U) :
    ψ.Realize memRel v = ZPhiBoundedFormula.Realize memRel ψ v default := rfl
/-- Any bound-variable tuple `xs : Fin 0 → U` agrees with `ZPhiFormula.Realize`. -/
theorem ZPhiFormula.boundedFormula_realize_eq {U : Type w} (memRel : U → U → Prop) {α : Type u}
    (ψ : ZPhiFormula α) (v : α → U) (xs : Fin 0 → U) :
    ZPhiBoundedFormula.Realize memRel ψ v xs ↔ ψ.Realize memRel v := by
  rw [ZPhiFormula.Realize, Unique.eq_default xs]

/-- Realization of `ZPhiBoundedFormula.alls` universally quantifies over `Fin n → U`. -/
@[simp, grind =] theorem ZPhiBoundedFormula.realize_alls {U : Type w} (memRel : U → U → Prop)
    {α : Type u} : ∀ {n : ℕ} (φ : ZPhiBoundedFormula α n) (v : α → U),
      φ.alls.Realize memRel v ↔ ∀ xs : Fin n → U, φ.Realize memRel v xs
  | 0, φ, v => ⟨fun h xs ↦ (ZPhiFormula.boundedFormula_realize_eq memRel φ v xs).mpr h,
      fun h ↦ (ZPhiFormula.boundedFormula_realize_eq memRel φ v default).mp (h default)⟩
  | n + 1, φ, v => by
      rw [alls, realize_alls]
      exact ⟨fun h ys ↦ Fin.snoc_init_self ys ▸ h (Fin.init ys) (ys (Fin.last n)),
        fun h xs x ↦ h (Fin.snoc xs x)⟩

/-- Pure membership realization of a closed `ZPhiSentence` on `(U, memRel)`. -/
nonrec def ZPhiSentence.Realize {U : Type w} (memRel : U → U → Prop) (σ : ZPhiSentence) : Prop :=
  σ.Realize memRel Empty.elim
/-- Unfolding equation for `ZPhiSentence.Realize`. -/
theorem ZPhiSentence.realize_def {U : Type w} (memRel : U → U → Prop) (σ : ZPhiSentence) :
    σ.Realize memRel = ZPhiFormula.Realize memRel σ Empty.elim := rfl

/-- Realization of `ZPhiBoundedFormula` is invariant under every surjective map respecting
`memRel`, even when `f` is non-injective. -/
theorem realize_comp_iff_of_surjective {U : Type w} {V : Type w'}
    {memRel₁ : U → U → Prop} {memRel₂ : V → V → Prop} {f : U → V}
    (hf : Function.Surjective f) (hmem : ∀ a b : U, memRel₁ a b ↔ memRel₂ (f a) (f b))
    {α : Type u} :
    ∀ {n : ℕ} (ψ : ZPhiBoundedFormula α n) (v : α → U) (xs : Fin n → U),
      ψ.Realize memRel₂ (f ∘ v) (f ∘ xs) ↔ ψ.Realize memRel₁ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .mem v₁ v₂, v, xs => by
      have hsum : ∀ u : α ⊕ Fin _, Sum.elim (f ∘ v) (f ∘ xs) u = f (Sum.elim v xs u) := by
        rintro (a | i) <;> rfl
      simp [hsum, (hmem _ _).symm]
  | _, .imp φ₁ φ₂, v, xs => by
      simp [realize_comp_iff_of_surjective hf hmem φ₁ v xs,
        realize_comp_iff_of_surjective hf hmem φ₂ v xs]
  | _, .all φ, v, xs => by
      simp only [ZPhiBoundedFormula.realize_all]; rw [hf.forall]; refine forall_congr' fun x ↦ ?_
      have hsnoc : Fin.snoc (f ∘ xs) (f x) = f ∘ Fin.snoc xs x := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rw [hsnoc]; exact realize_comp_iff_of_surjective hf hmem φ v (Fin.snoc xs x)

/-- Every embedded `ZPhiBoundedFormula` is equation-free in `Language.setTheory`. -/
theorem isEqFree_toSetFormula {α : Type u} :
    ∀ {n : ℕ} (ψ : ZPhiBoundedFormula α n), IsEqFree ψ.toSetFormula
  | _, .falsum => .falsum | _, .mem v₁ v₂ => .mem (.var v₁) (.var v₂)
  | _, .imp φ₁ φ₂ => (isEqFree_toSetFormula φ₁).imp (isEqFree_toSetFormula φ₂)
  | _, .all φ => (isEqFree_toSetFormula φ).all

/-- Realizing `ψ.toSetFormula` coincides with realizing `ψ` against `structMemRel U`. -/
@[simp] theorem realize_toSetFormula {U : Type w} [Language.setTheory.Structure U] {α : Type u} :
    ∀ {n : ℕ} (ψ : ZPhiBoundedFormula α n) (v : α → U) (xs : Fin n → U),
      ψ.toSetFormula.Realize v xs ↔
        ψ.Realize (fun a b ↦ Structure.RelMap Language.setTheory.memSymb ![a, b]) v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .mem _ _, _, _ => by simp [ZPhiBoundedFormula.toSetFormula]
  | _, .imp φ₁ φ₂, v, xs => by
      simp [ZPhiBoundedFormula.toSetFormula, realize_toSetFormula φ₁ v xs,
        realize_toSetFormula φ₂ v xs]
  | _, .all φ, _, _ => by simp [ZPhiBoundedFormula.toSetFormula, realize_toSetFormula φ]
/-- Realization of `(ψ : ZPhiFormula α).toSetFormula` as a `Language.setTheory.Formula`. -/
@[simp] theorem realize_toSetFormula_formula {U : Type w} [Language.setTheory.Structure U]
    {α : Type u} (ψ : ZPhiFormula α) (v : α → U) :
    Formula.Realize ψ.toSetFormula v ↔ ZPhiFormula.Realize (structMemRel U) ψ v :=
  realize_toSetFormula ψ v default
/-- Realization of `(σ : ZPhiSentence).toSetFormula` as a `Language.setTheory.Sentence`. -/
@[simp] theorem realize_toSetFormula_sentence {U : Type w} [Language.setTheory.Structure U]
    (σ : ZPhiSentence) :
    (U ⊨ σ.toSetFormula) ↔ ZPhiSentence.Realize (structMemRel U) σ := by
  rw [Sentence.Realize, ZPhiSentence.Realize, Unique.eq_default (Empty.elim : Empty → U)]
  exact realize_toSetFormula_formula (U := U) σ default

/-- Semantic non-definability of equality in $Z\Phi$: no `ψ : ZPhiFormula (Fin 2)` realizes to
`v 0 = v 1` across all `(U, memRel)`, witnessed on `Bool` with `fun _ _ ↦ False`. -/
theorem not_exists_zphiFormula_realize_iff_eq :
    ¬ ∃ ψ : ZPhiFormula (Fin 2),
      ∀ (U : Type) (memRel : U → U → Prop) (v : Fin 2 → U),
        ψ.Realize memRel v ↔ v 0 = v 1 := by
  rintro ⟨ψ, hψ⟩
  let emptyBool : Bool → Bool → Prop := fun _ _ ↦ False
  let emptyUnit : Unit → Unit → Prop := fun _ _ ↦ False
  let f : Bool → Unit := fun _ ↦ ()
  have hf : Function.Surjective f := fun ⟨⟩ ↦ ⟨false, rfl⟩
  let v₁ : Fin 2 → Bool := ![false, true]
  let v₂ : Fin 2 → Bool := ![false, false]
  have h1 := (realize_comp_iff_of_surjective (memRel₁ := emptyBool) (memRel₂ := emptyUnit)
    hf (fun _ _ ↦ Iff.rfl) ψ v₁ default).symm
  have h2 := (realize_comp_iff_of_surjective (memRel₁ := emptyBool) (memRel₂ := emptyUnit)
    hf (fun _ _ ↦ Iff.rfl) ψ v₂ default).symm
  have htrue := (ZPhiFormula.boundedFormula_realize_eq emptyBool ψ v₂ default).mpr
    ((hψ Bool emptyBool v₂).mpr rfl)
  have hfalse : ¬ ZPhiFormula.Realize emptyBool ψ v₁ := by rw [hψ Bool emptyBool v₁]; decide
  exact hfalse ((ZPhiFormula.boundedFormula_realize_eq emptyBool ψ v₁ default).mp
    ((h1.trans h2.symm).mpr htrue))

/-! ### 2. Similarity $\cong$, variable maps, and equality elimination -/

/-- Semantic membership similarity $a \cong b$: `∀ t : U, memRel t a ↔ memRel t b`. -/
def Similar {U : Type w} (memRel : U → U → Prop) (a b : U) : Prop :=
  ∀ t : U, memRel t a ↔ memRel t b
/-- Unfolding equation for `Similar`. -/
theorem similar_def {U : Type w} (memRel : U → U → Prop) (a b : U) :
    Similar memRel a b = ∀ t : U, memRel t a ↔ memRel t b := rfl
/-- Characterization of `Similar` as elementwise membership coextensiveness. -/
@[simp, grind =] theorem similar_iff {U : Type w} {memRel : U → U → Prop} {a b : U} :
    Similar memRel a b ↔ ∀ t : U, memRel t a ↔ memRel t b := Iff.rfl
/-- Reflexivity of `Similar`. -/
@[refl] theorem similar_refl {U : Type w} {memRel : U → U → Prop} (a : U) : Similar memRel a a :=
  fun _ ↦ Iff.rfl
/-- Symmetry of `Similar`. -/
@[symm] theorem similar_symm {U : Type w} {memRel : U → U → Prop} {a b : U}
    (h : Similar memRel a b) : Similar memRel b a := fun t ↦ (h t).symm
/-- Transitivity of `Similar`. -/
@[trans] theorem similar_trans {U : Type w} {memRel : U → U → Prop} {a b c : U}
    (hab : Similar memRel a b) (hbc : Similar memRel b c) : Similar memRel a c :=
  fun t ↦ (hab t).trans (hbc t)
/-- `Similar memRel` is an equivalence relation on `U`. -/
theorem equivalence_similar {U : Type w} (memRel : U → U → Prop) : Equivalence (Similar memRel) :=
  ⟨similar_refl, similar_symm, similar_trans⟩

/-- Shifts a variable in `α ⊕ Fin n` into `α ⊕ Fin (n + 1)` across a bound quantifier. -/
def liftVar {α : Type u} {n : ℕ} : α ⊕ Fin n → α ⊕ Fin (n + 1)
  | .inl a => .inl a | .inr i => .inr i.castSucc
/-- Evaluating `liftVar u` under `Fin.snoc xs t` recovers `Sum.elim v xs u`. -/
@[simp] theorem sumElim_snoc_liftVar {U : Type w} {α : Type u} {n : ℕ}
    (v : α → U) (xs : Fin n → U) (t : U) (u : α ⊕ Fin n) :
    Sum.elim v (Fin.snoc xs t) (liftVar u) = Sum.elim v xs u := by cases u <;> simp [liftVar]
/-- Lifts a variable map `α ⊕ Fin m → β ⊕ Fin n` across a `.all` binder. -/
def liftVarMap {α : Type u} {β : Type v} {m n : ℕ}
    (f : α ⊕ Fin m → β ⊕ Fin n) : α ⊕ Fin (m + 1) → β ⊕ Fin (n + 1)
  | .inl a => liftVar (f (.inl a))
  | .inr i => Fin.lastCases (.inr (Fin.last n)) (fun j ↦ liftVar (f (.inr j))) i

/-- Simultaneous free/bound variable renaming on `ZPhiBoundedFormula`. -/
def ZPhiBoundedFormula.mapVars {α : Type u} {β : Type v} :
    ∀ {m n : ℕ}, (α ⊕ Fin m → β ⊕ Fin n) → ZPhiBoundedFormula α m → ZPhiBoundedFormula β n
  | _, _, _, .falsum => .falsum | _, _, f, .mem v₁ v₂ => .mem (f v₁) (f v₂)
  | _, _, f, .imp φ₁ φ₂ => (φ₁.mapVars f).imp (φ₂.mapVars f)
  | _, _, f, .all φ => (φ.mapVars (liftVarMap f)).all

/-- Realization of `ZPhiBoundedFormula.mapVars` pulls back assignments along `f`. -/
@[simp] theorem ZPhiBoundedFormula.realize_mapVars {U : Type w} (memRel : U → U → Prop)
    {α : Type u} {β : Type v} :
    ∀ {m n : ℕ} (f : α ⊕ Fin m → β ⊕ Fin n) (φ : ZPhiBoundedFormula α m)
      (v : β → U) (xs : Fin n → U),
      (φ.mapVars f).Realize memRel v xs ↔
        φ.Realize memRel (fun a ↦ Sum.elim v xs (f (.inl a)))
          (fun i ↦ Sum.elim v xs (f (.inr i)))
  | _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, _, .mem v₁ v₂, _, _ => by cases v₁ <;> cases v₂ <;> rfl
  | _, _, f, .imp φ₁ φ₂, v, xs => by
      simp [mapVars, realize_mapVars memRel f φ₁ v xs, realize_mapVars memRel f φ₂ v xs]
  | _, _, f, .all φ, v, xs => by
      simp only [mapVars, realize_all]; refine forall_congr' fun t ↦ ?_
      rw [realize_mapVars memRel (liftVarMap f) φ v (Fin.snoc xs t)]
      have hl : (fun a ↦ Sum.elim v (Fin.snoc xs t) (liftVarMap f (.inl a))) =
          fun a ↦ Sum.elim v xs (f (.inl a)) := by ext a; simp [liftVarMap]
      have hr : (fun i ↦ Sum.elim v (Fin.snoc xs t) (liftVarMap f (.inr i))) =
          Fin.snoc (fun j ↦ Sum.elim v xs (f (.inr j))) t := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [liftVarMap]
      rw [hl, hr]

/-- Syntactic $Z\Phi$-formula expressing `u₁ ≅ u₂`, namely `∀ t, (t ∈ u₁ ↔ t ∈ u₂)`. -/
def zphiSimilar {α : Type u} {n : ℕ} (u₁ u₂ : α ⊕ Fin n) : ZPhiBoundedFormula α n :=
  ((ZPhiBoundedFormula.mem (.inr (Fin.last n)) (liftVar u₁)).iff
    (.mem (.inr (Fin.last n)) (liftVar u₂))).all
/-- Syntactic $Z\Phi$-formula expressing `¬ (u₁ ≅ u₂)` as
`∃ t, (t ∈ u₁ ∧ t ∉ u₂) ∨ (t ∈ u₂ ∧ t ∉ u₁)`. -/
def zphiNotSimilar {α : Type u} {n : ℕ} (u₁ u₂ : α ⊕ Fin n) : ZPhiBoundedFormula α n :=
  (((ZPhiBoundedFormula.mem (.inr (Fin.last n)) (liftVar u₁)).inf
      (ZPhiBoundedFormula.mem (.inr (Fin.last n)) (liftVar u₂)).not).sup
    ((ZPhiBoundedFormula.mem (.inr (Fin.last n)) (liftVar u₂)).inf
      (ZPhiBoundedFormula.mem (.inr (Fin.last n)) (liftVar u₁)).not)).ex

/-- `zphiSimilar u₁ u₂` realizes to `Similar memRel` on the values of `u₁` and `u₂`. -/
@[simp] theorem realize_zphiSimilar {U : Type w} (memRel : U → U → Prop) {α : Type u} {n : ℕ}
    (u₁ u₂ : α ⊕ Fin n) (v : α → U) (xs : Fin n → U) :
    (zphiSimilar u₁ u₂).Realize memRel v xs ↔
      Similar memRel (Sum.elim v xs u₁) (Sum.elim v xs u₂) := by simp [zphiSimilar, Similar]
/-- `zphiNotSimilar u₁ u₂` realizes to `¬ Similar memRel` on the values of `u₁` and `u₂`. -/
@[simp] theorem realize_zphiNotSimilar {U : Type w} (memRel : U → U → Prop) {α : Type u} {n : ℕ}
    (u₁ u₂ : α ⊕ Fin n) (v : α → U) (xs : Fin n → U) :
    (zphiNotSimilar u₁ u₂).Realize memRel v xs ↔
      ¬ Similar memRel (Sum.elim v xs u₁) (Sum.elim v xs u₂) := by
  classical
  simp only [zphiNotSimilar, ZPhiBoundedFormula.realize_ex, ZPhiBoundedFormula.realize_sup,
    ZPhiBoundedFormula.realize_inf, ZPhiBoundedFormula.realize_not, ZPhiBoundedFormula.realize_mem,
    Sum.elim_inr, Fin.snoc_last, sumElim_snoc_liftVar, Similar]
  push Not; exact exists_congr fun _ ↦ by tauto

/-- Extracts the underlying variable of any term in `Language.setTheory`. -/
def termVar {β : Type u} : Language.setTheory.Term β → β | .var v => v | .func f _ => f.elim
/-- `termVar` on `.var v` returns `v`. -/
@[simp] theorem termVar_var {β : Type u} (v : β) : termVar (.var v) = v := rfl
/-- Every term in `Language.setTheory` is `.var (termVar t)`. -/
@[simp] theorem var_termVar {β : Type u} (t : Language.setTheory.Term β) :
    Language.Term.var (termVar t) = t := by cases t with | var _ => rfl | func f _ => exact f.elim
/-- Realization of a `Language.setTheory.Term` evaluates the assignment at `termVar t`. -/
@[simp] theorem realize_term_eq {U : Type w} [Language.setTheory.Structure U] {β : Type u}
    (t : Language.setTheory.Term β) (v : β → U) : t.realize v = v (termVar t) := by
  cases t with | var _ => rfl | func f _ => exact f.elim

/-- Recursive equality elimination translating `Language.setTheory` bounded formulas into
`ZPhiBoundedFormula` by replacing every equation `t₁ = t₂` with `zphiSimilar`. -/
def elimEq {α : Type u} :
    ∀ {n : ℕ}, Language.setTheory.BoundedFormula α n → ZPhiBoundedFormula α n
  | _, .falsum => .falsum | _, .equal t₁ t₂ => zphiSimilar (termVar t₁) (termVar t₂)
  | _, .rel .mem ts => .mem (termVar (ts 0)) (termVar (ts 1))
  | _, .imp φ₁ φ₂ => (elimEq φ₁).imp (elimEq φ₂) | _, .all φ => (elimEq φ).all

/-- `elimEq` is a left inverse to `ZPhiBoundedFormula.toSetFormula`. -/
@[simp] theorem elimEq_toSetFormula {α : Type u} :
    ∀ {n : ℕ} (ψ : ZPhiBoundedFormula α n), elimEq ψ.toSetFormula = ψ
  | _, .falsum => rfl | _, .mem _ _ => rfl
  | _, .imp φ₁ φ₂ => by
      simp [ZPhiBoundedFormula.toSetFormula, elimEq, elimEq_toSetFormula φ₁, elimEq_toSetFormula φ₂]
  | _, .all φ => by simp [ZPhiBoundedFormula.toSetFormula, elimEq, elimEq_toSetFormula φ]

/-- `ZPhiBoundedFormula.toSetFormula` is injective. -/
theorem toSetFormula_injective {α : Type u} {n : ℕ} :
    Function.Injective (@ZPhiBoundedFormula.toSetFormula α n) :=
  Function.LeftInverse.injective elimEq_toSetFormula

/-- On any equation-free `Language.setTheory` bounded formula, `toSetFormula ∘ elimEq = id`. -/
theorem toSetFormula_elimEq_of_isEqFree {α : Type u} :
    ∀ {n : ℕ} {φ : Language.setTheory.BoundedFormula α n},
      IsEqFree φ → (elimEq φ).toSetFormula = φ
  | _, _, .falsum => rfl
  | _, _, .mem _ _ => by
      simp [Relations.boundedFormula₂, Relations.boundedFormula, elimEq,
        ZPhiBoundedFormula.toSetFormula]
  | _, _, .imp h₁ h₂ => by
      simp [elimEq, ZPhiBoundedFormula.toSetFormula,
        toSetFormula_elimEq_of_isEqFree h₁, toSetFormula_elimEq_of_isEqFree h₂]
  | _, _, .all h => by
      simp [elimEq, ZPhiBoundedFormula.toSetFormula, toSetFormula_elimEq_of_isEqFree h]

/-- The image of `ZPhiBoundedFormula.toSetFormula` is `{φ | IsEqFree φ}`. -/
theorem range_toSetFormula {α : Type u} {n : ℕ} :
    Set.range (@ZPhiBoundedFormula.toSetFormula α n) = {φ | IsEqFree φ} := by
  ext φ; exact ⟨by rintro ⟨ψ, rfl⟩; exact isEqFree_toSetFormula ψ,
    fun h ↦ ⟨elimEq φ, toSetFormula_elimEq_of_isEqFree h⟩⟩

/-- On any extensional `Language.setTheory`-structure `U`, every `Language.setTheory` bounded
formula `φ` has the exact same realization as its equation-free translation `elimEq φ`. -/
theorem realize_elimEq_iff_of_extensional {U : Type w} [Language.setTheory.Structure U]
    (hext : ∀ x y : U, Similar (structMemRel U) x y → x = y) {α : Type u} :
    ∀ {n : ℕ} (φ : Language.setTheory.BoundedFormula α n) (v : α → U) (xs : Fin n → U),
      φ.Realize v xs ↔ (elimEq φ).Realize (structMemRel U) v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
      simp only [BoundedFormula.Realize, realize_term_eq, elimEq, realize_zphiSimilar]
      exact ⟨fun h ↦ h ▸ similar_refl _, hext _ _⟩
  | _, .rel .mem ts, v, xs => by
      simp only [BoundedFormula.Realize, elimEq, ZPhiBoundedFormula.realize_mem, structMemRel]
      have hts : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim v xs)) =
          ![Sum.elim v xs (termVar (ts 0)), Sum.elim v xs (termVar (ts 1))] := by
        ext ⟨i, _⟩; match i with | 0 => simp | 1 => simp
      rw [hts]
  | _, .imp φ₁ φ₂, v, xs => by
      simp [elimEq, realize_elimEq_iff_of_extensional hext φ₁ v xs,
        realize_elimEq_iff_of_extensional hext φ₂ v xs]
  | _, .all φ, _, _ => by
      simp [BoundedFormula.Realize, elimEq, realize_elimEq_iff_of_extensional hext φ]

/-- Formula-level specialization of `realize_elimEq_iff_of_extensional`. -/
theorem realize_elimEq_formula_iff_of_extensional {U : Type w} [Language.setTheory.Structure U]
    (hext : ∀ x y : U, Similar (structMemRel U) x y → x = y) {α : Type u}
    (φ : Language.setTheory.Formula α) (v : α → U) :
    φ.Realize v ↔ ZPhiFormula.Realize (structMemRel U) (elimEq φ) v :=
  realize_elimEq_iff_of_extensional hext φ v default

/-! ### 3. Proper axioms and closed theories of $\mathrm{ZF}$ and $Z\Phi$ -/

/-- Index type for the nine proper axioms (and axiom schemas) of $\mathrm{ZF}$ without Choice. -/
inductive ZFAxiom : Type
  /-- `ZF1`: Extensionality. -/ | zf1Extensionality
  /-- `ZF2`: Empty Set. -/ | zf2EmptySet
  /-- `ZF3`: Pairing. -/ | zf3Pair
  /-- `ZF4`: Powerset. -/ | zf4Power
  /-- `ZF5`: Union. -/ | zf5Union
  /-- `ZF6`: First-order Separation schema. -/ | zf6Separation
  /-- `ZF7`: Infinity. -/ | zf7Infinity
  /-- `ZF8`: First-order Replacement schema. -/ | zf8Replacement
  /-- `ZF9`: Regularity (Foundation). -/ | zf9Regularity
  deriving DecidableEq

/-- Semantic satisfaction of each proper $\mathrm{ZF}$ axiom on `U`. -/
def SatisfiesZFAxiom (U : Type w) [Language.setTheory.Structure U] : ZFAxiom → Prop
  | .zf1Extensionality => ∀ x y : U, Similar (structMemRel U) x y → x = y
  | .zf2EmptySet => ∃ x : U, ∀ y : U, ¬ structMemRel U y x
  | .zf3Pair => ∀ x y : U, ∃ z : U, ∀ t : U, structMemRel U t z ↔ (t = x ∨ t = y)
  | .zf4Power => ∀ x : U, ∃ y : U, ∀ t : U,
      structMemRel U t y ↔ ∀ r : U, structMemRel U r t → structMemRel U r x
  | .zf5Union => ∀ x : U, ∃ y : U, ∀ z : U,
      structMemRel U z y ↔ ∃ w : U, structMemRel U z w ∧ structMemRel U w x
  | .zf6Separation =>
      ∀ (k : ℕ) (φ : Language.setTheory.Formula (Fin (k + 1))) (p : Fin k → U) (z : U),
        ∃ x : U, ∀ y : U, structMemRel U y x ↔ structMemRel U y z ∧ φ.Realize (Fin.cons y p)
  | .zf7Infinity =>
      ∃ x : U, (∃ e : U, (∀ t : U, ¬ structMemRel U t e) ∧ structMemRel U e x) ∧
        ∀ y : U, structMemRel U y x → ∃ s : U, structMemRel U s x ∧
          ∀ t : U, structMemRel U t s ↔ (structMemRel U t y ∨ t = y)
  | .zf8Replacement =>
      ∀ (k : ℕ) (φ : Language.setTheory.Formula (Fin (k + 2))) (p : Fin k → U),
        (∀ x : U, ∃ y : U, φ.Realize (Fin.cons x (Fin.cons y p)) ∧
          ∀ y' : U, φ.Realize (Fin.cons x (Fin.cons y' p)) → y = y') →
        ∀ z : U, ∃ w : U, ∀ t : U,
          structMemRel U t w ↔ ∃ s : U, structMemRel U s z ∧ φ.Realize (Fin.cons s (Fin.cons t p))
  | .zf9Regularity =>
      ∀ x : U, (∃ e : U, (∀ t : U, ¬ structMemRel U t e) ∧ x ≠ e) →
        ∃ y : U, structMemRel U y x ∧ ∀ t : U, ¬ (structMemRel U t x ∧ structMemRel U t y)

/-- A `Language.setTheory.Structure U` is a model of $\mathrm{ZF}$ if all nine `ZFAxiom`s hold. -/
def IsZFModelStructure (U : Type w) [Language.setTheory.Structure U] : Prop :=
  ∀ ax : ZFAxiom, SatisfiesZFAxiom U ax
/-- Unfolding equation for `IsZFModelStructure`. -/
theorem isZFModelStructure_def (U : Type w) [Language.setTheory.Structure U] :
    IsZFModelStructure U = ∀ ax : ZFAxiom, SatisfiesZFAxiom U ax := rfl
/-- Characterization of `IsZFModelStructure` by satisfaction of every `ZFAxiom`. -/
@[simp, grind =] theorem isZFModelStructure_iff {U : Type w} [Language.setTheory.Structure U] :
    IsZFModelStructure U ↔ ∀ ax : ZFAxiom, SatisfiesZFAxiom U ax := Iff.rfl

/-- Under `zf1Extensionality` and `zf2EmptySet`, non-equality to an empty element is equivalent to
having at least one `structMemRel`-member. -/
theorem exists_empty_and_ne_iff_exists_mem {U : Type w} [Language.setTheory.Structure U]
    (hext : SatisfiesZFAxiom U .zf1Extensionality)
    (hemp : SatisfiesZFAxiom U .zf2EmptySet) (x : U) :
    (∃ e : U, (∀ t : U, ¬ structMemRel U t e) ∧ x ≠ e) ↔ ∃ t : U, structMemRel U t x := by
  refine ⟨fun ⟨e, he, hne⟩ ↦ ?_, fun ⟨t₀, ht₀⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    exact hne (hext x e fun t ↦ ⟨fun htx ↦ (hno t htx).elim, fun hte ↦ (he t hte).elim⟩)
  · obtain ⟨e, he⟩ := hemp; exact ⟨e, he, fun hxe ↦ he t₀ (hxe ▸ ht₀)⟩

/-- Index type for the eight proper axioms (and axiom schemas) of $Z\Phi$. -/
inductive ZPhiAxiom : Type
  /-- `ZΦ2`: Empty Set. -/ | zphi2EmptySet
  /-- `ZΦ3`: Pairing up to similarity. -/ | zphi3Pair
  /-- `ZΦ4`: Powerset. -/ | zphi4Power
  /-- `ZΦ5`: Union. -/ | zphi5Union
  /-- `ZΦ6`: Equation-free Separation schema. -/ | zphi6Separation
  /-- `ZΦ7`: Infinity up to similarity. -/ | zphi7Infinity
  /-- `ZΦ8`: Equation-free Replacement up to similarity. -/ | zphi8Replacement
  /-- `ZΦ9`: Regularity with non-emptiness up to similarity. -/ | zphi9Regularity
  deriving DecidableEq

/-- Pure membership satisfaction of each proper $Z\Phi$ axiom on `(U, memRel)`. -/
def SatisfiesZPhiAxiom {U : Type w} (memRel : U → U → Prop) : ZPhiAxiom → Prop
  | .zphi2EmptySet => ∃ x : U, ∀ y : U, ¬ memRel y x
  | .zphi3Pair =>
      ∀ x y : U, ∃ z : U, ∀ t : U, memRel t z ↔ (Similar memRel t x ∨ Similar memRel t y)
  | .zphi4Power => ∀ x : U, ∃ y : U, ∀ t : U, memRel t y ↔ ∀ r : U, memRel r t → memRel r x
  | .zphi5Union => ∀ x : U, ∃ y : U, ∀ z : U, memRel z y ↔ ∃ w : U, memRel z w ∧ memRel w x
  | .zphi6Separation =>
      ∀ (k : ℕ) (ψ : ZPhiFormula (Fin (k + 1))) (p : Fin k → U) (z : U),
        ∃ x : U, ∀ y : U, memRel y x ↔ memRel y z ∧ ψ.Realize memRel (Fin.cons y p)
  | .zphi7Infinity =>
      ∃ x : U, (∃ e : U, (∀ t : U, ¬ memRel t e) ∧ memRel e x) ∧
        ∀ y : U, memRel y x →
          ∃ s : U, memRel s x ∧ ∀ t : U, memRel t s ↔ (memRel t y ∨ Similar memRel t y)
  | .zphi8Replacement =>
      ∀ (k : ℕ) (ψ : ZPhiFormula (Fin (k + 2))) (p : Fin k → U),
        (∀ x : U, ∃ y : U, ψ.Realize memRel (Fin.cons x (Fin.cons y p)) ∧
          ∀ y' : U, ψ.Realize memRel (Fin.cons x (Fin.cons y' p)) → Similar memRel y y') →
        ∀ z : U, ∃ w : U, ∀ t : U,
          memRel t w ↔ ∃ s : U, memRel s z ∧ ψ.Realize memRel (Fin.cons s (Fin.cons t p))
  | .zphi9Regularity =>
      ∀ x : U, (∃ e : U, (∀ t : U, ¬ memRel t e) ∧ ¬ Similar memRel x e) →
        ∃ y : U, memRel y x ∧ ∀ t : U, ¬ (memRel t x ∧ memRel t y)

/-- A binary relation `(U, memRel)` is a model of $Z\Phi$ if all eight `ZPhiAxiom`s hold. -/
def IsZPhiModel {U : Type w} (memRel : U → U → Prop) : Prop :=
  ∀ ax : ZPhiAxiom, SatisfiesZPhiAxiom memRel ax
/-- Unfolding equation for `IsZPhiModel`. -/
theorem isZPhiModel_def {U : Type w} (memRel : U → U → Prop) :
    IsZPhiModel memRel = ∀ ax : ZPhiAxiom, SatisfiesZPhiAxiom memRel ax := rfl
/-- Characterization of `IsZPhiModel` by satisfaction of every `ZPhiAxiom`. -/
@[simp, grind =]
theorem isZPhiModel_iff {U : Type w} {memRel : U → U → Prop} :
    IsZPhiModel memRel ↔ ∀ ax : ZPhiAxiom, SatisfiesZPhiAxiom memRel ax := Iff.rfl

/-- Under `zphi2EmptySet`, dissimilarity from an empty element is equivalent to having at least one
`memRel`-member. -/
theorem exists_empty_and_not_similar_iff_exists_mem {U : Type w} {memRel : U → U → Prop}
    (hemp : SatisfiesZPhiAxiom memRel .zphi2EmptySet) (x : U) :
    (∃ e : U, (∀ t : U, ¬ memRel t e) ∧ ¬ Similar memRel x e) ↔ ∃ t : U, memRel t x := by
  refine ⟨fun ⟨e, he, hnsim⟩ ↦ ?_, fun ⟨t₀, ht₀⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    exact hnsim fun t ↦ ⟨fun htx ↦ (hno t htx).elim, fun hte ↦ (he t hte).elim⟩
  · obtain ⟨e, he⟩ := hemp; exact ⟨e, he, fun hsim ↦ he t₀ ((hsim t₀).mp ht₀)⟩

/-! #### Explicit closed sentences and theories for $Z\Phi$ and $\mathrm{ZF}$ -/

private lemma sumElim_finCases2 {U : Type w} {k m : ℕ} (p : Fin k → U) (xs : Fin m → U)
    (u₀ u₁ : Fin m) :
    (fun a : Fin (k + 2) ↦
      Sum.elim p xs (Fin.cases (.inr u₀) (Fin.cases (.inr u₁) (fun i ↦ .inl i)) a)) =
      Fin.cons (xs u₀) (Fin.cons (xs u₁) p) := by
  ext j; refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun i ↦ ?_) j') j <;>
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
      Sum.elim_inl, Sum.elim_inr]

/-- Universally closes all `k` free variables of `φ : ZPhiFormula (Fin k)` into a `ZPhiSentence`. -/
def zphiUnivClose {k : ℕ} (φ : ZPhiFormula (Fin k)) : ZPhiSentence :=
  (φ.mapVars (fun | .inl i => .inr i | .inr j => Fin.elim0 j)).alls

/-- Realization of `zphiUnivClose φ` universally quantifies over parameter tuples `Fin k → U`. -/
@[simp]
theorem realize_zphiUnivClose {U : Type w} (memRel : U → U → Prop) {k : ℕ}
    (φ : ZPhiFormula (Fin k)) :
    (zphiUnivClose φ).Realize memRel ↔ ∀ p : Fin k → U, φ.Realize memRel p := by
  rw [zphiUnivClose, ZPhiSentence.Realize, ZPhiBoundedFormula.realize_alls]
  refine forall_congr' fun p ↦ ?_
  rw [ZPhiBoundedFormula.realize_mapVars, ZPhiFormula.boundedFormula_realize_eq]; rfl

/-- Closed $Z\Phi$-sentence for Empty Set (`ZΦ2`). -/
def zphiSentenceEmptySet : ZPhiSentence := ((ZPhiBoundedFormula.mem (.inr 1) (.inr 0)).not.all).ex
/-- Closed $Z\Phi$-sentence for Pairing (`ZΦ3`). -/
def zphiSentencePair : ZPhiSentence :=
  ((((ZPhiBoundedFormula.mem (.inr 3) (.inr 2)).iff
      ((zphiSimilar (.inr 3) (.inr 0)).sup (zphiSimilar (.inr 3) (.inr 1)))).all).ex).all.all
/-- Closed $Z\Phi$-sentence for Powerset (`ZΦ4`). -/
def zphiSentencePower : ZPhiSentence :=
  ((((ZPhiBoundedFormula.mem (.inr 2) (.inr 1)).iff (((ZPhiBoundedFormula.mem (.inr 3) (.inr 2)).imp
      (ZPhiBoundedFormula.mem (.inr 3) (.inr 0))).all)).all).ex).all
/-- Closed $Z\Phi$-sentence for Union (`ZΦ5`). -/
def zphiSentenceUnion : ZPhiSentence :=
  ((((ZPhiBoundedFormula.mem (.inr 2) (.inr 1)).iff (((ZPhiBoundedFormula.mem (.inr 2) (.inr 3)).inf
      (ZPhiBoundedFormula.mem (.inr 3) (.inr 0))).ex)).all).ex).all
/-- Closed $Z\Phi$-sentence instance of Separation (`ZΦ6`) for `ψ : ZPhiFormula (Fin (k + 1))`. -/
def zphiSentenceSeparation {k : ℕ} (ψ : ZPhiFormula (Fin (k + 1))) : ZPhiSentence :=
  let ψSub : ZPhiBoundedFormula (Fin k) 3 :=
    ψ.mapVars fun | .inl j => Fin.cases (.inr 2) (fun i ↦ .inl i) j | .inr r => Fin.elim0 r
  zphiUnivClose ((((ZPhiBoundedFormula.mem (.inr 2) (.inr 1)).iff
      ((ZPhiBoundedFormula.mem (.inr 2) (.inr 0)).inf ψSub)).all).ex).all
/-- Closed $Z\Phi$-sentence for Infinity (`ZΦ7`). -/
def zphiSentenceInfinity : ZPhiSentence :=
  ((((((ZPhiBoundedFormula.mem (.inr 2) (.inr 1)).not).all).inf (.mem (.inr 1) (.inr 0))).ex).inf
    (((ZPhiBoundedFormula.mem (.inr 1) (.inr 0)).imp
      (((ZPhiBoundedFormula.mem (.inr 2) (.inr 0)).inf
        (((ZPhiBoundedFormula.mem (.inr 3) (.inr 2)).iff
          ((ZPhiBoundedFormula.mem (.inr 3) (.inr 1)).sup
            (zphiSimilar (.inr 3) (.inr 1)))).all)).ex)).all)).ex
/-- Closed $Z\Phi$-sentence instance of Replacement (`ZΦ8`) for `ψ : ZPhiFormula (Fin (k + 2))`. -/
def zphiSentenceReplacement {k : ℕ} (ψ : ZPhiFormula (Fin (k + 2))) : ZPhiSentence :=
  let mapPair {m : ℕ} (u₀ u₁ : Fin m) : Fin (k + 2) ⊕ Fin 0 → Fin k ⊕ Fin m := fun
    | .inl j => Fin.cases (.inr u₀) (Fin.cases (.inr u₁) (fun i ↦ .inl i)) j | .inr r => Fin.elim0 r
  let prem : ZPhiFormula (Fin k) :=
    ((((ψ.mapVars (mapPair (m := 2) 0 1)).inf (((ψ.mapVars (mapPair (m := 3) 0 2)).imp
      (zphiSimilar (.inr 1) (.inr 2))).all)).ex)).all
  let concl : ZPhiFormula (Fin k) :=
    ((((ZPhiBoundedFormula.mem (.inr 2) (.inr 1)).iff
      (((ZPhiBoundedFormula.mem (.inr 3) (.inr 0)).inf
        (ψ.mapVars (mapPair (m := 4) 3 2))).ex)).all).ex).all
  zphiUnivClose (prem.imp concl)
/-- Closed $Z\Phi$-sentence for Regularity (`ZΦ9`). -/
def zphiSentenceRegularity : ZPhiSentence :=
  ((((((ZPhiBoundedFormula.mem (.inr 2) (.inr 1)).not).all).inf
      (zphiNotSimilar (.inr 0) (.inr 1))).ex).imp
    (((ZPhiBoundedFormula.mem (.inr 1) (.inr 0)).inf
      ((((ZPhiBoundedFormula.mem (.inr 2) (.inr 0)).inf
        (.mem (.inr 2) (.inr 1))).not).all)).ex)).all

@[simp] private lemma realize_zphiSentenceSeparation {U : Type w} (memRel : U → U → Prop) {k : ℕ}
    (ψ : ZPhiFormula (Fin (k + 1))) :
    (zphiSentenceSeparation ψ).Realize memRel ↔
      ∀ (p : Fin k → U) (z : U), ∃ x : U, ∀ y : U,
        memRel y x ↔ memRel y z ∧ ψ.Realize memRel (Fin.cons y p) := by
  simp only [zphiSentenceSeparation, realize_zphiUnivClose, ZPhiFormula.Realize,
    ZPhiBoundedFormula.realize_all, ZPhiBoundedFormula.realize_ex, ZPhiBoundedFormula.realize_iff,
    ZPhiBoundedFormula.realize_inf, ZPhiBoundedFormula.realize_mem,
    ZPhiBoundedFormula.realize_mapVars, Sum.elim_inr]
  refine forall_congr' fun p ↦ forall_congr' fun z ↦ exists_congr fun x ↦ forall_congr' fun y ↦ ?_
  let xs : Fin 3 → U := Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → U) z) x) y
  have hcons : (fun a : Fin (k + 1) ↦
      Sum.elim p xs (Fin.cases (.inr 2) (fun i ↦ .inl i) a)) = Fin.cons y p := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;>
      simp [xs, Fin.cases_zero, Fin.cases_succ, Fin.snoc]
  rw [hcons, ZPhiFormula.boundedFormula_realize_eq]; simp [ZPhiFormula.Realize, Fin.snoc]

@[simp] private lemma realize_zphiSentenceReplacement {U : Type w} (memRel : U → U → Prop) {k : ℕ}
    (ψ : ZPhiFormula (Fin (k + 2))) :
    (zphiSentenceReplacement ψ).Realize memRel ↔
      ∀ p : Fin k → U,
        (∀ x : U, ∃ y : U, ψ.Realize memRel (Fin.cons x (Fin.cons y p)) ∧
          ∀ y' : U, ψ.Realize memRel (Fin.cons x (Fin.cons y' p)) → Similar memRel y y') →
        ∀ z : U, ∃ w : U, ∀ t : U,
          memRel t w ↔ ∃ s : U, memRel s z ∧ ψ.Realize memRel (Fin.cons s (Fin.cons t p)) := by
  simp only [zphiSentenceReplacement, realize_zphiUnivClose, ZPhiFormula.Realize,
    ZPhiBoundedFormula.realize_imp, ZPhiBoundedFormula.realize_all, ZPhiBoundedFormula.realize_ex,
    ZPhiBoundedFormula.realize_inf, ZPhiBoundedFormula.realize_iff, ZPhiBoundedFormula.realize_mem,
    ZPhiBoundedFormula.realize_mapVars, realize_zphiSimilar, Sum.elim_inr]
  refine forall_congr' fun p ↦ imp_congr ?_ ?_
  · refine forall_congr' fun x ↦ exists_congr fun y ↦ and_congr ?_ (forall_congr' fun y' ↦ ?_)
    · rw [sumElim_finCases2, ZPhiFormula.boundedFormula_realize_eq]
      simp [ZPhiFormula.Realize, Fin.snoc]
    · refine imp_congr ?_ (by simp [Fin.snoc])
      rw [sumElim_finCases2, ZPhiFormula.boundedFormula_realize_eq]
      simp [ZPhiFormula.Realize, Fin.snoc]
  · refine forall_congr' fun z ↦ exists_congr fun w ↦ forall_congr' fun t ↦ ?_
    refine iff_congr (by simp [Fin.snoc]) (exists_congr fun s ↦ and_congr (by simp [Fin.snoc]) ?_)
    rw [sumElim_finCases2, ZPhiFormula.boundedFormula_realize_eq]
    simp [ZPhiFormula.Realize, Fin.snoc]

private lemma realize_zphiSentence_single {U : Type w} (memRel : U → U → Prop) :
    (zphiSentenceEmptySet.Realize memRel ↔ SatisfiesZPhiAxiom memRel .zphi2EmptySet) ∧
    (zphiSentencePair.Realize memRel ↔ SatisfiesZPhiAxiom memRel .zphi3Pair) ∧
    (zphiSentencePower.Realize memRel ↔ SatisfiesZPhiAxiom memRel .zphi4Power) ∧
    (zphiSentenceUnion.Realize memRel ↔ SatisfiesZPhiAxiom memRel .zphi5Union) ∧
    (zphiSentenceInfinity.Realize memRel ↔ SatisfiesZPhiAxiom memRel .zphi7Infinity) ∧
    (zphiSentenceRegularity.Realize memRel ↔ SatisfiesZPhiAxiom memRel .zphi9Regularity) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zphiSentenceEmptySet, zphiSentencePair, zphiSentencePower, zphiSentenceUnion,
      zphiSentenceInfinity, zphiSentenceRegularity, ZPhiSentence.Realize, ZPhiFormula.Realize,
      SatisfiesZPhiAxiom, Fin.snoc]

/-- Complete closed sentence theory `zphiTheory : Set ZPhiSentence` of $Z\Phi$. -/
def zphiTheory : Set ZPhiSentence :=
  {zphiSentenceEmptySet, zphiSentencePair, zphiSentencePower, zphiSentenceUnion,
    zphiSentenceInfinity, zphiSentenceRegularity} ∪
  (⋃ k : ℕ, Set.range (@zphiSentenceSeparation k)) ∪
  (⋃ k : ℕ, Set.range (@zphiSentenceReplacement k))

/-- Realizing every closed sentence in `zphiTheory` is equivalent to `IsZPhiModel memRel`. -/
theorem realize_zphiTheory_iff_isZPhiModel {U : Type w} (memRel : U → U → Prop) :
    (∀ σ ∈ zphiTheory, σ.Realize memRel) ↔ IsZPhiModel memRel := by
  obtain ⟨h2, h3, h4, h5, h7, h9⟩ := realize_zphiSentence_single memRel
  constructor
  · intro h ax
    cases ax with
    | zphi2EmptySet => exact h2.mp (h _ (by simp [zphiTheory]))
    | zphi3Pair => exact h3.mp (h _ (by simp [zphiTheory]))
    | zphi4Power => exact h4.mp (h _ (by simp [zphiTheory]))
    | zphi5Union => exact h5.mp (h _ (by simp [zphiTheory]))
    | zphi6Separation =>
        exact fun k ψ p z ↦ (realize_zphiSentenceSeparation memRel ψ).mp
          (h _ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ψ, rfl⟩)))) p z
    | zphi7Infinity => exact h7.mp (h _ (by simp [zphiTheory]))
    | zphi8Replacement =>
        exact fun k ψ p hu z ↦ (realize_zphiSentenceReplacement memRel ψ).mp
          (h _ (Or.inr (Set.mem_iUnion.mpr ⟨k, ψ, rfl⟩))) p hu z
    | zphi9Regularity => exact h9.mp (h _ (by simp [zphiTheory]))
  · intro h σ hσ; rcases hσ with (hfin | hsep) | hrep
    · rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h2.mpr (h .zphi2EmptySet), h3.mpr (h .zphi3Pair), h4.mpr (h .zphi4Power),
        h5.mpr (h .zphi5Union), h7.mpr (h .zphi7Infinity), h9.mpr (h .zphi9Regularity)]
    · obtain ⟨k, ψ, rfl⟩ := Set.mem_iUnion.mp hsep
      exact (realize_zphiSentenceSeparation memRel ψ).mpr (h .zphi6Separation k ψ)
    · obtain ⟨k, ψ, rfl⟩ := Set.mem_iUnion.mp hrep
      exact (realize_zphiSentenceReplacement memRel ψ).mpr (h .zphi8Replacement k ψ)

/-- Universal closure of `Language.setTheory.Formula (Fin k)` to a `Language.setTheory.Sentence`. -/
def zfUnivClose {k : ℕ} (φ : Language.setTheory.Formula (Fin k)) : Language.setTheory.Sentence :=
  (BoundedFormula.relabel Sum.inr φ).alls
/-- Realization of `zfUnivClose φ` universally quantifies over `Fin k → U`. -/
@[simp] theorem realize_zfUnivClose {U : Type w} [Language.setTheory.Structure U] {k : ℕ}
    (φ : Language.setTheory.Formula (Fin k)) :
    (U ⊨ zfUnivClose φ) ↔ ∀ p : Fin k → U, φ.Realize p := by
  simp only [zfUnivClose, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_relabel, Sum.elim_comp_inr, Fin.castAdd_zero, Fin.cast_refl,
    Function.comp_id]
  exact forall_congr' fun xs ↦ Formula.boundedFormula_realize_eq_realize φ xs _

/-- Closed `Language.setTheory` sentence for Extensionality (`ZF1`). -/
def zfSentenceExtensionality : Language.setTheory.Sentence :=
  (((zphiSimilar (.inr 0) (.inr 1)).toSetFormula.imp
      (Term.bdEqual (.var (.inr 0)) (.var (.inr 1)))).all).all
/-- Closed `Language.setTheory` sentence for Empty Set (`ZF2`). -/
def zfSentenceEmptySet : Language.setTheory.Sentence := zphiSentenceEmptySet.toSetFormula
/-- Closed `Language.setTheory` sentence for Pairing (`ZF3`). -/
def zfSentencePair : Language.setTheory.Sentence :=
  let memF {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
    Language.setTheory.memSymb.boundedFormula₂ (.var (.inr i)) (.var (.inr j))
  ((((memF 3 2).iff (Term.bdEqual (.var (.inr 3)) (.var (.inr 0)) ⊔
      Term.bdEqual (.var (.inr 3)) (.var (.inr 1)))).all).ex).all.all
/-- Closed `Language.setTheory` sentence for Powerset (`ZF4`). -/
def zfSentencePower : Language.setTheory.Sentence := zphiSentencePower.toSetFormula
/-- Closed `Language.setTheory` sentence for Union (`ZF5`). -/
def zfSentenceUnion : Language.setTheory.Sentence := zphiSentenceUnion.toSetFormula
/-- Closed `Language.setTheory` sentence instance of Separation (`ZF6`). -/
def zfSentenceSeparation {k : ℕ} (φ : Language.setTheory.Formula (Fin (k + 1))) :
    Language.setTheory.Sentence :=
  let φSub : Language.setTheory.BoundedFormula (Fin k) 3 :=
    BoundedFormula.relabel (Fin.cases (.inr 2) (fun i ↦ .inl i)) φ
  zfUnivClose ((((Language.setTheory.memSymb.boundedFormula₂ (.var (.inr 2)) (.var (.inr 1))).iff
      (Language.setTheory.memSymb.boundedFormula₂ (.var (.inr 2)) (.var (.inr 0)) ⊓
        φSub)).all).ex).all
/-- Closed `Language.setTheory` sentence for Infinity (`ZF7`). -/
def zfSentenceInfinity : Language.setTheory.Sentence :=
  let memF {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
    Language.setTheory.memSymb.boundedFormula₂ (.var (.inr i)) (.var (.inr j))
  ((((((memF 2 1).not).all) ⊓ memF 1 0).ex) ⊓
    (((memF 1 0).imp ((memF 2 0 ⊓ (((memF 3 2).iff
      (memF 3 1 ⊔ Term.bdEqual (.var (.inr 3)) (.var (.inr 1)))).all)).ex)).all)).ex
/-- Closed `Language.setTheory` sentence instance of Replacement (`ZF8`). -/
def zfSentenceReplacement {k : ℕ} (φ : Language.setTheory.Formula (Fin (k + 2))) :
    Language.setTheory.Sentence :=
  let mapPair {m : ℕ} (u₀ u₁ : Fin m) : Fin (k + 2) → Fin k ⊕ Fin m :=
    Fin.cases (.inr u₀) (Fin.cases (.inr u₁) (fun i ↦ .inl i))
  let prem : Language.setTheory.Formula (Fin k) :=
    (((BoundedFormula.relabel (mapPair (m := 2) 0 1) φ ⊓
      (((BoundedFormula.relabel (mapPair (m := 3) 0 2) φ).imp
        (Term.bdEqual (.var (.inr 1)) (.var (.inr 2)))).all)).ex)).all
  let concl : Language.setTheory.Formula (Fin k) :=
    ((((Language.setTheory.memSymb.boundedFormula₂ (.var (.inr 2)) (.var (.inr 1))).iff
      ((Language.setTheory.memSymb.boundedFormula₂ (.var (.inr 3)) (.var (.inr 0)) ⊓
        BoundedFormula.relabel (mapPair (m := 4) 3 2) φ).ex)).all).ex).all
  zfUnivClose (prem.imp concl)
/-- Closed `Language.setTheory` sentence for Regularity (`ZF9`). -/
def zfSentenceRegularity : Language.setTheory.Sentence :=
  let memF {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
    Language.setTheory.memSymb.boundedFormula₂ (.var (.inr i)) (.var (.inr j))
  ((((((memF 2 1).not).all) ⊓ (Term.bdEqual (.var (.inr 0)) (.var (.inr 1))).not).ex).imp
    ((memF 1 0 ⊓ (((memF 2 0 ⊓ memF 2 1).not).all)).ex)).all

/-- `zfSentenceEmptySet` (`ZF2`) contains no equations. -/
theorem isEqFree_zfSentenceEmptySet : IsEqFree zfSentenceEmptySet :=
  isEqFree_toSetFormula zphiSentenceEmptySet
/-- `zfSentencePower` (`ZF4`) contains no equations. -/
theorem isEqFree_zfSentencePower : IsEqFree zfSentencePower :=
  isEqFree_toSetFormula zphiSentencePower
/-- `zfSentenceUnion` (`ZF5`) contains no equations. -/
theorem isEqFree_zfSentenceUnion : IsEqFree zfSentenceUnion :=
  isEqFree_toSetFormula zphiSentenceUnion
/-- For every `ψ : ZPhiFormula (Fin (k + 1))`, `(zphiSentenceSeparation ψ).toSetFormula` is
equation-free and realizes on `U` to the `ψ.toSetFormula`-instance of `zf6Separation`. -/
theorem isEqFree_toSetFormula_zphiSentenceSeparation {k : ℕ} (ψ : ZPhiFormula (Fin (k + 1))) :
    IsEqFree (zphiSentenceSeparation ψ).toSetFormula ∧
      ∀ (U : Type w) [Language.setTheory.Structure U],
        (U ⊨ (zphiSentenceSeparation ψ).toSetFormula) ↔
          ∀ (p : Fin k → U) (z : U), ∃ x : U, ∀ y : U, structMemRel U y x ↔
            structMemRel U y z ∧ Formula.Realize ψ.toSetFormula (Fin.cons y p) :=
  ⟨isEqFree_toSetFormula _, fun U _ ↦ by simp [realize_toSetFormula_sentence (U := U)]⟩

@[simp] private lemma realize_zfSentenceSeparation {U : Type w} [Language.setTheory.Structure U]
    {k : ℕ} (φ : Language.setTheory.Formula (Fin (k + 1))) :
    (U ⊨ zfSentenceSeparation φ) ↔
      ∀ (p : Fin k → U) (z : U), ∃ x : U, ∀ y : U,
        structMemRel U y x ↔ structMemRel U y z ∧ φ.Realize (Fin.cons y p) := by
  simp only [zfSentenceSeparation, realize_zfUnivClose, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, BoundedFormula.realize_relabel,
    Term.realize_var, Sum.elim_inr, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine forall_congr' fun p ↦ forall_congr' fun z ↦ exists_congr fun x ↦ forall_congr' fun y ↦ ?_
  let xs : Fin 3 → U := Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → U) z) x) y
  have hcons : (Sum.elim p xs ∘ Fin.cases (.inr 2) (fun i ↦ .inl i)) = Fin.cons y p := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;>
      simp [xs, Fin.cases_zero, Fin.cases_succ, Fin.snoc]
  rw [hcons, Formula.boundedFormula_realize_eq_realize]; simp [Formula.Realize, Fin.snoc]

@[simp] private lemma realize_zfSentenceReplacement {U : Type w} [Language.setTheory.Structure U]
    {k : ℕ} (φ : Language.setTheory.Formula (Fin (k + 2))) :
    (U ⊨ zfSentenceReplacement φ) ↔
      ∀ p : Fin k → U,
        (∀ x : U, ∃ y : U, φ.Realize (Fin.cons x (Fin.cons y p)) ∧
          ∀ y' : U, φ.Realize (Fin.cons x (Fin.cons y' p)) → y = y') →
        ∀ z : U, ∃ w : U, ∀ t : U, structMemRel U t w ↔
          ∃ s : U, structMemRel U s z ∧ φ.Realize (Fin.cons s (Fin.cons t p)) := by
  simp only [zfSentenceReplacement, realize_zfUnivClose, Formula.Realize,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_iff, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_relabel, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inr, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine forall_congr' fun p ↦ imp_congr ?_ ?_
  · refine forall_congr' fun x ↦ exists_congr fun y ↦ and_congr ?_ (forall_congr' fun y' ↦ ?_)
    · rw [Function.comp_def, sumElim_finCases2, Formula.boundedFormula_realize_eq_realize]
      simp [Formula.Realize, Fin.snoc]
    · refine imp_congr ?_ (by simp [Fin.snoc])
      rw [Function.comp_def, sumElim_finCases2, Formula.boundedFormula_realize_eq_realize]
      simp [Formula.Realize, Fin.snoc]
  · refine forall_congr' fun z ↦ exists_congr fun w ↦ forall_congr' fun t ↦ ?_
    refine iff_congr (by simp [Fin.snoc, structMemRel])
      (exists_congr fun s ↦ and_congr (by simp [Fin.snoc, structMemRel]) ?_)
    rw [Function.comp_def, sumElim_finCases2, Formula.boundedFormula_realize_eq_realize]
    simp [Formula.Realize, Fin.snoc]

/-- Complete closed first-order theory `zfTheory : Language.setTheory.Theory` of $\mathrm{ZF}$. -/
def zfTheory : Language.setTheory.Theory :=
  {zfSentenceExtensionality, zfSentenceEmptySet, zfSentencePair, zfSentencePower,
    zfSentenceUnion, zfSentenceInfinity, zfSentenceRegularity} ∪
  (⋃ k : ℕ, Set.range (@zfSentenceSeparation k)) ∪
  (⋃ k : ℕ, Set.range (@zfSentenceReplacement k))

private lemma realize_zfSentence_single {U : Type w} [Language.setTheory.Structure U] :
    ((U ⊨ zfSentenceExtensionality) ↔ SatisfiesZFAxiom U .zf1Extensionality) ∧
    ((U ⊨ zfSentenceEmptySet) ↔ SatisfiesZFAxiom U .zf2EmptySet) ∧
    ((U ⊨ zfSentencePair) ↔ SatisfiesZFAxiom U .zf3Pair) ∧
    ((U ⊨ zfSentencePower) ↔ SatisfiesZFAxiom U .zf4Power) ∧
    ((U ⊨ zfSentenceUnion) ↔ SatisfiesZFAxiom U .zf5Union) ∧
    ((U ⊨ zfSentenceInfinity) ↔ SatisfiesZFAxiom U .zf7Infinity) ∧
    ((U ⊨ zfSentenceRegularity) ↔ SatisfiesZFAxiom U .zf9Regularity) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zfSentenceExtensionality, zfSentenceEmptySet, zfSentencePair, zfSentencePower,
      zfSentenceUnion, zfSentenceInfinity, zfSentenceRegularity, zphiSentenceEmptySet,
      zphiSentencePower, zphiSentenceUnion, Sentence.Realize, Formula.Realize,
      SatisfiesZFAxiom, structMemRel, Fin.snoc]

/-- Modeling `zfTheory` (`U ⊨ zfTheory`) is equivalent to `IsZFModelStructure U`. -/
theorem models_zfTheory_iff_isZFModelStructure (U : Type w) [Language.setTheory.Structure U] :
    (U ⊨ zfTheory) ↔ IsZFModelStructure U := by
  rw [Theory.model_iff]
  obtain ⟨h1, h2, h3, h4, h5, h7, h9⟩ := realize_zfSentence_single (U := U)
  refine ⟨fun h ax ↦ ?_, fun h σ hσ ↦ ?_⟩
  · cases ax with
    | zf1Extensionality => exact h1.mp (h _ (by simp [zfTheory]))
    | zf2EmptySet => exact h2.mp (h _ (by simp [zfTheory]))
    | zf3Pair => exact h3.mp (h _ (by simp [zfTheory]))
    | zf4Power => exact h4.mp (h _ (by simp [zfTheory]))
    | zf5Union => exact h5.mp (h _ (by simp [zfTheory]))
    | zf6Separation =>
        exact fun k φ p z ↦ (realize_zfSentenceSeparation φ).mp
          (h _ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, φ, rfl⟩)))) p z
    | zf7Infinity => exact h7.mp (h _ (by simp [zfTheory]))
    | zf8Replacement =>
        exact fun k φ p hu z ↦ (realize_zfSentenceReplacement φ).mp
          (h _ (Or.inr (Set.mem_iUnion.mpr ⟨k, φ, rfl⟩))) p hu z
    | zf9Regularity => exact h9.mp (h _ (by simp [zfTheory]))
  · rcases hσ with (hfin | hsep) | hrep
    · rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h1.mpr (h .zf1Extensionality), h2.mpr (h .zf2EmptySet), h3.mpr (h .zf3Pair),
        h4.mpr (h .zf4Power), h5.mpr (h .zf5Union), h7.mpr (h .zf7Infinity),
        h9.mpr (h .zf9Regularity)]
    · obtain ⟨k, φ, rfl⟩ := Set.mem_iUnion.mp hsep
      exact (realize_zfSentenceSeparation φ).mpr (h .zf6Separation k φ)
    · obtain ⟨k, φ, rfl⟩ := Set.mem_iUnion.mp hrep
      exact (realize_zfSentenceReplacement φ).mpr (h .zf8Replacement k φ)

/-! #### Invariance under relational isomorphisms and first-order equivalences -/

/-- Any surjective membership-preserving map preserves and reflects every closed `ZPhiSentence`. -/
theorem zphiSentence_realize_iff_of_surjective {U : Type w} {V : Type w'}
    {memRel₁ : U → U → Prop} {memRel₂ : V → V → Prop} {f : U → V}
    (hf : Function.Surjective f) (hmem : ∀ a b : U, memRel₁ a b ↔ memRel₂ (f a) (f b))
    (σ : ZPhiSentence) : σ.Realize memRel₁ ↔ σ.Realize memRel₂ := by
  have h := (realize_comp_iff_of_surjective hf hmem σ Empty.elim default).symm
  rw [Unique.eq_default (f ∘ default)] at h
  have hempty : f ∘ (Empty.elim : Empty → U) = Empty.elim := Subsingleton.elim _ _
  rwa [hempty] at h

/-- Satisfaction of each `ZPhiAxiom` is invariant along any relational isomorphism `e`. -/
theorem RelIso.satisfiesZPhiAxiom_iff {U : Type w} {V : Type w'}
    {memRel₁ : U → U → Prop} {memRel₂ : V → V → Prop} (e : memRel₁ ≃r memRel₂) (ax : ZPhiAxiom) :
    SatisfiesZPhiAxiom memRel₁ ax ↔ SatisfiesZPhiAxiom memRel₂ ax := by
  have hsent := fun σ ↦
    zphiSentence_realize_iff_of_surjective e.surjective (fun _ _ ↦ e.map_rel_iff.symm) σ
  obtain ⟨l2, l3, l4, l5, l7, l9⟩ := realize_zphiSentence_single memRel₁
  obtain ⟨r2, r3, r4, r5, r7, r9⟩ := realize_zphiSentence_single memRel₂
  cases ax with
  | zphi2EmptySet => exact l2.symm.trans ((hsent _).trans r2)
  | zphi3Pair => exact l3.symm.trans ((hsent _).trans r3)
  | zphi4Power => exact l4.symm.trans ((hsent _).trans r4)
  | zphi5Union => exact l5.symm.trans ((hsent _).trans r5)
  | zphi6Separation =>
      exact forall_congr' fun _ ↦ forall_congr' fun ψ ↦ by
        simpa using hsent (zphiSentenceSeparation ψ)
  | zphi7Infinity => exact l7.symm.trans ((hsent _).trans r7)
  | zphi8Replacement =>
      exact forall_congr' fun _ ↦ forall_congr' fun ψ ↦ by
        simpa using hsent (zphiSentenceReplacement ψ)
  | zphi9Regularity => exact l9.symm.trans ((hsent _).trans r9)

/-- `IsZPhiModel` is invariant along any relational isomorphism `e : memRel₁ ≃r memRel₂`. -/
theorem RelIso.isZPhiModel_iff {U : Type w} {V : Type w'}
    {memRel₁ : U → U → Prop} {memRel₂ : V → V → Prop} (e : memRel₁ ≃r memRel₂) :
    IsZPhiModel memRel₁ ↔ IsZPhiModel memRel₂ := forall_congr' (RelIso.satisfiesZPhiAxiom_iff e)

/-- `IsZFModelStructure` is invariant along any `Language.setTheory`-equivalence `e`. -/
theorem FirstOrder.Language.Equiv.isZFModelStructure_iff {U : Type w} {V : Type w'}
    [Language.setTheory.Structure U] [Language.setTheory.Structure V]
    (e : U ≃[Language.setTheory] V) : IsZFModelStructure U ↔ IsZFModelStructure V := by
  rw [← models_zfTheory_iff_isZFModelStructure, ← models_zfTheory_iff_isZFModelStructure,
    Theory.model_iff, Theory.model_iff]
  exact forall₂_congr fun σ _ ↦ StrongHomClass.realize_sentence e σ

/-! #### Canonical bridge to `ZFSet` and `VonNeumannModels` -/

/-- `ZFSet.{u}` satisfies all nine proper axioms of $\mathrm{ZF}$. -/
theorem isZFModelStructure_zfSet : IsZFModelStructure ZFSet.{u} := by
  have hext : SatisfiesZFAxiom ZFSet.{u} .zf1Extensionality := fun _ _ h ↦ ZFSet.ext h
  have hemp : SatisfiesZFAxiom ZFSet.{u} .zf2EmptySet := ⟨∅, ZFSet.notMem_empty⟩
  intro ax; cases ax with
  | zf1Extensionality => exact hext
  | zf2EmptySet => exact hemp
  | zf3Pair => exact fun x y ↦ ⟨{x, y}, fun _ ↦ ZFSet.mem_pair⟩
  | zf4Power =>
      refine fun x ↦ ⟨ZFSet.powerset x, fun t ↦ ?_⟩
      simp only [structMemRel_zfSet, ZFSet.mem_powerset, ZFSet.subset_def]
  | zf5Union =>
      refine fun x ↦ ⟨ZFSet.sUnion x, fun z ↦ ?_⟩
      simp only [structMemRel_zfSet, ZFSet.mem_sUnion]; exact exists_congr fun _ ↦ and_comm
  | zf6Separation =>
      refine fun _ φ p z ↦ ⟨z.sep fun y ↦ φ.Realize (Fin.cons y p), fun y ↦ ?_⟩
      simp only [structMemRel_zfSet, ZFSet.mem_sep]
  | zf7Infinity =>
      refine ⟨ZFSet.omega, ⟨∅, ZFSet.notMem_empty, ZFSet.omega_zero⟩, fun y hy ↦ ?_⟩
      refine ⟨insert y y, ZFSet.omega_succ hy, fun t ↦ ?_⟩
      simp only [structMemRel_zfSet, ZFSet.mem_insert_iff, or_comm]
  | zf8Replacement =>
      intro _ φ p huniq z
      let f : ZFSet.{u} → ZFSet.{u} := fun x ↦ Classical.choose (huniq x)
      refine ⟨@ZFSet.image f (Classical.allZFSetDefinable _) z, fun t ↦ ?_⟩
      simp only [structMemRel_zfSet]; rw [@ZFSet.mem_image f (Classical.allZFSetDefinable _)]
      exact ⟨by rintro ⟨s, hsz, rfl⟩; exact ⟨s, hsz, (Classical.choose_spec (huniq s)).1⟩,
        by rintro ⟨s, hsz, hst⟩; exact ⟨s, hsz, (Classical.choose_spec (huniq s)).2 t hst⟩⟩
  | zf9Regularity =>
      intro x hx; obtain ⟨t₀, ht₀⟩ := (exists_empty_and_ne_iff_exists_mem hext hemp x).mp hx
      let S : Set ZFSet.{u} := {y : ZFSet.{u} | y ∈ x}
      exact ⟨ZFSet.mem_wf.min S ⟨t₀, ht₀⟩, ZFSet.mem_wf.min_mem S ⟨t₀, ht₀⟩,
        fun _ ⟨htx, htm⟩ ↦ ZFSet.mem_wf.not_lt_min S htx htm⟩

private theorem partialReplacement_of_zf2_zf6_zf8 {U : Type w} [Language.setTheory.Structure U]
    (hzf2 : SatisfiesZFAxiom U .zf2EmptySet) (hzf6 : SatisfiesZFAxiom U .zf6Separation)
    (hzf8 : SatisfiesZFAxiom U .zf8Replacement) (n : ℕ)
    (φ : Language.setTheory.Formula (Fin (n + 2))) (a : U) (p : Fin n → U)
    (hpart : ∀ x : U, structMemRel U x a → ∀ y₁ y₂ : U,
      φ.Realize (Fin.cons x (Fin.cons y₁ p)) → φ.Realize (Fin.cons x (Fin.cons y₂ p)) → y₁ = y₂) :
    ∃ b : U, ∀ y : U, structMemRel U y b ↔
      ∃ x : U, structMemRel U x a ∧ φ.Realize (Fin.cons x (Fin.cons y p)) := by
  classical
  obtain ⟨d, _⟩ := hzf2
  let q : Fin (n + 2) → U := Fin.cons a (Fin.cons d p)
  let g₁ : Fin (n + 2) → Fin ((n + 2) + 2) :=
    Fin.cases 0 (Fin.cases (0 : Fin (n + 3)).succ (fun i ↦ i.succ.succ.succ.succ))
  let g₂ : Fin (n + 2) → Fin ((n + 2) + 2) ⊕ Fin 1 :=
    Fin.cases (.inl 0) (Fin.cases (.inr 0) (fun i ↦ .inl i.succ.succ.succ.succ))
  let xMemA : Language.setTheory.Formula (Fin ((n + 2) + 2)) :=
    Language.setTheory.memSymb.formula₂ (.var 0) (.var (0 : Fin (n + 2)).succ.succ)
  let φTot : Language.setTheory.Formula (Fin ((n + 2) + 2)) :=
    (xMemA ⊓ Formula.relabel g₁ φ) ⊔ ((xMemA ⊓ (BoundedFormula.relabel g₂ φ).ex).not ⊓
      Term.equal (.var (0 : Fin (n + 3)).succ) (.var (0 : Fin (n + 1)).succ.succ.succ))
  have hrealTot : ∀ x y : U, φTot.Realize (Fin.cons x (Fin.cons y q)) ↔
      (structMemRel U x a ∧ φ.Realize (Fin.cons x (Fin.cons y p))) ∨
        (¬ (structMemRel U x a ∧ ∃ y' : U, φ.Realize (Fin.cons x (Fin.cons y' p))) ∧ y = d) := by
    intro x y
    simp only [φTot, xMemA, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      Formula.realize_rel₂, Formula.realize_relabel, Formula.realize_equal, Term.realize_var]
    have hg₁ : (Fin.cons x (Fin.cons y q) ∘ g₁) = Fin.cons x (Fin.cons y p) := by
      ext j; refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun i ↦ ?_) j') j <;>
        simp only [g₁, q, Function.comp_apply, Fin.cases_zero, Fin.cases_succ,
          Fin.cons_zero, Fin.cons_succ]
    have hg₂ : ∀ y' : U,
        (Sum.elim (Fin.cons x (Fin.cons y q)) (Fin.snoc (default : Fin 0 → U) y') ∘ g₂) =
          Fin.cons x (Fin.cons y' p) := by
      intro y'; ext j; refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun i ↦ ?_) j') j
      · rfl
      · simp only [g₂, Function.comp_apply, Fin.cases_zero, Fin.cases_succ,
          Sum.elim_inr, Fin.cons_zero, Fin.cons_succ]; rfl
      · simp only [g₂, q, Function.comp_apply, Fin.cases_succ, Sum.elim_inl, Fin.cons_succ]
    rw [hg₁]
    simp only [Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_relabel,
      Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, Fin.cons_zero, Fin.cons_succ, q]
    have hex_eq : (∃ x_1 : U, BoundedFormula.Realize φ
        (Sum.elim (Fin.cons x (Fin.cons y (Fin.cons a (Fin.cons d p)))) (Fin.snoc default x_1) ∘ g₂)
        (Fin.snoc default x_1 ∘ Fin.natAdd 1)) ↔
        ∃ y' : U, BoundedFormula.Realize φ (Fin.cons x (Fin.cons y' p)) default :=
      exists_congr fun y' ↦ by rw [hg₂ y', Formula.boundedFormula_realize_eq_realize]; rfl
    rw [hex_eq]
  have huniq : ∀ x : U, ∃ y : U, φTot.Realize (Fin.cons x (Fin.cons y q)) ∧
      ∀ y' : U, φTot.Realize (Fin.cons x (Fin.cons y' q)) → y = y' := by
    intro x
    by_cases hex : structMemRel U x a ∧ ∃ y₀ : U, φ.Realize (Fin.cons x (Fin.cons y₀ p))
    · obtain ⟨hxa, y₀, hy₀⟩ := hex
      refine ⟨y₀, (hrealTot x y₀).mpr (Or.inl ⟨hxa, hy₀⟩), fun y' hy' ↦ ?_⟩
      rcases (hrealTot x y').mp hy' with ⟨_, hy'φ⟩ | ⟨hnot, _⟩
      · exact hpart x hxa y₀ y' hy₀ hy'φ
      · exact (hnot ⟨hxa, y₀, hy₀⟩).elim
    · refine ⟨d, (hrealTot x d).mpr (Or.inr ⟨hex, rfl⟩), fun y' hy' ↦ ?_⟩
      rcases (hrealTot x y').mp hy' with ⟨hxa, hy'φ⟩ | ⟨_, rfl⟩
      · exact (hex ⟨hxa, y', hy'φ⟩).elim
      · rfl
  obtain ⟨w, hw⟩ := hzf8 (n + 2) φTot q huniq a
  let r : Fin (n + 1) → U := Fin.cons a p
  let g₃ : Fin (n + 2) → Fin ((n + 1) + 1) ⊕ Fin 1 :=
    Fin.cases (.inr 0) (Fin.cases (.inl 0) (fun i ↦ .inl i.succ.succ))
  let ψSep : Language.setTheory.Formula (Fin ((n + 1) + 1)) :=
    ((Language.setTheory.memSymb.boundedFormula₂
        (.var (.inr 0)) (.var (.inl (0 : Fin (n + 1)).succ))) ⊓ BoundedFormula.relabel g₃ φ).ex
  have hrealSep : ∀ y : U, ψSep.Realize (Fin.cons y r) ↔
      ∃ x : U, structMemRel U x a ∧ φ.Realize (Fin.cons x (Fin.cons y p)) := by
    intro y
    simp only [ψSep, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₂, BoundedFormula.realize_relabel, Term.realize_var,
      Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
    refine exists_congr fun x ↦ ?_
    have hg₃ : (Sum.elim (Fin.cons y r) (Fin.snoc (default : Fin 0 → U) x) ∘ g₃) =
        Fin.cons x (Fin.cons y p) := by
      ext j; refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun i ↦ ?_) j') j
      · rfl
      · simp only [g₃, Function.comp_apply, Fin.cases_zero, Fin.cases_succ,
          Sum.elim_inl, Fin.cons_zero, Fin.cons_succ]
      · simp only [g₃, r, Function.comp_apply, Fin.cases_succ, Sum.elim_inl, Fin.cons_succ]
    rw [hg₃, Formula.boundedFormula_realize_eq_realize]
    simp [r, Formula.Realize, Fin.snoc, structMemRel]
  obtain ⟨b, hb⟩ := hzf6 (n + 1) ψSep r w
  exact ⟨b, fun y ↦ (hb y).trans ((and_congr_right' (hrealSep y)).trans
    ⟨fun ⟨_, h⟩ ↦ h, fun ⟨x, hxa, hxy⟩ ↦
      ⟨(hw y).mpr ⟨x, hxa, (hrealTot x y).mpr (Or.inl ⟨hxa, hxy⟩)⟩, x, hxa, hxy⟩⟩)⟩

/-- For any set `M : ZFSet.{u}`, `M.toSubstructure` satisfies `IsZFModelStructure` if and only if
`M` satisfies every `ZFSet.ZFCAxiom` other than Choice. -/
theorem isZFModelStructure_toSubstructure_iff {M : ZFSet.{u}} :
    IsZFModelStructure M.toSubstructure ↔
      ∀ ax : ZFSet.ZFCAxiom, ax ≠ .choice → ZFSet.SatisfiesZFCAxiom M ax := by
  constructor
  · intro h ax hne; cases ax with
    | extensionality =>
        exact fun x hx y hy hxy ↦
          congrArg Subtype.val (h .zf1Extensionality ⟨x, hx⟩ ⟨y, hy⟩ fun z ↦ hxy z.1 z.2)
    | foundation =>
        intro x hx ⟨y₀, hy₀M, hy₀x⟩
        obtain ⟨⟨y, hyM⟩, hyx, hdisj⟩ := h .zf9Regularity ⟨x, hx⟩
          ((exists_empty_and_ne_iff_exists_mem (h .zf1Extensionality)
            (h .zf2EmptySet) ⟨x, hx⟩).mpr ⟨⟨y₀, hy₀M⟩, hy₀x⟩)
        exact ⟨y, hyM, hyx, fun z hzM hzy hzx ↦ hdisj ⟨z, hzM⟩ ⟨hzx, hzy⟩⟩
    | pairing =>
        intro x hx y hy; obtain ⟨⟨z, hzM⟩, hz⟩ := h .zf3Pair ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨z, hzM, fun t htM ↦ (hz ⟨t, htM⟩).trans (or_congr Subtype.ext_iff Subtype.ext_iff)⟩
    | union =>
        intro x hx; obtain ⟨⟨u, huM⟩, hu⟩ := h .zf5Union ⟨x, hx⟩
        exact ⟨u, huM, fun z hzM ↦ (hu ⟨z, hzM⟩).trans
          ⟨fun ⟨w, hzw, hwx⟩ ↦ ⟨w.1, w.2, hwx, hzw⟩,
           fun ⟨w, hwM, hwx, hzw⟩ ↦ ⟨⟨w, hwM⟩, hzw, hwx⟩⟩⟩
    | powerset =>
        intro x hx; obtain ⟨⟨p, hpM⟩, hp⟩ := h .zf4Power ⟨x, hx⟩
        exact ⟨p, hpM, fun z hzM ↦ (hp ⟨z, hzM⟩).trans
          ⟨fun hr w hwM hwz ↦ hr ⟨w, hwM⟩ hwz, fun hr w hwz ↦ hr w.1 w.2 hwz⟩⟩
    | infinity =>
        obtain ⟨⟨I, hIM⟩, ⟨⟨e, heM⟩, he_emp, heI⟩, hstep⟩ := h .zf7Infinity
        refine ⟨I, hIM, ⟨e, heM, heI, fun z hzM ↦ he_emp ⟨z, hzM⟩⟩, fun x hxM hxI ↦ ?_⟩
        obtain ⟨⟨s, hsM⟩, hsI, hs⟩ := hstep ⟨x, hxM⟩ hxI
        exact ⟨s, hsM, hsI, fun z hzM ↦ (hs ⟨z, hzM⟩).trans (or_congr Iff.rfl Subtype.ext_iff)⟩
    | separation => exact fun n φ a p ↦ h .zf6Separation n φ p a
    | replacement =>
        exact fun n φ a p hpart ↦ partialReplacement_of_zf2_zf6_zf8 (h .zf2EmptySet)
          (h .zf6Separation) (h .zf8Replacement) n φ a p hpart
    | choice => exact (hne rfl).elim
  · intro h
    have hext : SatisfiesZFAxiom M.toSubstructure .zf1Extensionality := fun x y hsim ↦
      Subtype.ext (h .extensionality (by decide) x.1 x.2 y.1 y.2 fun z hzM ↦ hsim ⟨z, hzM⟩)
    have hemp : SatisfiesZFAxiom M.toSubstructure .zf2EmptySet := by
      obtain ⟨_, _, ⟨e, heM, _, he_emp⟩, _⟩ := h .infinity (by decide)
      exact ⟨⟨e, heM⟩, fun y ↦ he_emp y.1 y.2⟩
    intro ax; cases ax with
    | zf1Extensionality => exact hext
    | zf2EmptySet => exact hemp
    | zf3Pair =>
        intro x y; obtain ⟨p, hpM, hp⟩ := h .pairing (by decide) x.1 x.2 y.1 y.2
        exact ⟨⟨p, hpM⟩, fun t ↦ (hp t.1 t.2).trans
          (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
    | zf4Power =>
        intro x; obtain ⟨p, hpM, hp⟩ := h .powerset (by decide) x.1 x.2
        exact ⟨⟨p, hpM⟩, fun t ↦ (hp t.1 t.2).trans
          ⟨fun hr r hrt ↦ hr r.1 r.2 hrt, fun hr w hwM hwt ↦ hr ⟨w, hwM⟩ hwt⟩⟩
    | zf5Union =>
        intro x; obtain ⟨u, huM, hu⟩ := h .union (by decide) x.1 x.2
        exact ⟨⟨u, huM⟩, fun z ↦ (hu z.1 z.2).trans
          ⟨fun ⟨w, hwM, hwx, hzw⟩ ↦ ⟨⟨w, hwM⟩, hzw, hwx⟩,
           fun ⟨w, hzw, hwx⟩ ↦ ⟨w.1, w.2, hwx, hzw⟩⟩⟩
    | zf6Separation => exact fun k φ p z ↦ h .separation (by decide) k φ z p
    | zf7Infinity =>
        obtain ⟨I, hIM, ⟨e, heM, heI, he_emp⟩, hstep⟩ := h .infinity (by decide)
        refine ⟨⟨I, hIM⟩, ⟨⟨e, heM⟩, fun t ↦ he_emp t.1 t.2, heI⟩, fun y hyI ↦ ?_⟩
        obtain ⟨s, hsM, hsI, hs⟩ := hstep y.1 y.2 hyI
        exact ⟨⟨s, hsM⟩, hsI, fun t ↦ (hs t.1 t.2).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
    | zf8Replacement =>
        refine fun k φ p huniq z ↦ h .replacement (by decide) k φ z p fun x _ y₁ y₂ h₁ h₂ ↦ ?_
        obtain ⟨y, _, hu⟩ := huniq x; exact (hu y₁ h₁).symm.trans (hu y₂ h₂)
    | zf9Regularity =>
        intro x hx; obtain ⟨t₀, ht₀⟩ := (exists_empty_and_ne_iff_exists_mem hext hemp x).mp hx
        obtain ⟨y, hyM, hyx, hdisj⟩ := h .foundation (by decide) x.1 x.2 ⟨t₀.1, t₀.2, ht₀⟩
        exact ⟨⟨y, hyM⟩, hyx, fun t ⟨htx, hty⟩ ↦ hdisj t.1 t.2 hty htx⟩

/-- Every set `M : ZFSet.{u}` satisfying `ZFSet.SatisfiesZFC M` yields a set-sized $\mathrm{ZF}$
model `M.toSubstructure`. -/
theorem isZFModelStructure_of_satisfiesZFC {M : ZFSet.{u}} (h : ZFSet.SatisfiesZFC M) :
    IsZFModelStructure M.toSubstructure :=
  isZFModelStructure_toSubstructure_iff.mpr fun ax _ ↦ h ax
/-- Unconditionally in `ZFSet.{u + 1}`, `(V_ Ordinal.univ.{u, u + 1}).toSubstructure` is a
set-sized model of $\mathrm{ZF}$. -/
theorem isZFModelStructure_vonNeumann_univ :
    IsZFModelStructure (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure :=
  isZFModelStructure_of_satisfiesZFC ZFSet.satisfiesZFC_vonNeumann_univ

/-! ### 4. Equivalence and contextual substitutivity of formula biconditional $\Leftrightarrow$ -/

/-- Semantic equivalence of two `ZPhiBoundedFormula`s over `(U, memRel)`. -/
def ZPhiSemEquiv {U : Type w} (memRel : U → U → Prop) {α : Type u} {n : ℕ}
    (φ ψ : ZPhiBoundedFormula α n) : Prop :=
  ∀ (v : α → U) (xs : Fin n → U), (φ.iff ψ).Realize memRel v xs
/-- Unfolding equation for `ZPhiSemEquiv`. -/
theorem zphiSemEquiv_def {U : Type w} (memRel : U → U → Prop) {α : Type u} {n : ℕ}
    (φ ψ : ZPhiBoundedFormula α n) :
    ZPhiSemEquiv memRel φ ψ = ∀ v xs, (φ.iff ψ).Realize memRel v xs := rfl
/-- Characterization of `ZPhiSemEquiv` via pointwise realization of `.iff`. -/
@[simp, grind =] theorem zphiSemEquiv_iff {U : Type w} {memRel : U → U → Prop} {α : Type u} {n : ℕ}
    {φ ψ : ZPhiBoundedFormula α n} :
    ZPhiSemEquiv memRel φ ψ ↔ ∀ v xs, (φ.iff ψ).Realize memRel v xs := Iff.rfl

/-- Logical equivalence (validity of `φ.iff ψ` across all models `(U, memRel)`). -/
def ZPhiLogicalEquiv {α : Type u} {n : ℕ} (φ ψ : ZPhiBoundedFormula α n) : Prop :=
  ∀ (U : Type u) (memRel : U → U → Prop), ZPhiSemEquiv memRel φ ψ
/-- Unfolding equation for `ZPhiLogicalEquiv`. -/
theorem zphiLogicalEquiv_def {α : Type u} {n : ℕ} (φ ψ : ZPhiBoundedFormula α n) :
    ZPhiLogicalEquiv φ ψ = ∀ (U : Type u) (memRel : U → U → Prop), ZPhiSemEquiv memRel φ ψ := rfl
/-- Characterization of `ZPhiLogicalEquiv`. -/
@[simp, grind =] theorem zphiLogicalEquiv_iff {α : Type u} {n : ℕ} {φ ψ : ZPhiBoundedFormula α n} :
    ZPhiLogicalEquiv φ ψ ↔ ∀ (U : Type u) (memRel : U → U → Prop), ZPhiSemEquiv memRel φ ψ :=
  Iff.rfl

/-- Pointwise reflexivity of `.iff` in $Z\Phi$. -/
theorem zphiBoundedFormula_iff_refl {U : Type w} (memRel : U → U → Prop) {α : Type u} {n : ℕ}
    (φ : ZPhiBoundedFormula α n) (v : α → U) (xs : Fin n → U) :
    (φ.iff φ).Realize memRel v xs := by simp
/-- Pointwise symmetry of `.iff` in $Z\Phi$. -/
theorem zphiBoundedFormula_iff_symm {U : Type w} {memRel : U → U → Prop} {α : Type u} {n : ℕ}
    {φ ψ : ZPhiBoundedFormula α n} {v : α → U} {xs : Fin n → U}
    (h : (φ.iff ψ).Realize memRel v xs) : (ψ.iff φ).Realize memRel v xs := by
  simpa using (ZPhiBoundedFormula.realize_iff memRel φ ψ v xs).mp h |>.symm
/-- Pointwise transitivity of `.iff` in $Z\Phi$. -/
theorem zphiBoundedFormula_iff_trans {U : Type w} {memRel : U → U → Prop} {α : Type u} {n : ℕ}
    {φ ψ χ : ZPhiBoundedFormula α n} {v : α → U} {xs : Fin n → U}
    (h₁ : (φ.iff ψ).Realize memRel v xs) (h₂ : (ψ.iff χ).Realize memRel v xs) :
    (φ.iff χ).Realize memRel v xs := by
  rw [ZPhiBoundedFormula.realize_iff] at h₁ h₂ ⊢; exact h₁.trans h₂
/-- `ZPhiSemEquiv memRel` is an equivalence relation on `ZPhiBoundedFormula α n`. -/
theorem equivalence_zphiSemEquiv {U : Type w} (memRel : U → U → Prop) {α : Type u} {n : ℕ} :
    Equivalence (@ZPhiSemEquiv U memRel α n) :=
  ⟨fun φ v xs ↦ zphiBoundedFormula_iff_refl memRel φ v xs,
   fun h v xs ↦ zphiBoundedFormula_iff_symm (h v xs),
   fun h₁ h₂ v xs ↦ zphiBoundedFormula_iff_trans (h₁ v xs) (h₂ v xs)⟩
/-- `ZPhiLogicalEquiv` is an equivalence relation on `ZPhiBoundedFormula α n`. -/
theorem equivalence_zphiLogicalEquiv {α : Type u} {n : ℕ} : Equivalence (@ZPhiLogicalEquiv α n) :=
  ⟨fun _ _ memRel ↦ (equivalence_zphiSemEquiv memRel).refl _,
   fun h U memRel ↦ (equivalence_zphiSemEquiv memRel).symm (h U memRel),
   fun h₁ h₂ U memRel ↦ (equivalence_zphiSemEquiv memRel).trans (h₁ U memRel) (h₂ U memRel)⟩

/-- One-hole syntactic context transforming a `ZPhiBoundedFormula α m` into a
`ZPhiBoundedFormula α n`. -/
inductive ZPhiContext (α : Type u) (m : ℕ) : ℕ → Type u
  /-- The bare hole at bound-variable depth `m`. -/ | hole : ZPhiContext α m m
  /-- Hole in `C[·] → χ`. -/
  | impLeft {n : ℕ} (C : ZPhiContext α m n) (χ : ZPhiBoundedFormula α n) : ZPhiContext α m n
  /-- Hole in `χ → C[·]`. -/
  | impRight {n : ℕ} (χ : ZPhiBoundedFormula α n) (C : ZPhiContext α m n) : ZPhiContext α m n
  /-- Hole inside `∀ x, C[·]`. -/ | all {n : ℕ} (C : ZPhiContext α m (n + 1)) : ZPhiContext α m n

/-- Plugs `φ : ZPhiBoundedFormula α m` into `C : ZPhiContext α m n`. -/
def ZPhiContext.plug {α : Type u} {m : ℕ} :
    ∀ {n : ℕ}, ZPhiContext α m n → ZPhiBoundedFormula α m → ZPhiBoundedFormula α n
  | _, .hole, φ => φ | _, .impLeft C χ, φ => (C.plug φ).imp χ
  | _, .impRight χ C, φ => χ.imp (C.plug φ) | _, .all C, φ => (C.plug φ).all

/-- Contextual substitutivity of `.iff` in $Z\Phi$: if `(φ.iff ψ)` holds for all `xs : Fin m → U`,
then `(C.plug φ).iff (C.plug ψ)` holds in every context `C`. -/
theorem zphiContext_plug_iff_of_iff {U : Type w} {memRel : U → U → Prop} {α : Type u} {m : ℕ}
    {φ ψ : ZPhiBoundedFormula α m} {v : α → U}
    (h : ∀ xs : Fin m → U, (φ.iff ψ).Realize memRel v xs) :
    ∀ {n : ℕ} (C : ZPhiContext α m n) (ys : Fin n → U),
      ((C.plug φ).iff (C.plug ψ)).Realize memRel v ys
  | _, .hole, ys => h ys
  | _, .impLeft C _, ys => by
      simp [ZPhiContext.plug, (ZPhiBoundedFormula.realize_iff memRel _ _ v ys).mp
        (zphiContext_plug_iff_of_iff h C ys)]
  | _, .impRight _ C, ys => by
      simp [ZPhiContext.plug, (ZPhiBoundedFormula.realize_iff memRel _ _ v ys).mp
        (zphiContext_plug_iff_of_iff h C ys)]
  | _, .all C, ys => by
      simp only [ZPhiContext.plug, ZPhiBoundedFormula.realize_iff, ZPhiBoundedFormula.realize_all]
      exact forall_congr' fun x ↦ (ZPhiBoundedFormula.realize_iff memRel _ _ v (Fin.snoc ys x)).mp
        (zphiContext_plug_iff_of_iff h C (Fin.snoc ys x))

/-- `ZPhiLogicalEquiv` is a congruence with respect to arbitrary contexts `ZPhiContext`. -/
theorem ZPhiLogicalEquiv.plug {α : Type u} {m n : ℕ} {φ ψ : ZPhiBoundedFormula α m}
    (h : ZPhiLogicalEquiv φ ψ) (C : ZPhiContext α m n) :
    ZPhiLogicalEquiv (C.plug φ) (C.plug ψ) :=
  fun U memRel v ys ↦ zphiContext_plug_iff_of_iff (h U memRel v) C ys

/-! ### 5. Disproofs of literal quantifier placements in compiled source formulas -/

/-- Literal prenex formula $\forall x\forall y\forall z((z\in x \Leftrightarrow z\in y)\Rightarrow
x = y)$ printed in the compiled source display for Extensionality (`ZF1`). -/
def LiteralZF1Extensionality (U : Type w) [Language.setTheory.Structure U] : Prop :=
  ∀ x y z : U, (structMemRel U z x ↔ structMemRel U z y) → x = y
/-- Unfolding equation for `LiteralZF1Extensionality`. -/
theorem literalZF1Extensionality_def (U : Type w) [Language.setTheory.Structure U] :
    LiteralZF1Extensionality U = ∀ x y z : U, (structMemRel U z x ↔ structMemRel U z y) → x = y :=
  rfl
/-- Characterization of `LiteralZF1Extensionality`. -/
@[simp, grind =]
theorem literalZF1Extensionality_iff {U : Type w} [Language.setTheory.Structure U] :
    LiteralZF1Extensionality U ↔ ∀ x y z : U, (structMemRel U z x ↔ structMemRel U z y) → x = y :=
  Iff.rfl
/-- Concrete counterexample on `ZFSet.{u}`: `x = ∅`, `y = {{∅}}`, and `z = ∅` agree on membership
of `z` (`∅ ∉ ∅` and `∅ ∉ {{∅}}`), yet `∅ ≠ {{∅}}`. -/
theorem not_literalZF1Extensionality_zfSet : ¬ LiteralZF1Extensionality ZFSet.{u} := by
  intro h
  have hnot_mem : (∅ : ZFSet.{u}) ∉ ({{∅}} : ZFSet.{u}) := by
    rw [ZFSet.mem_singleton]; intro heq
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← heq] at hmem; exact ZFSet.notMem_empty ∅ hmem
  have heq : (∅ : ZFSet.{u}) = {{∅}} :=
    h ∅ {{∅}} ∅ ⟨fun hm ↦ (ZFSet.notMem_empty ∅ hm).elim, fun hm ↦ (hnot_mem hm).elim⟩
  have hmem : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← heq] at hmem; exact ZFSet.notMem_empty {∅} hmem
/-- Any `Language.setTheory`-structure satisfying `LiteralZF1Extensionality`, Pairing (`zf3Pair`),
Union (`zf5Union`), and Separation (`zf6Separation`) collapses to a `Subsingleton` via Russell
separation `{t ∈ x ∪ y | t ∉ t}`. -/
theorem subsingleton_of_literalZF1Extensionality {U : Type w} [Language.setTheory.Structure U]
    (hlit : LiteralZF1Extensionality U) (hpair : SatisfiesZFAxiom U .zf3Pair)
    (hunion : SatisfiesZFAxiom U .zf5Union) (hsep : SatisfiesZFAxiom U .zf6Separation) :
    Subsingleton U := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hpair x y; obtain ⟨u, hu⟩ := hunion p
  obtain ⟨r, hr⟩ := hsep 0 (Language.setTheory.memSymb.formula₂ (.var 0) (.var 0)).not Fin.elim0 u
  have hrr : structMemRel U r r ↔ structMemRel U r u ∧ ¬ structMemRel U r r := by
    simpa [structMemRel] using hr r
  have hnot_ru : ¬ structMemRel U r u := fun hru ↦
    let hnot_rr : ¬ structMemRel U r r := fun hm ↦ (hrr.mp hm).2 hm
    hnot_rr (hrr.mpr ⟨hru, hnot_rr⟩)
  exact hlit x y r
    ⟨fun hrx ↦ (hnot_ru ((hu r).mpr ⟨x, hrx, (hp x).mpr (Or.inl rfl)⟩)).elim,
     fun hry ↦ (hnot_ru ((hu r).mpr ⟨y, hry, (hp y).mpr (Or.inr rfl)⟩)).elim⟩
/-- `LiteralZF1Extensionality` is incompatible with `zf2EmptySet`, `zf3Pair`, `zf5Union`, and
`zf6Separation`. -/
theorem not_literalZF1Extensionality_of_zf_axioms {U : Type w} [Language.setTheory.Structure U]
    (hemp : SatisfiesZFAxiom U .zf2EmptySet) (hpair : SatisfiesZFAxiom U .zf3Pair)
    (hunion : SatisfiesZFAxiom U .zf5Union) (hsep : SatisfiesZFAxiom U .zf6Separation) :
    ¬ LiteralZF1Extensionality U := by
  intro hlit; have hsub := subsingleton_of_literalZF1Extensionality hlit hpair hunion hsep
  obtain ⟨e, he⟩ := hemp; obtain ⟨z, hz⟩ := hpair e e
  exact he e (hsub.elim z e ▸ (hz e).mpr (Or.inl rfl))
/-- No model of $\mathrm{ZF}$ (`IsZFModelStructure U`) satisfies `LiteralZF1Extensionality U`. -/
theorem not_literalZF1Extensionality_of_isZFModelStructure {U : Type w}
    [Language.setTheory.Structure U] (h : IsZFModelStructure U) : ¬ LiteralZF1Extensionality U :=
  not_literalZF1Extensionality_of_zf_axioms (h .zf2EmptySet) (h .zf3Pair) (h .zf5Union)
    (h .zf6Separation)
/-- `(V_ Ordinal.univ.{u, u + 1}).toSubstructure` refutes `LiteralZF1Extensionality`. -/
theorem not_literalZF1Extensionality_vonNeumann_univ :
    ¬ LiteralZF1Extensionality (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure :=
  not_literalZF1Extensionality_of_isZFModelStructure isZFModelStructure_vonNeumann_univ

/-- Literal Replacement schema using the compiled source's uniqueness abbreviation
$\exists y\exists y'((\mathcal{F}(x, y)\wedge \mathcal{F}(x, y'))\Rightarrow y = y')$. -/
def LiteralZF8Replacement (U : Type w) [Language.setTheory.Structure U] : Prop :=
  ∀ (k : ℕ) (φ : Language.setTheory.Formula (Fin (k + 2))) (p : Fin k → U),
    (∀ x : U, ∃ y y' : U,
      (φ.Realize (Fin.cons x (Fin.cons y p)) ∧ φ.Realize (Fin.cons x (Fin.cons y' p))) → y = y') →
    ∀ z : U, ∃ w : U, ∀ t : U,
      structMemRel U t w ↔ ∃ s : U, structMemRel U s z ∧ φ.Realize (Fin.cons s (Fin.cons t p))
/-- Unfolding equation for `LiteralZF8Replacement`. -/
theorem literalZF8Replacement_def (U : Type w) [Language.setTheory.Structure U] :
    LiteralZF8Replacement U =
      ∀ (k : ℕ) (φ : Language.setTheory.Formula (Fin (k + 2))) (p : Fin k → U),
        (∀ x : U, ∃ y y' : U, (φ.Realize (Fin.cons x (Fin.cons y p)) ∧
          φ.Realize (Fin.cons x (Fin.cons y' p))) → y = y') →
        ∀ z : U, ∃ w : U, ∀ t : U, structMemRel U t w ↔
          ∃ s : U, structMemRel U s z ∧ φ.Realize (Fin.cons s (Fin.cons t p)) := rfl
/-- Characterization of `LiteralZF8Replacement`. -/
@[simp, grind =] theorem literalZF8Replacement_iff {U : Type w} [Language.setTheory.Structure U] :
    LiteralZF8Replacement U ↔
      ∀ (k : ℕ) (φ : Language.setTheory.Formula (Fin (k + 2))) (p : Fin k → U),
        (∀ x : U, ∃ y y' : U, (φ.Realize (Fin.cons x (Fin.cons y p)) ∧
          φ.Realize (Fin.cons x (Fin.cons y' p))) → y = y') →
        ∀ z : U, ∃ w : U, ∀ t : U, structMemRel U t w ↔
          ∃ s : U, structMemRel U s z ∧ φ.Realize (Fin.cons s (Fin.cons t p)) := Iff.rfl
/-- Literal Replacement schema in $Z\Phi$ using the compiled source's uniqueness abbreviation with
`Similar memRel y y'`. -/
def LiteralZPhi8Replacement {U : Type w} (memRel : U → U → Prop) : Prop :=
  ∀ (k : ℕ) (ψ : ZPhiFormula (Fin (k + 2))) (p : Fin k → U),
    (∀ x : U, ∃ y y' : U, (ψ.Realize memRel (Fin.cons x (Fin.cons y p)) ∧
      ψ.Realize memRel (Fin.cons x (Fin.cons y' p))) → Similar memRel y y') →
    ∀ z : U, ∃ w : U, ∀ t : U,
      memRel t w ↔ ∃ s : U, memRel s z ∧ ψ.Realize memRel (Fin.cons s (Fin.cons t p))
/-- Unfolding equation for `LiteralZPhi8Replacement`. -/
theorem literalZPhi8Replacement_def {U : Type w} (memRel : U → U → Prop) :
    LiteralZPhi8Replacement memRel =
      ∀ (k : ℕ) (ψ : ZPhiFormula (Fin (k + 2))) (p : Fin k → U),
        (∀ x : U, ∃ y y' : U, (ψ.Realize memRel (Fin.cons x (Fin.cons y p)) ∧
          ψ.Realize memRel (Fin.cons x (Fin.cons y' p))) → Similar memRel y y') →
        ∀ z : U, ∃ w : U, ∀ t : U, memRel t w ↔
          ∃ s : U, memRel s z ∧ ψ.Realize memRel (Fin.cons s (Fin.cons t p)) := rfl
/-- Characterization of `LiteralZPhi8Replacement`. -/
@[simp, grind =] theorem literalZPhi8Replacement_iff {U : Type w} {memRel : U → U → Prop} :
    LiteralZPhi8Replacement memRel ↔
      ∀ (k : ℕ) (ψ : ZPhiFormula (Fin (k + 2))) (p : Fin k → U),
        (∀ x : U, ∃ y y' : U, (ψ.Realize memRel (Fin.cons x (Fin.cons y p)) ∧
          ψ.Realize memRel (Fin.cons x (Fin.cons y' p))) → Similar memRel y y') →
        ∀ z : U, ∃ w : U, ∀ t : U, memRel t w ↔
          ∃ s : U, memRel s z ∧ ψ.Realize memRel (Fin.cons s (Fin.cons t p)) := Iff.rfl
/-- `LiteralZF8Replacement` is inconsistent with `zf2EmptySet`, `zf3Pair`, and `zf6Separation`:
taking `φ = ⊤` on `{e}` yields a universal set, contradicting Russell separation. -/
theorem not_literalZF8Replacement_of_zf2_zf3_zf6 {U : Type w} [Language.setTheory.Structure U]
    (hemp : SatisfiesZFAxiom U .zf2EmptySet) (hpair : SatisfiesZFAxiom U .zf3Pair)
    (hsep : SatisfiesZFAxiom U .zf6Separation) : ¬ LiteralZF8Replacement U := by
  intro hlit; obtain ⟨e, _⟩ := hemp; obtain ⟨z, hz⟩ := hpair e e
  obtain ⟨w, hw⟩ := hlit 0 ⊤ Fin.elim0 (fun x ↦ ⟨x, x, fun _ ↦ rfl⟩) z
  have huniv : ∀ t : U, structMemRel U t w :=
    fun t ↦ (hw t).mpr ⟨e, (hz e).mpr (Or.inl rfl), False.elim⟩
  obtain ⟨r, hr⟩ := hsep 0 (Language.setTheory.memSymb.formula₂ (.var 0) (.var 0)).not Fin.elim0 w
  have hrr : structMemRel U r r ↔ ¬ structMemRel U r r := by
    simpa [structMemRel, huniv r] using hr r
  exact absurd (hrr.mpr fun hm ↦ hrr.mp hm hm) (fun hm ↦ hrr.mp hm hm)
/-- `ZFSet.{u}` refutes `LiteralZF8Replacement`. -/
theorem not_literalZF8Replacement_zfSet : ¬ LiteralZF8Replacement ZFSet.{u} :=
  not_literalZF8Replacement_of_zf2_zf3_zf6 (isZFModelStructure_zfSet .zf2EmptySet)
    (isZFModelStructure_zfSet .zf3Pair) (isZFModelStructure_zfSet .zf6Separation)
/-- `(V_ Ordinal.univ.{u, u + 1}).toSubstructure` refutes `LiteralZF8Replacement`. -/
theorem not_literalZF8Replacement_vonNeumann_univ :
    ¬ LiteralZF8Replacement (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure :=
  not_literalZF8Replacement_of_zf2_zf3_zf6 (isZFModelStructure_vonNeumann_univ .zf2EmptySet)
    (isZFModelStructure_vonNeumann_univ .zf3Pair)
    (isZFModelStructure_vonNeumann_univ .zf6Separation)
/-- `LiteralZPhi8Replacement` is inconsistent with `zphi2EmptySet`, `zphi3Pair`, and
`zphi6Separation`: taking `ψ = .top` on `{e}` yields a universal element `w`, contradicting
equation-free Russell separation `{y ∈ w | y ∉ y}`. -/
theorem not_literalZPhi8Replacement_of_zphi2_zphi3_zphi6 {U : Type w} {memRel : U → U → Prop}
    (hemp : SatisfiesZPhiAxiom memRel .zphi2EmptySet)
    (hpair : SatisfiesZPhiAxiom memRel .zphi3Pair)
    (hsep : SatisfiesZPhiAxiom memRel .zphi6Separation) : ¬ LiteralZPhi8Replacement memRel := by
  intro hlit; obtain ⟨e, _⟩ := hemp; obtain ⟨z, hz⟩ := hpair e e
  obtain ⟨w, hw⟩ := hlit 0 .top Fin.elim0 (fun x ↦ ⟨x, x, fun _ ↦ similar_refl x⟩) z
  have huniv : ∀ t : U, memRel t w :=
    fun t ↦ (hw t).mpr ⟨e, (hz e).mpr (Or.inl (similar_refl e)), by simp [ZPhiFormula.Realize]⟩
  obtain ⟨r, hr⟩ := hsep 0 (ZPhiBoundedFormula.mem (.inl 0) (.inl 0)).not Fin.elim0 w
  have hrr : memRel r r ↔ ¬ memRel r r := by simpa [ZPhiFormula.Realize, huniv r] using hr r
  exact absurd (hrr.mpr fun hm ↦ hrr.mp hm hm) (fun hm ↦ hrr.mp hm hm)
/-- No model of $Z\Phi$ (`IsZPhiModel memRel`) satisfies `LiteralZPhi8Replacement memRel`. -/
theorem not_literalZPhi8Replacement_of_isZPhiModel {U : Type w} {memRel : U → U → Prop}
    (h : IsZPhiModel memRel) : ¬ LiteralZPhi8Replacement memRel :=
  not_literalZPhi8Replacement_of_zphi2_zphi3_zphi6
    (h .zphi2EmptySet) (h .zphi3Pair) (h .zphi6Separation)

end Papers.arxiv_2410_19976
