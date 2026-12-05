module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.PartialReplacement

/-!
# Non-Logical Symbol Bounds Under Substitutions

This module proves invariance and inclusion bounds for nominals (`noms`), predicates (`preds`),
individual constants (`consSet`), and free object variables (`fvars`) under uniform
substitutions and partial replacements (`Form.IsObjRepl`), supporting Craig interpolation and
soundness/completeness proofs.

## Main declarations

- `Papers.arxiv_2412_01484.Form.noms_substBVar`, `noms_substTVar_subset`,
  `noms_substNom_subset`: nominal occurrence bounds.
- `Papers.arxiv_2412_01484.Form.preds_substBVar`, `preds_substTVar`,
  `preds_replaceObjAtom`, `preds_substNom`, `IsObjRepl.preds_eq`: predicate invariance.
- `Papers.arxiv_2412_01484.Form.consSet_substBVar_subset`, `consSet_replaceObjAtom_subset`:
  constant occurrence bounds.
- `Papers.arxiv_2412_01484.Form.fvars_substBVar_subset`, `fvars_replaceObjAtom_subset`: free
  object variable occurrence bounds.

## Source correspondence

- `main.tex`: vocabulary
  tracking under tableau rule substitutions and interpolant formation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

namespace Form

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-! ### Non-Logical Symbol Bounds Under Substitutions -/

@[simp]
lemma noms_substBVar (x : ℕ) (η : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.substBVar x η).noms = φ.noms := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex y _ ih | lambdaAtom y _ _ ih => by_cases h : y = x <;> simp [h, ih]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x <;> simp [h₁, h₂, ih₁, ih₂]

@[simp]
lemma noms_replaceObjAtom [DecidableEq Cons] (src tgt : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src tgt).noms = φ.noms := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma IsObjRepl.noms_eq {src tgt : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : IsObjRepl src tgt φ φ') : φ'.noms = φ.noms := by
  induction h with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma noms_substTVar_subset (x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).noms ⊆ φ.noms ∪ ξ.nomSet := by
  have hAt : ∀ a : TenseAtom Nom, (a.substTVar x ξ).nomSet ⊆ a.nomSet ∪ ξ.nomSet := by
    intro a; cases a with
    | nom _ => simp
    | tvar y => by_cases hy : y = x <;> simp [hy]
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom a => simpa using hAt a
  | tenseIota y _ ih =>
    by_cases h : y = x
    · subst h; simp only [substTVar_tenseIota, ↓reduceIte, noms_tenseIota]
      exact Set.subset_union_left
    · simp only [substTVar_tenseIota, h, ↓reduceIte, noms_tenseIota]; exact ih
  | down y _ ih =>
    by_cases h : y = x
    · subst h; simp only [substTVar_down, ↓reduceIte, noms_down]; exact Set.subset_union_left
    · simp only [substTVar_down, h, ↓reduceIte, noms_down]; exact ih
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ =>
    simp only [substTVar_and, substTVar_lambdaIota, noms_and, noms_lambdaIota]
    exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | atAtom a _ ih =>
    simp only [substTVar_atAtom, noms_atAtom]
    exact Set.union_subset ((hAt a).trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | atIota y _ _ ih₁ ih₂ =>
    by_cases h : y = x
    · subst h; simp only [substTVar_atIota, ↓reduceIte, noms_atIota]
      exact Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
    · simp only [substTVar_atIota, h, ↓reduceIte, noms_atIota]
      exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
        (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))

lemma noms_substNom_subset [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom)
    (φ : Form Pred Cons Nom) :
    (φ.substNom j ξ).noms ⊆ (φ.noms \ {j}) ∪ ξ.nomSet := by
  have hAt : ∀ a : TenseAtom Nom, (a.substNom j ξ).nomSet ⊆ (a.nomSet \ {j}) ∪ ξ.nomSet := by
    intro a; cases a with
    | tvar _ => simp
    | nom k => by_cases hk : k = j <;> simp [hk]
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom a => simpa using hAt a
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | down _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [substNom_and, substNom_lambdaIota, substNom_atIota,
      noms_and, noms_lambdaIota, noms_atIota]
    exact Set.union_subset
      (ih₁.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      (ih₂.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))
  | atAtom a _ ih =>
    simp only [substNom_atAtom, noms_atAtom]
    exact Set.union_subset
      ((hAt a).trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      (ih.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))

@[simp]
lemma preds_substBVar (x : ℕ) (η : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.substBVar x η).preds = φ.preds := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex y _ ih | lambdaAtom y _ _ ih => by_cases h : y = x <;> simp [h, ih]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x <;> simp [h₁, h₂, ih₁, ih₂]

@[simp]
lemma preds_substTVar (x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).preds = φ.preds := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota y _ ih | down y _ ih => by_cases h : y = x <;> simp [h, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih | atAtom _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atIota y _ _ ih₁ ih₂ => by_cases h : y = x <;> simp [h, ih₁, ih₂]

@[simp]
lemma preds_replaceObjAtom [DecidableEq Cons] (src tgt : ObjAtom Cons)
    (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src tgt).preds = φ.preds := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
lemma preds_substNom [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substNom j ξ).preds = φ.preds := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma IsObjRepl.preds_eq {src tgt : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : IsObjRepl src tgt φ φ') : φ'.preds = φ.preds := by
  induction h with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
lemma consSet_substTVar (x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).consSet = φ.consSet := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota y _ ih | down y _ ih => by_cases h : y = x <;> simp [h, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih | atAtom _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atIota y _ _ ih₁ ih₂ => by_cases h : y = x <;> simp [h, ih₁, ih₂]

@[simp]
lemma consSet_substNom [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom)
    (φ : Form Pred Cons Nom) :
    (φ.substNom j ξ).consSet = φ.consSet := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
lemma fvars_substTVar (x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).fvars = φ.fvars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota y _ ih | down y _ ih => by_cases h : y = x <;> simp [h, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih | atAtom _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atIota y _ _ ih₁ ih₂ => by_cases h : y = x <;> simp [h, ih₁, ih₂]

@[simp]
lemma fvars_substNom [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom)
    (φ : Form Pred Cons Nom) :
    (φ.substNom j ξ).fvars = φ.fvars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma consSet_substBVar_subset (x : ℕ) (η : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.substBVar x η).consSet ⊆ φ.consSet ∪ η.consSet := by
  have hAt : ∀ a : ObjAtom Cons, (a.substBVar x η).consSet ⊆ a.consSet ∪ η.consSet := by
    intro a; cases a with
    | fvar _ | cons _ => simp
    | bvar y => by_cases hy : y = x <;> simp [hy]
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args =>
    simp only [substBVar_pred, consSet_pred]
    exact Set.iUnion_subset fun i ↦ (hAt (args i)).trans
      (Set.union_subset_union_left _ (Set.subset_iUnion (fun k ↦ (args k).consSet) i))
  | eq η₁ η₂ =>
    simp only [substBVar_eq, consSet_eq]
    exact Set.union_subset ((hAt η₁).trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hAt η₂).trans (Set.union_subset_union_left _ Set.subset_union_right))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simpa using ih
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [substBVar_and, substBVar_atIota, consSet_and, consSet_atIota]
    exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | ex y _ ih =>
    by_cases h : y = x
    · subst h; simp only [substBVar_ex, ↓reduceIte, consSet_ex]; exact Set.subset_union_left
    · simp only [substBVar_ex, h, ↓reduceIte, consSet_ex]; exact ih
  | lambdaAtom y _ η' ih =>
    by_cases h : y = x
    · subst h; simp only [substBVar_lambdaAtom, ↓reduceIte, consSet_lambdaAtom]
      exact Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        ((hAt η').trans (Set.union_subset_union_left _ Set.subset_union_right))
    · simp only [substBVar_lambdaAtom, h, ↓reduceIte, consSet_lambdaAtom]
      exact Set.union_subset (ih.trans (Set.union_subset_union_left _ Set.subset_union_left))
        ((hAt η').trans (Set.union_subset_union_left _ Set.subset_union_right))
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x
    · subst h₁ h₂; simp only [substBVar_lambdaIota, ↓reduceIte, consSet_lambdaIota]
      exact Set.subset_union_left
    · subst h₁; simp only [substBVar_lambdaIota, ↓reduceIte, h₂, consSet_lambdaIota]
      exact Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
    · subst h₂; simp only [substBVar_lambdaIota, ↓reduceIte, h₁, consSet_lambdaIota]
      exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
        (Set.subset_union_right.trans Set.subset_union_left)
    · simp only [substBVar_lambdaIota, h₁, h₂, ↓reduceIte, consSet_lambdaIota]
      exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
        (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))

lemma fvars_substBVar_subset (x : ℕ) (η : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.substBVar x η).fvars ⊆ φ.fvars ∪ η.fvarSet := by
  have hAt : ∀ a : ObjAtom Cons, (a.substBVar x η).fvarSet ⊆ a.fvarSet ∪ η.fvarSet := by
    intro a; cases a with
    | fvar _ | cons _ => simp
    | bvar y => by_cases hy : y = x <;> simp [hy]
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args =>
    simp only [substBVar_pred, fvars_pred]
    exact Set.iUnion_subset fun i ↦ (hAt (args i)).trans
      (Set.union_subset_union_left _ (Set.subset_iUnion (fun k ↦ (args k).fvarSet) i))
  | eq η₁ η₂ =>
    simp only [substBVar_eq, fvars_eq]
    exact Set.union_subset ((hAt η₁).trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hAt η₂).trans (Set.union_subset_union_left _ Set.subset_union_right))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simpa using ih
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [substBVar_and, substBVar_atIota, fvars_and, fvars_atIota]
    exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | ex y _ ih =>
    by_cases h : y = x
    · subst h; simp only [substBVar_ex, ↓reduceIte, fvars_ex]; exact Set.subset_union_left
    · simp only [substBVar_ex, h, ↓reduceIte, fvars_ex]; exact ih
  | lambdaAtom y _ η' ih =>
    by_cases h : y = x
    · subst h; simp only [substBVar_lambdaAtom, ↓reduceIte, fvars_lambdaAtom]
      exact Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        ((hAt η').trans (Set.union_subset_union_left _ Set.subset_union_right))
    · simp only [substBVar_lambdaAtom, h, ↓reduceIte, fvars_lambdaAtom]
      exact Set.union_subset (ih.trans (Set.union_subset_union_left _ Set.subset_union_left))
        ((hAt η').trans (Set.union_subset_union_left _ Set.subset_union_right))
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x
    · subst h₁ h₂; simp only [substBVar_lambdaIota, ↓reduceIte, fvars_lambdaIota]
      exact Set.subset_union_left
    · subst h₁; simp only [substBVar_lambdaIota, ↓reduceIte, h₂, fvars_lambdaIota]
      exact Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
    · subst h₂; simp only [substBVar_lambdaIota, ↓reduceIte, h₁, fvars_lambdaIota]
      exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
        (Set.subset_union_right.trans Set.subset_union_left)
    · simp only [substBVar_lambdaIota, h₁, h₂, ↓reduceIte, fvars_lambdaIota]
      exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
        (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))

lemma consSet_replaceObjAtom_subset [DecidableEq Cons] (src tgt : ObjAtom Cons)
    (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src tgt).consSet ⊆ (φ.consSet \ src.consSet) ∪ tgt.consSet := by
  have hAt : ∀ a : ObjAtom Cons,
      (a.replace src tgt).consSet ⊆ (a.consSet \ src.consSet) ∪ tgt.consSet := by
    intro a; by_cases h : a = src
    · subst h; simp
    · rw [ObjAtom.replace_of_ne h]
      intro c hc; refine Set.mem_union_left _ ⟨hc, ?_⟩
      cases a <;> cases src <;> simp_all
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args =>
    simp only [replaceObjAtom_pred, consSet_pred]
    exact Set.iUnion_subset fun i ↦ (hAt (args i)).trans (Set.union_subset_union_left _
      (Set.sdiff_subset_sdiff_left (Set.subset_iUnion (fun k ↦ (args k).consSet) i)))
  | eq η₁ η₂ =>
    simp only [replaceObjAtom_eq, consSet_eq]
    exact Set.union_subset
      ((hAt η₁).trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_left)))
      ((hAt η₂).trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_right)))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [replaceObjAtom_and, replaceObjAtom_lambdaIota, replaceObjAtom_atIota,
      consSet_and, consSet_lambdaIota, consSet_atIota]
    exact Set.union_subset
      (ih₁.trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_left)))
      (ih₂.trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_right)))
  | lambdaAtom _ _ η ih =>
    simp only [replaceObjAtom_lambdaAtom, consSet_lambdaAtom]
    exact Set.union_subset
      (ih.trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_left)))
      ((hAt η).trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_right)))

lemma fvars_replaceObjAtom_subset [DecidableEq Cons] (src tgt : ObjAtom Cons)
    (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src tgt).fvars ⊆ (φ.fvars \ src.fvarSet) ∪ tgt.fvarSet := by
  have hAt : ∀ a : ObjAtom Cons,
      (a.replace src tgt).fvarSet ⊆ (a.fvarSet \ src.fvarSet) ∪ tgt.fvarSet := by
    intro a; by_cases h : a = src
    · subst h; simp
    · rw [ObjAtom.replace_of_ne h]
      intro c hc; refine Set.mem_union_left _ ⟨hc, ?_⟩
      cases a <;> cases src <;> simp_all
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args =>
    simp only [replaceObjAtom_pred, fvars_pred]
    exact Set.iUnion_subset fun i ↦ (hAt (args i)).trans (Set.union_subset_union_left _
      (Set.sdiff_subset_sdiff_left (Set.subset_iUnion (fun k ↦ (args k).fvarSet) i)))
  | eq η₁ η₂ =>
    simp only [replaceObjAtom_eq, fvars_eq]
    exact Set.union_subset
      ((hAt η₁).trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_left)))
      ((hAt η₂).trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_right)))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [replaceObjAtom_and, replaceObjAtom_lambdaIota, replaceObjAtom_atIota,
      fvars_and, fvars_lambdaIota, fvars_atIota]
    exact Set.union_subset
      (ih₁.trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_left)))
      (ih₂.trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_right)))
  | lambdaAtom _ _ η ih =>
    simp only [replaceObjAtom_lambdaAtom, fvars_lambdaAtom]
    exact Set.union_subset
      (ih.trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_left)))
      ((hAt η).trans (Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_left
        Set.subset_union_right)))

lemma IsObjRepl.consSet_subset {src tgt : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : IsObjRepl src tgt φ φ') : φ'.consSet ⊆ φ.consSet ∪ tgt.consSet := by
  have hAt : ∀ a a' : ObjAtom Cons, a' = a ∨ (a = src ∧ a' = tgt) →
      a'.consSet ⊆ a.consSet ∪ tgt.consSet := by
    intro a a' h'; rcases h' with rfl | ⟨rfl, rfl⟩
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  induction h with
  | bot | tenseAtom _ => simp
  | pred _ hargs =>
    simp only [consSet_pred]
    exact Set.iUnion_subset fun i ↦ (hAt _ _ (hargs i)).trans
      (Set.union_subset_union_left _ (Set.subset_iUnion (fun k ↦ (_ : ObjAtom Cons).consSet) i))
  | eq h₁ h₂ =>
    simp only [consSet_eq]
    exact Set.union_subset
      ((hAt _ _ h₁).trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hAt _ _ h₂).trans (Set.union_subset_union_left _ Set.subset_union_right))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [consSet_and, consSet_lambdaIota, consSet_atIota]
    exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | lambdaAtom _ _ hη ih =>
    simp only [consSet_lambdaAtom]
    exact Set.union_subset (ih.trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hAt _ _ hη).trans (Set.union_subset_union_left _ Set.subset_union_right))

lemma IsObjRepl.fvars_subset {src tgt : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : IsObjRepl src tgt φ φ') : φ'.fvars ⊆ φ.fvars ∪ tgt.fvarSet := by
  have hAt : ∀ a a' : ObjAtom Cons, a' = a ∨ (a = src ∧ a' = tgt) →
      a'.fvarSet ⊆ a.fvarSet ∪ tgt.fvarSet := by
    intro a a' h'; rcases h' with rfl | ⟨rfl, rfl⟩
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  induction h with
  | bot | tenseAtom _ => simp
  | pred _ hargs =>
    simp only [fvars_pred]
    exact Set.iUnion_subset fun i ↦ (hAt _ _ (hargs i)).trans
      (Set.union_subset_union_left _ (Set.subset_iUnion (fun k ↦ (_ : ObjAtom Cons).fvarSet) i))
  | eq h₁ h₂ =>
    simp only [fvars_eq]
    exact Set.union_subset
      ((hAt _ _ h₁).trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hAt _ _ h₂).trans (Set.union_subset_union_left _ Set.subset_union_right))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [fvars_and, fvars_lambdaIota, fvars_atIota]
    exact Set.union_subset (ih₁.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih₂.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | lambdaAtom _ _ hη ih =>
    simp only [fvars_lambdaAtom]
    exact Set.union_subset (ih.trans (Set.union_subset_union_left _ Set.subset_union_left))
      ((hAt _ _ hη).trans (Set.union_subset_union_left _ Set.subset_union_right))

end Form

end Papers.arxiv_2412_01484
