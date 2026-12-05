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

public import Papers.arxiv_2412_01484.TableauRules
public import Papers.arxiv_2412_01484.SymbolOccurrences

import Mathlib.Data.Set.Finite.Lattice

/-!
# Alpha-Renaming Operations for Formulas and Branches

This module defines free object variable renaming (`Form.renameFVar`) and proves substitution,
partial-replacement, and symbol-occurrence preservation lemmas for both `Form.renameFVar` and
`Form.substNom`, along with image lemmas on tableau branch symbol sets.

## Main declarations

- `Papers.arxiv_2412_01484.ObjAtom.renameFVar`, `Papers.arxiv_2412_01484.Form.renameFVar`:
  uniform renaming of a free object variable `a` to `a'`.
- `Papers.arxiv_2412_01484.Form.substBVar_renameFVar`,
  `Papers.arxiv_2412_01484.Form.substTVar_renameFVar`,
  `Papers.arxiv_2412_01484.Form.IsObjRepl.renameFVar`: commutation with substitutions.
- `Papers.arxiv_2412_01484.Form.substTVar_substNom`,
  `Papers.arxiv_2412_01484.Form.substBVar_substNom`,
  `Papers.arxiv_2412_01484.Form.IsObjRepl.substNom`: commutation for nominal renaming.
- `Papers.arxiv_2412_01484.notMem_branchFVars_image_renameFVar`,
  `Papers.arxiv_2412_01484.notMem_branchNoms_image_substNom`: freshness preservation.

## Source correspondence

- `main.tex`: fresh-variable and fresh-nominal hygiene for tableau transformations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

section Renaming

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-! ### Free Object Variable Renaming on `ObjAtom` and `Form` -/

/-- Uniformly rename free object variable `a` to `a'` in `η`. -/
def ObjAtom.renameFVar (a a' : ℕ) : ObjAtom Cons → ObjAtom Cons
  | .fvar c => .fvar (if c = a then a' else c)
  | .cons c => .cons c
  | .bvar x => .bvar x

@[simp] lemma ObjAtom.renameFVar_self (a : ℕ) (η : ObjAtom Cons) :
    η.renameFVar a a = η := by
  cases η with
  | fvar c => by_cases h : c = a <;> simp [ObjAtom.renameFVar, h]
  | cons _ | bvar _ => rfl

@[simp] lemma ObjAtom.renameFVar_fvar_self (a a' : ℕ) :
    (.fvar a : ObjAtom Cons).renameFVar a a' = .fvar a' := by
  simp [ObjAtom.renameFVar]

@[simp] lemma ObjAtom.renameFVar_fvar_of_ne {a c : ℕ} (h : c ≠ a) (a' : ℕ) :
    (.fvar c : ObjAtom Cons).renameFVar a a' = .fvar c := by
  simp [ObjAtom.renameFVar, h]

@[simp] lemma ObjAtom.renameFVar_cons (a a' : ℕ) (c : Cons) :
    (.cons c : ObjAtom Cons).renameFVar a a' = .cons c := by rfl

@[simp] lemma ObjAtom.renameFVar_bvar (a a' x : ℕ) :
    (.bvar x : ObjAtom Cons).renameFVar a a' = .bvar x := by rfl

lemma ObjAtom.renameFVar_fvar_eq (a a' c : ℕ) :
    (.fvar c : ObjAtom Cons).renameFVar a a' = .fvar (if c = a then a' else c) := by
  simp [ObjAtom.renameFVar]

lemma ObjAtom.isFreeOrCons_renameFVar (a a' : ℕ) (η : ObjAtom Cons) :
    (η.renameFVar a a').isFreeOrCons = η.isFreeOrCons := by
  cases η with
  | fvar c => rw [ObjAtom.renameFVar_fvar_eq, ObjAtom.isFreeOrCons_fvar, ObjAtom.isFreeOrCons_fvar]
  | cons _ => rw [ObjAtom.renameFVar_cons]
  | bvar _ => rw [ObjAtom.renameFVar_bvar]

lemma ObjAtom.renameFVar_of_notMem {a : ℕ} (a' : ℕ) {η : ObjAtom Cons} (h : a ∉ η.fvarSet) :
    η.renameFVar a a' = η := by
  cases η with
  | fvar c =>
    have hca : c ≠ a := fun hc ↦ h (by simp [hc])
    simp [hca]
  | cons _ | bvar _ => rfl

lemma ObjAtom.mem_fvarSet_renameFVar (a a' c : ℕ) (η : ObjAtom Cons)
    (h : c ∈ η.fvarSet) : (if c = a then a' else c) ∈ (η.renameFVar a a').fvarSet := by
  cases η with
  | fvar d =>
    simp only [ObjAtom.fvarSet_fvar, Set.mem_singleton_iff] at h
    subst h; simp [ObjAtom.renameFVar]
  | cons _ | bvar _ => simp at h

lemma ObjAtom.substBVar_renameFVar (a a' x : ℕ) (η b : ObjAtom Cons) :
    (η.substBVar x b).renameFVar a a' =
      (η.renameFVar a a').substBVar x (b.renameFVar a a') := by
  cases η with
  | fvar c => rw [ObjAtom.substBVar_fvar, ObjAtom.renameFVar_fvar_eq, ObjAtom.substBVar_fvar]
  | cons c => rw [ObjAtom.substBVar_cons, ObjAtom.renameFVar_cons, ObjAtom.substBVar_cons]
  | bvar y => by_cases hy : y = x <;> simp [hy]

/-- Uniformly rename free object variable `a` to `a'` throughout `φ`. -/
def Form.renameFVar (a a' : ℕ) : Form Pred Cons Nom → Form Pred Cons Nom
  | .bot => .bot
  | .pred P args => .pred P (fun i ↦ (args i).renameFVar a a')
  | .eq η₁ η₂ => .eq (η₁.renameFVar a a') (η₂.renameFVar a a')
  | .tenseAtom ξ => .tenseAtom ξ
  | .tenseIota x φ => .tenseIota x (φ.renameFVar a a')
  | .neg φ => .neg (φ.renameFVar a a')
  | .and φ ψ => .and (φ.renameFVar a a') (ψ.renameFVar a a')
  | .future φ => .future (φ.renameFVar a a')
  | .past φ => .past (φ.renameFVar a a')
  | .ex x φ => .ex x (φ.renameFVar a a')
  | .lambdaAtom x ψ η => .lambdaAtom x (ψ.renameFVar a a') (η.renameFVar a a')
  | .lambdaIota x ψ y φ => .lambdaIota x (ψ.renameFVar a a') y (φ.renameFVar a a')
  | .atAtom ξ φ => .atAtom ξ (φ.renameFVar a a')
  | .atIota x θ φ => .atIota x (θ.renameFVar a a') (φ.renameFVar a a')
  | .down x φ => .down x (φ.renameFVar a a')

section RenameSimp

variable (a a' x y : ℕ) (η₁ η₂ : ObjAtom Cons) (ξ : TenseAtom Nom)
  (θ φ ψ : Form Pred Cons Nom)

@[simp] lemma Form.renameFVar_bot :
    (.bot : Form Pred Cons Nom).renameFVar a a' = .bot := by rfl
@[simp] lemma Form.renameFVar_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (Form.pred P args : Form Pred Cons Nom).renameFVar a a' =
      .pred P (fun i ↦ (args i).renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_eq :
    (Form.eq η₁ η₂ : Form Pred Cons Nom).renameFVar a a' =
      .eq (η₁.renameFVar a a') (η₂.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_tenseAtom :
    (Form.tenseAtom ξ : Form Pred Cons Nom).renameFVar a a' = .tenseAtom ξ := by rfl
@[simp] lemma Form.renameFVar_tenseIota :
    (Form.tenseIota x φ).renameFVar a a' = .tenseIota x (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_neg :
    (Form.neg φ).renameFVar a a' = .neg (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_and :
    (Form.and φ ψ).renameFVar a a' = .and (φ.renameFVar a a') (ψ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_future :
    (Form.future φ).renameFVar a a' = .future (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_past :
    (Form.past φ).renameFVar a a' = .past (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_ex :
    (Form.ex x φ).renameFVar a a' = .ex x (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_lambdaAtom :
    (Form.lambdaAtom x ψ η₁).renameFVar a a' =
      .lambdaAtom x (ψ.renameFVar a a') (η₁.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_lambdaIota :
    (Form.lambdaIota x ψ y φ).renameFVar a a' =
      .lambdaIota x (ψ.renameFVar a a') y (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_atAtom :
    (Form.atAtom ξ φ).renameFVar a a' = .atAtom ξ (φ.renameFVar a a') := by rfl
lemma Form.renameFVar_atNom (j : Nom) :
    (Form.atNom j φ).renameFVar a a' = .atNom j (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_atIota :
    (Form.atIota x θ φ).renameFVar a a' =
      .atIota x (θ.renameFVar a a') (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_down :
    (Form.down x φ).renameFVar a a' = .down x (φ.renameFVar a a') := by rfl
@[simp] lemma Form.renameFVar_neq :
    (Form.neq η₁ η₂ : Form Pred Cons Nom).renameFVar a a' =
      .neq (η₁.renameFVar a a') (η₂.renameFVar a a') := by
  simp [Form.neq_def]

end RenameSimp

lemma Form.renameFVar_of_notMem {a : ℕ} (a' : ℕ) {φ : Form Pred Cons Nom} (h : a ∉ φ.fvars) :
    φ.renameFVar a a' = φ := by
  induction φ with
  | bot | tenseAtom _ => simp
  | pred P args =>
    simp only [Form.fvars_pred, Set.mem_iUnion, not_exists] at h
    simp only [Form.renameFVar_pred, Form.pred.injEq, heq_eq_eq, true_and]
    funext i; exact ObjAtom.renameFVar_of_notMem a' (h i)
  | eq η₁ η₂ =>
    simp only [Form.fvars_eq, Set.mem_union, not_or] at h
    simp [ObjAtom.renameFVar_of_notMem a' h.1, ObjAtom.renameFVar_of_notMem a' h.2]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih =>
    simp at h; simp [ih h]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [Form.fvars_and, Form.fvars_lambdaIota, Form.fvars_atIota,
      Set.mem_union, not_or] at h
    simp [ih₁ h.1, ih₂ h.2]
  | lambdaAtom _ _ _ ih =>
    simp only [Form.fvars_lambdaAtom, Set.mem_union, not_or] at h
    simp [ih h.1, ObjAtom.renameFVar_of_notMem a' h.2]

lemma Form.substBVar_renameFVar (a a' x : ℕ) (b : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.substBVar x b).renameFVar a a' =
      (φ.renameFVar a a').substBVar x (b.renameFVar a a') := by
  induction φ with
  | bot | tenseAtom _ => simp
  | pred P args =>
    simp only [Form.substBVar_pred, Form.renameFVar_pred, ObjAtom.substBVar_renameFVar]
  | eq η₁ η₂ =>
    simp only [Form.substBVar_eq, Form.renameFVar_eq, ObjAtom.substBVar_renameFVar]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex y _ ih => by_cases hy : y = x <;> simp [hy, ih]
  | lambdaAtom y _ _ ih =>
    by_cases hy : y = x <;> simp [hy, ih, ObjAtom.substBVar_renameFVar]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz, ih₁, ih₂]

lemma Form.substTVar_renameFVar (a a' x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).renameFVar a a' = (φ.renameFVar a a').substTVar x ξ := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota y _ ih | down y _ ih => by_cases hy : y = x <;> simp [hy, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih | atAtom _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atIota y _ _ ih₁ ih₂ => by_cases hy : y = x <;> simp [hy, ih₁, ih₂]

lemma Form.IsObjRepl.renameFVar (a a' : ℕ) {src tgt : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
    IsObjRepl (src.renameFVar a a') (tgt.renameFVar a a')
      (φ.renameFVar a a') (φ'.renameFVar a a') := by
  have hAt : ∀ x x' : ObjAtom Cons, x' = x ∨ (x = src ∧ x' = tgt) →
      x'.renameFVar a a' = x.renameFVar a a' ∨
        (x.renameFVar a a' = src.renameFVar a a' ∧
          x'.renameFVar a a' = tgt.renameFVar a a') := by
    rintro x x' (rfl | ⟨rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  induction h with
  | bot => rw [Form.renameFVar_bot]; exact .bot
  | pred P hargs => simp only [Form.renameFVar_pred]; exact .pred P fun i ↦ hAt _ _ (hargs i)
  | eq h₁ h₂ => simp only [Form.renameFVar_eq]; exact .eq (hAt _ _ h₁) (hAt _ _ h₂)
  | tenseAtom ξ => rw [Form.renameFVar_tenseAtom]; exact .tenseAtom ξ
  | tenseIota x _ ih => simp only [Form.renameFVar_tenseIota]; exact .tenseIota x ih
  | neg _ ih => simp only [Form.renameFVar_neg]; exact .neg ih
  | and _ _ ih₁ ih₂ => simp only [Form.renameFVar_and]; exact .and ih₁ ih₂
  | future _ ih => simp only [Form.renameFVar_future]; exact .future ih
  | past _ ih => simp only [Form.renameFVar_past]; exact .past ih
  | ex x _ ih => simp only [Form.renameFVar_ex]; exact .ex x ih
  | lambdaAtom x _ hη ih =>
    simp only [Form.renameFVar_lambdaAtom]; exact .lambdaAtom x ih (hAt _ _ hη)
  | lambdaIota x y _ _ ih₁ ih₂ =>
    simp only [Form.renameFVar_lambdaIota]; exact .lambdaIota x y ih₁ ih₂
  | atAtom ξ _ ih => simp only [Form.renameFVar_atAtom]; exact .atAtom ξ ih
  | atIota x _ _ ih₁ ih₂ => simp only [Form.renameFVar_atIota]; exact .atIota x ih₁ ih₂
  | down x _ ih => simp only [Form.renameFVar_down]; exact .down x ih

lemma Form.mem_fvars_renameFVar (a a' c : ℕ) (φ : Form Pred Cons Nom) (hc : c ∈ φ.fvars) :
    (if c = a then a' else c) ∈ (φ.renameFVar a a').fvars := by
  induction φ with
  | bot | tenseAtom _ => simp at hc
  | pred P args =>
    simp only [Form.fvars_pred, Set.mem_iUnion] at hc
    rcases hc with ⟨i, hi⟩
    rw [Form.renameFVar_pred, Form.fvars_pred]
    exact Set.mem_iUnion.mpr ⟨i, ObjAtom.mem_fvarSet_renameFVar a a' c (args i) hi⟩
  | eq η₁ η₂ =>
    simp only [Form.fvars_eq, Set.mem_union] at hc
    simp only [Form.renameFVar_eq, Form.fvars_eq, Set.mem_union]
    rcases hc with h1 | h2
    · exact .inl (ObjAtom.mem_fvarSet_renameFVar a a' c η₁ h1)
    · exact .inr (ObjAtom.mem_fvarSet_renameFVar a a' c η₂ h2)
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih =>
    simp only [Form.renameFVar_tenseIota, Form.renameFVar_neg, Form.renameFVar_future,
      Form.renameFVar_past, Form.renameFVar_ex, Form.renameFVar_atAtom, Form.renameFVar_down,
      Form.fvars_tenseIota, Form.fvars_neg, Form.fvars_future, Form.fvars_past, Form.fvars_ex,
      Form.fvars_atAtom, Form.fvars_down] at hc ⊢
    exact ih hc
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [Form.renameFVar_and, Form.renameFVar_lambdaIota, Form.renameFVar_atIota,
      Form.fvars_and, Form.fvars_lambdaIota, Form.fvars_atIota, Set.mem_union] at hc ⊢
    rcases hc with h1 | h2
    · exact .inl (ih₁ h1)
    · exact .inr (ih₂ h2)
  | lambdaAtom _ _ η ih =>
    simp only [Form.fvars_lambdaAtom, Set.mem_union] at hc
    simp only [Form.renameFVar_lambdaAtom, Form.fvars_lambdaAtom, Set.mem_union]
    rcases hc with h1 | h2
    · exact .inl (ih h1)
    · exact .inr (ObjAtom.mem_fvarSet_renameFVar a a' c η h2)

lemma Form.fvars_renameFVar_subset (a a' : ℕ) (φ : Form Pred Cons Nom) :
    (φ.renameFVar a a').fvars ⊆ insert a' (φ.fvars \ {a}) := by
  have hAt : ∀ η : ObjAtom Cons,
      (η.renameFVar a a').fvarSet ⊆ insert a' (η.fvarSet \ {a}) := by
    intro η; cases η with
    | cons _ | bvar _ => simp
    | fvar c => by_cases hc : c = a <;> simp [hc, Set.mem_singleton_iff]
  induction φ with
  | bot | tenseAtom _ => simp
  | pred P args =>
    simp only [Form.renameFVar_pred, Form.fvars_pred]
    exact Set.iUnion_subset fun i ↦ (hAt (args i)).trans <| by
      intro x hx
      rcases hx with rfl | ⟨hxa, hne⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨Set.mem_iUnion.mpr ⟨i, hxa⟩, hne⟩
  | eq η₁ η₂ =>
    simp only [Form.renameFVar_eq, Form.fvars_eq]
    exact Set.union_subset
      ((hAt η₁).trans (Set.insert_subset_insert
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      ((hAt η₂).trans (Set.insert_subset_insert
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [Form.renameFVar_and, Form.renameFVar_lambdaIota, Form.renameFVar_atIota,
      Form.fvars_and, Form.fvars_lambdaIota, Form.fvars_atIota]
    exact Set.union_subset
      (ih₁.trans (Set.insert_subset_insert (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      (ih₂.trans (Set.insert_subset_insert (Set.sdiff_subset_sdiff_left Set.subset_union_right)))
  | lambdaAtom _ _ η ih =>
    simp only [Form.renameFVar_lambdaAtom, Form.fvars_lambdaAtom]
    exact Set.union_subset
      (ih.trans (Set.insert_subset_insert (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      ((hAt η).trans (Set.insert_subset_insert
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))

@[simp] lemma Form.consSet_renameFVar (a a' : ℕ) (φ : Form Pred Cons Nom) :
    (φ.renameFVar a a').consSet = φ.consSet := by
  have hAt : ∀ η : ObjAtom Cons, (η.renameFVar a a').consSet = η.consSet := by
    intro η; cases η with
    | fvar c => rw [ObjAtom.renameFVar_fvar_eq, ObjAtom.consSet_fvar, ObjAtom.consSet_fvar]
    | cons _ | bvar _ => rfl
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args => simp only [Form.renameFVar_pred, Form.consSet_pred, hAt]
  | eq η₁ η₂ => simp only [Form.renameFVar_eq, Form.consSet_eq, hAt]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lambdaAtom _ _ η ih => simp [ih, hAt]

@[simp] lemma Form.noms_renameFVar (a a' : ℕ) (φ : Form Pred Cons Nom) :
    (φ.renameFVar a a').noms = φ.noms := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp] lemma Form.freeBVars_renameFVar (a a' : ℕ) (φ : Form Pred Cons Nom) :
    (φ.renameFVar a a').freeBVars = φ.freeBVars := by
  have hAt : ∀ η : ObjAtom Cons, (η.renameFVar a a').bvarSet = η.bvarSet := by
    intro η; cases η with
    | fvar c => rw [ObjAtom.renameFVar_fvar_eq, ObjAtom.bvarSet_fvar, ObjAtom.bvarSet_fvar]
    | cons _ | bvar _ => rfl
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args => simp only [Form.renameFVar_pred, Form.freeBVars_pred, hAt]
  | eq η₁ η₂ => simp only [Form.renameFVar_eq, Form.freeBVars_eq, hAt]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lambdaAtom _ _ η ih => simp [ih, hAt]

@[simp] lemma Form.freeTVars_renameFVar (a a' : ℕ) (φ : Form Pred Cons Nom) :
    (φ.renameFVar a a').freeTVars = φ.freeTVars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-! ### Nominal Renaming Helpers -/

@[simp] lemma Form.freeTVars_substNom_nom [DecidableEq Nom] (i i' : Nom)
    (φ : Form Pred Cons Nom) :
    (φ.substNom i (.nom i')).freeTVars = φ.freeTVars := by
  exact Form.freeTVars_substNom_of_empty i (by rw [TenseAtom.tvarSet_nom]) φ

lemma Form.mem_noms_substNom [DecidableEq Nom] (i i' k : Nom) (φ : Form Pred Cons Nom)
    (hk : k ∈ φ.noms) : (if k = i then i' else k) ∈ (φ.substNom i (.nom i')).noms := by
  have hAt : ∀ a : TenseAtom Nom, k ∈ a.nomSet →
      (if k = i then i' else k) ∈ (a.substNom i (.nom i')).nomSet := by
    intro a ha; cases a with
    | tvar _ => simp at ha
    | nom j =>
      simp only [TenseAtom.nomSet_nom, Set.mem_singleton_iff] at ha
      subst ha
      by_cases hki : k = i <;> simp [hki]
  induction φ with
  | bot | pred _ _ | eq _ _ => simp at hk
  | tenseAtom a =>
    rw [Form.noms_tenseAtom] at hk
    rw [Form.substNom_tenseAtom, Form.noms_tenseAtom]
    exact hAt a hk
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | down _ _ ih =>
    simp only [Form.substNom_tenseIota, Form.substNom_neg, Form.substNom_future,
      Form.substNom_past, Form.substNom_ex, Form.substNom_lambdaAtom, Form.substNom_down,
      Form.noms_tenseIota, Form.noms_neg, Form.noms_future, Form.noms_past, Form.noms_ex,
      Form.noms_lambdaAtom, Form.noms_down] at hk ⊢
    exact ih hk
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [Form.substNom_and, Form.substNom_lambdaIota, Form.substNom_atIota,
      Form.noms_and, Form.noms_lambdaIota, Form.noms_atIota, Set.mem_union] at hk ⊢
    rcases hk with h1 | h2
    · exact .inl (ih₁ h1)
    · exact .inr (ih₂ h2)
  | atAtom a _ ih =>
    simp only [Form.noms_atAtom, Set.mem_union] at hk
    simp only [Form.substNom_atAtom, Form.noms_atAtom, Set.mem_union]
    rcases hk with h1 | h2
    · exact .inl (hAt a h1)
    · exact .inr (ih h2)

@[simp] lemma Form.substNom_neq [DecidableEq Nom] (i : Nom) (ξ : TenseAtom Nom)
    (η₁ η₂ : ObjAtom Cons) :
    (Form.neq η₁ η₂ : Form Pred Cons Nom).substNom i ξ = .neq η₁ η₂ := by
  simp [Form.neq_def]

lemma Form.substTVar_substNom [DecidableEq Nom] (i i' : Nom) (x : ℕ) (ξ : TenseAtom Nom)
    (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).substNom i (.nom i') =
      (φ.substNom i (.nom i')).substTVar x (ξ.substNom i (.nom i')) := by
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom a =>
    cases a with
    | nom k => by_cases hk : k = i <;> simp [hk]
    | tvar y => by_cases hy : y = x <;> simp [hy]
  | tenseIota y _ ih | down y _ ih => by_cases hy : y = x <;> simp [hy, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atAtom a _ ih =>
    simp only [Form.substTVar_atAtom, Form.substNom_atAtom, ih, Form.atAtom.injEq, and_true]
    cases a with
    | nom k => by_cases hk : k = i <;> simp [hk]
    | tvar y => by_cases hy : y = x <;> simp [hy]
  | atIota y _ _ ih₁ ih₂ => by_cases hy : y = x <;> simp [hy, ih₁, ih₂]

lemma Form.substBVar_substNom [DecidableEq Nom] (i i' : Nom) (x : ℕ) (b : ObjAtom Cons)
    (φ : Form Pred Cons Nom) :
    (φ.substBVar x b).substNom i (.nom i') = (φ.substNom i (.nom i')).substBVar x b := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex y _ ih | lambdaAtom y _ _ ih => by_cases hy : y = x <;> simp [hy, ih]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz, ih₁, ih₂]

lemma Form.substNom_of_notMem [DecidableEq Nom] {i : Nom} (ξ : TenseAtom Nom)
    {φ : Form Pred Cons Nom} (hi : i ∉ φ.noms) :
    φ.substNom i ξ = φ := by
  have hAt : ∀ a : TenseAtom Nom, i ∉ a.nomSet → a.substNom i ξ = a := by
    intro a ha; cases a with
    | tvar _ => rw [TenseAtom.substNom_tvar]
    | nom k =>
      have hki : k ≠ i := fun h ↦ ha (by simp [h])
      simp [hki]
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom a => simp only [Form.noms_tenseAtom] at hi; simp [hAt a hi]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | down _ _ ih => simp at hi; simp [ih hi]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [Form.noms_and, Form.noms_lambdaIota, Form.noms_atIota, Set.mem_union, not_or] at hi
    simp [ih₁ hi.1, ih₂ hi.2]
  | atAtom a _ ih =>
    simp only [Form.noms_atAtom, Set.mem_union, not_or] at hi
    simp [hAt a hi.1, ih hi.2]

lemma Form.IsObjRepl.substNom [DecidableEq Nom] (i i' : Nom) {src tgt : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
    IsObjRepl src tgt (φ.substNom i (.nom i')) (φ'.substNom i (.nom i')) := by
  induction h with
  | bot => rw [Form.substNom_bot]; exact .bot
  | pred P hargs => simp only [Form.substNom_pred]; exact .pred P hargs
  | eq h₁ h₂ => simp only [Form.substNom_eq]; exact .eq h₁ h₂
  | tenseAtom ξ => rw [Form.substNom_tenseAtom]; exact .tenseAtom (ξ.substNom i (.nom i'))
  | tenseIota x _ ih => simp only [Form.substNom_tenseIota]; exact .tenseIota x ih
  | neg _ ih => simp only [Form.substNom_neg]; exact .neg ih
  | and _ _ ih₁ ih₂ => simp only [Form.substNom_and]; exact .and ih₁ ih₂
  | future _ ih => simp only [Form.substNom_future]; exact .future ih
  | past _ ih => simp only [Form.substNom_past]; exact .past ih
  | ex x _ ih => simp only [Form.substNom_ex]; exact .ex x ih
  | lambdaAtom x _ hη ih => simp only [Form.substNom_lambdaAtom]; exact .lambdaAtom x ih hη
  | lambdaIota x y _ _ ih₁ ih₂ =>
    simp only [Form.substNom_lambdaIota]; exact .lambdaIota x y ih₁ ih₂
  | atAtom ξ _ ih =>
    simp only [Form.substNom_atAtom]; exact .atAtom (ξ.substNom i (.nom i')) ih
  | atIota x _ _ ih₁ ih₂ => simp only [Form.substNom_atIota]; exact .atIota x ih₁ ih₂
  | down x _ ih => simp only [Form.substNom_down]; exact .down x ih

/-! ### Branch Occurrence Lemmas under Renaming -/

lemma branchFVars_image_renameFVar_subset (a a' : ℕ) (B : Set (Form Pred Cons Nom)) :
    BranchFVars ((fun φ ↦ Form.renameFVar a a' φ) '' B) ⊆ insert a' (BranchFVars B \ {a}) := by
  intro x hx
  rcases mem_branchFVars_iff.mp hx with ⟨ψ, ⟨φ, hφ, rfl⟩, hmem⟩
  rcases Form.fvars_renameFVar_subset a a' φ hmem with rfl | ⟨hxφ, hxa⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨mem_branchFVars_iff.mpr ⟨φ, hφ, hxφ⟩, hxa⟩

lemma branchCons_image_renameFVar (a a' : ℕ) (B : Set (Form Pred Cons Nom)) :
    BranchCons ((fun φ ↦ Form.renameFVar a a' φ) '' B) = BranchCons B := by
  ext c; simp [mem_branchCons_iff]

lemma branchNoms_image_renameFVar (a a' : ℕ) (B : Set (Form Pred Cons Nom)) :
    BranchNoms ((fun φ ↦ Form.renameFVar a a' φ) '' B) = BranchNoms B := by
  ext j; simp [mem_branchNoms_iff]

lemma mem_branchObjAtoms_image_renameFVar (a a' : ℕ) (B : Set (Form Pred Cons Nom))
    {b : ObjAtom Cons} (hb : b ∈ BranchObjAtoms B) :
    b.renameFVar a a' ∈ BranchObjAtoms ((fun φ ↦ Form.renameFVar a a' φ) '' B) := by
  rw [mem_branchObjAtoms_iff] at hb
  rcases hb with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · rcases mem_branchFVars_iff.mp hc with ⟨φ, hφ, hcf⟩
    by_cases hca : c = a
    · subst hca
      rw [ObjAtom.renameFVar_fvar_self, mem_branchObjAtoms_fvar, mem_branchFVars_iff]
      refine ⟨φ.renameFVar c a', ⟨φ, hφ, rfl⟩, ?_⟩
      simpa using Form.mem_fvars_renameFVar c a' c φ hcf
    · rw [ObjAtom.renameFVar_fvar_of_ne hca a', mem_branchObjAtoms_fvar, mem_branchFVars_iff]
      refine ⟨φ.renameFVar a a', ⟨φ, hφ, rfl⟩, ?_⟩
      simpa [hca] using Form.mem_fvars_renameFVar a a' c φ hcf
  · rw [ObjAtom.renameFVar_cons, mem_branchObjAtoms_cons, branchCons_image_renameFVar]
    exact hc

lemma branchNoms_image_substNom_subset [DecidableEq Nom] (i i' : Nom)
    (B : Set (Form Pred Cons Nom)) :
    BranchNoms ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) ⊆
      insert i' (BranchNoms B \ {i}) := by
  intro k hk
  rcases mem_branchNoms_iff.mp hk with ⟨ψ, ⟨φ, hφ, rfl⟩, hmem⟩
  rcases Form.noms_substNom_subset i (.nom i') φ hmem with ⟨hkφ, hki⟩ | hmem'
  · exact Set.mem_insert_of_mem _ ⟨mem_branchNoms_iff.mpr ⟨φ, hφ, hkφ⟩, hki⟩
  · rw [TenseAtom.nomSet_nom, Set.mem_singleton_iff] at hmem'
    exact hmem' ▸ Set.mem_insert _ _

lemma branchFVars_image_substNom [DecidableEq Nom] (i i' : Nom)
    (B : Set (Form Pred Cons Nom)) :
    BranchFVars ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) = BranchFVars B := by
  ext a; simp [mem_branchFVars_iff]

lemma branchCons_image_substNom [DecidableEq Nom] (i i' : Nom)
    (B : Set (Form Pred Cons Nom)) :
    BranchCons ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) = BranchCons B := by
  ext c; simp [mem_branchCons_iff]

lemma branchObjAtoms_image_substNom [DecidableEq Nom] (i i' : Nom)
    (B : Set (Form Pred Cons Nom)) :
    BranchObjAtoms ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) = BranchObjAtoms B := by
  ext η
  simp only [mem_branchObjAtoms_iff, branchFVars_image_substNom, branchCons_image_substNom]

lemma mem_branchNoms_image_substNom [DecidableEq Nom] (i i' k : Nom)
    (B : Set (Form Pred Cons Nom)) (hk : k ∈ BranchNoms B) :
    (if k = i then i' else k) ∈ BranchNoms ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) := by
  rcases mem_branchNoms_iff.mp hk with ⟨φ, hφ, hkφ⟩
  exact mem_branchNoms_iff.mpr
    ⟨φ.substNom i (.nom i'), ⟨φ, hφ, rfl⟩, Form.mem_noms_substNom i i' k φ hkφ⟩

lemma Form.notMem_fvars_renameFVar_self {a a' : ℕ} (hne : a' ≠ a) (φ : Form Pred Cons Nom) :
    a ∉ (φ.renameFVar a a').fvars := by
  intro hm
  rcases Form.fvars_renameFVar_subset a a' φ hm with rfl | ⟨_, hne_a⟩
  · exact hne rfl
  · exact hne_a rfl

lemma Form.notMem_noms_substNom_self [DecidableEq Nom] {i i' : Nom} (hne : i' ≠ i)
    (φ : Form Pred Cons Nom) :
    i ∉ (φ.substNom i (.nom i')).noms := by
  intro hm
  rcases Form.noms_substNom_subset i (.nom i') φ hm with ⟨_, hne_i⟩ | hm'
  · exact hne_i rfl
  · rw [TenseAtom.nomSet_nom, Set.mem_singleton_iff] at hm'
    exact hne hm'.symm

lemma set_image_renameFVar_eq_self {a : ℕ} (a' : ℕ) {B : Set (Form Pred Cons Nom)}
    (ha : a ∉ BranchFVars B) : (fun φ ↦ Form.renameFVar a a' φ) '' B = B := by
  ext φ; constructor
  · rintro ⟨ψ, hψ, rfl⟩
    have hna : a ∉ ψ.fvars := fun hm ↦ ha (mem_branchFVars_iff.mpr ⟨ψ, hψ, hm⟩)
    dsimp only
    rwa [Form.renameFVar_of_notMem a' hna]
  · intro hφ
    have hna : a ∉ φ.fvars := fun hm ↦ ha (mem_branchFVars_iff.mpr ⟨φ, hφ, hm⟩)
    exact ⟨φ, hφ, Form.renameFVar_of_notMem a' hna⟩

lemma set_image_substNom_eq_self [DecidableEq Nom] {i : Nom} (i' : Nom)
    {B : Set (Form Pred Cons Nom)} (hi : i ∉ BranchNoms B) :
    (fun φ ↦ Form.substNom i (.nom i') φ) '' B = B := by
  ext φ; constructor
  · rintro ⟨ψ, hψ, rfl⟩
    have hni : i ∉ ψ.noms := fun hm ↦ hi (mem_branchNoms_iff.mpr ⟨ψ, hψ, hm⟩)
    dsimp only
    rwa [Form.substNom_of_notMem (.nom i') hni]
  · intro hφ
    have hni : i ∉ φ.noms := fun hm ↦ hi (mem_branchNoms_iff.mpr ⟨φ, hφ, hm⟩)
    exact ⟨φ, hφ, Form.substNom_of_notMem (.nom i') hni⟩

lemma notMem_branchFVars_image_renameFVar {a a' c : ℕ} {B : Set (Form Pred Cons Nom)}
    (hc : c ∉ BranchFVars B) (_ha' : a' ∉ BranchFVars B) (hca' : c ≠ a' ∨ c = a) :
    (if c = a then a' else c) ∉ BranchFVars ((fun φ ↦ Form.renameFVar a a' φ) '' B) := by
  by_cases hca : c = a
  · subst hca
    simp only [↓reduceIte]
    rwa [set_image_renameFVar_eq_self a' hc]
  · have hcne : c ≠ a' := hca'.resolve_right hca
    simp only [hca, ↓reduceIte]
    intro hm
    rcases branchFVars_image_renameFVar_subset a a' B hm with heq | ⟨hmem, _⟩
    · exact hcne heq
    · exact hc hmem

lemma notMem_branchNoms_image_substNom [DecidableEq Nom] {i i' k : Nom}
    {B : Set (Form Pred Cons Nom)} (hk : k ∉ BranchNoms B) (_hi' : i' ∉ BranchNoms B)
    (hki' : k ≠ i' ∨ k = i) :
    (if k = i then i' else k) ∉ BranchNoms ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) := by
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    rwa [set_image_substNom_eq_self i' hk]
  · have hkne : k ≠ i' := hki'.resolve_right hki
    simp only [hki, ↓reduceIte]
    intro hm
    rcases branchNoms_image_substNom_subset i i' B hm with heq | ⟨hmem, _⟩
    · exact hkne heq
    · exact hk hmem

lemma notMem_branchFVars_image_renameFVar_self {a a' : ℕ} (hne : a' ≠ a)
    (B : Set (Form Pred Cons Nom)) :
    a ∉ BranchFVars ((fun φ ↦ Form.renameFVar a a' φ) '' B) := by
  intro hm
  rcases mem_branchFVars_iff.mp hm with ⟨_, ⟨φ, _, rfl⟩, hmem⟩
  exact Form.notMem_fvars_renameFVar_self hne φ hmem

lemma notMem_branchNoms_image_substNom_self [DecidableEq Nom] {i i' : Nom} (hne : i' ≠ i)
    (B : Set (Form Pred Cons Nom)) :
    i ∉ BranchNoms ((fun φ ↦ Form.substNom i (.nom i') φ) '' B) := by
  intro hm
  rcases mem_branchNoms_iff.mp hm with ⟨_, ⟨φ, _, rfl⟩, hmem⟩
  exact Form.notMem_noms_substNom_self hne φ hmem

lemma branchFVars_union (B₁ B₂ : Set (Form Pred Cons Nom)) :
    BranchFVars (B₁ ∪ B₂) = BranchFVars B₁ ∪ BranchFVars B₂ := by
  ext x; simp only [mem_branchFVars_iff, Set.mem_union]
  constructor
  · rintro ⟨φ, hφ | hφ, hx⟩
    · exact .inl ⟨φ, hφ, hx⟩
    · exact .inr ⟨φ, hφ, hx⟩
  · rintro (⟨φ, hφ, hx⟩ | ⟨φ, hφ, hx⟩)
    · exact ⟨φ, .inl hφ, hx⟩
    · exact ⟨φ, .inr hφ, hx⟩

lemma branchNoms_union (B₁ B₂ : Set (Form Pred Cons Nom)) :
    BranchNoms (B₁ ∪ B₂) = BranchNoms B₁ ∪ BranchNoms B₂ := by
  ext j; simp only [mem_branchNoms_iff, Set.mem_union]
  constructor
  · rintro ⟨φ, hφ | hφ, hj⟩
    · exact .inl ⟨φ, hφ, hj⟩
    · exact .inr ⟨φ, hφ, hj⟩
  · rintro (⟨φ, hφ, hj⟩ | ⟨φ, hφ, hj⟩)
    · exact ⟨φ, .inl hφ, hj⟩
    · exact ⟨φ, .inr hφ, hj⟩

lemma finite_branchFVars_of_finite {C : Set (Form Pred Cons Nom)} (hC : C.Finite) :
    (BranchFVars C).Finite := by
  have heq : BranchFVars C = ⋃ φ ∈ C, φ.fvars := by
    ext x; simp only [mem_branchFVars_iff, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact Set.Finite.biUnion hC fun φ _ ↦ φ.finite_fvars

lemma finite_branchNoms_of_finite {C : Set (Form Pred Cons Nom)} (hC : C.Finite) :
    (BranchNoms C).Finite := by
  have heq : BranchNoms C = ⋃ φ ∈ C, φ.noms := by
    ext j; simp only [mem_branchNoms_iff, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact Set.Finite.biUnion hC fun φ _ ↦ φ.finite_noms

end Renaming

end Papers.arxiv_2412_01484
