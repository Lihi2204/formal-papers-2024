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

public import Papers.arxiv_2412_01484.Substitution

/-!
# Partial Object Replacements for $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$

This module formalizes the partial object replacement relation $\varphi[\eta_1/\!/\eta_2]$ and its
finite enumeration on formulas of $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$, along with
structural size and free-variable preservation needed for rule $(\mathsf{RR})$ in tableau
soundness, completeness, and Craig interpolation.

## Main declarations

- `Papers.arxiv_2412_01484.ObjAtom.allRepls`,
  `Papers.arxiv_2412_01484.ObjAtom.mem_allRepls_iff`: atomic partial replacements.
- `Papers.arxiv_2412_01484.Form.IsObjRepl`: partial replacement relation
  $\varphi[\eta_1/\!/\eta_2]$.
- `Papers.arxiv_2412_01484.Form.allObjRepls`,
  `Papers.arxiv_2412_01484.Form.mem_allObjRepls_iff`: finite enumeration of all partial
  replacements of `src` by `tgt` in a formula.

## Source correspondence

- `main.tex`: partial replacement
  $\varphi[\eta_1/\!/\eta_2]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

/-- All atomic partial replacements of `src` by `tgt` at a single atom `a`. -/
def ObjAtom.allRepls {Cons : Type v} [DecidableEq Cons] (src tgt a : ObjAtom Cons) :
    List (ObjAtom Cons) :=
  if a = src then [a, tgt] else [a]

@[simp]
lemma ObjAtom.mem_allRepls_iff {Cons : Type v} [DecidableEq Cons] {src tgt a a' : ObjAtom Cons} :
    a' ∈ ObjAtom.allRepls src tgt a ↔ a' = a ∨ (a = src ∧ a' = tgt) := by
  unfold ObjAtom.allRepls
  by_cases h : a = src <;> simp [h]

namespace Form

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Partial replacement relation $\varphi' = \varphi[b_1/\!/b_2]$: some (possibly none or all)
occurrences of `src` in $\varphi$ are replaced by `tgt`. -/
inductive IsObjRepl (src tgt : ObjAtom Cons) :
    Form Pred Cons Nom → Form Pred Cons Nom → Prop
  | bot : IsObjRepl src tgt .bot .bot
  | pred {n : ℕ} (P : Pred n) {args args' : Fin n → ObjAtom Cons}
      (h : ∀ i, args' i = args i ∨ (args i = src ∧ args' i = tgt)) :
      IsObjRepl src tgt (.pred P args) (.pred P args')
  | eq {η₁ η₂ η₁' η₂' : ObjAtom Cons}
      (h₁ : η₁' = η₁ ∨ (η₁ = src ∧ η₁' = tgt))
      (h₂ : η₂' = η₂ ∨ (η₂ = src ∧ η₂' = tgt)) :
      IsObjRepl src tgt (.eq η₁ η₂) (.eq η₁' η₂')
  | tenseAtom (ξ : TenseAtom Nom) : IsObjRepl src tgt (.tenseAtom ξ) (.tenseAtom ξ)
  | tenseIota (x : ℕ) {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.tenseIota x φ) (.tenseIota x φ')
  | neg {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.neg φ) (.neg φ')
  | and {φ φ' ψ ψ' : Form Pred Cons Nom}
      (h₁ : IsObjRepl src tgt φ φ') (h₂ : IsObjRepl src tgt ψ ψ') :
      IsObjRepl src tgt (.and φ ψ) (.and φ' ψ')
  | future {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.future φ) (.future φ')
  | past {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.past φ) (.past φ')
  | ex (x : ℕ) {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.ex x φ) (.ex x φ')
  | lambdaAtom (x : ℕ) {ψ ψ' : Form Pred Cons Nom} {η η' : ObjAtom Cons}
      (hψ : IsObjRepl src tgt ψ ψ') (hη : η' = η ∨ (η = src ∧ η' = tgt)) :
      IsObjRepl src tgt (.lambdaAtom x ψ η) (.lambdaAtom x ψ' η')
  | lambdaIota (x : ℕ) {ψ ψ' : Form Pred Cons Nom} (y : ℕ) {φ φ' : Form Pred Cons Nom}
      (hψ : IsObjRepl src tgt ψ ψ') (hφ : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.lambdaIota x ψ y φ) (.lambdaIota x ψ' y φ')
  | atAtom (ξ : TenseAtom Nom) {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.atAtom ξ φ) (.atAtom ξ φ')
  | atIota (x : ℕ) {θ θ' φ φ' : Form Pred Cons Nom}
      (hθ : IsObjRepl src tgt θ θ') (hφ : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.atIota x θ φ) (.atIota x θ' φ')
  | down (x : ℕ) {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
      IsObjRepl src tgt (.down x φ) (.down x φ')

private def allTupleRepls [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    ∀ {n : ℕ}, (Fin n → ObjAtom Cons) → List (Fin n → ObjAtom Cons)
  | 0, _ => [Fin.elim0]
  | _ + 1, args =>
    (ObjAtom.allRepls src tgt (args 0)).flatMap fun head ↦
      (allTupleRepls src tgt (fun i ↦ args i.succ)).map (Fin.cons head)

private lemma mem_allTupleRepls_iff [DecidableEq Cons] {src tgt : ObjAtom Cons} :
    ∀ {n : ℕ} {args args' : Fin n → ObjAtom Cons},
      args' ∈ allTupleRepls src tgt args ↔
        ∀ i, args' i = args i ∨ (args i = src ∧ args' i = tgt)
  | 0, _, args' => by
    simp only [allTupleRepls, List.mem_singleton]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | n + 1, args, args' => by
    simp only [allTupleRepls, List.mem_flatMap, List.mem_map, ObjAtom.mem_allRepls_iff,
      mem_allTupleRepls_iff]
    constructor
    · rintro ⟨head, h0, tail, htail, rfl⟩ i
      exact Fin.cases h0 (fun j ↦ htail j) i
    · intro h
      refine ⟨args' 0, h 0, fun j ↦ args' j.succ, fun j ↦ h j.succ, ?_⟩
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Finite list of all partial replacements $\varphi[b_1/\!/b_2]$ of `src` by `tgt` in `φ`. -/
def allObjRepls [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    Form Pred Cons Nom → List (Form Pred Cons Nom)
  | .bot => [.bot]
  | .pred P args => (allTupleRepls src tgt args).map (.pred P)
  | .eq η₁ η₂ =>
    (ObjAtom.allRepls src tgt η₁).flatMap fun η₁' ↦
      (ObjAtom.allRepls src tgt η₂).map (.eq η₁')
  | .tenseAtom ξ => [.tenseAtom ξ]
  | .tenseIota x φ => (φ.allObjRepls src tgt).map (.tenseIota x)
  | .neg φ => (φ.allObjRepls src tgt).map .neg
  | .and φ ψ =>
    (φ.allObjRepls src tgt).flatMap fun φ' ↦ (ψ.allObjRepls src tgt).map (.and φ')
  | .future φ => (φ.allObjRepls src tgt).map .future
  | .past φ => (φ.allObjRepls src tgt).map .past
  | .ex x φ => (φ.allObjRepls src tgt).map (.ex x)
  | .lambdaAtom x ψ η =>
    (ψ.allObjRepls src tgt).flatMap fun ψ' ↦
      (ObjAtom.allRepls src tgt η).map (.lambdaAtom x ψ')
  | .lambdaIota x ψ y φ =>
    (ψ.allObjRepls src tgt).flatMap fun ψ' ↦
      (φ.allObjRepls src tgt).map (.lambdaIota x ψ' y)
  | .atAtom ξ φ => (φ.allObjRepls src tgt).map (.atAtom ξ)
  | .atIota x θ φ =>
    (θ.allObjRepls src tgt).flatMap fun θ' ↦
      (φ.allObjRepls src tgt).map (.atIota x θ')
  | .down x φ => (φ.allObjRepls src tgt).map (.down x)

@[simp]
lemma mem_allObjRepls_iff [DecidableEq Cons] {src tgt : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} :
    φ' ∈ φ.allObjRepls src tgt ↔ IsObjRepl src tgt φ φ' := by
  induction φ generalizing φ' with
  | bot =>
    simp only [allObjRepls, List.mem_singleton]
    exact ⟨by rintro rfl; exact .bot, fun h ↦ by cases h; rfl⟩
  | pred P args =>
    simp only [allObjRepls, List.mem_map, mem_allTupleRepls_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨args', hargs, rfl⟩; exact .pred P hargs
    · cases h with | pred _ hargs => exact ⟨_, hargs, rfl⟩
  | eq η₁ η₂ =>
    simp only [allObjRepls, List.mem_flatMap, List.mem_map, ObjAtom.mem_allRepls_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨η₁', h₁, η₂', h₂, rfl⟩; exact .eq h₁ h₂
    · cases h with | eq h₁ h₂ => exact ⟨_, h₁, _, h₂, rfl⟩
  | tenseAtom ξ =>
    simp only [allObjRepls, List.mem_singleton]
    exact ⟨by rintro rfl; exact .tenseAtom ξ, fun h ↦ by cases h; rfl⟩
  | tenseIota x φ ih =>
    simp only [allObjRepls, List.mem_map, ih]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact .tenseIota x h, fun h ↦ by cases h; exact ⟨_, ‹_›, rfl⟩⟩
  | neg φ ih =>
    simp only [allObjRepls, List.mem_map, ih]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact .neg h, fun h ↦ by cases h; exact ⟨_, ‹_›, rfl⟩⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [allObjRepls, List.mem_flatMap, List.mem_map, ih₁, ih₂]
    exact ⟨by rintro ⟨_, h₁, _, h₂, rfl⟩; exact .and h₁ h₂,
      fun h ↦ by cases h; exact ⟨_, ‹_›, _, ‹_›, rfl⟩⟩
  | future φ ih =>
    simp only [allObjRepls, List.mem_map, ih]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact .future h, fun h ↦ by cases h; exact ⟨_, ‹_›, rfl⟩⟩
  | past φ ih =>
    simp only [allObjRepls, List.mem_map, ih]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact .past h, fun h ↦ by cases h; exact ⟨_, ‹_›, rfl⟩⟩
  | ex x φ ih =>
    simp only [allObjRepls, List.mem_map, ih]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact .ex x h, fun h ↦ by cases h; exact ⟨_, ‹_›, rfl⟩⟩
  | lambdaAtom x ψ η ih =>
    simp only [allObjRepls, List.mem_flatMap, List.mem_map, ih, ObjAtom.mem_allRepls_iff]
    exact ⟨by rintro ⟨_, h₁, _, h₂, rfl⟩; exact .lambdaAtom x h₁ h₂,
      fun h ↦ by cases h; exact ⟨_, ‹_›, _, ‹_›, rfl⟩⟩
  | lambdaIota x ψ y φ ih₁ ih₂ =>
    simp only [allObjRepls, List.mem_flatMap, List.mem_map, ih₁, ih₂]
    exact ⟨by rintro ⟨_, h₁, _, h₂, rfl⟩; exact .lambdaIota x y h₁ h₂,
      fun h ↦ by cases h; exact ⟨_, ‹_›, _, ‹_›, rfl⟩⟩
  | atAtom ξ φ ih =>
    simp only [allObjRepls, List.mem_map, ih]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact .atAtom ξ h, fun h ↦ by cases h; exact ⟨_, ‹_›, rfl⟩⟩
  | atIota x θ φ ih₁ ih₂ =>
    simp only [allObjRepls, List.mem_flatMap, List.mem_map, ih₁, ih₂]
    exact ⟨by rintro ⟨_, h₁, _, h₂, rfl⟩; exact .atIota x h₁ h₂,
      fun h ↦ by cases h; exact ⟨_, ‹_›, _, ‹_›, rfl⟩⟩
  | down x φ ih =>
    simp only [allObjRepls, List.mem_map, ih]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact .down x h, fun h ↦ by cases h; exact ⟨_, ‹_›, rfl⟩⟩

lemma isObjRepl_refl (src tgt : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    IsObjRepl src tgt φ φ := by
  induction φ with
  | bot => exact .bot
  | pred P _ => exact .pred P fun _ ↦ .inl rfl
  | eq _ _ => exact .eq (.inl rfl) (.inl rfl)
  | tenseAtom ξ => exact .tenseAtom ξ
  | tenseIota x _ ih => exact .tenseIota x ih
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | future _ ih => exact .future ih
  | past _ ih => exact .past ih
  | ex x _ ih => exact .ex x ih
  | lambdaAtom x _ _ ih => exact .lambdaAtom x ih (.inl rfl)
  | lambdaIota x _ y _ ih₁ ih₂ => exact .lambdaIota x y ih₁ ih₂
  | atAtom ξ _ ih => exact .atAtom ξ ih
  | atIota x _ _ ih₁ ih₂ => exact .atIota x ih₁ ih₂
  | down x _ ih => exact .down x ih

lemma isObjRepl_replaceObjAtom [DecidableEq Cons] (src tgt : ObjAtom Cons)
    (φ : Form Pred Cons Nom) :
    IsObjRepl src tgt φ (φ.replaceObjAtom src tgt) := by
  have hAt : ∀ a : ObjAtom Cons,
      a.replace src tgt = a ∨ (a = src ∧ a.replace src tgt = tgt) := fun a ↦ by
    by_cases h : a = src
    · subst h; exact .inr ⟨rfl, ObjAtom.replace_self _ _⟩
    · exact .inl (ObjAtom.replace_of_ne h)
  induction φ with
  | bot => rw [replaceObjAtom_bot]; exact .bot
  | pred P args => rw [replaceObjAtom_pred]; exact .pred P fun i ↦ hAt (args i)
  | eq η₁ η₂ => rw [replaceObjAtom_eq]; exact .eq (hAt η₁) (hAt η₂)
  | tenseAtom ξ => rw [replaceObjAtom_tenseAtom]; exact .tenseAtom ξ
  | tenseIota x _ ih => rw [replaceObjAtom_tenseIota]; exact .tenseIota x ih
  | neg _ ih => rw [replaceObjAtom_neg]; exact .neg ih
  | and _ _ ih₁ ih₂ => rw [replaceObjAtom_and]; exact .and ih₁ ih₂
  | future _ ih => rw [replaceObjAtom_future]; exact .future ih
  | past _ ih => rw [replaceObjAtom_past]; exact .past ih
  | ex x _ ih => rw [replaceObjAtom_ex]; exact .ex x ih
  | lambdaAtom x _ η ih => rw [replaceObjAtom_lambdaAtom]; exact .lambdaAtom x ih (hAt η)
  | lambdaIota x _ y _ ih₁ ih₂ => rw [replaceObjAtom_lambdaIota]; exact .lambdaIota x y ih₁ ih₂
  | atAtom ξ _ ih => rw [replaceObjAtom_atAtom]; exact .atAtom ξ ih
  | atIota x _ _ ih₁ ih₂ => rw [replaceObjAtom_atIota]; exact .atIota x ih₁ ih₂
  | down x _ ih => rw [replaceObjAtom_down]; exact .down x ih

lemma IsObjRepl.size_eq {src tgt : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : IsObjRepl src tgt φ φ') : φ'.size = φ.size := by
  induction h with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma IsObjRepl.freeBVars_eq {src tgt : ObjAtom Cons}
    (hsrc : src.isFreeOrCons = true) (htgt : tgt.isFreeOrCons = true)
    {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') :
    φ'.freeBVars = φ.freeBVars := by
  have hAt : ∀ a a' : ObjAtom Cons, a' = a ∨ (a = src ∧ a' = tgt) → a'.bvarSet = a.bvarSet := by
    intro a a' h'
    rcases h' with rfl | ⟨rfl, rfl⟩
    · rfl
    · cases a <;> cases a' <;> simp at hsrc htgt ⊢
  induction h with
  | bot | tenseAtom _ => rfl
  | pred _ hargs =>
    ext z; simp only [freeBVars_pred, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hAt _ _ (hargs i)).symm ▸ hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (hAt _ _ (hargs i)) ▸ hi⟩⟩
  | eq h₁ h₂ => simp [hAt _ _ h₁, hAt _ _ h₂]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lambdaAtom _ _ hη ih => simp [ih, hAt _ _ hη]

lemma IsObjRepl.freeTVars_eq {src tgt : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : IsObjRepl src tgt φ φ') : φ'.freeTVars = φ.freeTVars := by
  induction h with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | down _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih
  | lambdaAtom _ _ _ ih | atAtom _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma IsObjRepl.noFreeBinders {src tgt : ObjAtom Cons}
    (hsrc : src.isFreeOrCons = true) (htgt : tgt.isFreeOrCons = true)
    {φ φ' : Form Pred Cons Nom} (h : IsObjRepl src tgt φ φ') (hφ : φ.NoFreeBinders) :
    φ'.NoFreeBinders := by
  rw [noFreeBinders_iff] at hφ ⊢
  exact ⟨(h.freeBVars_eq hsrc htgt).trans hφ.1, h.freeTVars_eq.trans hφ.2⟩

end Form

end Papers.arxiv_2412_01484
