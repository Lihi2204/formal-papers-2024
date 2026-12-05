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

public import Papers.arxiv_2412_01484.Syntax

/-!
# Uniform Substitutions for $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$

This module defines uniform substitutions on formulas of
$\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$ and establishes structural complexity preservation
and free-variable closure needed for the Substitution Lemma, tableau soundness, completeness, and
Craig interpolation.

## Main declarations

- `Papers.arxiv_2412_01484.Form.substBVar`: uniform substitution of free occurrences of a bound
  object variable `x` with an `ObjAtom Cons`.
- `Papers.arxiv_2412_01484.Form.substTVar`: uniform substitution of free occurrences of a tense
  variable `x` with a `TenseAtom Nom`.
- `Papers.arxiv_2412_01484.Form.replaceObjAtom`: uniform replacement of an object atom `src` by
  `tgt`.
- `Papers.arxiv_2412_01484.Form.substNom`: uniform replacement of a nominal `j` by a
  `TenseAtom Nom`.

## Source correspondence

- `main.tex`: uniform
  substitution $\varphi[\eta_1/\eta_2]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

namespace Form

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-! ### Uniform Substitutions -/

/-- Substitute free occurrences of bound object variable `x` with `η : ObjAtom Cons`. -/
def substBVar (x : ℕ) (η : ObjAtom Cons) : Form Pred Cons Nom → Form Pred Cons Nom
  | .bot => .bot
  | .pred P args => .pred P (fun i ↦ (args i).substBVar x η)
  | .eq η₁ η₂ => .eq (η₁.substBVar x η) (η₂.substBVar x η)
  | .tenseAtom ξ => .tenseAtom ξ
  | .tenseIota z φ => .tenseIota z (φ.substBVar x η)
  | .neg φ => .neg (φ.substBVar x η)
  | .and φ ψ => .and (φ.substBVar x η) (ψ.substBVar x η)
  | .future φ => .future (φ.substBVar x η)
  | .past φ => .past (φ.substBVar x η)
  | .ex y φ => if y = x then .ex y φ else .ex y (φ.substBVar x η)
  | .lambdaAtom y ψ η' =>
    .lambdaAtom y (if y = x then ψ else ψ.substBVar x η) (η'.substBVar x η)
  | .lambdaIota y ψ z φ =>
    .lambdaIota y (if y = x then ψ else ψ.substBVar x η)
      z (if z = x then φ else φ.substBVar x η)
  | .atAtom ξ φ => .atAtom ξ (φ.substBVar x η)
  | .atIota z θ φ => .atIota z (θ.substBVar x η) (φ.substBVar x η)
  | .down z φ => .down z (φ.substBVar x η)

/-- Substitute free occurrences of tense variable `x` with `ξ : TenseAtom Nom`. -/
def substTVar (x : ℕ) (ξ : TenseAtom Nom) : Form Pred Cons Nom → Form Pred Cons Nom
  | .bot => .bot
  | .pred P args => .pred P args
  | .eq η₁ η₂ => .eq η₁ η₂
  | .tenseAtom ξ' => .tenseAtom (ξ'.substTVar x ξ)
  | .tenseIota y φ => if y = x then .tenseIota y φ else .tenseIota y (φ.substTVar x ξ)
  | .neg φ => .neg (φ.substTVar x ξ)
  | .and φ ψ => .and (φ.substTVar x ξ) (ψ.substTVar x ξ)
  | .future φ => .future (φ.substTVar x ξ)
  | .past φ => .past (φ.substTVar x ξ)
  | .ex y φ => .ex y (φ.substTVar x ξ)
  | .lambdaAtom y ψ η => .lambdaAtom y (ψ.substTVar x ξ) η
  | .lambdaIota y ψ z φ => .lambdaIota y (ψ.substTVar x ξ) z (φ.substTVar x ξ)
  | .atAtom ξ' φ => .atAtom (ξ'.substTVar x ξ) (φ.substTVar x ξ)
  | .atIota y θ φ =>
    .atIota y (if y = x then θ else θ.substTVar x ξ) (φ.substTVar x ξ)
  | .down y φ => if y = x then .down y φ else .down y (φ.substTVar x ξ)

/-- Uniformly replace atomic object expression `src` with `tgt` throughout a formula. -/
def replaceObjAtom [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    Form Pred Cons Nom → Form Pred Cons Nom
  | .bot => .bot
  | .pred P args => .pred P (fun i ↦ (args i).replace src tgt)
  | .eq η₁ η₂ => .eq (η₁.replace src tgt) (η₂.replace src tgt)
  | .tenseAtom ξ => .tenseAtom ξ
  | .tenseIota x φ => .tenseIota x (φ.replaceObjAtom src tgt)
  | .neg φ => .neg (φ.replaceObjAtom src tgt)
  | .and φ ψ => .and (φ.replaceObjAtom src tgt) (ψ.replaceObjAtom src tgt)
  | .future φ => .future (φ.replaceObjAtom src tgt)
  | .past φ => .past (φ.replaceObjAtom src tgt)
  | .ex x φ => .ex x (φ.replaceObjAtom src tgt)
  | .lambdaAtom x ψ η => .lambdaAtom x (ψ.replaceObjAtom src tgt) (η.replace src tgt)
  | .lambdaIota x ψ y φ =>
    .lambdaIota x (ψ.replaceObjAtom src tgt) y (φ.replaceObjAtom src tgt)
  | .atAtom ξ φ => .atAtom ξ (φ.replaceObjAtom src tgt)
  | .atIota x θ φ => .atIota x (θ.replaceObjAtom src tgt) (φ.replaceObjAtom src tgt)
  | .down x φ => .down x (φ.replaceObjAtom src tgt)

/-- Uniformly replace nominal `j` with `ξ : TenseAtom Nom` throughout a formula. -/
def substNom [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom) :
    Form Pred Cons Nom → Form Pred Cons Nom
  | .bot => .bot
  | .pred P args => .pred P args
  | .eq η₁ η₂ => .eq η₁ η₂
  | .tenseAtom ξ' => .tenseAtom (ξ'.substNom j ξ)
  | .tenseIota x φ => .tenseIota x (φ.substNom j ξ)
  | .neg φ => .neg (φ.substNom j ξ)
  | .and φ ψ => .and (φ.substNom j ξ) (ψ.substNom j ξ)
  | .future φ => .future (φ.substNom j ξ)
  | .past φ => .past (φ.substNom j ξ)
  | .ex x φ => .ex x (φ.substNom j ξ)
  | .lambdaAtom x ψ η => .lambdaAtom x (ψ.substNom j ξ) η
  | .lambdaIota x ψ y φ => .lambdaIota x (ψ.substNom j ξ) y (φ.substNom j ξ)
  | .atAtom ξ' φ => .atAtom (ξ'.substNom j ξ) (φ.substNom j ξ)
  | .atIota x θ φ => .atIota x (θ.substNom j ξ) (φ.substNom j ξ)
  | .down x φ => .down x (φ.substNom j ξ)

section SubstSimp

variable (x y z : ℕ) (η η' η₁ η₂ : ObjAtom Cons) (ξ ξ' : TenseAtom Nom)
  (θ φ ψ : Form Pred Cons Nom)

@[simp] lemma substBVar_bot : (bot : Form Pred Cons Nom).substBVar x η = .bot := by rfl
@[simp] lemma substBVar_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).substBVar x η =
      .pred P (fun i ↦ (args i).substBVar x η) := by rfl
@[simp] lemma substBVar_eq :
    (eq η₁ η₂ : Form Pred Cons Nom).substBVar x η =
      .eq (η₁.substBVar x η) (η₂.substBVar x η) := by rfl
@[simp] lemma substBVar_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).substBVar x η =
    .tenseAtom ξ := by rfl
@[simp] lemma substBVar_tenseIota :
    (tenseIota z φ).substBVar x η = .tenseIota z (φ.substBVar x η) := by rfl
@[simp] lemma substBVar_neg : (neg φ).substBVar x η = .neg (φ.substBVar x η) := by rfl
@[simp] lemma substBVar_and :
    (and φ ψ).substBVar x η = .and (φ.substBVar x η) (ψ.substBVar x η) := by rfl
@[simp] lemma substBVar_future : (future φ).substBVar x η = .future (φ.substBVar x η) := by rfl
@[simp] lemma substBVar_past : (past φ).substBVar x η = .past (φ.substBVar x η) := by rfl
@[simp] lemma substBVar_ex :
    (ex y φ).substBVar x η = if y = x then .ex y φ else .ex y (φ.substBVar x η) := by rfl
@[simp] lemma substBVar_lambdaAtom :
    (lambdaAtom y ψ η').substBVar x η =
      .lambdaAtom y (if y = x then ψ else ψ.substBVar x η) (η'.substBVar x η) := by rfl
@[simp] lemma substBVar_lambdaIota :
    (lambdaIota y ψ z φ).substBVar x η =
      .lambdaIota y (if y = x then ψ else ψ.substBVar x η)
        z (if z = x then φ else φ.substBVar x η) := by rfl
@[simp] lemma substBVar_atAtom :
    (atAtom ξ φ).substBVar x η = .atAtom ξ (φ.substBVar x η) := by rfl
@[simp] lemma substBVar_atIota :
    (atIota z θ φ).substBVar x η = .atIota z (θ.substBVar x η) (φ.substBVar x η) := by rfl
@[simp] lemma substBVar_down : (down z φ).substBVar x η = .down z (φ.substBVar x η) := by rfl

@[simp] lemma substTVar_bot : (bot : Form Pred Cons Nom).substTVar x ξ = .bot := by rfl
@[simp] lemma substTVar_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).substTVar x ξ = .pred P args := by rfl
@[simp] lemma substTVar_eq : (eq η₁ η₂ : Form Pred Cons Nom).substTVar x ξ = .eq η₁ η₂ := by rfl
@[simp] lemma substTVar_tenseAtom :
    (tenseAtom ξ' : Form Pred Cons Nom).substTVar x ξ = .tenseAtom (ξ'.substTVar x ξ) := by rfl
@[simp] lemma substTVar_tenseIota :
    (tenseIota y φ).substTVar x ξ =
      if y = x then .tenseIota y φ else .tenseIota y (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_neg : (neg φ).substTVar x ξ = .neg (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_and :
    (and φ ψ).substTVar x ξ = .and (φ.substTVar x ξ) (ψ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_future : (future φ).substTVar x ξ = .future (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_past : (past φ).substTVar x ξ = .past (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_ex : (ex y φ).substTVar x ξ = .ex y (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_lambdaAtom :
    (lambdaAtom y ψ η).substTVar x ξ = .lambdaAtom y (ψ.substTVar x ξ) η := by rfl
@[simp] lemma substTVar_lambdaIota :
    (lambdaIota y ψ z φ).substTVar x ξ =
      .lambdaIota y (ψ.substTVar x ξ) z (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_atAtom :
    (atAtom ξ' φ).substTVar x ξ = .atAtom (ξ'.substTVar x ξ) (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_atIota :
    (atIota y θ φ).substTVar x ξ =
      .atIota y (if y = x then θ else θ.substTVar x ξ) (φ.substTVar x ξ) := by rfl
@[simp] lemma substTVar_down :
    (down y φ).substTVar x ξ = if y = x then .down y φ else .down y (φ.substTVar x ξ) := by rfl

@[simp] lemma replaceObjAtom_bot [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (bot : Form Pred Cons Nom).replaceObjAtom src tgt = .bot := by rfl
@[simp] lemma replaceObjAtom_pred [DecidableEq Cons] (src tgt : ObjAtom Cons)
    {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).replaceObjAtom src tgt =
      .pred P (fun i ↦ (args i).replace src tgt) := by rfl
@[simp] lemma replaceObjAtom_eq [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (eq η₁ η₂ : Form Pred Cons Nom).replaceObjAtom src tgt =
      .eq (η₁.replace src tgt) (η₂.replace src tgt) := by rfl
@[simp] lemma replaceObjAtom_tenseAtom [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (tenseAtom ξ : Form Pred Cons Nom).replaceObjAtom src tgt = .tenseAtom ξ := by rfl
@[simp] lemma replaceObjAtom_tenseIota [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (tenseIota x φ).replaceObjAtom src tgt = .tenseIota x (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_neg [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (neg φ).replaceObjAtom src tgt = .neg (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_and [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (and φ ψ).replaceObjAtom src tgt =
      .and (φ.replaceObjAtom src tgt) (ψ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_future [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (future φ).replaceObjAtom src tgt = .future (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_past [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (past φ).replaceObjAtom src tgt = .past (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_ex [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (ex x φ).replaceObjAtom src tgt = .ex x (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_lambdaAtom [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (lambdaAtom x ψ η).replaceObjAtom src tgt =
      .lambdaAtom x (ψ.replaceObjAtom src tgt) (η.replace src tgt) := by rfl
@[simp] lemma replaceObjAtom_lambdaIota [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (lambdaIota x ψ y φ).replaceObjAtom src tgt =
      .lambdaIota x (ψ.replaceObjAtom src tgt) y (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_atAtom [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (atAtom ξ φ).replaceObjAtom src tgt = .atAtom ξ (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_atIota [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (atIota x θ φ).replaceObjAtom src tgt =
      .atIota x (θ.replaceObjAtom src tgt) (φ.replaceObjAtom src tgt) := by rfl
@[simp] lemma replaceObjAtom_down [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    (down x φ).replaceObjAtom src tgt = .down x (φ.replaceObjAtom src tgt) := by rfl

@[simp] lemma substNom_bot [DecidableEq Nom] (j : Nom) :
    (bot : Form Pred Cons Nom).substNom j ξ = .bot := by rfl
@[simp] lemma substNom_pred [DecidableEq Nom] (j : Nom) {n : ℕ} (P : Pred n)
    (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).substNom j ξ = .pred P args := by rfl
@[simp] lemma substNom_eq [DecidableEq Nom] (j : Nom) :
    (eq η₁ η₂ : Form Pred Cons Nom).substNom j ξ = .eq η₁ η₂ := by rfl
@[simp] lemma substNom_tenseAtom [DecidableEq Nom] (j : Nom) :
    (tenseAtom ξ' : Form Pred Cons Nom).substNom j ξ = .tenseAtom (ξ'.substNom j ξ) := by rfl
@[simp] lemma substNom_tenseIota [DecidableEq Nom] (j : Nom) :
    (tenseIota x φ).substNom j ξ = .tenseIota x (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_neg [DecidableEq Nom] (j : Nom) :
    (neg φ).substNom j ξ = .neg (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_and [DecidableEq Nom] (j : Nom) :
    (and φ ψ).substNom j ξ = .and (φ.substNom j ξ) (ψ.substNom j ξ) := by rfl
@[simp] lemma substNom_future [DecidableEq Nom] (j : Nom) :
    (future φ).substNom j ξ = .future (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_past [DecidableEq Nom] (j : Nom) :
    (past φ).substNom j ξ = .past (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_ex [DecidableEq Nom] (j : Nom) :
    (ex x φ).substNom j ξ = .ex x (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_lambdaAtom [DecidableEq Nom] (j : Nom) :
    (lambdaAtom x ψ η).substNom j ξ = .lambdaAtom x (ψ.substNom j ξ) η := by rfl
@[simp] lemma substNom_lambdaIota [DecidableEq Nom] (j : Nom) :
    (lambdaIota x ψ y φ).substNom j ξ = .lambdaIota x (ψ.substNom j ξ) y (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_atAtom [DecidableEq Nom] (j : Nom) :
    (atAtom ξ' φ).substNom j ξ = .atAtom (ξ'.substNom j ξ) (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_atIota [DecidableEq Nom] (j : Nom) :
    (atIota x θ φ).substNom j ξ = .atIota x (θ.substNom j ξ) (φ.substNom j ξ) := by rfl
@[simp] lemma substNom_down [DecidableEq Nom] (j : Nom) :
    (down x φ).substNom j ξ = .down x (φ.substNom j ξ) := by rfl

end SubstSimp

/-! ### Structural Size Preservation -/

@[simp]
lemma size_substBVar (x : ℕ) (η : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.substBVar x η).size = φ.size := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex y _ ih | lambdaAtom y _ _ ih => by_cases h : y = x <;> simp [h, ih]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x <;> simp [h₁, h₂, ih₁, ih₂]

@[simp]
lemma size_substTVar (x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).size = φ.size := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota y _ ih | down y _ ih => by_cases h : y = x <;> simp [h, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih | atAtom _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atIota y _ _ ih₁ ih₂ => by_cases h : y = x <;> simp [h, ih₁, ih₂]

@[simp]
lemma size_replaceObjAtom [DecidableEq Cons] (src tgt : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src tgt).size = φ.size := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
lemma size_substNom [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substNom j ξ).size = φ.size := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-! ### Atom Occurrence Helpers -/

private lemma bvarSet_substBVar_of_isFreeOrCons (x : ℕ) {η : ObjAtom Cons}
    (hη : η.isFreeOrCons = true) (a : ObjAtom Cons) :
    (a.substBVar x η).bvarSet = a.bvarSet \ {x} := by
  cases a with
  | fvar _ | cons _ => simp
  | bvar y =>
    by_cases hy : y = x
    · subst hy
      cases η with
      | fvar _ | cons _ => simp
      | bvar _ => simp at hη
    · ext z; simp only [ObjAtom.substBVar_bvar_of_ne hy, ObjAtom.bvarSet_bvar,
        Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ ⟨hz, fun hzx ↦ hy (hz.symm.trans hzx)⟩, fun h ↦ h.1⟩

private lemma bvarSet_replace_of_isFreeOrCons [DecidableEq Cons] {src tgt : ObjAtom Cons}
    (hsrc : src.isFreeOrCons = true) (htgt : tgt.isFreeOrCons = true) (a : ObjAtom Cons) :
    (a.replace src tgt).bvarSet = a.bvarSet := by
  by_cases h : a = src
  · subst h
    cases a with
    | fvar _ | cons _ =>
      cases tgt with
      | fvar _ | cons _ => simp
      | bvar _ => simp at htgt
    | bvar _ => simp at hsrc
  · simp [ObjAtom.replace_of_ne h]

private lemma bvarSet_replace_bvar [DecidableEq Cons] (src : ObjAtom Cons) (x : ℕ)
    (a : ObjAtom Cons) :
    (a.replace src (.bvar x)).bvarSet ⊆ insert x a.bvarSet := by
  by_cases h : a = src
  · subst h; simp
  · simp [h, Set.subset_insert]

private lemma tvarSet_substTVar_of_empty (x : ℕ) {ξ : TenseAtom Nom} (hξ : ξ.tvarSet = ∅)
    (a : TenseAtom Nom) :
    (a.substTVar x ξ).tvarSet = a.tvarSet \ {x} := by
  cases a with
  | nom _ => simp
  | tvar y =>
    by_cases hy : y = x
    · subst hy; simp [hξ]
    · ext z; simp only [TenseAtom.substTVar_tvar_of_ne hy, TenseAtom.tvarSet_tvar,
        Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ ⟨hz, fun hzx ↦ hy (hz.symm.trans hzx)⟩, fun h ↦ h.1⟩

private lemma tvarSet_substNom_subset [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom)
    (a : TenseAtom Nom) :
    (a.substNom j ξ).tvarSet ⊆ a.tvarSet ∪ ξ.tvarSet := by
  cases a with
  | tvar _ => simp
  | nom k => by_cases hk : k = j <;> simp [hk]

private lemma tvarSet_substNom_of_empty [DecidableEq Nom] (j : Nom) {ξ : TenseAtom Nom}
    (hξ : ξ.tvarSet = ∅) (a : TenseAtom Nom) :
    (a.substNom j ξ).tvarSet = a.tvarSet := by
  cases a with
  | tvar _ => simp
  | nom k => by_cases hk : k = j <;> simp [hk, hξ]

/-! ### Free Variable and Occurrence Preservation -/

lemma freeBVars_substBVar (x : ℕ) {η : ObjAtom Cons} (hη : η.isFreeOrCons = true)
    (φ : Form Pred Cons Nom) :
    (φ.substBVar x η).freeBVars = φ.freeBVars \ {x} := by
  have hAt := bvarSet_substBVar_of_isFreeOrCons x hη
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args =>
    ext z; simp only [substBVar_pred, freeBVars_pred, Set.mem_iUnion, Set.mem_sdiff, hAt]
    exact ⟨fun ⟨i, hi, hzx⟩ ↦ ⟨⟨i, hi⟩, hzx⟩, fun ⟨⟨i, hi⟩, hzx⟩ ↦ ⟨i, hi, hzx⟩⟩
  | eq η₁ η₂ =>
    ext z; simp only [substBVar_eq, freeBVars_eq, Set.mem_union, Set.mem_sdiff, hAt]; tauto
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ =>
    ext z; simp only [substBVar_and, freeBVars_and, Set.mem_union, Set.mem_sdiff, ih₁, ih₂]; tauto
  | atIota _ _ _ ih₁ ih₂ =>
    ext z; simp only [substBVar_atIota, freeBVars_atIota, Set.mem_union, Set.mem_sdiff, ih₁, ih₂]
    tauto
  | ex y _ ih =>
    by_cases h : y = x
    · subst h; ext z; simp
    · ext z; simp [h, ih]; tauto
  | lambdaAtom y _ _ ih =>
    by_cases h : y = x
    · subst h; ext z; simp [hAt]; tauto
    · ext z; simp [h, ih, hAt]; tauto
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x
    · subst h₁ h₂; ext w; simp
    · subst h₁; ext w; simp [h₂, ih₂]; tauto
    · subst h₂; ext w; simp [h₁, ih₁]; tauto
    · ext w; simp [h₁, h₂, ih₁, ih₂]; tauto

lemma freeTVars_substBVar (x : ℕ) (η : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    (φ.substBVar x η).freeTVars = φ.freeTVars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex y _ ih | lambdaAtom y _ _ ih => by_cases h : y = x <;> simp [h, ih]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x <;> simp [h₁, h₂, ih₁, ih₂]

lemma freeTVars_substTVar (x : ℕ) {ξ : TenseAtom Nom} (hξ : ξ.tvarSet = ∅)
    (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).freeTVars = φ.freeTVars \ {x} := by
  have hAt := tvarSet_substTVar_of_empty x hξ
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom _ => simp [hAt]
  | tenseIota y _ ih | down y _ ih =>
    by_cases h : y = x
    · subst h; ext z; simp
    · ext z; simp [h, ih]; tauto
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ =>
    ext z; simp only [substTVar_and, freeTVars_and, Set.mem_union, Set.mem_sdiff, ih₁, ih₂]; tauto
  | lambdaIota _ _ _ _ ih₁ ih₂ =>
    ext z
    simp only [substTVar_lambdaIota, freeTVars_lambdaIota, Set.mem_union, Set.mem_sdiff, ih₁, ih₂]
    tauto
  | atAtom _ _ ih =>
    ext z; simp only [substTVar_atAtom, freeTVars_atAtom, Set.mem_union, Set.mem_sdiff, hAt, ih]
    tauto
  | atIota y _ _ ih₁ ih₂ =>
    by_cases h : y = x
    · subst h; ext z; simp [ih₂]; tauto
    · ext z; simp [h, ih₁, ih₂]; tauto

lemma freeBVars_substTVar (x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    (φ.substTVar x ξ).freeBVars = φ.freeBVars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota y _ ih | down y _ ih => by_cases h : y = x <;> simp [h, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih | atAtom _ _ ih =>
    simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atIota y _ _ ih₁ ih₂ => by_cases h : y = x <;> simp [h, ih₁, ih₂]

lemma freeBVars_replaceObjAtom [DecidableEq Cons] {src tgt : ObjAtom Cons}
    (hsrc : src.isFreeOrCons = true) (htgt : tgt.isFreeOrCons = true)
    (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src tgt).freeBVars = φ.freeBVars := by
  have hAt := bvarSet_replace_of_isFreeOrCons hsrc htgt
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ _ | eq _ _ => simp [hAt]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lambdaAtom _ _ _ ih => simp [ih, hAt]

lemma freeTVars_replaceObjAtom [DecidableEq Cons] (src tgt : ObjAtom Cons)
    (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src tgt).freeTVars = φ.freeTVars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | down _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih
  | lambdaAtom _ _ _ ih | atAtom _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma freeBVars_substNom [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom)
    (φ : Form Pred Cons Nom) :
    (φ.substNom j ξ).freeBVars = φ.freeBVars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma freeTVars_substNom_of_empty [DecidableEq Nom] (j : Nom) {ξ : TenseAtom Nom}
    (hξ : ξ.tvarSet = ∅) (φ : Form Pred Cons Nom) :
    (φ.substNom j ξ).freeTVars = φ.freeTVars := by
  have hAt := tvarSet_substNom_of_empty j hξ
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom _ => simp [hAt]
  | tenseIota _ _ ih | down _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih
  | lambdaAtom _ _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | atAtom _ _ ih => simp [hAt, ih]

private lemma sdiff_singleton_insert_subset (x y : ℕ) {A B : Set ℕ} (h : A ⊆ insert x B) :
    A \ {y} ⊆ insert x (B \ {y}) := by
  intro z hz
  rcases h hz.1 with rfl | hb
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨hb, hz.2⟩

lemma freeBVars_replaceObjAtom_bvar_subset [DecidableEq Cons] (src : ObjAtom Cons) (x : ℕ)
    (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src (.bvar x)).freeBVars ⊆ insert x φ.freeBVars := by
  have hAt := bvarSet_replace_bvar src x
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args =>
    simp only [replaceObjAtom_pred, freeBVars_pred]
    exact Set.iUnion_subset fun i ↦ (hAt (args i)).trans
      (Set.insert_subset_insert (Set.subset_iUnion (fun k ↦ (args k).bvarSet) i))
  | eq η₁ η₂ =>
    simp only [replaceObjAtom_eq, freeBVars_eq]
    exact Set.union_subset ((hAt η₁).trans (Set.insert_subset_insert Set.subset_union_left))
      ((hAt η₂).trans (Set.insert_subset_insert Set.subset_union_right))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simpa using ih
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [replaceObjAtom_and, replaceObjAtom_atIota, freeBVars_and, freeBVars_atIota]
    exact Set.union_subset (ih₁.trans (Set.insert_subset_insert Set.subset_union_left))
      (ih₂.trans (Set.insert_subset_insert Set.subset_union_right))
  | ex y _ ih =>
    simp only [replaceObjAtom_ex, freeBVars_ex]; exact sdiff_singleton_insert_subset x y ih
  | lambdaAtom y _ η ih =>
    simp only [replaceObjAtom_lambdaAtom, freeBVars_lambdaAtom]
    exact Set.union_subset ((sdiff_singleton_insert_subset x y ih).trans
      (Set.insert_subset_insert Set.subset_union_left))
      ((hAt η).trans (Set.insert_subset_insert Set.subset_union_right))
  | lambdaIota y _ w _ ih₁ ih₂ =>
    simp only [replaceObjAtom_lambdaIota, freeBVars_lambdaIota]
    exact Set.union_subset ((sdiff_singleton_insert_subset x y ih₁).trans
      (Set.insert_subset_insert Set.subset_union_left))
      ((sdiff_singleton_insert_subset x w ih₂).trans
      (Set.insert_subset_insert Set.subset_union_right))

lemma freeTVars_substNom_tvar_subset [DecidableEq Nom] (j : Nom) (x : ℕ)
    (φ : Form Pred Cons Nom) :
    (φ.substNom j (.tvar x)).freeTVars ⊆ insert x φ.freeTVars := by
  have hAt : ∀ a : TenseAtom Nom, (a.substNom j (.tvar x)).tvarSet ⊆ insert x a.tvarSet :=
    fun a ↦ (tvarSet_substNom_subset j (.tvar x) a).trans (by simp [Set.union_comm])
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom a => simpa using hAt a
  | tenseIota y _ ih | down y _ ih =>
    simp only [substNom_tenseIota, substNom_down, freeTVars_tenseIota, freeTVars_down]
    exact sdiff_singleton_insert_subset x y ih
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ =>
    simp only [substNom_and, substNom_lambdaIota, freeTVars_and, freeTVars_lambdaIota]
    exact Set.union_subset (ih₁.trans (Set.insert_subset_insert Set.subset_union_left))
      (ih₂.trans (Set.insert_subset_insert Set.subset_union_right))
  | atAtom a _ ih =>
    simp only [substNom_atAtom, freeTVars_atAtom]
    exact Set.union_subset ((hAt a).trans (Set.insert_subset_insert Set.subset_union_left))
      (ih.trans (Set.insert_subset_insert Set.subset_union_right))
  | atIota y _ _ ih₁ ih₂ =>
    simp only [substNom_atIota, freeTVars_atIota]
    exact Set.union_subset ((sdiff_singleton_insert_subset x y ih₁).trans
      (Set.insert_subset_insert Set.subset_union_left))
      (ih₂.trans (Set.insert_subset_insert Set.subset_union_right))

lemma allBVars_replaceObjAtom_bvar_subset [DecidableEq Cons] (src : ObjAtom Cons) (x : ℕ)
    (φ : Form Pred Cons Nom) :
    (φ.replaceObjAtom src (.bvar x)).allBVars ⊆ insert x φ.allBVars := by
  have hAt := bvarSet_replace_bvar src x
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args =>
    simp only [replaceObjAtom_pred, allBVars_pred]
    exact Set.iUnion_subset fun i ↦ (hAt (args i)).trans
      (Set.insert_subset_insert (Set.subset_iUnion (fun k ↦ (args k).bvarSet) i))
  | eq η₁ η₂ =>
    simp only [replaceObjAtom_eq, allBVars_eq]
    exact Set.union_subset ((hAt η₁).trans (Set.insert_subset_insert Set.subset_union_left))
      ((hAt η₂).trans (Set.insert_subset_insert Set.subset_union_right))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simpa using ih
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp only [replaceObjAtom_and, replaceObjAtom_atIota, allBVars_and, allBVars_atIota]
    exact Set.union_subset (ih₁.trans (Set.insert_subset_insert Set.subset_union_left))
      (ih₂.trans (Set.insert_subset_insert Set.subset_union_right))
  | ex y _ ih =>
    simp only [replaceObjAtom_ex, allBVars_ex]
    exact Set.insert_subset (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (ih.trans (Set.insert_subset_insert (Set.subset_insert _ _)))
  | lambdaAtom y _ η ih =>
    simp only [replaceObjAtom_lambdaAtom, allBVars_lambdaAtom]
    exact Set.insert_subset (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.union_subset
      (ih.trans (Set.insert_subset_insert
        (Set.subset_union_left.trans (Set.subset_insert _ _))))
      ((hAt η).trans (Set.insert_subset_insert
        (Set.subset_union_right.trans (Set.subset_insert _ _)))))
  | lambdaIota y _ w _ ih₁ ih₂ =>
    simp only [replaceObjAtom_lambdaIota, allBVars_lambdaIota]
    exact Set.insert_subset (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.insert_subset (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (Set.union_subset
          (ih₁.trans (Set.insert_subset_insert (Set.subset_union_left.trans
            ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))))
          (ih₂.trans (Set.insert_subset_insert (Set.subset_union_right.trans
            ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))))))

lemma allTVars_substNom_tvar_subset [DecidableEq Nom] (j : Nom) (x : ℕ)
    (φ : Form Pred Cons Nom) :
    (φ.substNom j (.tvar x)).allTVars ⊆ insert x φ.allTVars := by
  have hAt : ∀ a : TenseAtom Nom, (a.substNom j (.tvar x)).tvarSet ⊆ insert x a.tvarSet :=
    fun a ↦ (tvarSet_substNom_subset j (.tvar x) a).trans (by simp [Set.union_comm])
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom a => simpa using hAt a
  | tenseIota y _ ih | down y _ ih =>
    simp only [substNom_tenseIota, substNom_down, allTVars_tenseIota, allTVars_down]
    exact Set.insert_subset (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (ih.trans (Set.insert_subset_insert (Set.subset_insert _ _)))
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ =>
    simp only [substNom_and, substNom_lambdaIota, allTVars_and, allTVars_lambdaIota]
    exact Set.union_subset (ih₁.trans (Set.insert_subset_insert Set.subset_union_left))
      (ih₂.trans (Set.insert_subset_insert Set.subset_union_right))
  | atAtom a _ ih =>
    simp only [substNom_atAtom, allTVars_atAtom]
    exact Set.union_subset ((hAt a).trans (Set.insert_subset_insert Set.subset_union_left))
      (ih.trans (Set.insert_subset_insert Set.subset_union_right))
  | atIota y _ _ ih₁ ih₂ =>
    simp only [substNom_atIota, allTVars_atIota]
    exact Set.insert_subset (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.union_subset
        (ih₁.trans (Set.insert_subset_insert
          (Set.subset_union_left.trans (Set.subset_insert _ _))))
        (ih₂.trans (Set.insert_subset_insert
          (Set.subset_union_right.trans (Set.subset_insert _ _)))))

lemma NoFreeBinders.substBVar {x : ℕ} {η : ObjAtom Cons} {φ : Form Pred Cons Nom}
    (hη : η.isFreeOrCons = true) (hφ : φ.freeBVars ⊆ {x}) (ht : φ.freeTVars = ∅) :
    (φ.substBVar x η).NoFreeBinders := by
  rw [noFreeBinders_iff]
  exact ⟨(freeBVars_substBVar x hη φ).trans (Set.sdiff_eq_empty.mpr hφ),
    (freeTVars_substBVar x η φ).trans ht⟩

lemma NoFreeBinders.substTVar {x : ℕ} {ξ : TenseAtom Nom} {φ : Form Pred Cons Nom}
    (hξ : ξ.tvarSet = ∅) (hb : φ.freeBVars = ∅) (ht : φ.freeTVars ⊆ {x}) :
    (φ.substTVar x ξ).NoFreeBinders := by
  rw [noFreeBinders_iff]
  exact ⟨(freeBVars_substTVar x ξ φ).trans hb,
    (freeTVars_substTVar x hξ φ).trans (Set.sdiff_eq_empty.mpr ht)⟩

lemma NoFreeBinders.replaceObjAtom [DecidableEq Cons] {src tgt : ObjAtom Cons}
    (hsrc : src.isFreeOrCons = true) (htgt : tgt.isFreeOrCons = true)
    {φ : Form Pred Cons Nom} (hφ : φ.NoFreeBinders) :
    (φ.replaceObjAtom src tgt).NoFreeBinders := by
  rw [noFreeBinders_iff] at hφ ⊢
  exact ⟨(freeBVars_replaceObjAtom hsrc htgt φ).trans hφ.1,
    (freeTVars_replaceObjAtom src tgt φ).trans hφ.2⟩

lemma NoFreeBinders.substNom [DecidableEq Nom] {j : Nom} {ξ : TenseAtom Nom}
    (hξ : ξ.tvarSet = ∅) {φ : Form Pred Cons Nom} (hφ : φ.NoFreeBinders) :
    (φ.substNom j ξ).NoFreeBinders := by
  rw [noFreeBinders_iff] at hφ ⊢
  exact ⟨(freeBVars_substNom j ξ φ).trans hφ.1,
    (freeTVars_substNom_of_empty j hξ φ).trans hφ.2⟩

end Form

end Papers.arxiv_2412_01484
