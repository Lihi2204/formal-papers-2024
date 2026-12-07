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
public import Mathlib.Basic.Rel

/-!
# Semantics of $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$

This module formalizes tense first-order frames (using `SetRel` from `Mathlib.Basic.Rel`),
constant-domain models, assignments, Tarskian/hybrid satisfaction, validity, satisfiability,
global and local entailment, and state-independence for
$\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$.

## Main declarations

- `Papers.arxiv_2412_01484.TenseFrame`, `Papers.arxiv_2412_01484.TenseModel`,
  `Papers.arxiv_2412_01484.Assignment`: frames, rigid-constant constant-domain models, and
  variable assignments.
- `Papers.arxiv_2412_01484.evalObjAtom`, `Papers.arxiv_2412_01484.evalTenseAtom`: evaluation
  of atomic object and temporal expressions.
- `Papers.arxiv_2412_01484.Sat`, `Papers.arxiv_2412_01484.Valid`,
  `Papers.arxiv_2412_01484.Satisfiable`, `Papers.arxiv_2412_01484.SetSatisfiable`:
  satisfaction, validity, and satisfiability.
- `Papers.arxiv_2412_01484.GlobalEntails`, `Papers.arxiv_2412_01484.LocalEntails`:
  global and local semantic consequence.

## Source correspondence

- `main.tex`: frames, models,
  assignments, satisfaction clauses, validity, and entailment.

## Formalization Notes

None for the semantic definitions.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂ u₃ u₄

/-! ### Frames, Models, and Assignments -/

/-- A tense first-order frame $\mathcal{F} = (\mathcal{T}, \prec, \mathcal{D})$ with non-empty
sets of time instances and objects and temporal precedence `prec : SetRel Time Time`. -/
structure TenseFrame : Type (max (u₁ + 1) (u₂ + 1)) where
  /-- Universe of time instances $\mathcal{T}$. -/
  Time : Type u₁
  /-- Temporal precedence relation $\prec \subseteq \mathcal{T} \times \mathcal{T}$. -/
  prec : SetRel Time Time
  /-- Constant object domain $\mathcal{D}$. -/
  Obj : Type u₂
  /-- Nonemptiness of the temporal universe. -/
  nonemptyTime : Nonempty Time
  /-- Nonemptiness of the object domain. -/
  nonemptyObj : Nonempty Obj

namespace TenseFrame

/-- Universe-lift a `TenseFrame` to `Type (max u₁ u₃)` and `Type (max u₂ u₄)`. -/
@[expose] def ulift (F : TenseFrame.{u₁, u₂}) : TenseFrame.{max u₁ u₃, max u₂ u₄} where
  Time := ULift.{u₃} F.Time
  prec := {p | (p.1.down, p.2.down) ∈ F.prec}
  Obj := ULift.{u₄} F.Obj
  nonemptyTime := ⟨ULift.up F.nonemptyTime.some⟩
  nonemptyObj := ⟨ULift.up F.nonemptyObj.some⟩

/-- Equational form of the lifted time universe of `F.ulift`. -/
@[simp]
lemma ulift_time (F : TenseFrame.{u₁, u₂}) :
    (F.ulift.{u₁, u₂, u₃, u₄}).Time = ULift.{u₃} F.Time := rfl

/-- Equational form of the lifted object universe of `F.ulift`. -/
@[simp]
lemma ulift_obj (F : TenseFrame.{u₁, u₂}) :
    (F.ulift.{u₁, u₂, u₃, u₄}).Obj = ULift.{u₄} F.Obj := rfl

@[simp]
lemma mem_ulift_prec (F : TenseFrame.{u₁, u₂})
    (p : (F.ulift.{u₁, u₂, u₃, u₄}).Time × (F.ulift.{u₁, u₂, u₃, u₄}).Time) :
    p ∈ (F.ulift.{u₁, u₂, u₃, u₄}).prec ↔ (p.1.down, p.2.down) ∈ F.prec := by rfl

end TenseFrame

/-- A constant-domain tense first-order model $\mathcal{M} = (\mathcal{F}, \mathcal{I})$ with
rigid nominals and individual constants and time-dependent predicate extensions. -/
structure TenseModel (Pred : ℕ → Type u) (Cons : Type v) (Nom : Type w) :
    Type (max u v w (u₁ + 1) (u₂ + 1)) where
  /-- Underlying tense frame. -/
  frame : TenseFrame.{u₁, u₂}
  /-- Rigid nominal interpretation $\mathcal{I} : \mathsf{NOM} \to \mathcal{T}$. -/
  interpNom : Nom → frame.Time
  /-- Rigid individual constant interpretation $\mathcal{I} : \mathsf{CONS} \to \mathcal{D}$. -/
  interpCons : Cons → frame.Obj
  /-- Time-indexed predicate extension $\mathcal{I}(P, t) \subseteq \mathcal{D}^n$. -/
  interpPred : ∀ {n : ℕ}, Pred n → frame.Time → Set (Fin n → frame.Obj)

/-- Variable assignment $\mathcal{v}$ mapping `TVAR` to `F.Time` and `FVAR`/`BVAR` to `F.Obj`. -/
@[ext]
structure Assignment (F : TenseFrame.{u₁, u₂}) : Type (max u₁ u₂) where
  /-- Assignment on tense variables `TVAR`. -/
  tvarVal : ℕ → F.Time
  /-- Assignment on free object variables `FVAR`. -/
  fvarVal : ℕ → F.Obj
  /-- Assignment on bound object variables `BVAR`. -/
  bvarVal : ℕ → F.Obj

namespace Assignment

variable {F : TenseFrame.{u₁, u₂}}

/-- Default constant assignment obtained from frame nonemptiness. -/
noncomputable def default (F : TenseFrame.{u₁, u₂}) : Assignment F where
  tvarVal _ := F.nonemptyTime.some
  fvarVal _ := F.nonemptyObj.some
  bvarVal _ := F.nonemptyObj.some

/-- Update bound object variable `x` to `o` in assignment `v`. -/
def updateBVar (v : Assignment F) (x : ℕ) (o : F.Obj) : Assignment F where
  tvarVal := v.tvarVal
  fvarVal := v.fvarVal
  bvarVal y := if y = x then o else v.bvarVal y

/-- Update free object variable `a` to `o` in assignment `v`. -/
def updateFVar (v : Assignment F) (a : ℕ) (o : F.Obj) : Assignment F where
  tvarVal := v.tvarVal
  fvarVal b := if b = a then o else v.fvarVal b
  bvarVal := v.bvarVal

/-- Update tense variable `x` to `t` in assignment `v`. -/
def updateTVar (v : Assignment F) (x : ℕ) (t : F.Time) : Assignment F where
  tvarVal y := if y = x then t else v.tvarVal y
  fvarVal := v.fvarVal
  bvarVal := v.bvarVal

@[simp] lemma updateBVar_tvarVal (v : Assignment F) (x : ℕ) (o : F.Obj) :
    (v.updateBVar x o).tvarVal = v.tvarVal := by rfl

@[simp] lemma updateBVar_fvarVal (v : Assignment F) (x : ℕ) (o : F.Obj) :
    (v.updateBVar x o).fvarVal = v.fvarVal := by rfl

@[simp] lemma updateBVar_bvarVal_self (v : Assignment F) (x : ℕ) (o : F.Obj) :
    (v.updateBVar x o).bvarVal x = o := by cases v; simp [updateBVar]

@[simp] lemma updateBVar_bvarVal_of_ne (v : Assignment F) {x y : ℕ} (h : y ≠ x) (o : F.Obj) :
    (v.updateBVar x o).bvarVal y = v.bvarVal y := by cases v; simp [updateBVar, h]

@[simp] lemma updateFVar_tvarVal (v : Assignment F) (a : ℕ) (o : F.Obj) :
    (v.updateFVar a o).tvarVal = v.tvarVal := by rfl

@[simp] lemma updateFVar_bvarVal (v : Assignment F) (a : ℕ) (o : F.Obj) :
    (v.updateFVar a o).bvarVal = v.bvarVal := by rfl

@[simp] lemma updateFVar_fvarVal_self (v : Assignment F) (a : ℕ) (o : F.Obj) :
    (v.updateFVar a o).fvarVal a = o := by cases v; simp [updateFVar]

@[simp] lemma updateFVar_fvarVal_of_ne (v : Assignment F) {a b : ℕ} (h : b ≠ a) (o : F.Obj) :
    (v.updateFVar a o).fvarVal b = v.fvarVal b := by cases v; simp [updateFVar, h]

@[simp] lemma updateTVar_fvarVal (v : Assignment F) (x : ℕ) (t : F.Time) :
    (v.updateTVar x t).fvarVal = v.fvarVal := by rfl

@[simp] lemma updateTVar_bvarVal (v : Assignment F) (x : ℕ) (t : F.Time) :
    (v.updateTVar x t).bvarVal = v.bvarVal := by rfl

@[simp] lemma updateTVar_tvarVal_self (v : Assignment F) (x : ℕ) (t : F.Time) :
    (v.updateTVar x t).tvarVal x = t := by cases v; simp [updateTVar]

@[simp] lemma updateTVar_tvarVal_of_ne (v : Assignment F) {x y : ℕ} (h : y ≠ x) (t : F.Time) :
    (v.updateTVar x t).tvarVal y = v.tvarVal y := by cases v; simp [updateTVar, h]

lemma updateBVar_updateBVar_self (v : Assignment F) (x : ℕ) (o₁ o₂ : F.Obj) :
    (v.updateBVar x o₁).updateBVar x o₂ = v.updateBVar x o₂ := by
  cases v; ext z <;> simp [updateBVar]; split_ifs <;> rfl

lemma updateBVar_comm (v : Assignment F) {x y : ℕ} (h : x ≠ y) (o₁ o₂ : F.Obj) :
    (v.updateBVar x o₁).updateBVar y o₂ = (v.updateBVar y o₂).updateBVar x o₁ := by
  cases v
  ext z
  · simp
  · simp
  · by_cases hx : z = x <;> by_cases hy : z = y
    · exact absurd (hx.symm.trans hy) h
    · subst hx; simp [h]
    · subst hy; simp [h.symm]
    · simp [hx, hy]

lemma updateTVar_updateTVar_self (v : Assignment F) (x : ℕ) (t₁ t₂ : F.Time) :
    (v.updateTVar x t₁).updateTVar x t₂ = v.updateTVar x t₂ := by
  cases v; ext z <;> simp [updateTVar]; split_ifs <;> rfl

lemma updateTVar_comm (v : Assignment F) {x y : ℕ} (h : x ≠ y) (t₁ t₂ : F.Time) :
    (v.updateTVar x t₁).updateTVar y t₂ = (v.updateTVar y t₂).updateTVar x t₁ := by
  cases v
  ext z
  · by_cases hx : z = x <;> by_cases hy : z = y
    · exact absurd (hx.symm.trans hy) h
    · subst hx; simp [h]
    · subst hy; simp [h.symm]
    · simp [hx, hy]
  · simp
  · simp

lemma updateBVar_updateTVar (v : Assignment F) (x y : ℕ) (o : F.Obj) (t : F.Time) :
    (v.updateBVar x o).updateTVar y t = (v.updateTVar y t).updateBVar x o := by
  cases v
  ext z
  · by_cases hy : z = y <;> simp [hy]
  · simp
  · by_cases hx : z = x <;> simp [hx]

lemma updateFVar_updateBVar (v : Assignment F) (a x : ℕ) (o₁ o₂ : F.Obj) :
    (v.updateFVar a o₁).updateBVar x o₂ = (v.updateBVar x o₂).updateFVar a o₁ := by
  cases v
  ext z
  · simp
  · by_cases ha : z = a <;> simp [ha]
  · by_cases hx : z = x <;> simp [hx]

lemma updateFVar_updateTVar (v : Assignment F) (a x : ℕ) (o : F.Obj) (t : F.Time) :
    (v.updateFVar a o).updateTVar x t = (v.updateTVar x t).updateFVar a o := by
  cases v
  ext z
  · by_cases hx : z = x <;> simp [hx]
  · by_cases ha : z = a <;> simp [ha]
  · simp

end Assignment

namespace TenseModel

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Re-interpret nominal `j` at world `t` while keeping the underlying frame and all other
interpretations fixed. -/
@[expose] def withNom [DecidableEq Nom] (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (j : Nom) (t : M.frame.Time) : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom where
  frame := M.frame
  interpNom k := if k = j then t else M.interpNom k
  interpCons := M.interpCons
  interpPred := M.interpPred

/-- Re-interpret individual constant `c` as `o` while keeping the underlying frame and all other
interpretations fixed. -/
@[expose] def withCons [DecidableEq Cons] (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (c : Cons) (o : M.frame.Obj) : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom where
  frame := M.frame
  interpNom := M.interpNom
  interpCons d := if d = c then o else M.interpCons d
  interpPred := M.interpPred

@[simp] lemma withNom_frame [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (j : Nom) (t : M.frame.Time) :
    (M.withNom j t).frame = M.frame := rfl

@[simp] lemma withNom_interpNom_self [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (j : Nom) (t : M.frame.Time) :
    (M.withNom j t).interpNom j = t := by cases M; simp [withNom]

@[simp] lemma withNom_interpNom_of_ne [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) {j k : Nom} (h : k ≠ j) (t : M.frame.Time) :
    (M.withNom j t).interpNom k = M.interpNom k := by cases M; simp [withNom, h]

@[simp] lemma withNom_interpCons [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (j : Nom) (t : M.frame.Time) :
    (M.withNom j t).interpCons = M.interpCons := rfl

@[simp] lemma withNom_interpPred [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (j : Nom) (t : M.frame.Time)
    {n : ℕ} (P : Pred n) :
    (M.withNom j t).interpPred P = M.interpPred P := rfl

@[simp] lemma withCons_frame [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (c : Cons) (o : M.frame.Obj) :
    (M.withCons c o).frame = M.frame := rfl

@[simp] lemma withCons_interpCons_self [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (c : Cons) (o : M.frame.Obj) :
    (M.withCons c o).interpCons c = o := by cases M; simp [withCons]

@[simp] lemma withCons_interpCons_of_ne [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) {c d : Cons} (h : d ≠ c) (o : M.frame.Obj) :
    (M.withCons c o).interpCons d = M.interpCons d := by cases M; simp [withCons, h]

@[simp] lemma withCons_interpNom [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (c : Cons) (o : M.frame.Obj) :
    (M.withCons c o).interpNom = M.interpNom := rfl

@[simp] lemma withCons_interpPred [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (c : Cons) (o : M.frame.Obj)
    {n : ℕ} (P : Pred n) :
    (M.withCons c o).interpPred P = M.interpPred P := rfl

/-- Universe-lift a `TenseModel`. -/
@[expose] def ulift (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) :
    TenseModel.{u, v, w, max u₁ u₃, max u₂ u₄} Pred Cons Nom where
  frame := M.frame.ulift.{u₁, u₂, u₃, u₄}
  interpNom j := ULift.up (M.interpNom j)
  interpCons c := ULift.up (M.interpCons c)
  interpPred P t := {tup | (fun i ↦ (tup i).down) ∈ M.interpPred P t.down}

/-- Lift a world of `M` into `(M.ulift).frame.Time`. -/
abbrev upTime (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time) :
    (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).frame.Time := ULift.up t

/-- Lift an object of `M` into `(M.ulift).frame.Obj`. -/
abbrev upObj (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (o : M.frame.Obj) :
    (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).frame.Obj := ULift.up o

@[simp] lemma ulift_frame (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) :
    (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).frame = M.frame.ulift.{u₁, u₂, u₃, u₄} := rfl

@[simp] lemma ulift_interpNom (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (j : Nom) :
    (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).interpNom j = ULift.up (M.interpNom j) := rfl

@[simp] lemma ulift_interpCons (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (c : Cons) :
    (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).interpCons c = ULift.up (M.interpCons c) := rfl

@[simp] lemma mem_ulift_interpPred (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    {n : ℕ} (P : Pred n) (t : (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).frame.Time)
    (tup : Fin n → (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).frame.Obj) :
    tup ∈ (M.ulift.{u, v, w, u₁, u₂, u₃, u₄}).interpPred P t ↔
      (fun i ↦ (tup i).down) ∈ M.interpPred P t.down := by rfl

end TenseModel

/-! ### Atom Evaluation and Satisfaction -/

section Semantics

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Evaluation $\mathcal{I}_{\mathcal{v}}(\eta) \in \mathcal{D}$ of an `ObjAtom Cons`. -/
def evalObjAtom (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) : ObjAtom Cons → M.frame.Obj
  | .fvar a => v.fvarVal a
  | .cons c => M.interpCons c
  | .bvar x => v.bvarVal x

/-- Evaluation $\mathcal{I}_{\mathcal{v}}(\bm{\eta}) \in \mathcal{T}$ of a `TenseAtom Nom`. -/
def evalTenseAtom (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) : TenseAtom Nom → M.frame.Time
  | .tvar x => v.tvarVal x
  | .nom j => M.interpNom j

@[simp] lemma evalObjAtom_fvar (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (a : ℕ) :
    evalObjAtom M v (.fvar a) = v.fvarVal a := by rfl

@[simp] lemma evalObjAtom_cons (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (c : Cons) :
    evalObjAtom M v (.cons c) = M.interpCons c := by rfl

@[simp] lemma evalObjAtom_bvar (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (x : ℕ) :
    evalObjAtom M v (.bvar x) = v.bvarVal x := by rfl

@[simp] lemma evalTenseAtom_tvar (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (x : ℕ) :
    evalTenseAtom M v (.tvar x) = v.tvarVal x := by rfl

@[simp] lemma evalTenseAtom_nom (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (j : Nom) :
    evalTenseAtom M v (.nom j) = M.interpNom j := by rfl

lemma evalObjAtom_updateBVar_of_isFreeOrCons
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    (x : ℕ) (o : M.frame.Obj) {η : ObjAtom Cons} (hη : η.isFreeOrCons = true) :
    evalObjAtom M (v.updateBVar x o) η = evalObjAtom M v η := by
  cases M; cases v
  cases η with
  | fvar _ | cons _ => simp
  | bvar _ => simp at hη

lemma evalTenseAtom_updateTVar_of_empty
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    (x : ℕ) (t : M.frame.Time) {ξ : TenseAtom Nom} (hξ : ξ.tvarSet = ∅) :
    evalTenseAtom M (v.updateTVar x t) ξ = evalTenseAtom M v ξ := by
  cases M; cases v
  cases ξ with
  | nom _ => simp
  | tvar _ => simp at hξ

@[simp] lemma evalObjAtom_updateTVar
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    (x : ℕ) (t : M.frame.Time) (η : ObjAtom Cons) :
    evalObjAtom M (v.updateTVar x t) η = evalObjAtom M v η := by
  cases M; cases v; cases η <;> simp

@[simp] lemma evalTenseAtom_updateBVar
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    (x : ℕ) (o : M.frame.Obj) (ξ : TenseAtom Nom) :
    evalTenseAtom M (v.updateBVar x o) ξ = evalTenseAtom M v ξ := by
  cases M; cases v; cases ξ <;> simp

@[simp] lemma evalTenseAtom_updateFVar
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    (a : ℕ) (o : M.frame.Obj) (ξ : TenseAtom Nom) :
    evalTenseAtom M (v.updateFVar a o) ξ = evalTenseAtom M v ξ := by
  cases M; cases v; cases ξ <;> simp

@[simp] lemma evalObjAtom_withNom [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (j : Nom) (s : M.frame.Time)
    (v : Assignment M.frame) (η : ObjAtom Cons) :
    evalObjAtom (M.withNom j s) v η = evalObjAtom M v η := by
  cases M; cases v; cases η <;> rfl

@[simp] lemma evalTenseAtom_withCons [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (c : Cons) (o : M.frame.Obj)
    (v : Assignment M.frame) (ξ : TenseAtom Nom) :
    evalTenseAtom (M.withCons c o) v ξ = evalTenseAtom M v ξ := by
  cases M; cases v; cases ξ <;> rfl

/-- Tarskian and hybrid tense satisfaction $\mathcal{M}, t, \mathcal{v} \models \varphi$. -/
def Sat (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame) : Form Pred Cons Nom → Prop
  | .bot => False
  | .pred P args => (fun i ↦ evalObjAtom M v (args i)) ∈ M.interpPred P t
  | .eq η₁ η₂ => evalObjAtom M v η₁ = evalObjAtom M v η₂
  | .tenseAtom ξ => t = evalTenseAtom M v ξ
  | .tenseIota x φ =>
    Sat M t (v.updateTVar x t) φ ∧
      ∀ s : M.frame.Time, Sat M s (v.updateTVar x s) φ → s = t
  | .neg φ => ¬ Sat M t v φ
  | .and φ ψ => Sat M t v φ ∧ Sat M t v ψ
  | .future φ => ∃ s : M.frame.Time, (t, s) ∈ M.frame.prec ∧ Sat M s v φ
  | .past φ => ∃ s : M.frame.Time, (s, t) ∈ M.frame.prec ∧ Sat M s v φ
  | .ex x φ => ∃ o : M.frame.Obj, Sat M t (v.updateBVar x o) φ
  | .lambdaAtom x ψ η => Sat M t (v.updateBVar x (evalObjAtom M v η)) ψ
  | .lambdaIota x ψ y φ =>
    ∃ o : M.frame.Obj, Sat M t (v.updateBVar y o) φ ∧ Sat M t (v.updateBVar x o) ψ ∧
      ∀ o' : M.frame.Obj, Sat M t (v.updateBVar y o') φ → o' = o
  | .atAtom ξ φ => Sat M (evalTenseAtom M v ξ) v φ
  | .atIota x θ φ =>
    ∃ s : M.frame.Time,
      (Sat M s (v.updateTVar x s) θ ∧
        ∀ r : M.frame.Time, Sat M r (v.updateTVar x r) θ → r = s) ∧ Sat M s v φ
  | .down x φ => Sat M t (v.updateTVar x t) φ

section SatSimp

variable (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
  (t : M.frame.Time) (v : Assignment M.frame)

@[simp] lemma sat_bot : Sat M t v (.bot : Form Pred Cons Nom) ↔ False := by rfl
@[simp] lemma sat_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    Sat M t v (.pred P args : Form Pred Cons Nom) ↔
      (fun i ↦ evalObjAtom M v (args i)) ∈ M.interpPred P t := by rfl
@[simp] lemma sat_eq (η₁ η₂ : ObjAtom Cons) :
    Sat M t v (.eq η₁ η₂ : Form Pred Cons Nom) ↔
      evalObjAtom M v η₁ = evalObjAtom M v η₂ := by rfl
@[simp] lemma sat_tenseAtom (ξ : TenseAtom Nom) :
    Sat M t v (.tenseAtom ξ : Form Pred Cons Nom) ↔ t = evalTenseAtom M v ξ := by rfl
@[simp] lemma sat_tenseIota (x : ℕ) (φ : Form Pred Cons Nom) :
    Sat M t v (.tenseIota x φ) ↔
      Sat M t (v.updateTVar x t) φ ∧
        ∀ s : M.frame.Time, Sat M s (v.updateTVar x s) φ → s = t := by rfl
@[simp] lemma sat_neg (φ : Form Pred Cons Nom) :
    Sat M t v (.neg φ) ↔ ¬ Sat M t v φ := by rfl
@[simp] lemma sat_and (φ ψ : Form Pred Cons Nom) :
    Sat M t v (.and φ ψ) ↔ Sat M t v φ ∧ Sat M t v ψ := by rfl
@[simp] lemma sat_future (φ : Form Pred Cons Nom) :
    Sat M t v (.future φ) ↔ ∃ s : M.frame.Time, (t, s) ∈ M.frame.prec ∧ Sat M s v φ := by rfl
@[simp] lemma sat_past (φ : Form Pred Cons Nom) :
    Sat M t v (.past φ) ↔ ∃ s : M.frame.Time, (s, t) ∈ M.frame.prec ∧ Sat M s v φ := by rfl
@[simp] lemma sat_ex (x : ℕ) (φ : Form Pred Cons Nom) :
    Sat M t v (.ex x φ) ↔ ∃ o : M.frame.Obj, Sat M t (v.updateBVar x o) φ := by rfl
@[simp] lemma sat_lambdaAtom (x : ℕ) (ψ : Form Pred Cons Nom) (η : ObjAtom Cons) :
    Sat M t v (.lambdaAtom x ψ η) ↔
      Sat M t (v.updateBVar x (evalObjAtom M v η)) ψ := by rfl
@[simp] lemma sat_lambdaIota (x y : ℕ) (ψ φ : Form Pred Cons Nom) :
    Sat M t v (.lambdaIota x ψ y φ) ↔
      ∃ o : M.frame.Obj, Sat M t (v.updateBVar y o) φ ∧ Sat M t (v.updateBVar x o) ψ ∧
        ∀ o' : M.frame.Obj, Sat M t (v.updateBVar y o') φ → o' = o := by rfl
@[simp] lemma sat_atAtom (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    Sat M t v (.atAtom ξ φ) ↔ Sat M (evalTenseAtom M v ξ) v φ := by rfl
@[simp] lemma sat_atIota (x : ℕ) (θ φ : Form Pred Cons Nom) :
    Sat M t v (.atIota x θ φ) ↔
      ∃ s : M.frame.Time, Sat M s v (.tenseIota x θ) ∧ Sat M s v φ := by rfl
@[simp] lemma sat_down (x : ℕ) (φ : Form Pred Cons Nom) :
    Sat M t v (.down x φ) ↔ Sat M t (v.updateTVar x t) φ := by rfl

lemma sat_atAtom_iff_exists (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    Sat M t v (.atAtom ξ φ) ↔
      ∃ s : M.frame.Time, Sat M s v (.tenseAtom ξ) ∧ Sat M s v φ := by
  simp

@[simp] lemma sat_neq (η₁ η₂ : ObjAtom Cons) :
    Sat M t v (.neq η₁ η₂ : Form Pred Cons Nom) ↔
      evalObjAtom M v η₁ ≠ evalObjAtom M v η₂ := by
  simp [Form.neq_def]

@[simp] lemma sat_top : Sat M t v (.top : Form Pred Cons Nom) ↔ True := by
  simp [Form.top_def]

@[simp] lemma sat_or (φ ψ : Form Pred Cons Nom) :
    Sat M t v (.or φ ψ) ↔ Sat M t v φ ∨ Sat M t v ψ := by
  simp [Form.or_def]; tauto

@[simp] lemma sat_imp (φ ψ : Form Pred Cons Nom) :
    Sat M t v (.imp φ ψ) ↔ (Sat M t v φ → Sat M t v ψ) := by
  simp [Form.imp_def, Form.or_def]

@[simp] lemma sat_iff (φ ψ : Form Pred Cons Nom) :
    Sat M t v (.iff φ ψ) ↔ (Sat M t v φ ↔ Sat M t v ψ) := by
  simp [Form.iff_def]; tauto

@[simp] lemma sat_all (x : ℕ) (φ : Form Pred Cons Nom) :
    Sat M t v (.all x φ) ↔ ∀ o : M.frame.Obj, Sat M t (v.updateBVar x o) φ := by
  simp [Form.all_def]

@[simp] lemma sat_going (φ : Form Pred Cons Nom) :
    Sat M t v (.going φ) ↔ ∀ s : M.frame.Time, (t, s) ∈ M.frame.prec → Sat M s v φ := by
  simp [Form.going_def]

@[simp] lemma sat_has (φ : Form Pred Cons Nom) :
    Sat M t v (.has φ) ↔ ∀ s : M.frame.Time, (s, t) ∈ M.frame.prec → Sat M s v φ := by
  simp [Form.has_def]

end SatSimp

/-- Satisfiability of a single formula in models with universes `u₁, u₂`. -/
def Satisfiable (φ : Form Pred Cons Nom) : Prop :=
  ∃ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), Sat M t v φ

/-- Simultaneous satisfiability of a set of formulas in models with universes `u₁, u₂`. -/
def SetSatisfiable (Γ : Set (Form Pred Cons Nom)) : Prop :=
  ∃ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), ∀ φ ∈ Γ, Sat M t v φ

/-- Truth of $\varphi$ in model $\mathcal{M}$ under assignment $\mathcal{v}$
($\mathcal{M}, \mathcal{v} \models \varphi$). -/
def TrueInModel (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    (φ : Form Pred Cons Nom) : Prop :=
  ∀ t : M.frame.Time, Sat M t v φ

/-- Validity of $\varphi$ across all tense models with universes `u₁, u₂` ($\models \varphi$). -/
def Valid (φ : Form Pred Cons Nom) : Prop :=
  ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame),
    TrueInModel M v φ

/-- Global entailment between formulas. -/
def GlobalEntails (φ ψ : Form Pred Cons Nom) : Prop :=
  ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame),
    TrueInModel M v φ → TrueInModel M v ψ

/-- Local entailment between formulas. -/
def LocalEntails (φ ψ : Form Pred Cons Nom) : Prop :=
  ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame), Sat M t v φ → Sat M t v ψ

/-- A formula is state-independent when its satisfaction does not depend on the evaluation world. -/
def IsStateIndep (φ : Form Pred Cons Nom) : Prop :=
  ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    (t₁ t₂ : M.frame.Time), Sat M t₁ v φ ↔ Sat M t₂ v φ

lemma satisfiable_iff (φ : Form Pred Cons Nom) :
    Satisfiable.{u, v, w, u₁, u₂} φ ↔
      ∃ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
        (v : Assignment M.frame), Sat M t v φ := by rfl

lemma setSatisfiable_iff (Γ : Set (Form Pred Cons Nom)) :
    SetSatisfiable.{u, v, w, u₁, u₂} Γ ↔
      ∃ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
        (v : Assignment M.frame), ∀ φ ∈ Γ, Sat M t v φ := by rfl

lemma trueInModel_iff (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (v : Assignment M.frame) (φ : Form Pred Cons Nom) :
    TrueInModel M v φ ↔ ∀ t : M.frame.Time, Sat M t v φ := by rfl

lemma valid_def (φ : Form Pred Cons Nom) :
    Valid.{u, v, w, u₁, u₂} φ ↔
      ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame),
        TrueInModel M v φ := by rfl

lemma valid_iff (φ : Form Pred Cons Nom) :
    Valid.{u, v, w, u₁, u₂} φ ↔
      ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
        (t : M.frame.Time), Sat M t v φ := by rfl

lemma globalEntails_iff (φ ψ : Form Pred Cons Nom) :
    GlobalEntails.{u, v, w, u₁, u₂} φ ψ ↔
      ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame),
        TrueInModel M v φ → TrueInModel M v ψ := by rfl

lemma localEntails_iff (φ ψ : Form Pred Cons Nom) :
    LocalEntails.{u, v, w, u₁, u₂} φ ψ ↔
      ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
        (v : Assignment M.frame), Sat M t v φ → Sat M t v ψ := by rfl

lemma isStateIndep_iff (φ : Form Pred Cons Nom) :
    IsStateIndep.{u, v, w, u₁, u₂} φ ↔
      ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
        (t₁ t₂ : M.frame.Time), Sat M t₁ v φ ↔ Sat M t₂ v φ := by rfl

@[simp]
lemma setSatisfiable_singleton_iff (φ : Form Pred Cons Nom) :
    SetSatisfiable.{u, v, w, u₁, u₂} {φ} ↔ Satisfiable.{u, v, w, u₁, u₂} φ := by
  simp [setSatisfiable_iff, satisfiable_iff]

lemma SetSatisfiable.mono {Γ Δ : Set (Form Pred Cons Nom)} (hsub : Γ ⊆ Δ)
    (hΔ : SetSatisfiable.{u, v, w, u₁, u₂} Δ) : SetSatisfiable.{u, v, w, u₁, u₂} Γ := by
  rcases hΔ with ⟨M, t, v, h⟩
  exact ⟨M, t, v, fun φ hφ ↦ h φ (hsub hφ)⟩

lemma valid_iff_not_satisfiable_neg (φ : Form Pred Cons Nom) :
    Valid.{u, v, w, u₁, u₂} φ ↔ ¬ Satisfiable.{u, v, w, u₁, u₂} (.neg φ) := by
  simp only [Valid, TrueInModel, Satisfiable, sat_neg, not_exists, not_not]
  exact ⟨fun h M t v ↦ h M v t, fun h M v t ↦ h M t v⟩

lemma Valid.sat {φ : Form Pred Cons Nom} (h : Valid.{u, v, w, u₁, u₂} φ)
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time)
    (v : Assignment M.frame) : Sat M t v φ :=
  h M v t

lemma localEntails_of_valid_imp {φ ψ : Form Pred Cons Nom}
    (h : Valid.{u, v, w, u₁, u₂} (φ.imp ψ)) : LocalEntails.{u, v, w, u₁, u₂} φ ψ :=
  fun M t v hp ↦ (sat_imp M t v φ ψ).mp (h M v t) hp

lemma valid_imp_of_localEntails {φ ψ : Form Pred Cons Nom}
    (h : LocalEntails.{u, v, w, u₁, u₂} φ ψ) : Valid.{u, v, w, u₁, u₂} (φ.imp ψ) :=
  fun M v t ↦ (sat_imp M t v φ ψ).mpr (h M t v)

lemma LocalEntails.globalEntails {φ ψ : Form Pred Cons Nom}
    (h : LocalEntails.{u, v, w, u₁, u₂} φ ψ) : GlobalEntails.{u, v, w, u₁, u₂} φ ψ :=
  fun M v hφ t ↦ h M t v (hφ t)

lemma isStateIndep_bot : IsStateIndep.{u, v, w, u₁, u₂} (.bot : Form Pred Cons Nom) := by
  intro _ _ _ _; simp

lemma isStateIndep_eq (η₁ η₂ : ObjAtom Cons) :
    IsStateIndep.{u, v, w, u₁, u₂} (.eq η₁ η₂ : Form Pred Cons Nom) := by
  intro _ _ _ _; simp

lemma isStateIndep_atAtom (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    IsStateIndep.{u, v, w, u₁, u₂} (.atAtom ξ φ) := by
  intro _ _ _ _; simp

lemma isStateIndep_atIota (x : ℕ) (θ φ : Form Pred Cons Nom) :
    IsStateIndep.{u, v, w, u₁, u₂} (.atIota x θ φ) := by
  intro _ _ _ _; simp

lemma isStateIndep_neg {φ : Form Pred Cons Nom} (h : IsStateIndep.{u, v, w, u₁, u₂} φ) :
    IsStateIndep.{u, v, w, u₁, u₂} (.neg φ) :=
  fun M v t₁ t₂ ↦ not_congr (h M v t₁ t₂)

lemma isStateIndep_neq (η₁ η₂ : ObjAtom Cons) :
    IsStateIndep.{u, v, w, u₁, u₂} (.neq η₁ η₂ : Form Pred Cons Nom) := by
  rw [Form.neq_def]
  exact isStateIndep_neg (isStateIndep_eq η₁ η₂)

end Semantics

end Papers.arxiv_2412_01484
