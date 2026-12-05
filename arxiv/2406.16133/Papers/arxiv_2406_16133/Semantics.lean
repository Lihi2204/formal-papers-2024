module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "First-order Logic with
   Being a Thesis Modal Operator", arXiv:2406.16133, https://arxiv.org/abs/2406.16133. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16133.Syntax
public import Mathlib.ModelTheory.Satisfiability
public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof

/-!
# Variable-Domain Semantics and Universal Structures

This module formalizes variable-domain first-order modal structures $\mathfrak{C}$, world-dependent
valuations and variants, satisfaction, universal structures $\mathfrak{U}\mathfrak{C}$, logical
validity, the first-order thesis set $\mathsf{FOL}$ (bridged to both Mathlib's `⊨ᵇ` and
`FirstOrder.Language.Theory.HilbertProves`), existence of universal structures, and the
semantic coincidence and substitution lemmas.

## Main declarations

- `Papers.arxiv_2406_16133.VariableDomainStructure`: variable-domain structures
  $\mathcal{A} = \langle \mathcal{W}, \{\mathcal{D}_w\}_{w \in \mathcal{W}}, I \rangle$.
- `Papers.arxiv_2406_16133.VariableDomainStructure.Valuation`, `Valuation.update`:
  world-dependent variable valuations and single-world updates $v^a_x(w)$.
- `Papers.arxiv_2406_16133.VariableDomainStructure.Satisfies`, `ValidIn`: satisfaction and
  global validity in a variable-domain structure.
- `Papers.arxiv_2406_16133.FOL`: the set of $\BOX$-free first-order theses, proved equivalent to
  validity in all structures and to syntactic Hilbert first-order provability.
- `Papers.arxiv_2406_16133.VariableDomainStructure.IsUniversal`: the class
  $\mathfrak{U}\mathfrak{C}$ of universal structures.
- `Papers.arxiv_2406_16133.LogicallyValid`: logical validity across universal structures.
- `Papers.arxiv_2406_16133.exists_universal_structure`: inhabitation of
  $\mathfrak{U}\mathfrak{C}$.

## Source correspondence

- `main.tex` (`arXiv:2406.16133v1`): Section 2 ($\mathfrak{C}$,
  satisfaction, $\mathsf{FOL}$, $\mathfrak{U}\mathfrak{C}$, logical validity). Verified under
  standard Lean axioms.

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

@[expose] public section

namespace Papers.arxiv_2406_16133

open FirstOrder FirstOrder.Language

universe u v w d w₀ wb db

/-- A first-order structure with nonempty set of possible worlds and nonempty variable domains
$\mathcal{A} = \langle \mathcal{W}, \{\mathcal{D}_w\}_{w \in \mathcal{W}}, I \rangle$. -/
structure VariableDomainStructure (L : FirstOrder.Language.{u, v}) :
    Type (max u v (w + 1) (d + 1)) where
  /-- Nonempty carrier type $\mathcal{W}$ of possible worlds. -/
  Worlds : Type w
  /-- Nonemptiness witness for the set of possible worlds $\mathcal{W}$. -/
  worldsNonempty : Nonempty Worlds
  /-- World-indexed object domain $\mathcal{D}_w$ for each possible world $w \in \mathcal{W}$. -/
  Dom : Worlds → Type d
  /-- Nonemptiness witness for each world's object domain $\mathcal{D}_w$. -/
  domNonempty : ∀ w : Worlds, Nonempty (Dom w)
  /-- First-order `L`-structure on each world domain $\mathcal{D}_w$. -/
  struct : ∀ w : Worlds, L.Structure (Dom w)

namespace VariableDomainStructure

/-- A world-dependent valuation assigns to each variable `x` and world `w` an element of
`A.Dom w`. -/
abbrev Valuation {L : FirstOrder.Language.{u, v}} (A : VariableDomainStructure.{u, v, w, d} L)
    (Var : Type w₀) : Type (max w w₀ d) :=
  (x : Var) → (w : A.Worlds) → A.Dom w

theorem valuation_nonempty {L : FirstOrder.Language.{u, v}}
    (A : VariableDomainStructure.{u, v, w, d} L) (Var : Type w₀) :
    Nonempty (A.Valuation Var) :=
  ⟨fun _ w ↦ (A.domNonempty w).some⟩

/-- Single-world valuation variant $v^a_x(w)$, mapping `(x, w)` to `a` and leaving all other
variable-world pairs unchanged. -/
noncomputable def Valuation.update {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀}
    (v : A.Valuation Var) (x : Var) (w : A.Worlds) (a : A.Dom w) : A.Valuation Var :=
  let : DecidableEq Var := Classical.decEq Var
  let : DecidableEq A.Worlds := Classical.decEq A.Worlds
  fun y w' ↦ if h : y = x ∧ w' = w then h.2 ▸ a else v y w'

@[simp]
theorem Valuation.update_self {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀}
    (v : A.Valuation Var) (x : Var) (w : A.Worlds) (a : A.Dom w) :
    v.update x w a x w = a := by
  classical
  simp [Valuation.update]

@[simp]
theorem Valuation.update_of_ne_var {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀}
    (v : A.Valuation Var) {x y : Var} (hyx : y ≠ x) (w w' : A.Worlds) (a : A.Dom w) :
    v.update x w a y w' = v y w' := by
  classical
  simp [Valuation.update, hyx]

@[simp]
theorem Valuation.update_of_ne_world {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀}
    (v : A.Valuation Var) (x y : Var) {w w' : A.Worlds} (hww : w' ≠ w) (a : A.Dom w) :
    v.update x w a y w' = v y w' := by
  classical
  simp [Valuation.update, hww]

theorem Valuation.update_idem {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀}
    (v : A.Valuation Var) (x : Var) (w : A.Worlds) (a b : A.Dom w) :
    (v.update x w a).update x w b = v.update x w b := by
  classical
  funext y w'
  by_cases hy : y = x <;> by_cases hw : w' = w <;> simp [Valuation.update, hy, hw]

theorem Valuation.update_comm {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀}
    (v : A.Valuation Var) {x z : Var} (hxz : x ≠ z) (w : A.Worlds) (a b : A.Dom w) :
    (v.update x w a).update z w b = (v.update z w b).update x w a := by
  classical
  funext y w'
  by_cases hyx : y = x
  · by_cases hw : w' = w
    · subst hw; subst hyx; simp [Valuation.update, hxz]
    · simp [Valuation.update, hyx, hw]
  · by_cases hyz : y = z
    · by_cases hw : w' = w
      · subst hw; subst hyz; simp [Valuation.update, hxz.symm]
      · simp [Valuation.update, hyz, hw]
    · simp [Valuation.update, hyx, hyz]

/-- Satisfaction $\mathcal{A}, v, w \models \varphi$ in a variable-domain structure. -/
def Satisfies {L : FirstOrder.Language.{u, v}}
    (A : VariableDomainStructure.{u, v, w, d} L) {Var : Type w₀}
    (v : A.Valuation Var) (w : A.Worlds) : ModalFOFormula L Var → Prop
  | .rel R xs => @Structure.RelMap L (A.Dom w) (A.struct w) _ R (fun i ↦ v (xs i) w)
  | .equal x y => v x w = v y w
  | .neg φ => ¬ Satisfies A v w φ
  | .imp φ ψ => Satisfies A v w φ → Satisfies A v w ψ
  | .all x φ => ∀ a : A.Dom w, Satisfies A (v.update x w a) w φ
  | .box φ => ∀ (v' : A.Valuation Var) (w' : A.Worlds), Satisfies A v' w' φ

section SatisfiesAPI

variable {L : FirstOrder.Language.{u, v}} {A : VariableDomainStructure.{u, v, w, d} L}
  {Var : Type w₀} {v : A.Valuation Var} {w : A.Worlds}

@[simp]
theorem satisfies_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    A.Satisfies v w (.rel R xs) ↔
      @Structure.RelMap L (A.Dom w) (A.struct w) _ R (fun i ↦ v (xs i) w) := Iff.rfl

@[simp]
theorem satisfies_equal (x y : Var) :
    A.Satisfies v w (.equal x y) ↔ v x w = v y w := Iff.rfl

@[simp]
theorem satisfies_neg (φ : ModalFOFormula L Var) :
    A.Satisfies v w φ.neg ↔ ¬ A.Satisfies v w φ := Iff.rfl

@[simp]
theorem satisfies_imp (φ ψ : ModalFOFormula L Var) :
    A.Satisfies v w (φ.imp ψ) ↔ (A.Satisfies v w φ → A.Satisfies v w ψ) := Iff.rfl

@[simp]
theorem satisfies_all (x : Var) (φ : ModalFOFormula L Var) :
    A.Satisfies v w (φ.all x) ↔ ∀ a : A.Dom w, A.Satisfies (v.update x w a) w φ := Iff.rfl

@[simp]
theorem satisfies_box (φ : ModalFOFormula L Var) :
    A.Satisfies v w φ.box ↔
      ∀ (v' : A.Valuation Var) (w' : A.Worlds), A.Satisfies v' w' φ := Iff.rfl

@[simp]
theorem satisfies_dia (φ : ModalFOFormula L Var) :
    A.Satisfies v w φ.dia ↔
      ∃ (v' : A.Valuation Var) (w' : A.Worlds), A.Satisfies v' w' φ := by
  rw [ModalFOFormula.dia_def, satisfies_neg, satisfies_box]
  push Not
  simp only [satisfies_neg, not_not]

@[simp]
theorem satisfies_ex (x : Var) (φ : ModalFOFormula L Var) :
    A.Satisfies v w (φ.ex x) ↔ ∃ a : A.Dom w, A.Satisfies (v.update x w a) w φ := by
  rw [ModalFOFormula.ex_def, satisfies_neg, satisfies_all]
  push Not
  simp only [satisfies_neg, not_not]

@[simp]
theorem satisfies_or (φ ψ : ModalFOFormula L Var) :
    A.Satisfies v w (φ.or ψ) ↔ A.Satisfies v w φ ∨ A.Satisfies v w ψ := by
  rw [ModalFOFormula.or_def, satisfies_imp, satisfies_neg]
  tauto

@[simp]
theorem satisfies_and (φ ψ : ModalFOFormula L Var) :
    A.Satisfies v w (φ.and ψ) ↔ A.Satisfies v w φ ∧ A.Satisfies v w ψ := by
  rw [ModalFOFormula.and_def, satisfies_neg, satisfies_imp, satisfies_neg]
  tauto

@[simp]
theorem satisfies_iff (φ ψ : ModalFOFormula L Var) :
    A.Satisfies v w (φ.iff ψ) ↔ (A.Satisfies v w φ ↔ A.Satisfies v w ψ) := by
  rw [ModalFOFormula.iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  tauto

@[simp]
theorem satisfies_botWith (x₀ : Var) :
    ¬ A.Satisfies v w (ModalFOFormula.botWith x₀) := by
  rw [ModalFOFormula.botWith_def, satisfies_neg, satisfies_all, not_not]
  intro a
  simp

@[simp]
theorem satisfies_topWith (x₀ : Var) :
    A.Satisfies v w (ModalFOFormula.topWith x₀) := by
  rw [ModalFOFormula.topWith_def, satisfies_neg]
  exact satisfies_botWith x₀

@[simp]
theorem satisfies_conjList (x₀ : Var) (l : List (ModalFOFormula L Var)) :
    A.Satisfies v w (ModalFOFormula.conjList x₀ l) ↔ ∀ φ ∈ l, A.Satisfies v w φ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

@[simp]
theorem satisfies_disjList (x₀ : Var) (l : List (ModalFOFormula L Var)) :
    A.Satisfies v w (ModalFOFormula.disjList x₀ l) ↔ ∃ φ ∈ l, A.Satisfies v w φ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

theorem satisfies_propEval (φ : ModalFOFormula L Var) :
    ModalFOFormula.propEval (fun ψ ↦ @decide (A.Satisfies v w ψ) (Classical.propDecidable _)) φ =
      true ↔ A.Satisfies v w φ := by
  classical
  induction φ with
  | rel R xs => simp
  | equal x y => simp
  | neg φ ih =>
    simp only [ModalFOFormula.propEval_neg, Bool.not_eq_true', satisfies_neg]
    cases h : ModalFOFormula.propEval (fun ψ ↦ decide (A.Satisfies v w ψ)) φ <;> simp_all
  | imp φ ψ ih1 ih2 =>
    simp only [ModalFOFormula.propEval_imp, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, satisfies_imp]
    rw [← Bool.not_eq_true, ih1, ih2]
    exact or_iff_not_imp_left.symm.symm.trans (by tauto)
  | all x φ => simp
  | box φ => simp

theorem satisfies_of_isClassicalTaut {φ : ModalFOFormula L Var}
    (ht : φ.IsClassicalTaut) : A.Satisfies v w φ :=
  (satisfies_propEval φ).mp (ht _)

end SatisfiesAPI

/-- Global satisfaction $\mathcal{A} \models \varphi$: satisfied under every valuation and every
possible world in $\mathcal{A}$. -/
def ValidIn {L : FirstOrder.Language.{u, v}}
    (A : VariableDomainStructure.{u, v, w, d} L) {Var : Type w₀}
    (φ : ModalFOFormula L Var) : Prop :=
  ∀ (v : A.Valuation Var) (w : A.Worlds), A.Satisfies v w φ

theorem validIn_def {L : FirstOrder.Language.{u, v}}
    (A : VariableDomainStructure.{u, v, w, d} L) {Var : Type w₀} (φ : ModalFOFormula L Var) :
    A.ValidIn φ = ∀ (v : A.Valuation Var) (w : A.Worlds), A.Satisfies v w φ := rfl

theorem validIn_iff {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀} {φ : ModalFOFormula L Var} :
    A.ValidIn φ ↔ ∀ (v : A.Valuation Var) (w : A.Worlds), A.Satisfies v w φ := Iff.rfl

/-- Single-world variable-domain structure built from an ordinary nonempty first-order
`L`-structure `M`. -/
def ofStructure (L : FirstOrder.Language.{u, v}) (M : Type d) [hM : Nonempty M]
    [hS : L.Structure M] : VariableDomainStructure.{u, v, 0, d} L where
  Worlds := PUnit
  worldsNonempty := ⟨PUnit.unit⟩
  Dom _ := M
  domNonempty _ := hM
  struct _ := hS

end VariableDomainStructure

section CoincidenceAndSubstitution

variable {L : FirstOrder.Language.{u, v}} {A : VariableDomainStructure.{u, v, w, d} L}
  {Var : Type w₀}

theorem satisfies_congr_free {v₁ v₂ : A.Valuation Var} {w : A.Worlds}
    {φ : ModalFOFormula L Var} (h : ∀ x : Var, φ.hasFreeOcc x → v₁ x w = v₂ x w) :
    A.Satisfies v₁ w φ ↔ A.Satisfies v₂ w φ := by
  classical
  induction φ generalizing v₁ v₂ with
  | rel R xs =>
    simp only [VariableDomainStructure.satisfies_rel]
    have hfun : (fun i ↦ v₁ (xs i) w) = (fun i ↦ v₂ (xs i) w) := by
      funext i; exact h (xs i) ⟨i, rfl⟩
    rw [hfun]
  | equal x y =>
    simp only [VariableDomainStructure.satisfies_equal,
      h x (Or.inl rfl), h y (Or.inr rfl)]
  | neg φ ih => simp only [VariableDomainStructure.satisfies_neg, ih h]
  | imp φ ψ ih1 ih2 =>
    simp only [VariableDomainStructure.satisfies_imp,
      ih1 fun x hx ↦ h x (Or.inl hx), ih2 fun x hx ↦ h x (Or.inr hx)]
  | all z φ ih =>
    simp only [VariableDomainStructure.satisfies_all]
    refine forall_congr' fun a ↦ ih fun x hx ↦ ?_
    by_cases hxz : x = z
    · subst hxz; simp
    · rw [VariableDomainStructure.Valuation.update_of_ne_var v₁ hxz,
        VariableDomainStructure.Valuation.update_of_ne_var v₂ hxz]
      exact h x ⟨Ne.symm hxz, hx⟩
  | box φ => simp only [VariableDomainStructure.satisfies_box]

theorem satisfies_update_of_not_hasFreeOcc (v : A.Valuation Var) {x : Var} (w : A.Worlds)
    (a : A.Dom w) {φ : ModalFOFormula L Var} (hx : ¬ φ.hasFreeOcc x) :
    A.Satisfies (v.update x w a) w φ ↔ A.Satisfies v w φ := by
  refine satisfies_congr_free fun y hy ↦ ?_
  have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
  exact VariableDomainStructure.Valuation.update_of_ne_var v hyx w w a

theorem satisfies_substFree_iff (v : A.Valuation Var) (w : A.Worlds) (y x : Var)
    {φ : ModalFOFormula L Var} (hsub : φ.IsSubstitutable y x) :
    A.Satisfies v w (φ.substFree y x) ↔ A.Satisfies (v.update x w (v y w)) w φ := by
  classical
  induction φ generalizing v with
  | rel R xs =>
    rw [ModalFOFormula.substFree_rel]
    simp only [VariableDomainStructure.satisfies_rel]
    have hfun : (fun i ↦ v (if xs i = x then y else xs i) w) =
        (fun i ↦ (v.update x w (v y w)) (xs i) w) := by
      funext i
      by_cases hix : xs i = x
      · subst hix; simp
      · simp [hix]
    rw [hfun]
  | equal a b =>
    rw [ModalFOFormula.substFree_equal]
    simp only [VariableDomainStructure.satisfies_equal]
    have hval : ∀ z : Var, v (if z = x then y else z) w = (v.update x w (v y w)) z w := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    rw [hval a, hval b]
  | neg φ ih =>
    simp only [ModalFOFormula.substFree_neg, VariableDomainStructure.satisfies_neg, ih v hsub]
  | imp φ ψ ih1 ih2 =>
    simp only [ModalFOFormula.substFree_imp, VariableDomainStructure.satisfies_imp,
      ih1 v hsub.1, ih2 v hsub.2]
  | all z φ ih =>
    by_cases hzx : z = x
    · subst hzx
      rw [ModalFOFormula.substFree_all_of_eq]
      simp only [VariableDomainStructure.satisfies_all,
        VariableDomainStructure.Valuation.update_idem]
    · rw [ModalFOFormula.substFree_all_of_ne hzx]
      by_cases hxφ : φ.hasFreeOcc x
      · obtain ⟨hzy, hsubφ⟩ := hsub hzx hxφ
        simp only [VariableDomainStructure.satisfies_all]
        refine forall_congr' fun a ↦ ?_
        rw [ih (v.update z w a) hsubφ,
          VariableDomainStructure.Valuation.update_of_ne_var v hzy.symm,
          VariableDomainStructure.Valuation.update_comm v hzx]
      · have hno : ¬ (φ.all z).hasFreeOcc x := fun ⟨_, hc⟩ ↦ hxφ hc
        rw [← ModalFOFormula.substFree_all_of_ne hzx,
          ModalFOFormula.substFree_of_not_hasFreeOcc hno,
          satisfies_update_of_not_hasFreeOcc v w (v y w) hno]
  | box φ =>
    simp only [ModalFOFormula.substFree_box, VariableDomainStructure.satisfies_box]

theorem satisfies_isPartialFreeSubst {v : A.Valuation Var} {w : A.Worlds} {x y : Var}
    (heq : v x w = v y w) {φ φ' : ModalFOFormula L Var}
    (hsub : ModalFOFormula.IsPartialFreeSubst x y φ φ') :
    A.Satisfies v w φ ↔ A.Satisfies v w φ' := by
  induction hsub generalizing v with
  | refl _ => rfl
  | rel R xs ys h =>
    simp only [VariableDomainStructure.satisfies_rel]
    have hfun : (fun i ↦ v (xs i) w) = (fun i ↦ v (ys i) w) := by
      funext i
      rcases h i with hi | ⟨hx, hy⟩
      · rw [hi]
      · rw [hx, hy, heq]
    rw [hfun]
  | equal a b a' b' ha hb =>
    simp only [VariableDomainStructure.satisfies_equal]
    have ha' : v a w = v a' w := ha.elim (fun h ↦ by rw [h]) (fun ⟨h1, h2⟩ ↦ by rw [h1, h2, heq])
    have hb' : v b w = v b' w := hb.elim (fun h ↦ by rw [h]) (fun ⟨h1, h2⟩ ↦ by rw [h1, h2, heq])
    rw [ha', hb']
  | neg _ ih => simp only [VariableDomainStructure.satisfies_neg, ih heq]
  | imp _ _ ih1 ih2 => simp only [VariableDomainStructure.satisfies_imp, ih1 heq, ih2 heq]
  | @all z B B' hzx hzy _ ih =>
    simp only [VariableDomainStructure.satisfies_all]
    refine forall_congr' fun a ↦ ih (by
      rw [VariableDomainStructure.Valuation.update_of_ne_var v hzx.symm,
        VariableDomainStructure.Valuation.update_of_ne_var v hzy.symm, heq])

end CoincidenceAndSubstitution

section FOLBridge

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

private lemma satisfies_world_bounded_iff_realize (B : VariableDomainStructure.{u, v, w, d} L)
    (w : B.Worlds) :
    ∀ {n : ℕ} (env : Var → Var ⊕ Fin n) (φ : ModalFOFormula L Var) (hbf : φ.IsBoxFree)
      (v : Var → B.Dom w) (xs : Fin n → B.Dom w) (v₀ : B.Valuation Var),
      (∀ z : Var, v₀ z w = Sum.elim v xs (env z)) →
      (let : L.Structure (B.Dom w) := B.struct w
       B.Satisfies v₀ w φ ↔ (ModalFOFormula.toBoundedFormula env φ hbf).Realize v xs) := by
  intro n env φ hbf v xs v₀ hv₀
  induction φ generalizing n env v xs v₀ with
  | rel R ys =>
    rw [ModalFOFormula.toBoundedFormula_rel]
    simp only [BoundedFormula.Realize, Term.realize_var]
    have hfun : (fun i ↦ v₀ (ys i) w) = (fun i ↦ Sum.elim v xs (env (ys i))) := by
      funext i; exact hv₀ (ys i)
    change (@Structure.RelMap L (B.Dom w) (B.struct w) _ R (fun i ↦ v₀ (ys i) w) ↔
      @Structure.RelMap L (B.Dom w) (B.struct w) _ R (fun i ↦ Sum.elim v xs (env (ys i))))
    rw [hfun]
  | equal x y =>
    rw [ModalFOFormula.toBoundedFormula_equal]
    simp only [BoundedFormula.Realize, Term.realize_var]
    change v₀ x w = v₀ y w ↔ Sum.elim v xs (env x) = Sum.elim v xs (env y)
    rw [hv₀ x, hv₀ y]
  | neg φ ih =>
    rw [ModalFOFormula.toBoundedFormula_neg]
    simp only [BoundedFormula.realize_not]
    exact not_congr (ih env hbf v xs v₀ hv₀)
  | imp φ ψ ih1 ih2 =>
    rw [ModalFOFormula.toBoundedFormula_imp]
    simp only [BoundedFormula.realize_imp]
    exact imp_congr (ih1 env hbf.1 v xs v₀ hv₀) (ih2 env hbf.2 v xs v₀ hv₀)
  | all x φ ih =>
    classical
    rw [ModalFOFormula.toBoundedFormula_all]
    dsimp only []
    simp only [BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    refine ih (fun z ↦ if z = x then Sum.inr (Fin.last n) else Sum.map id Fin.castSucc (env z))
      hbf v (Fin.snoc xs a) (v₀.update x w a) fun z ↦ ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · simp only [hzx, ↓reduceIte, VariableDomainStructure.Valuation.update_of_ne_var v₀ hzx, hv₀ z]
      cases env z <;> simp
  | box _ => exact False.elim hbf

theorem satisfies_boxFree_iff_realize (B : VariableDomainStructure.{u, v, w, d} L)
    (w : B.Worlds) (v : B.Valuation Var) (φ : ModalFOFormula L Var) (hbf : φ.IsBoxFree) :
    let : L.Structure (B.Dom w) := B.struct w
    B.Satisfies v w φ ↔ (φ.toFOLFormula hbf).Realize (fun x ↦ v x w) :=
  satisfies_world_bounded_iff_realize B w Sum.inl φ hbf (fun x ↦ v x w) default v fun _ ↦ rfl

theorem satisfies_ofStructure_iff_realize (M : Type d) [Nonempty M] [L.Structure M]
    (v : Var → M) (φ : ModalFOFormula L Var) (hbf : φ.IsBoxFree) :
    (VariableDomainStructure.ofStructure L M).Satisfies (fun x _ ↦ v x) PUnit.unit φ ↔
      (φ.toFOLFormula hbf).Realize v :=
  satisfies_boxFree_iff_realize (VariableDomainStructure.ofStructure L M) PUnit.unit
    (fun x _ ↦ v x) φ hbf

theorem validIn_ofStructure_iff_realize (M : Type d) [Nonempty M] [L.Structure M]
    (φ : ModalFOFormula L Var) (hbf : φ.IsBoxFree) :
    (VariableDomainStructure.ofStructure L M).ValidIn φ ↔
      ∀ v : Var → M, (φ.toFOLFormula hbf).Realize v := by
  constructor
  · intro hv v
    exact (satisfies_ofStructure_iff_realize M v φ hbf).mp (hv (fun x _ ↦ v x) PUnit.unit)
  · intro hr v w
    cases w
    exact (satisfies_ofStructure_iff_realize M (fun x ↦ v x PUnit.unit) φ hbf).mpr
      (hr (fun x ↦ v x PUnit.unit))

/-- The set $\mathsf{FOL}$ of $\BOX$-free first-order theses in language `L` over `Var`. -/
def FOL (L : FirstOrder.Language.{u, v}) (Var : Type w₀) : Set (ModalFOFormula L Var) :=
  { φ | ∃ h : φ.IsBoxFree,
    ∀ (M : Theory.ModelType.{u, v, max u v w₀} (∅ : L.Theory)) (v : Var → M),
      (φ.toFOLFormula h).Realize v }

theorem mem_FOL_iff {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree) :
    φ ∈ FOL L Var ↔ (∅ : L.Theory) ⊨ᵇ (φ.toFOLFormula hbf) := by
  rw [Theory.models_formula_iff]
  exact ⟨fun h ↦ by change ∃ _, _ at h; exact h.2, fun hm ↦ ⟨hbf, hm⟩⟩

theorem isBoxFree_of_mem_FOL {φ : ModalFOFormula L Var} (h : φ ∈ FOL L Var) : φ.IsBoxFree := by
  change ∃ hbf, _ at h
  exact h.1

theorem mem_FOL_iff_hilbertProves {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree) :
    φ ∈ FOL L Var ↔
      PaperLib.FirstOrder.Language.Theory.HilbertProves (∅ : (L[[Var]]).Theory)
        (Formula.equivSentence (φ.toFOLFormula hbf)) := by
  rw [mem_FOL_iff hbf, Theory.models_formula_iff_onTheory_models_equivSentence]
  have hemp : (L.lhomWithConstants Var).onTheory (∅ : L.Theory) = ∅ := by
    ext σ; simp [LHom.onTheory]
  rw [hemp, PaperLib.FirstOrder.Language.Theory.hilbertProves_iff_models]

theorem exists_countermodel_of_not_mem_FOL {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree)
    (hnot : φ ∉ FOL L Var) :
    ∃ (M : Type (max u v w₀)) (_ : Nonempty M) (_ : L.Structure M) (v : Var → M),
      ¬ (φ.toFOLFormula hbf).Realize v := by
  have hnmod : ¬ ((∅ : L.Theory) ⊨ᵇ (φ.toFOLFormula hbf)) :=
    fun hm ↦ hnot ((mem_FOL_iff hbf).mpr hm)
  rw [Theory.models_formula_iff_onTheory_models_equivSentence] at hnmod
  have hemp : (L.lhomWithConstants Var).onTheory (∅ : L.Theory) = ∅ := by
    ext σ; simp [LHom.onTheory]
  rw [hemp, Theory.models_iff_not_satisfiable, Set.empty_union, Classical.not_not] at hnmod
  obtain ⟨M₀⟩ := hnmod
  have hrealNot : M₀ ⊨ Formula.not (Formula.equivSentence (φ.toFOLFormula hbf)) :=
    Theory.realize_sentence_of_mem _ (Set.mem_singleton _)
  rw [Sentence.realize_not] at hrealNot
  let _ : L.Structure M₀ := (L.lhomWithConstants Var).reduct M₀
  have hne : Nonempty M₀ := inferInstance
  refine ⟨M₀, hne, inferInstance, fun x ↦ (L.con x : M₀), fun hreal ↦ hrealNot ?_⟩
  exact (Formula.realize_equivSentence (M := M₀) (φ.toFOLFormula hbf)).mpr hreal

theorem realize_of_mem_FOL {φ : ModalFOFormula L Var} (h : φ ∈ FOL L Var)
    (M : Type d) [Nonempty M] [L.Structure M] (v : Var → M) :
    ∃ hbf : φ.IsBoxFree, (φ.toFOLFormula hbf).Realize v := by
  have hbf : φ.IsBoxFree := isBoxFree_of_mem_FOL h
  have hmod : (∅ : L.Theory) ⊨ᵇ (φ.toFOLFormula hbf) := (mem_FOL_iff hbf).mp h
  exact ⟨hbf, hmod.realize_formula M⟩

theorem mem_FOL_iff_forall_structure {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree) :
    φ ∈ FOL L Var ↔
      ∀ (M : Type (max u v w₀)) [Nonempty M] [L.Structure M] (v : Var → M),
        (φ.toFOLFormula hbf).Realize v := by
  rw [mem_FOL_iff hbf]
  constructor
  · intro h M _ _ v
    exact h.realize_formula M
  · intro h
    rw [Theory.models_formula_iff]
    intro M v
    exact h M v

theorem mem_FOL_of_forall_validIn {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree)
    (hB : ∀ (B : VariableDomainStructure.{u, v, 0, max u v w₀} L), B.ValidIn φ) :
    φ ∈ FOL L Var := by
  by_contra hnot
  obtain ⟨M, hne, hS, v, hnr⟩ := exists_countermodel_of_not_mem_FOL hbf hnot
  exact hnr ((validIn_ofStructure_iff_realize M φ hbf).mp
    (hB (VariableDomainStructure.ofStructure L M)) v)

theorem validIn_of_mem_FOL {φ : ModalFOFormula L Var} (h : φ ∈ FOL L Var)
    (B : VariableDomainStructure.{u, v, w, d} L) : B.ValidIn φ := by
  have hbf : φ.IsBoxFree := isBoxFree_of_mem_FOL h
  have hmod : (∅ : L.Theory) ⊨ᵇ (φ.toFOLFormula hbf) := (mem_FOL_iff hbf).mp h
  intro v world
  let : Nonempty (B.Dom world) := B.domNonempty world
  let : L.Structure (B.Dom world) := B.struct world
  exact (satisfies_boxFree_iff_realize B world v φ hbf).mpr (hmod.realize_formula (B.Dom world))

theorem mem_FOL_iff_forall_validIn {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree) :
    φ ∈ FOL L Var ↔
      ∀ (B : VariableDomainStructure.{u, v, 0, max u v w₀} L), B.ValidIn φ :=
  ⟨fun h B ↦ validIn_of_mem_FOL h B, mem_FOL_of_forall_validIn hbf⟩

end FOLBridge

section UniversalStructures

open VariableDomainStructure

/-- A variable-domain structure `A` belongs to the universal class $\mathfrak{U}\mathfrak{C}$
iff every $\BOX$-free formula valid in `A` is valid in all variable-domain structures $\mathcal{B}
\in \mathfrak{C}$. -/
def VariableDomainStructure.IsUniversal {L : FirstOrder.Language.{u, v}} (Var : Type w₀)
    (A : VariableDomainStructure.{u, v, w, d} L) : Prop :=
  ∀ φ : ModalFOFormula L Var, φ.IsBoxFree → A.ValidIn φ →
    ∀ B : VariableDomainStructure.{u, v, 0, max u v w₀} L, B.ValidIn φ

theorem VariableDomainStructure.isUniversal_def {L : FirstOrder.Language.{u, v}}
    (Var : Type w₀) (A : VariableDomainStructure.{u, v, w, d} L) :
    A.IsUniversal Var =
      (∀ φ : ModalFOFormula L Var, φ.IsBoxFree → A.ValidIn φ →
        ∀ B : VariableDomainStructure.{u, v, 0, max u v w₀} L, B.ValidIn φ) := rfl

theorem VariableDomainStructure.isUniversal_iff_forall_mem_FOL
    {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    {A : VariableDomainStructure.{u, v, w, d} L} :
    A.IsUniversal Var ↔
      ∀ φ : ModalFOFormula L Var, φ.IsBoxFree → A.ValidIn φ → φ ∈ FOL L Var := by
  refine ⟨fun hU φ hbf hA ↦ (mem_FOL_iff_forall_validIn hbf).mpr (hU φ hbf hA), ?_⟩
  intro hF φ hbf hA B
  exact validIn_of_mem_FOL (hF φ hbf hA) B

theorem VariableDomainStructure.IsUniversal.mem_FOL_of_validIn
    {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    {A : VariableDomainStructure.{u, v, w, d} L} (hU : A.IsUniversal Var)
    {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree) (hA : A.ValidIn φ) : φ ∈ FOL L Var :=
  (isUniversal_iff_forall_mem_FOL.mp hU) φ hbf hA

theorem VariableDomainStructure.IsUniversal.validIn_of_validIn
    {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    {A : VariableDomainStructure.{u, v, w, d} L} (hU : A.IsUniversal Var)
    {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree) (hA : A.ValidIn φ)
    (B : VariableDomainStructure.{u, v, wb, db} L) : B.ValidIn φ :=
  validIn_of_mem_FOL (hU.mem_FOL_of_validIn hbf hA) B

/-- Every universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ falsifies every
$\BOX$-free formula that is not a first-order thesis. -/
theorem VariableDomainStructure.IsUniversal.exists_counterexample_of_not_mem_FOL
    {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    {A : VariableDomainStructure.{u, v, w, d} L} (hU : A.IsUniversal Var)
    {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree) (hnfol : φ ∉ FOL L Var) :
    ∃ (v : A.Valuation Var) (w : A.Worlds), ¬ A.Satisfies v w φ := by
  by_contra hall
  push Not at hall
  exact hnfol (hU.mem_FOL_of_validIn hbf hall)

/-- Universe-lifted copy of a variable-domain structure, lifting world carrier by `wb` and
each world's object domain by `db` while preserving satisfaction up to equivalence. -/
def VariableDomainStructure.ulift {L : FirstOrder.Language.{u, v}}
    (A : VariableDomainStructure.{u, v, w, d} L) :
    VariableDomainStructure.{u, v, max w wb, max d db} L where
  Worlds := ULift.{wb, w} A.Worlds
  worldsNonempty := ⟨ULift.up A.worldsNonempty.some⟩
  Dom w := ULift.{db, d} (A.Dom w.down)
  domNonempty w := ⟨ULift.up (A.domNonempty w.down).some⟩
  struct w :=
    { funMap := fun f xs ↦ ULift.up
        (@Structure.funMap L (A.Dom w.down) (A.struct w.down) _ f fun i ↦ (xs i).down)
      RelMap := fun R xs ↦
        @Structure.RelMap L (A.Dom w.down) (A.struct w.down) _ R fun i ↦ (xs i).down }

@[simp]
theorem VariableDomainStructure.satisfies_ulift_iff {L : FirstOrder.Language.{u, v}}
    (A : VariableDomainStructure.{u, v, w, d} L) {Var : Type w₀}
    (v : (VariableDomainStructure.ulift.{u, v, w, d, wb, db} A).Valuation Var)
    (w : (VariableDomainStructure.ulift.{u, v, w, d, wb, db} A).Worlds)
    (φ : ModalFOFormula L Var) :
    (VariableDomainStructure.ulift.{u, v, w, d, wb, db} A).Satisfies v w φ ↔
      A.Satisfies (fun x w' ↦ (v x (ULift.up w')).down) w.down φ := by
  induction φ generalizing v w with
  | rel R xs => rfl
  | equal x y =>
    simp only [satisfies_equal]
    exact ⟨congrArg ULift.down, congrArg ULift.up⟩
  | neg φ ih => simp only [satisfies_neg, ih]
  | imp φ ψ ih1 ih2 => simp only [satisfies_imp, ih1, ih2]
  | all x φ ih =>
    classical
    rcases w with ⟨w₀⟩
    simp only [satisfies_all]
    constructor
    · intro h a
      have h' := (ih (v.update x ⟨w₀⟩ (ULift.up a)) ⟨w₀⟩).mp (h (ULift.up a))
      refine (satisfies_congr_free (A := A) (fun z _ ↦ ?_)).mp h'
      by_cases hzx : z = x
      · subst hzx
        exact (congrArg ULift.down
          (Valuation.update_self (A := A.ulift) v z ⟨w₀⟩ (ULift.up a))).trans
          (Valuation.update_self (A := A) (fun x w' ↦ (v x ⟨w'⟩).down) z w₀ a).symm
      · exact (congrArg ULift.down
          (Valuation.update_of_ne_var (A := A.ulift) v hzx ⟨w₀⟩ ⟨w₀⟩ (ULift.up a))).trans
          (Valuation.update_of_ne_var (A := A) (fun x w' ↦ (v x ⟨w'⟩).down) hzx w₀ w₀ a).symm
    · intro h ⟨a⟩
      refine (ih (v.update x ⟨w₀⟩ ⟨a⟩) ⟨w₀⟩).mpr ?_
      refine (satisfies_congr_free (A := A) (fun z _ ↦ ?_)).mpr (h a)
      by_cases hzx : z = x
      · subst hzx
        exact (congrArg ULift.down (Valuation.update_self (A := A.ulift) v z ⟨w₀⟩ ⟨a⟩)).trans
          (Valuation.update_self (A := A) (fun x w' ↦ (v x ⟨w'⟩).down) z w₀ a).symm
      · exact (congrArg ULift.down
          (Valuation.update_of_ne_var (A := A.ulift) v hzx ⟨w₀⟩ ⟨w₀⟩ ⟨a⟩)).trans
          (Valuation.update_of_ne_var (A := A) (fun x w' ↦ (v x ⟨w'⟩).down) hzx w₀ w₀ a).symm
  | box φ ih =>
    simp only [satisfies_box]
    constructor
    · intro h v' w'
      exact (ih (fun x u ↦ ULift.up (v' x u.down)) (ULift.up w')).mp
        (h (fun x u ↦ ULift.up (v' x u.down)) (ULift.up w'))
    · intro h v' w'
      exact (ih v' w').mpr (h _ _)

@[simp]
theorem VariableDomainStructure.validIn_ulift_iff {L : FirstOrder.Language.{u, v}}
    (A : VariableDomainStructure.{u, v, w, d} L) {Var : Type w₀} (φ : ModalFOFormula L Var) :
    (VariableDomainStructure.ulift.{u, v, w, d, wb, db} A).ValidIn φ ↔ A.ValidIn φ := by
  constructor
  · intro h v w
    exact (satisfies_ulift_iff A (fun x u ↦ ULift.up (v x u.down)) (ULift.up w) φ).mp
      (h (fun x u ↦ ULift.up (v x u.down)) (ULift.up w))
  · intro h v w
    exact (satisfies_ulift_iff A v w φ).mpr (h _ _)

theorem VariableDomainStructure.IsUniversal.ulift {L : FirstOrder.Language.{u, v}}
    {Var : Type w₀} {A : VariableDomainStructure.{u, v, w, d} L} (hU : A.IsUniversal Var) :
    (VariableDomainStructure.ulift.{u, v, w, d, wb, db} A).IsUniversal Var :=
  fun φ hbf hval ↦ hU φ hbf ((validIn_ulift_iff A φ).mp hval)

/-- Logical validity across universal structures $\mathfrak{U}\mathfrak{C}$. -/
def LogicallyValid (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    (φ : ModalFOFormula L Var) : Prop :=
  ∀ A : VariableDomainStructure.{u, v, max v w₀, max u v w₀} L,
    A.IsUniversal Var → A.ValidIn φ

theorem logicallyValid_def (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    (φ : ModalFOFormula L Var) :
    LogicallyValid L Var φ =
      (∀ A : VariableDomainStructure.{u, v, max v w₀, max u v w₀} L,
        A.IsUniversal Var → A.ValidIn φ) := rfl

theorem botWith_not_mem_FOL (L : FirstOrder.Language.{u, v}) {Var : Type w₀} (x₀ : Var) :
    (ModalFOFormula.botWith x₀ : ModalFOFormula L Var) ∉ FOL L Var := by
  intro hmem
  let : L.Structure PUnit.{1} := Inhabited.trivialStructure L
  have hval := validIn_of_mem_FOL hmem (VariableDomainStructure.ofStructure L PUnit.{1})
  exact satisfies_botWith x₀ (hval (fun _ _ ↦ PUnit.unit) PUnit.unit)

private noncomputable def countermodelWorldData {L : FirstOrder.Language.{u, v}}
    {Var : Type w₀} (w : { φ : ModalFOFormula L Var // φ.IsBoxFree ∧ φ ∉ FOL L Var }) :
    Σ (M : Type (max u v w₀)),
      PLift (Nonempty M) × L.Structure M × (Var → M) :=
  let h := exists_countermodel_of_not_mem_FOL w.2.1 w.2.2
  let M := Classical.choose h
  let hne := Classical.choose (Classical.choose_spec h)
  let hS := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let v :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  ⟨M, ⟨hne⟩, hS, v⟩

/-- Construction of a universal structure in $\mathfrak{U}\mathfrak{C}$ whenever `Var` is
nonempty, witnessing non-vacuity of $\mathfrak{U}\mathfrak{C}$. -/
theorem exists_universal_structure (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    [Nonempty Var] :
    ∃ A : VariableDomainStructure.{u, v, max v w₀, max u v w₀} L, A.IsUniversal Var := by
  let x₀ : Var := Classical.arbitrary Var
  let W := { φ : ModalFOFormula L Var // φ.IsBoxFree ∧ φ ∉ FOL L Var }
  have hW : Nonempty W :=
    ⟨⟨ModalFOFormula.botWith x₀, ModalFOFormula.isBoxFree_botWith x₀,
      botWith_not_mem_FOL L x₀⟩⟩
  let A : VariableDomainStructure.{u, v, max v w₀, max u v w₀} L :=
    { Worlds := W
      worldsNonempty := hW
      Dom := fun w ↦ (countermodelWorldData w).1
      domNonempty := fun w ↦ (countermodelWorldData w).2.1.down
      struct := fun w ↦ (countermodelWorldData w).2.2.1 }
  refine ⟨A, isUniversal_iff_forall_mem_FOL.mpr fun φ hbf hA ↦ ?_⟩
  by_contra hnfol
  let w : W := ⟨φ, hbf, hnfol⟩
  let v : A.Valuation Var := fun x w' ↦ (countermodelWorldData w').2.2.2 x
  have hsat : A.Satisfies v w φ := hA v w
  let : L.Structure (A.Dom w) := A.struct w
  have hreal : (φ.toFOLFormula hbf).Realize (fun x ↦ v x w) :=
    (satisfies_boxFree_iff_realize A w v φ hbf).mp hsat
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_countermodel_of_not_mem_FOL hbf hnfol))))
  exact hspec hreal

private def exPrefix {L : FirstOrder.Language.{u, v}} {Var : Type w₀} (f : ℕ ↪ Var) :
    ℕ → ModalFOFormula L Var → ModalFOFormula L Var
  | 0, φ => φ
  | k + 1, φ => (exPrefix f k φ).ex (f k)

private lemma isBoxFree_exPrefix {L : FirstOrder.Language.{u, v}} {Var : Type w₀} (f : ℕ ↪ Var)
    (n : ℕ) {φ : ModalFOFormula L Var} (h : φ.IsBoxFree) : (exPrefix f n φ).IsBoxFree := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ModalFOFormula.isBoxFree_ex (f n) _).mpr ih

private noncomputable def updateFin {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀} (f : ℕ ↪ Var)
    (v : A.Valuation Var) (w : A.Worlds) :
    (k : ℕ) → (Fin k → A.Dom w) → A.Valuation Var
  | 0, _ => v
  | k + 1, g => (updateFin f v w k (fun i ↦ g i.castSucc)).update (f k) w (g (Fin.last k))

private lemma updateFin_apply_lt {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀} (f : ℕ ↪ Var)
    (v : A.Valuation Var) (w : A.Worlds) (k : ℕ) (g : Fin k → A.Dom w) (i : Fin k) :
    updateFin f v w k g (f i.1) w = g i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [updateFin]
    · have hne : f j.1 ≠ f k := fun h ↦ absurd (f.injective h) (Nat.ne_of_lt j.2)
      simp only [updateFin, Fin.val_castSucc,
        VariableDomainStructure.Valuation.update_of_ne_var _ hne]
      exact ih (fun t ↦ g t.castSucc) j

private lemma satisfies_exPrefix {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀} (f : ℕ ↪ Var)
    (v : A.Valuation Var) (w : A.Worlds) (n : ℕ) (φ : ModalFOFormula L Var) :
    A.Satisfies v w (exPrefix f n φ) ↔
      ∃ g : Fin n → A.Dom w, A.Satisfies (updateFin f v w n g) w φ := by
  induction n generalizing v with
  | zero =>
    refine ⟨fun h ↦ ⟨finZeroElim, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ n ih =>
    simp only [exPrefix, VariableDomainStructure.satisfies_ex, ih]
    constructor
    · rintro ⟨a, g, hg⟩
      refine ⟨Fin.snoc (α := fun _ ↦ A.Dom w) g a, ?_⟩
      have heq : updateFin f v w (n + 1) (Fin.snoc (α := fun _ ↦ A.Dom w) g a) =
          updateFin f (v.update (f n) w a) w n g := by
        change (updateFin f v w n (fun i ↦ Fin.snoc (α := fun _ ↦ A.Dom w) g a i.castSucc)).update
            (f n) w (Fin.snoc (α := fun _ ↦ A.Dom w) g a (Fin.last n)) =
          updateFin f (v.update (f n) w a) w n g
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        suffices hcomm : ∀ (k : ℕ) (hk : k ≤ n) (h : Fin k → A.Dom w),
            (updateFin f v w k h).update (f n) w a = updateFin f (v.update (f n) w a) w k h by
          exact hcomm n le_rfl g
        intro k hk h
        induction k with
        | zero => rfl
        | succ k ihk =>
          have hne : f k ≠ f n := fun he ↦ absurd (f.injective he) (by omega)
          simp only [updateFin,
            VariableDomainStructure.Valuation.update_comm _ hne,
            ihk (Nat.le_of_succ_le hk) _]
      rwa [heq]
    · rintro ⟨g, hg⟩
      refine ⟨g (Fin.last n), fun i ↦ g i.castSucc, ?_⟩
      have heq : updateFin f (v.update (f n) w (g (Fin.last n))) w n (fun i ↦ g i.castSucc) =
          updateFin f v w (n + 1) g := by
        change updateFin f (v.update (f n) w (g (Fin.last n))) w n (fun i ↦ g i.castSucc) =
          (updateFin f v w n (fun i ↦ g i.castSucc)).update (f n) w (g (Fin.last n))
        suffices hcomm : ∀ (k : ℕ) (hk : k ≤ n) (h : Fin k → A.Dom w),
            updateFin f (v.update (f n) w (g (Fin.last n))) w k h =
            (updateFin f v w k h).update (f n) w (g (Fin.last n)) by
          exact hcomm n le_rfl _
        intro k hk h
        induction k with
        | zero => rfl
        | succ k ihk =>
          have hne : f k ≠ f n := fun he ↦ absurd (f.injective he) (by omega)
          simp only [updateFin, ihk (Nat.le_of_succ_le hk),
            VariableDomainStructure.Valuation.update_comm _ hne]
      rwa [heq]

private def exactSizeSentence {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    (f : ℕ ↪ Var) (n : ℕ) : ModalFOFormula L Var :=
  let nePairs : List (ModalFOFormula L Var) :=
    (List.finRange n).flatMap fun i ↦
      ((List.finRange n).filter fun j ↦ j.1 < i.1).map fun j ↦
        ModalFOFormula.neg (.equal (f i.1) (f j.1))
  let cover : ModalFOFormula L Var :=
    (ModalFOFormula.disjList (f 0)
      ((List.finRange n).map fun i ↦ .equal (f n) (f i.1))).all (f n)
  exPrefix f n ((ModalFOFormula.conjList (f 0) nePairs).and cover)

private lemma isBoxFree_exactSizeSentence {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    (f : ℕ ↪ Var) (n : ℕ) : (exactSizeSentence (L := L) f n).IsBoxFree := by
  refine isBoxFree_exPrefix f n ((ModalFOFormula.isBoxFree_and _ _).mpr ⟨?_, ?_⟩)
  · suffices h : ∀ l : List (ModalFOFormula L Var), (∀ ψ ∈ l, ψ.IsBoxFree) →
        (ModalFOFormula.conjList (f 0) l).IsBoxFree by
      apply h
      intro ψ hψ
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hψ
      rcases hψ with ⟨i, _, j, _, rfl⟩
      trivial
    intro l hl
    induction l with
    | nil => exact ModalFOFormula.isBoxFree_topWith (f 0)
    | cons a t ih =>
      exact (ModalFOFormula.isBoxFree_and a _).mpr
        ⟨hl a List.mem_cons_self, ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)⟩
  · rw [ModalFOFormula.isBoxFree_all]
    suffices h : ∀ l : List (ModalFOFormula L Var), (∀ ψ ∈ l, ψ.IsBoxFree) →
        (ModalFOFormula.disjList (f 0) l).IsBoxFree by
      apply h
      intro ψ hψ
      simp only [List.mem_map] at hψ
      rcases hψ with ⟨i, _, rfl⟩
      trivial
    intro l hl
    induction l with
    | nil => exact ModalFOFormula.isBoxFree_botWith (f 0)
    | cons a t ih =>
      exact (ModalFOFormula.isBoxFree_or a _).mpr
        ⟨hl a List.mem_cons_self, ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)⟩

private lemma satisfies_exactSizeSentence_iff {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, w, d} L} {Var : Type w₀} (f : ℕ ↪ Var)
    (v : A.Valuation Var) (w : A.Worlds) (n : ℕ) :
    A.Satisfies v w (exactSizeSentence f n) ↔ Nonempty (A.Dom w ≃ Fin n) := by
  simp only [exactSizeSentence, satisfies_exPrefix, VariableDomainStructure.satisfies_and,
    VariableDomainStructure.satisfies_conjList, List.mem_flatMap, List.mem_finRange,
    List.mem_map, List.mem_filter, VariableDomainStructure.satisfies_all,
    VariableDomainStructure.satisfies_disjList]
  constructor
  · rintro ⟨g, hne, hcov⟩
    have hinj : Function.Injective g := by
      intro i j hij
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hp := hne (.neg (.equal (f j.1) (f i.1)))
          ⟨j, trivial, i, ⟨trivial, by simpa using hlt⟩, rfl⟩
        simp only [VariableDomainStructure.satisfies_neg,
          VariableDomainStructure.satisfies_equal,
          updateFin_apply_lt] at hp
        exact absurd hij.symm hp
      · exact Fin.ext heq
      · have hp := hne (.neg (.equal (f i.1) (f j.1)))
          ⟨i, trivial, j, ⟨trivial, by simpa using hgt⟩, rfl⟩
        simp only [VariableDomainStructure.satisfies_neg,
          VariableDomainStructure.satisfies_equal,
          updateFin_apply_lt] at hp
        exact absurd hij hp
    have hsurj : Function.Surjective g := by
      intro a
      obtain ⟨ψ, ⟨i, _, rfl⟩, ha⟩ := hcov a
      have hne_i : f i.1 ≠ f n := fun h ↦ absurd (f.injective h) (Nat.ne_of_lt i.2)
      simp only [VariableDomainStructure.satisfies_equal,
        VariableDomainStructure.Valuation.update_self,
        VariableDomainStructure.Valuation.update_of_ne_var _ hne_i,
        updateFin_apply_lt] at ha
      exact ⟨i, ha.symm⟩
    exact ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).symm⟩
  · rintro ⟨e⟩
    refine ⟨e.symm, ?_, ?_⟩
    · rintro _ ⟨i, _, j, ⟨_, hji⟩, rfl⟩
      have hij : i ≠ j := fun h ↦ by subst h; simp at hji
      simp only [VariableDomainStructure.satisfies_neg,
        VariableDomainStructure.satisfies_equal,
        updateFin_apply_lt]
      exact e.symm.injective.ne hij
    · intro a
      refine ⟨.equal (f n) (f (e a).1), ⟨e a, trivial, rfl⟩, ?_⟩
      have hne_i : f (e a).1 ≠ f n := fun h ↦ absurd (f.injective h) (Nat.ne_of_lt (e a).2)
      simp only [VariableDomainStructure.satisfies_equal,
        VariableDomainStructure.Valuation.update_self,
        VariableDomainStructure.Valuation.update_of_ne_var _ hne_i,
        updateFin_apply_lt, Equiv.symm_apply_apply]

/-- Every universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ over an infinite variable
type has infinitely many possible worlds. -/
theorem VariableDomainStructure.IsUniversal.infinite_worlds {L : FirstOrder.Language.{u, v}}
    {Var : Type w₀} [Infinite Var] {A : VariableDomainStructure.{u, v, w, d} L}
    (hU : A.IsUniversal Var) : Infinite A.Worlds := by
  let f : ℕ ↪ Var := Infinite.natEmbedding Var
  have hex : ∀ n : ℕ, ∃ w : A.Worlds, Nonempty (A.Dom w ≃ Fin (n + 1)) := by
    intro n
    let φ : ModalFOFormula L Var := (exactSizeSentence f (n + 1)).neg
    have hbf : φ.IsBoxFree := isBoxFree_exactSizeSentence f (n + 1)
    have hnotValid : ¬ ∀ B : VariableDomainStructure.{u, v, 0, max u v w₀} L, B.ValidIn φ := by
      intro hall
      let : L.Structure (ULift.{max u v w₀, 0} (Fin (n + 1))) :=
        Inhabited.trivialStructure L
      let B := VariableDomainStructure.ofStructure L (ULift.{max u v w₀, 0} (Fin (n + 1)))
      let vB : B.Valuation Var := fun _ _ ↦ ULift.up (0 : Fin (n + 1))
      let wB : B.Worlds := PUnit.unit
      have hv := hall B vB wB
      have heq : Nonempty (B.Dom wB ≃ Fin (n + 1)) := ⟨Equiv.ulift⟩
      exact hv ((satisfies_exactSizeSentence_iff f vB wB (n + 1)).mpr heq)
    have hnotA : ¬ A.ValidIn φ := fun hA ↦ hnotValid (hU φ hbf hA)
    change ¬ A.ValidIn (exactSizeSentence f (n + 1)).neg at hnotA
    simp only [VariableDomainStructure.validIn_def, not_forall,
      VariableDomainStructure.satisfies_neg, Classical.not_not] at hnotA
    obtain ⟨v, w, hw⟩ := hnotA
    exact ⟨w, (satisfies_exactSizeSentence_iff f v w (n + 1)).mp hw⟩
  choose g hg using hex
  refine Infinite.of_injective g fun n m hnm ↦ ?_
  obtain ⟨en⟩ := hg n
  obtain ⟨em⟩ := hg m
  have heq : Fin (n + 1) ≃ Fin (m + 1) := en.symm.trans (hnm ▸ em)
  have hcard := Fintype.card_congr heq
  simpa using hcard

/-- Every universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ over an infinite variable
type has infinitely many total objects across its world domains $\bigcup_w \mathcal{D}_w$. -/
theorem VariableDomainStructure.IsUniversal.infinite_sigma_dom {L : FirstOrder.Language.{u, v}}
    {Var : Type w₀} [Infinite Var] {A : VariableDomainStructure.{u, v, w, d} L}
    (hU : A.IsUniversal Var) : Infinite (Σ w : A.Worlds, A.Dom w) := by
  have : Infinite A.Worlds := hU.infinite_worlds
  exact Infinite.of_injective (fun w : A.Worlds ↦ ⟨w, (A.domNonempty w).some⟩)
    fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1

end UniversalStructures

end Papers.arxiv_2406_16133
