module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.HomOr
import Mathlib.Tactic.FinCases

/-!
# Tractable OR-Construction: Component Decomposition and Fixing Lemmas (Section 3.1)

This module formalizes:
- The `S`-component decomposition of `CSP(OR_T[A₁, A₂])` (`orTractable_inCSP_iff_components`),
  used in Lemma 3.11, Corollary 3.12, and Theorem 5.8.
- **Lemma 3.13 (`lem:fixingIntegerSolutionInOr`)**: both the counterexample when `Z = ∅`
  (`lem_fixingIntegerSolutionInOr_empty_counterexample`) and the sharp repaired theorem under
  `Z.Nonempty` (together with Claims A, B, and C).
-/

public section

namespace Papers.arxiv_2407_09097

universe u v

open FirstOrder Language Structure Finset

private theorem eqRec_partialHom_apply_tr {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] {X Y : Finset B} (h : X = Y)
    (f : PartialHom L (B := B) (A := A) X) (x : B) (hxY : x ∈ Y) :
    (h ▸ f : PartialHom L (B := B) (A := A) Y) ⟨x, hxY⟩ = f ⟨x, h ▸ hxY⟩ := by
  subst h; rfl

/-! ### `S`-Component Decomposition for `OR_T[A₁, A₂]` -/

/-- A vertex `v` of an `orLang L₁ L₂`-structure `C` is a `τ₁`-vertex if it appears in some
`τ₁`-relation tuple or as the first coordinate of some `S`-pair. -/
def IsLeftVert {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] (v : C) : Prop :=
  (∃ (r : ℕ) (R₁ : L₁.Relations r) (t : Fin r → C),
    RelMap (L := orLang L₁ L₂) (OrRel.left R₁) t ∧ ∃ j, t j = v) ∨
  (∃ w : C, RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![v, w])

/-- Unfolding lemma for `IsLeftVert`. -/
theorem isLeftVert_iff {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] (v : C) :
    IsLeftVert (L₁ := L₁) (L₂ := L₂) C v ↔
      (∃ (r : ℕ) (R₁ : L₁.Relations r) (t : Fin r → C),
        RelMap (L := orLang L₁ L₂) (OrRel.left R₁) t ∧ ∃ j, t j = v) ∨
      (∃ w : C, RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![v, w]) :=
  Iff.rfl

/-- A vertex `v` of an `orLang L₁ L₂`-structure `C` is a `τ₂`-vertex if it appears in some
`τ₂`-relation tuple or as the second coordinate of some `S`-pair. -/
def IsRightVert {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] (v : C) : Prop :=
  (∃ (r : ℕ) (R₂ : L₂.Relations r) (t : Fin r → C),
    RelMap (L := orLang L₁ L₂) (OrRel.right R₂) t ∧ ∃ j, t j = v) ∨
  (∃ w : C, RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![w, v])

/-- Unfolding lemma for `IsRightVert`. -/
theorem isRightVert_iff {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C]
    (v : C) :
    IsRightVert (L₁ := L₁) (L₂ := L₂) C v ↔
      (∃ (r : ℕ) (R₂ : L₂.Relations r) (t : Fin r → C),
        RelMap (L := orLang L₁ L₂) (OrRel.right R₂) t ∧ ∃ j, t j = v) ∨
      (∃ w : C, RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![w, v]) :=
  Iff.rfl

/-- Undirected Gaifman adjacency on an `orLang L₁ L₂`-structure `C` (spanning `τ₁`-relations,
`τ₂`-relations, and undirected `S`-edges). -/
def orAdj {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] (u w : C) : Prop :=
  (∃ (r : ℕ) (R₁ : L₁.Relations r) (t : Fin r → C),
    RelMap (L := orLang L₁ L₂) (OrRel.left R₁) t ∧ (∃ i, t i = u) ∧ (∃ j, t j = w)) ∨
  (∃ (r : ℕ) (R₂ : L₂.Relations r) (t : Fin r → C),
    RelMap (L := orLang L₁ L₂) (OrRel.right R₂) t ∧ (∃ i, t i = u) ∧ (∃ j, t j = w)) ∨
  RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![u, w] ∨
  RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![w, u]

/-- Unfolding lemma for `orAdj`. -/
theorem orAdj_iff {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] (u w : C) :
    orAdj (L₁ := L₁) (L₂ := L₂) C u w ↔
      (∃ (r : ℕ) (R₁ : L₁.Relations r) (t : Fin r → C),
        RelMap (L := orLang L₁ L₂) (OrRel.left R₁) t ∧ (∃ i, t i = u) ∧ (∃ j, t j = w)) ∨
      (∃ (r : ℕ) (R₂ : L₂.Relations r) (t : Fin r → C),
        RelMap (L := orLang L₁ L₂) (OrRel.right R₂) t ∧ (∃ i, t i = u) ∧ (∃ j, t j = w)) ∨
      RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![u, w] ∨
      RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![w, u] := Iff.rfl

/-- Symmetry of `orAdj`. -/
theorem orAdj_symm {L₁ L₂ : Language.{u, v}} {C : Type*} [(orLang L₁ L₂).Structure C]
    {u w : C} (h : orAdj (L₁ := L₁) (L₂ := L₂) C u w) :
    orAdj (L₁ := L₁) (L₂ := L₂) C w u := by
  rcases h with ⟨r, R₁, t, ht, hi, hj⟩ | ⟨r, R₂, t, ht, hi, hj⟩ | hS | hS
  · exact Or.inl ⟨r, R₁, t, ht, hj, hi⟩
  · exact Or.inr (Or.inl ⟨r, R₂, t, ht, hj, hi⟩)
  · exact Or.inr (Or.inr (Or.inr hS))
  · exact Or.inr (Or.inr (Or.inl hS))

/-- Connectedness (`S`-component equivalence relation) on `C`: reflexive-transitive closure of
`orAdj C`. -/
def orConn {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] (u w : C) : Prop :=
  Relation.ReflTransGen (orAdj (L₁ := L₁) (L₂ := L₂) C) u w

/-- Unfolding lemma for `orConn`. -/
theorem orConn_iff {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] (u w : C) :
    orConn (L₁ := L₁) (L₂ := L₂) C u w ↔
      Relation.ReflTransGen (orAdj (L₁ := L₁) (L₂ := L₂) C) u w := Iff.rfl

/-- Equivalence relation (setoid) for `orConn C`. -/
def orConnSetoid {L₁ L₂ : Language.{u, v}} (C : Type*) [(orLang L₁ L₂).Structure C] : Setoid C where
  r := orConn (L₁ := L₁) (L₂ := L₂) C
  iseqv :=
    { refl := fun _ ↦ Relation.ReflTransGen.refl
      symm := fun {u w} h ↦ by
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hadj ih => exact (Relation.ReflTransGen.single (orAdj_symm hadj)).trans ih
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Induced `L₁`-structure on a subset `S ⊆ C` of an `orLang L₁ L₂`-structure `C`. -/
@[instance_reducible, expose]
def orLeftSubStruct {L₁ L₂ : Language.{u, v}} [L₁.IsRelational]
    {C : Type*} [(orLang L₁ L₂).Structure C] (S : Set C) : L₁.Structure {u : C // u ∈ S} where
  funMap fn := isEmptyElim fn
  RelMap R₁ t := RelMap (L := orLang L₁ L₂) (OrRel.left R₁) (Subtype.val ∘ t)

/-- Induced `L₂`-structure on a subset `S ⊆ C` of an `orLang L₁ L₂`-structure `C`. -/
@[instance_reducible, expose]
def orRightSubStruct {L₁ L₂ : Language.{u, v}} [L₂.IsRelational]
    {C : Type*} [(orLang L₁ L₂).Structure C] (S : Set C) : L₂.Structure {u : C // u ∈ S} where
  funMap fn := isEmptyElim fn
  RelMap R₂ t := RelMap (L := orLang L₁ L₂) (OrRel.right R₂) (Subtype.val ∘ t)

/-- **`S`-component characterization of `CSP(OR_T[A₁, A₂])`** (core structural claim of
Lemma 3.11 / Corollary 3.12 / Theorem 5.8): an `orLang L₁ L₂`-structure `C` maps homomorphically
to `OR_T[A₁, A₂]` if and only if no vertex is both a `τ₁`-vertex and a `τ₂`-vertex, and in every
`orConn`-component `D` either `C[D|_1] ∈ CSP(A₁)` or `C[D|_2] ∈ CSP(A₂)`. -/
theorem orTractable_inCSP_iff_components {L₁ L₂ : Language.{u, v}}
    [L₁.IsRelational] [L₂.IsRelational]
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ C : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [(orLang L₁ L₂).Structure C] :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    InCSP (orLang L₁ L₂) (OrElem A₁ A₂) C ↔
      (∀ v : C, ¬ (IsLeftVert (L₁ := L₁) (L₂ := L₂) C v ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) C v)) ∧
      (∀ v : C,
        (let _ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
            {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) C u};
          InCSP L₁ A₁
            {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) C u}) ∨
        (let _ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
            {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) C u};
          InCSP L₂ A₂
            {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧
              IsRightVert (L₁ := L₁) (L₂ := L₂) C u})) := by
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  constructor
  · intro hCSP
    obtain ⟨f⟩ := inCSP_iff.mp hCSP
    have hL_img : ∀ v : C, IsLeftVert (L₁ := L₁) (L₂ := L₂) C v →
        (∃ a₁, f v = .inl a₁) ∨ f v = .c1 := by
      intro v hv
      rcases hv with ⟨r, R₁, t, ht, j, hj⟩ | ⟨w, hw⟩
      · rcases f.map_rel' (.left R₁) t ht with ⟨u, hu, _⟩ | hc | ⟨_, ⟨_, _, ha, _⟩, _⟩
        · left; refine ⟨u j, ?_⟩
          have h1 : f (t j) = OrElem.inl (u j) := congrFun hu j; rwa [hj] at h1
        · right; have h1 : f (t j) = .c1 := hc j; rwa [hj] at h1
        · exact False.elim ha
      · rcases f.map_rel' .sep ![v, w] hw with ⟨⟨a₁, ha₁⟩, _⟩ | ⟨hc | ⟨_, ha, _⟩, _⟩
        · exact Or.inl ⟨a₁, ha₁⟩
        · exact Or.inr hc
        · exact False.elim ha
    have hR_img : ∀ v : C, IsRightVert (L₁ := L₁) (L₂ := L₂) C v →
        (∃ a₂, f v = .inr a₂) ∨ f v = .c2 := by
      intro v hv
      rcases hv with ⟨r, R₂, t, ht, j, hj⟩ | ⟨w, hw⟩
      · rcases f.map_rel' (.right R₂) t ht with ⟨u, hu, _⟩ | hc | ⟨_, ⟨_, _, ha, _⟩, _⟩
        · left; refine ⟨u j, ?_⟩
          have h1 : f (t j) = OrElem.inr (u j) := congrFun hu j; rwa [hj] at h1
        · right; have h1 : f (t j) = .c2 := hc j; rwa [hj] at h1
        · exact False.elim ha
      · rcases f.map_rel' .sep ![w, v] hw with ⟨_, hc | ⟨_, ha, _⟩⟩ | ⟨_, ⟨a₂, ha₂⟩⟩
        · exact Or.inr hc
        · exact False.elim ha
        · exact Or.inl ⟨a₂, ha₂⟩
    have hdisj : ∀ v : C, ¬ (IsLeftVert (L₁ := L₁) (L₂ := L₂) C v ∧
        IsRightVert (L₁ := L₁) (L₂ := L₂) C v) := by
      intro v ⟨hvL, hvR⟩
      rcases hL_img v hvL with ⟨a₁, h1⟩ | h1 <;> rcases hR_img v hvR with ⟨a₂, h2⟩ | h2 <;>
        cases h1.symm.trans h2
    refine ⟨hdisj, fun v ↦ ?_⟩
    let Good : C → Prop := fun u ↦ (∃ a₁, f u = .inl a₁) ∨ f u = .c2
    have hGood_adj : ∀ u w : C, orAdj (L₁ := L₁) (L₂ := L₂) C u w → (Good u ↔ Good w) := by
      intro u w hadj
      rcases hadj with ⟨r, R₁, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨r, R₂, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩ |
          hS | hS
      · rcases f.map_rel' (.left R₁) t ht with ⟨u', hu', _⟩ | hc | ⟨_, ⟨_, _, ha, _⟩, _⟩
        · have hfi : f u = .inl (u' i) := by
            have h1 : f (t i) = OrElem.inl (u' i) := congrFun hu' i; rwa [hi] at h1
          have hfj : f w = .inl (u' j) := by
            have h1 : f (t j) = OrElem.inl (u' j) := congrFun hu' j; rwa [hj] at h1
          exact ⟨fun _ ↦ Or.inl ⟨u' j, hfj⟩, fun _ ↦ Or.inl ⟨u' i, hfi⟩⟩
        · have hfi : f u = .c1 := by have h1 : f (t i) = .c1 := hc i; rwa [hi] at h1
          have hfj : f w = .c1 := by have h1 : f (t j) = .c1 := hc j; rwa [hj] at h1
          simp [Good, hfi, hfj]
        · exact False.elim ha
      · rcases f.map_rel' (.right R₂) t ht with ⟨u', hu', _⟩ | hc | ⟨_, ⟨_, _, ha, _⟩, _⟩
        · have hfi : f u = .inr (u' i) := by
            have h1 : f (t i) = OrElem.inr (u' i) := congrFun hu' i; rwa [hi] at h1
          have hfj : f w = .inr (u' j) := by
            have h1 : f (t j) = OrElem.inr (u' j) := congrFun hu' j; rwa [hj] at h1
          simp [Good, hfi, hfj]
        · have hfi : f u = .c2 := by have h1 : f (t i) = .c2 := hc i; rwa [hi] at h1
          have hfj : f w = .c2 := by have h1 : f (t j) = .c2 := hc j; rwa [hj] at h1
          simp [Good, hfi, hfj]
        · exact False.elim ha
      · rcases f.map_rel' .sep ![u, w] hS with ⟨⟨a₁, hfu⟩, hfw | ⟨_, ha, _⟩⟩ |
            ⟨hfu | ⟨_, ha, _⟩, ⟨a₂, hfw⟩⟩
        · have hfu' : f u = .inl a₁ := hfu; have hfw' : f w = .c2 := hfw
          simp [Good, hfu', hfw']
        · exact False.elim ha
        · have hfu' : f u = .c1 := hfu; have hfw' : f w = .inr a₂ := hfw
          simp [Good, hfu', hfw']
        · exact False.elim ha
      · rcases f.map_rel' .sep ![w, u] hS with ⟨⟨a₁, hfw⟩, hfu | ⟨_, ha, _⟩⟩ |
            ⟨hfw | ⟨_, ha, _⟩, ⟨a₂, hfu⟩⟩
        · have hfw' : f w = .inl a₁ := hfw; have hfu' : f u = .c2 := hfu
          simp [Good, hfu', hfw']
        · exact False.elim ha
        · have hfw' : f w = .c1 := hfw; have hfu' : f u = .inr a₂ := hfu
          simp [Good, hfu', hfw']
        · exact False.elim ha
    have hGood_conn : ∀ u : C, orConn (L₁ := L₁) (L₂ := L₂) C v u → (Good v ↔ Good u) := by
      intro u hconn
      induction hconn with
      | refl => exact Iff.rfl
      | tail _ hadj ih => exact ih.trans (hGood_adj _ _ hadj)
    by_cases hvG : Good v
    · left
      let _ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
        {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) C u}
      rw [inCSP_iff]
      have hall : ∀ u : {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧
          IsLeftVert (L₁ := L₁) (L₂ := L₂) C u}, ∃ a₁, f u.1 = .inl a₁ := by
        intro u
        have hGu : Good u.1 := (hGood_conn u.1 u.2.1).mp hvG
        rcases hL_img u.1 u.2.2 with h1 | hc1
        · exact h1
        · rcases hGu with ⟨a₁, ha₁⟩ | hc2
          · exact ⟨a₁, ha₁⟩
          · cases hc1.symm.trans hc2
      choose g hg using hall
      refine ⟨{ toFun := g
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R₁ t ht ↦ ?_ }⟩
      rcases f.map_rel' (.left R₁) (Subtype.val ∘ t) ht with
          ⟨u', hu', hru'⟩ | hc1 | ⟨_, ⟨_, _, ha, _⟩, _⟩
      · have hEq : g ∘ t = u' := funext fun j ↦ by
          have h1 : f (t j).1 = OrElem.inl (u' j) := congrFun hu' j
          rw [hg (t j)] at h1
          exact OrElem.inl.inj h1
        exact hEq.symm ▸ hru'
      · cases r with
        | zero => exact isEmptyElim R₁
        | succ m =>
          have h1 : f (t 0).1 = .c1 := hc1 0
          rw [hg (t 0)] at h1
          exact absurd h1 (by simp)
      · exact False.elim ha
    · right
      let _ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
        {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) C u}
      rw [inCSP_iff]
      have hall : ∀ u : {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧
          IsRightVert (L₁ := L₁) (L₂ := L₂) C u}, ∃ a₂, f u.1 = .inr a₂ := by
        intro u
        have hGu : ¬ Good u.1 := fun h ↦ hvG ((hGood_conn u.1 u.2.1).mpr h)
        rcases hR_img u.1 u.2.2 with h2 | hc2
        · exact h2
        · exact absurd (Or.inr hc2) hGu
      choose g hg using hall
      refine ⟨{ toFun := g
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R₂ t ht ↦ ?_ }⟩
      rcases f.map_rel' (.right R₂) (Subtype.val ∘ t) ht with
          ⟨u', hu', hru'⟩ | hc2 | ⟨_, ⟨_, _, ha, _⟩, _⟩
      · have hEq : g ∘ t = u' := funext fun j ↦ by
          have h1 : f (t j).1 = OrElem.inr (u' j) := congrFun hu' j
          rw [hg (t j)] at h1
          exact OrElem.inr.inj h1
        exact hEq.symm ▸ hru'
      · cases r with
        | zero => exact isEmptyElim R₂
        | succ m =>
          have h1 : f (t 0).1 = .c2 := hc2 0
          rw [hg (t 0)] at h1
          exact absurd h1 (by simp)
      · exact False.elim ha
  · rintro ⟨hdisj, hcomp⟩
    rw [inCSP_iff]
    classical
    let Q := Quotient (orConnSetoid (L₁ := L₁) (L₂ := L₂) C)
    let P₁ : Q → Prop := fun q ↦
      let _ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
        {w : C | orConn (L₁ := L₁) (L₂ := L₂) C q.out w ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) C w}
      Nonempty ({w : C // orConn (L₁ := L₁) (L₂ := L₂) C q.out w ∧
        IsLeftVert (L₁ := L₁) (L₂ := L₂) C w} →[L₁] A₁)
    let P₂ : Q → Prop := fun q ↦
      let _ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
        {w : C | orConn (L₁ := L₁) (L₂ := L₂) C q.out w ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) C w}
      Nonempty ({w : C // orConn (L₁ := L₁) (L₂ := L₂) C q.out w ∧
        IsRightVert (L₁ := L₁) (L₂ := L₂) C w} →[L₂] A₂)
    have hq_choice : ∀ q : Q, P₁ q ∨ P₂ q := fun q ↦ by
      rcases hcomp q.out with h1 | h2
      · left
        let _ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
          {w : C | orConn (L₁ := L₁) (L₂ := L₂) C q.out w ∧
            IsLeftVert (L₁ := L₁) (L₂ := L₂) C w}
        exact inCSP_iff.mp h1
      · right
        let _ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
          {w : C | orConn (L₁ := L₁) (L₂ := L₂) C q.out w ∧
            IsRightVert (L₁ := L₁) (L₂ := L₂) C w}
        exact inCSP_iff.mp h2
    let mapOnClass : ∀ (q : Q) (u : C), orConn (L₁ := L₁) (L₂ := L₂) C q.out u →
        OrElem A₁ A₂ := fun q u hconn ↦
      if h1 : P₁ q then
        if hL : IsLeftVert (L₁ := L₁) (L₂ := L₂) C u then
          OrElem.inl (Classical.choice h1 ⟨u, hconn, hL⟩)
        else if IsRightVert (L₁ := L₁) (L₂ := L₂) C u then .c2 else .c1
      else
        if hR : IsRightVert (L₁ := L₁) (L₂ := L₂) C u then
          OrElem.inr (Classical.choice ((hq_choice q).resolve_left h1) ⟨u, hconn, hR⟩)
        else .c1
    let toF : C → OrElem A₁ A₂ := fun u ↦
      mapOnClass (Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) u) u
        (Quotient.exact (Quotient.out_eq (Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) u)))
    have htoF_eq : ∀ (q : Q) (u : C)
        (hq : Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) u = q)
        (hconn : orConn (L₁ := L₁) (L₂ := L₂) C q.out u), toF u = mapOnClass q u hconn := by
      intro q u hq hconn
      dsimp only [toF]
      subst hq; rfl
    refine ⟨{ toFun := toF
              map_fun' := fun fn ↦ isEmptyElim fn
              map_rel' := fun {r} R t ht ↦ ?_ }⟩
    cases R with
    | left R₁ =>
      cases r with
      | zero => exact isEmptyElim R₁
      | succ m =>
        have hL_all : ∀ j, IsLeftVert (L₁ := L₁) (L₂ := L₂) C (t j) :=
          fun j ↦ Or.inl ⟨m + 1, R₁, t, ht, j, rfl⟩
        have hq_eq : ∀ j, Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t j) =
            Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t 0) := fun j ↦
          Quotient.sound (Relation.ReflTransGen.single
            (Or.inl ⟨m + 1, R₁, t, ht, ⟨j, rfl⟩, ⟨0, rfl⟩⟩))
        let q0 : Q := Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t 0)
        have hconn_all : ∀ j, orConn (L₁ := L₁) (L₂ := L₂) C q0.out (t j) := fun j ↦
          Quotient.exact ((Quotient.out_eq q0).trans (hq_eq j).symm)
        by_cases h1 : P₁ q0
        · let _ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
            {w : C | orConn (L₁ := L₁) (L₂ := L₂) C q0.out w ∧
              IsLeftVert (L₁ := L₁) (L₂ := L₂) C w}
          let f₁ := Classical.choice h1
          refine Or.inl ⟨fun j ↦ f₁ ⟨t j, hconn_all j, hL_all j⟩, funext fun j ↦ ?_,
            f₁.map_rel' R₁ (fun j ↦ ⟨t j, hconn_all j, hL_all j⟩) ht⟩
          dsimp only [Function.comp_apply]
          rw [htoF_eq q0 (t j) (hq_eq j) (hconn_all j)]
          dsimp only [mapOnClass]
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true (hL_all j))]
        · refine Or.inr (Or.inl fun j ↦ ?_)
          have hnotR : ¬ IsRightVert (L₁ := L₁) (L₂ := L₂) C (t j) :=
            fun hR ↦ hdisj (t j) ⟨hL_all j, hR⟩
          dsimp only [Function.comp_apply]
          rw [htoF_eq q0 (t j) (hq_eq j) (hconn_all j)]
          dsimp only [mapOnClass]
          rw [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false hnotR)]
    | right R₂ =>
      cases r with
      | zero => exact isEmptyElim R₂
      | succ m =>
        have hR_all : ∀ j, IsRightVert (L₁ := L₁) (L₂ := L₂) C (t j) :=
          fun j ↦ Or.inl ⟨m + 1, R₂, t, ht, j, rfl⟩
        have hq_eq : ∀ j, Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t j) =
            Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t 0) := fun j ↦
          Quotient.sound (Relation.ReflTransGen.single
            (Or.inr (Or.inl ⟨m + 1, R₂, t, ht, ⟨j, rfl⟩, ⟨0, rfl⟩⟩)))
        let q0 : Q := Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t 0)
        have hconn_all : ∀ j, orConn (L₁ := L₁) (L₂ := L₂) C q0.out (t j) := fun j ↦
          Quotient.exact ((Quotient.out_eq q0).trans (hq_eq j).symm)
        by_cases h1 : P₁ q0
        · refine Or.inr (Or.inl fun j ↦ ?_)
          have hnotL : ¬ IsLeftVert (L₁ := L₁) (L₂ := L₂) C (t j) :=
            fun hL ↦ hdisj (t j) ⟨hL, hR_all j⟩
          dsimp only [Function.comp_apply]
          rw [htoF_eq q0 (t j) (hq_eq j) (hconn_all j)]
          dsimp only [mapOnClass]
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hnotL)]
          simp [hR_all j]
        · let _ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
            {w : C | orConn (L₁ := L₁) (L₂ := L₂) C q0.out w ∧
              IsRightVert (L₁ := L₁) (L₂ := L₂) C w}
          let f₂ := Classical.choice ((hq_choice q0).resolve_left h1)
          refine Or.inl ⟨fun j ↦ f₂ ⟨t j, hconn_all j, hR_all j⟩, funext fun j ↦ ?_,
            f₂.map_rel' R₂ (fun j ↦ ⟨t j, hconn_all j, hR_all j⟩) ht⟩
          dsimp only [Function.comp_apply]
          rw [htoF_eq q0 (t j) (hq_eq j) (hconn_all j)]
          dsimp only [mapOnClass]
          rw [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_left_of_eq_true (eq_true (hR_all j))]
    | sep =>
      have ht_eq : t = ![t 0, t 1] := funext fun j ↦ by fin_cases j <;> rfl
      have ht' : RelMap (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2) ![t 0, t 1] :=
        ht_eq ▸ ht
      have hL0 : IsLeftVert (L₁ := L₁) (L₂ := L₂) C (t 0) := Or.inr ⟨t 1, ht'⟩
      have hR1 : IsRightVert (L₁ := L₁) (L₂ := L₂) C (t 1) := Or.inr ⟨t 0, ht'⟩
      have hnotR0 : ¬ IsRightVert (L₁ := L₁) (L₂ := L₂) C (t 0) := fun h ↦ hdisj (t 0) ⟨hL0, h⟩
      have hnotL1 : ¬ IsLeftVert (L₁ := L₁) (L₂ := L₂) C (t 1) := fun h ↦ hdisj (t 1) ⟨h, hR1⟩
      have hq01 : Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t 1) =
          Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t 0) :=
        Quotient.sound (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ht'))))
      let q0 : Q := Quotient.mk (orConnSetoid (L₁ := L₁) (L₂ := L₂) C) (t 0)
      have hc0 : orConn (L₁ := L₁) (L₂ := L₂) C q0.out (t 0) := Quotient.exact (Quotient.out_eq q0)
      have hc1 : orConn (L₁ := L₁) (L₂ := L₂) C q0.out (t 1) :=
        Quotient.exact ((Quotient.out_eq q0).trans hq01.symm)
      by_cases h1 : P₁ q0
      · left
        have h0 : toF (t 0) = OrElem.inl (Classical.choice h1 ⟨t 0, hc0, hL0⟩) := by
          rw [htoF_eq q0 (t 0) rfl hc0]; dsimp only [mapOnClass]
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hL0)]
        have h1' : toF (t 1) = .c2 := by
          rw [htoF_eq q0 (t 1) hq01 hc1]; dsimp only [mapOnClass]
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hnotL1)]
          simp [hR1]
        exact ⟨⟨_, h0⟩, Or.inl h1'⟩
      · right
        have h0 : toF (t 0) = .c1 := by
          rw [htoF_eq q0 (t 0) rfl hc0]; dsimp only [mapOnClass]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false hnotR0)]
        have h1' : toF (t 1) =
            OrElem.inr (Classical.choice ((hq_choice q0).resolve_left h1) ⟨t 1, hc1, hR1⟩) := by
          rw [htoF_eq q0 (t 1) hq01 hc1]; dsimp only [mapOnClass]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true hR1)]
        exact ⟨Or.inl h0, ⟨_, h1'⟩⟩

/-! ### Constant Partial Homomorphisms `X ↦ c₁` and `X ↦ c₂` -/

/-- The constant partial homomorphism `X ↦ c₁` on `orEmbedLeft X`. -/
def orConstLeft {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (X : Finset B₁) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  { toFun := fun _ ↦ .c1
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ => exact Or.inr (Or.inl fun _ ↦ rfl)
      | right R₂ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
          cases h'
      | sep =>
        obtain ⟨_, ⟨b₂, hb₂⟩⟩ := ht
        dsimp only at hb₂
        have hmem := (t 1).2
        rw [hb₂] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
        cases h' }

/-- The constant partial homomorphism `X ↦ c₂` on `orEmbedRight X`. -/
def orConstRight {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (X : Finset B₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  { toFun := fun _ ↦ .c2
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
          cases h'
      | right R₂ => exact Or.inr (Or.inl fun _ ↦ rfl)
      | sep =>
        obtain ⟨⟨b₁, hb₁⟩, _⟩ := ht
        dsimp only at hb₁
        have hmem := (t 0).2
        rw [hb₁] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
        cases h' }

/-- Pointwise evaluation of `orConstLeft`. -/
@[simp]
theorem orConstLeft_apply {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (X : Finset B₁) (z : orEmbedLeft (B₂ := B₂) X) :
    orConstLeft (L₁ := L₁) (L₂ := L₂) (A₂ := A₂) W₁ W₂ X z = OrElem.c1 := by
  unfold orConstLeft; rfl

/-- Pointwise evaluation of `orConstRight`. -/
@[simp]
theorem orConstRight_apply {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (X : Finset B₂) (z : orEmbedRight (B₁ := B₁) X) :
    orConstRight (L₁ := L₁) (L₂ := L₂) (A₁ := A₁) W₁ W₂ X z = OrElem.c2 := by
  unfold orConstRight; rfl

/-! ### Lemma 3.13 (`lem:fixingIntegerSolutionInOr`): Counterexample, Claims A–C, and Repair -/

/-- **Counterexample to Lemma 3.13 (`lem:fixingIntegerSolutionInOr`) when `Z = ∅`**:
Without `Z.Nonempty`, the hypothesis `∀ f, c₁ ∈ f(Z) → Φ(x_{Z, f}) = 0` holds vacuously for `Z = ∅`,
yet any integral solution `Φ` lifted from `B₂ ∈ CSP(A₂)` puts weight `1` on `{b₁} ↦ c₁`. -/
theorem lem_fixingIntegerSolutionInOr_empty_counterexample :
    ∃ (L₁ L₂ : Language.{0, 0}) (_ : L₁.IsRelational) (_ : L₂.IsRelational)
      (_ : IsEmpty (L₁.Relations 0)) (_ : IsEmpty (L₂.Relations 0))
      (A₁ A₂ B₁ B₂ : Type) (_ : Fintype A₁) (_ : Fintype A₂)
      (_ : Fintype B₁) (_ : Fintype B₂)
      (_ : L₁.Structure A₁) (_ : L₂.Structure A₂)
      (_ : L₁.Structure B₁) (_ : L₂.Structure B₂)
      (_ : Nonempty B₁) (_ : Nonempty B₂),
      let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
      let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
      ∃ (Φ : CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) 3 → ℚ),
        IsWidthKSolution 3 Φ ∧
        (∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) ∧
        (∀ (f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
            (orEmbedLeft (∅ : Finset B₁))),
          (∃ x, f x = .c1) → Φ ⟨⟨orEmbedLeft ∅, by simp⟩, f⟩ = 0) ∧
        ∃ (X : Finset B₁) (_hX : #X ≤ 2)
          (g : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X)),
          (∃ x, g x = .c1) ∧
          Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ 3)⟩, g⟩ ≠ 0 := by
  classical
  let L : Language.{0, 0} := Language.empty
  let _ : L.Structure Unit := ⟨fun fn ↦ isEmptyElim fn, fun R ↦ isEmptyElim R⟩
  let _ : (orLang L L).Structure (OrElem Unit Unit) := orTractableStruct
  let _ : (orLang L L).Structure (Unit ⊕ Unit) := orInstanceStruct
  let hom : (Unit ⊕ Unit) →[orLang L L] (OrElem Unit Unit) :=
    { toFun := Sum.elim (fun _ ↦ .c1) (fun _ ↦ .inr ())
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun R t ht ↦ by
        cases R with
        | left R₁ => exact isEmptyElim R₁
        | right R₂ => exact isEmptyElim R₂
        | sep =>
          obtain ⟨⟨_, hb₁⟩, ⟨_, hb₂⟩⟩ := ht
          exact Or.inr ⟨Or.inl (by simp [hb₁]), ⟨(), by simp [hb₂]⟩⟩ }
  let Φ : CSPVar (orLang L L) (Unit ⊕ Unit) (OrElem Unit Unit) 3 → ℚ := fun v ↦
    if v.2 = PartialHom.ofHom hom v.1.1 then 1 else 0
  have hΦ_sol : IsWidthKSolution 3 Φ := by
    rw [isWidthKSolution_iff]
    constructor
    · intro X hX b _
      dsimp only
      let _ : DecidableEq (Unit ⊕ Unit) := Classical.decEq _
      intro g
      by_cases hg : g = PartialHom.ofHom hom (X.erase b)
      · dsimp only [Φ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]
        rw [Finset.sum_eq_single (PartialHom.ofHom hom X)]
        · simp
        · intro f _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        · intro hnot; exfalso; apply hnot
          rw [Finset.mem_filter]
          refine ⟨mem_partialHomFinset _, ?_⟩
          rw [hg]; ext x; rfl
      · dsimp only [Φ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        rw [Finset.mem_filter] at hf
        split_ifs with hf_eq
        · exfalso; apply hg
          rw [← hf.2, hf_eq]; ext x; rfl
        · rfl
    · rw [sum_partialHomFinset_empty]
      dsimp only [Φ]
      have : (PartialHom.empty (L := orLang L L) (B := Unit ⊕ Unit) (A := OrElem Unit Unit)) =
          PartialHom.ofHom hom ∅ := Subsingleton.elim _ _
      simp [this]
  refine ⟨L, L, inferInstance, inferInstance, inferInstance, inferInstance,
    Unit, Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Φ, hΦ_sol, fun v ↦ by
      dsimp only [Φ]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩,
    fun f ⟨x, _⟩ ↦ False.elim (by simpa using x.2),
    {()}, by simp, orConstLeft ∅ ∅ {()},
    ⟨⟨Sum.inl (), mem_orEmbedLeft.mpr ⟨(), Finset.mem_singleton_self (), rfl⟩⟩, rfl⟩, ?_⟩
  have heq : orConstLeft (L₁ := L) (L₂ := L) (A₁ := Unit) (A₂ := Unit) (B₁ := Unit) (B₂ := Unit)
      ∅ ∅ {()} = PartialHom.ofHom hom (orEmbedLeft {()}) := by
    ext ⟨x, hx⟩
    obtain ⟨_, _, rfl⟩ := mem_orEmbedLeft.mp hx
    rfl
  dsimp only [Φ]
  simp [heq]

/-- **Claim A of Lemma 3.13 (`clm:fixingIntegerSolutionInOr-A`, left side)**: If `g` on `X ⊆ B₁`
(`|X| ≤ k`) sends some `b ∈ X` into `A₁` and some `b' ∈ X` outside `A₁`, then any width-`(k + 1)`
solution `Φ` for `OR_T[A₁, A₂]` on `OR[B₁, B₂]` assigns `Φ(x_{X, g}) = 0`. -/
theorem clm_fixingIntegerSolutionInOr_A_left {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₂]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (X : Finset B₁) (hX : #X ≤ k)
    (g : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X))
    (hb : ∃ b : orEmbedLeft (B₂ := B₂) X, ∃ a₁ : A₁, g b = .inl a₁)
    (hb' : ∃ b' : orEmbedLeft (B₂ := B₂) X, ∀ a₁ : A₁, g b' ≠ .inl a₁) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩, g⟩ = 0 := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
  obtain ⟨y⟩ := ‹Nonempty B₂›
  let Y : Finset (B₁ ⊕ B₂) := insert (Sum.inr y) (orEmbedLeft X)
  have hy_not : (Sum.inr y : B₁ ⊕ B₂) ∉ orEmbedLeft X := by
    intro h; obtain ⟨_, _, heq⟩ := mem_orEmbedLeft.mp h; cases heq
  have hY_card : #Y ≤ k + 1 := by
    rw [Finset.card_insert_of_notMem hy_not]; simpa using hX
  have hsub : orEmbedLeft (B₂ := B₂) X ⊆ Y := Finset.subset_insert _ _
  have hΦ_eq := lem_csp_iso_subsets hΦ hY_card hsub g
  rw [← hΦ_eq]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  exfalso
  have hres := (Finset.mem_filter.mp hf).2
  obtain ⟨⟨xb, hxb⟩, a₁, ha₁⟩ := hb
  obtain ⟨⟨xb', hxb'⟩, ha₁'⟩ := hb'
  obtain ⟨b₁, _, rfl⟩ := mem_orEmbedLeft.mp hxb
  obtain ⟨b₁', _, rfl⟩ := mem_orEmbedLeft.mp hxb'
  have hf_b : f ⟨Sum.inl b₁, Finset.mem_insert_of_mem hxb⟩ = .inl a₁ := by
    have h1 := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
        (orEmbedLeft X) ↦ p ⟨Sum.inl b₁, hxb⟩) hres
    exact h1.trans ha₁
  have hf_b' : ∀ a : A₁, f ⟨Sum.inl b₁', Finset.mem_insert_of_mem hxb'⟩ ≠ .inl a := by
    have h1 := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
        (orEmbedLeft X) ↦ p ⟨Sum.inl b₁', hxb'⟩) hres
    change f ⟨Sum.inl b₁', Finset.mem_insert_of_mem hxb'⟩ = g ⟨Sum.inl b₁', hxb'⟩ at h1
    rw [h1]; exact ha₁'
  have hs1 := f.map_rel (.sep : (orLang L₁ L₂).Relations 2)
    ![⟨Sum.inl b₁, Finset.mem_insert_of_mem hxb⟩, ⟨Sum.inr y, Finset.mem_insert_self _ _⟩]
    ⟨⟨b₁, rfl⟩, ⟨y, rfl⟩⟩
  have hfy : f ⟨Sum.inr y, Finset.mem_insert_self _ _⟩ = .c2 := by
    rcases hs1 with ⟨_, hc | ⟨_, haW, _⟩⟩ | ⟨hc | ⟨_, haW, _⟩, _⟩
    · exact hc
    · exact False.elim haW
    · have h0 : f ⟨Sum.inl b₁, Finset.mem_insert_of_mem hxb⟩ = .c1 := hc
      cases hf_b.symm.trans h0
    · exact False.elim haW
  have hs2 := f.map_rel (.sep : (orLang L₁ L₂).Relations 2)
    ![⟨Sum.inl b₁', Finset.mem_insert_of_mem hxb'⟩, ⟨Sum.inr y, Finset.mem_insert_self _ _⟩]
    ⟨⟨b₁', rfl⟩, ⟨y, rfl⟩⟩
  rcases hs2 with ⟨⟨a, ha⟩, _⟩ | ⟨_, ⟨a₂, ha₂⟩⟩
  · exact hf_b' a ha
  · have h1 : f ⟨Sum.inr y, Finset.mem_insert_self _ _⟩ = .inr a₂ := ha₂
    cases hfy.symm.trans h1

/-- **Claim B of Lemma 3.13 (`clm:fixingIntegerSolutionInOr-B`, left side)**: If `g` on `X ⊆ B₁`
(`|X| ≤ k`) sends some `b ∈ X` into `A₂ ∪ {c₂}`, then `Φ(x_{X, g}) = 0`. -/
theorem clm_fixingIntegerSolutionInOr_B_left {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₂]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (X : Finset B₁) (hX : #X ≤ k)
    (g : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X))
    (hbad : ∃ b : orEmbedLeft (B₂ := B₂) X, g b = .c2 ∨ ∃ a₂ : A₂, g b = .inr a₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩, g⟩ = 0 := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
  obtain ⟨y⟩ := ‹Nonempty B₂›
  let Y : Finset (B₁ ⊕ B₂) := insert (Sum.inr y) (orEmbedLeft X)
  have hy_not : (Sum.inr y : B₁ ⊕ B₂) ∉ orEmbedLeft X := by
    intro h; obtain ⟨_, _, heq⟩ := mem_orEmbedLeft.mp h; cases heq
  have hY_card : #Y ≤ k + 1 := by
    rw [Finset.card_insert_of_notMem hy_not]; simpa using hX
  have hsub : orEmbedLeft (B₂ := B₂) X ⊆ Y := Finset.subset_insert _ _
  have hΦ_eq := lem_csp_iso_subsets hΦ hY_card hsub g
  rw [← hΦ_eq]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  exfalso
  have hres := (Finset.mem_filter.mp hf).2
  obtain ⟨⟨xb, hxb⟩, hgb⟩ := hbad
  obtain ⟨b₁, _, rfl⟩ := mem_orEmbedLeft.mp hxb
  have hfb : f ⟨Sum.inl b₁, Finset.mem_insert_of_mem hxb⟩ = g ⟨Sum.inl b₁, hxb⟩ := by
    have h1 := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
        (orEmbedLeft X) ↦ p ⟨Sum.inl b₁, hxb⟩) hres
    exact h1
  have hs := f.map_rel (.sep : (orLang L₁ L₂).Relations 2)
    ![⟨Sum.inl b₁, Finset.mem_insert_of_mem hxb⟩, ⟨Sum.inr y, Finset.mem_insert_self _ _⟩]
    ⟨⟨b₁, rfl⟩, ⟨y, rfl⟩⟩
  rcases hs with ⟨⟨a₁, ha₁⟩, _⟩ | ⟨hc1 | ⟨_, haW, _⟩, _⟩
  · have h0 : f ⟨Sum.inl b₁, Finset.mem_insert_of_mem hxb⟩ = .inl a₁ := ha₁
    rw [hfb] at h0
    rcases hgb with hc2 | ⟨a₂, ha₂⟩
    · cases h0.symm.trans hc2
    · cases h0.symm.trans ha₂
  · have h0 : f ⟨Sum.inl b₁, Finset.mem_insert_of_mem hxb⟩ = .c1 := hc1
    rw [hfb] at h0
    rcases hgb with hc2 | ⟨a₂, ha₂⟩
    · cases h0.symm.trans hc2
    · cases h0.symm.trans ha₂
  · exact False.elim haW

/-- **Claim C of Lemma 3.13 (`clm:fixingIntegerSolutionInOr-C`, left side)**: Propagation of
`Φ(x_{X, X ↦ c₁}) = 0` upwards by one element (keeping size `≤ k`) and downwards to any nonempty
subset. -/
theorem clm_fixingIntegerSolutionInOr_C_left {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [DecidableEq B₁]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₂]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (X : Finset B₁) (hX_ne : X.Nonempty) (hX : #X ≤ k)
    (hzero :
      let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
      let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
      Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩,
        orConstLeft ∅ ∅ X⟩ = 0) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    (∀ (b : B₁) (_hb : b ∉ X) (hY : #(insert b X) ≤ k),
      Φ ⟨⟨orEmbedLeft (insert b X),
          by rw [card_orEmbedLeft]; omega⟩,
        orConstLeft ∅ ∅ (insert b X)⟩ = 0) ∧
    (∀ (Y : Finset B₁) (_hY_ne : Y.Nonempty) (hYX : Y ⊆ X),
      Φ ⟨⟨orEmbedLeft Y, by
            rw [card_orEmbedLeft]
            exact (Finset.card_le_card hYX).trans (by omega)⟩,
        orConstLeft ∅ ∅ Y⟩ = 0) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
  have hnonconst_zero : ∀ (Z : Finset B₁) (hZ : #Z ≤ k)
      (f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft Z)),
      (∃ z : orEmbedLeft (B₂ := B₂) Z, f z = .c1) →
      f ≠ orConstLeft ∅ ∅ Z →
      Φ ⟨⟨orEmbedLeft Z, by simpa using (by omega : #Z ≤ k + 1)⟩, f⟩ = 0 := by
    intro Z hZ f ⟨z₁, hz₁⟩ hne
    have hex : ∃ z₂ : orEmbedLeft (B₂ := B₂) Z, f z₂ ≠ .c1 := by
      by_contra hall
      push Not at hall
      exact hne (PartialHom.ext (funext fun z ↦ hall z))
    obtain ⟨z₂, hz₂⟩ := hex
    cases hval : f z₂ with
    | inl a₁ =>
      exact clm_fixingIntegerSolutionInOr_A_left k Φ hΦ Z hZ f ⟨z₂, a₁, hval⟩
        ⟨z₁, fun a h ↦ by cases hz₁.symm.trans h⟩
    | inr a₂ =>
      exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ Z hZ f ⟨z₂, Or.inr ⟨a₂, hval⟩⟩
    | c1 => exact absurd hval hz₂
    | c2 =>
      exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ Z hZ f ⟨z₂, Or.inl hval⟩
  constructor
  · intro b _hb hY
    let Y := insert b X
    have hY_card : #Y ≤ k := hY
    have hsub : orEmbedLeft (B₂ := B₂) X ⊆ orEmbedLeft Y := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_orEmbedLeft.mp hx
      exact mem_orEmbedLeft.mpr ⟨y, Finset.mem_insert_of_mem hy, rfl⟩
    have hΦ_eq := lem_csp_iso_subsets hΦ
      (by rw [card_orEmbedLeft]; omega : #(orEmbedLeft (B₂ := B₂) Y) ≤ k + 1)
      hsub (orConstLeft ∅ ∅ X)
    rw [hzero] at hΦ_eq
    rw [← hΦ_eq]
    symm
    refine Finset.sum_eq_single (orConstLeft ∅ ∅ Y) (fun f hf hne ↦ ?_) (fun hnot_mem ↦ ?_)
    · obtain ⟨x₀, hx₀⟩ := hX_ne
      have hx₀X : (Sum.inl x₀ : B₁ ⊕ B₂) ∈ orEmbedLeft X :=
        mem_orEmbedLeft.mpr ⟨x₀, hx₀, rfl⟩
      have hfx₀ : f ⟨Sum.inl x₀, hsub hx₀X⟩ = .c1 := by
        exact congrArg
          (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X) ↦
            p ⟨Sum.inl x₀, hx₀X⟩) (Finset.mem_filter.mp hf).2
      exact hnonconst_zero Y hY f ⟨⟨Sum.inl x₀, hsub hx₀X⟩, hfx₀⟩ hne
    · exfalso; apply hnot_mem
      refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
      ext x; rfl
  · intro Y hY_ne hYX
    have hsub : orEmbedLeft (B₂ := B₂) Y ⊆ orEmbedLeft X := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_orEmbedLeft.mp hx
      exact mem_orEmbedLeft.mpr ⟨y, hYX hy, rfl⟩
    have hsub_eq := lem_csp_iso_subsets hΦ
      (by simpa using (by omega : #X ≤ k + 1) : #(orEmbedLeft (B₂ := B₂) X) ≤ k + 1)
      hsub (orConstLeft ∅ ∅ Y)
    rw [← hsub_eq]
    have hsingle :
        ∑ f ∈ (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
            (orEmbedLeft X)).filter (fun f ↦ f.restrict hsub = orConstLeft ∅ ∅ Y),
          Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩, f⟩ =
        Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩,
          orConstLeft ∅ ∅ X⟩ := by
      refine Finset.sum_eq_single (orConstLeft ∅ ∅ X) (fun f hf hne ↦ ?_) (fun hnot_mem ↦ ?_)
      · obtain ⟨y₀, hy₀⟩ := hY_ne
        have hy₀Y : (Sum.inl y₀ : B₁ ⊕ B₂) ∈ orEmbedLeft Y :=
          mem_orEmbedLeft.mpr ⟨y₀, hy₀, rfl⟩
        have hfy₀ : f ⟨Sum.inl y₀, hsub hy₀Y⟩ = .c1 := by
          have hres := congrArg
            (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft Y) ↦
              p ⟨Sum.inl y₀, hy₀Y⟩) (Finset.mem_filter.mp hf).2
          exact hres
        exact hnonconst_zero X hX f ⟨⟨Sum.inl y₀, hsub hy₀Y⟩, hfy₀⟩ hne
      · exfalso; apply hnot_mem
        refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
        ext x; rfl
    exact hsingle.trans hzero

/-- **Lemma 3.13 (`lem:fixingIntegerSolutionInOr`, left side, repaired with `Z.Nonempty`)**:
Let `k ≥ 2`, `B₂` nonempty, and `Φ` a solution to `L^{k+1, OR_T[A₁, A₂]}_CSP(OR[B₁, B₂])`.
If there is a nonempty `Z ⊆ B₁` (`|Z| ≤ k`) such that `Φ(x_{Z, f}) = 0` for every partial hom `f`
with `c₁ ∈ f(Z)`, then `Φ(x_{X, g}) = 0` for every `X ⊆ B₁` (`|X| ≤ k`) and every `g` with
`c₁ ∈ g(X)`. -/
theorem lem_fixingIntegerSolutionInOr_left {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₂]
    {k : ℕ} (hk : 2 ≤ k)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (Z : Finset B₁) (hZ_ne : Z.Nonempty) (hZ : #Z ≤ k)
    (hZ_zero :
      let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
      let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
      ∀ f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft Z),
        (∃ z, f z = .c1) →
        Φ ⟨⟨orEmbedLeft Z, by simpa using (by omega : #Z ≤ k + 1)⟩, f⟩ = 0) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    ∀ (X : Finset B₁) (hX : #X ≤ k)
      (g : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X)),
      (∃ x, g x = .c1) →
      Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩, g⟩ = 0 := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  have hZc : Φ ⟨⟨orEmbedLeft Z, by simpa using (by omega : #Z ≤ k + 1)⟩,
      orConstLeft ∅ ∅ Z⟩ = 0 :=
    hZ_zero (orConstLeft ∅ ∅ Z) ⟨⟨Sum.inl z₀, mem_orEmbedLeft.mpr ⟨z₀, hz₀, rfl⟩⟩, rfl⟩
  have hz0_zero : Φ ⟨⟨orEmbedLeft {z₀}, by simp⟩,
      orConstLeft ∅ ∅ {z₀}⟩ = 0 :=
    (clm_fixingIntegerSolutionInOr_C_left k Φ hΦ Z ⟨z₀, hz₀⟩ hZ hZc).2
      {z₀} (Finset.singleton_nonempty z₀) (Finset.singleton_subset_iff.mpr hz₀)
  have hsing : ∀ x₀ : B₁,
      Φ ⟨⟨orEmbedLeft {x₀}, by simp⟩,
        orConstLeft ∅ ∅ {x₀}⟩ = 0 := by
    intro x₀
    by_cases hEq : x₀ = z₀
    · subst hEq; exact hz0_zero
    · have hpair_card : #(insert x₀ {z₀}) ≤ k := by
        rw [Finset.card_insert_of_notMem (by simp [hEq])]; simp; omega
      have hpair_zero := (clm_fixingIntegerSolutionInOr_C_left k Φ hΦ {z₀}
        (Finset.singleton_nonempty z₀) (by simp; omega) hz0_zero).1
        x₀ (by simp [hEq]) hpair_card
      exact (clm_fixingIntegerSolutionInOr_C_left k Φ hΦ (insert x₀ {z₀})
        (Finset.insert_nonempty x₀ {z₀}) hpair_card hpair_zero).2
        {x₀} (Finset.singleton_nonempty x₀) (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_self x₀ {z₀}))
  have hall_const : ∀ (X : Finset B₁), X.Nonempty → (hX : #X ≤ k) →
      Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩,
        orConstLeft ∅ ∅ X⟩ = 0 := by
    intro X
    induction X using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert a S ha ih =>
      intro _ hcard
      by_cases hSne : S.Nonempty
      · have hScard : #S ≤ k := (Finset.card_le_card (Finset.subset_insert a S)).trans hcard
        exact (clm_fixingIntegerSolutionInOr_C_left k Φ hΦ S hSne hScard (ih hSne hScard)).1
          a ha hcard
      · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hS_empty
        exact hsing a
  intro X hX g ⟨x₁, hx₁⟩
  by_cases hconst : g = orConstLeft ∅ ∅ X
  · subst hconst
    obtain ⟨b₁, hb₁, _⟩ := mem_orEmbedLeft.mp x₁.2
    exact hall_const X ⟨b₁, hb₁⟩ hX
  · have hex : ∃ x₂ : orEmbedLeft (B₂ := B₂) X, g x₂ ≠ .c1 := by
      by_contra hall; push Not at hall; exact hconst (PartialHom.ext (funext fun z ↦ hall z))
    obtain ⟨x₂, hx₂⟩ := hex
    cases hval : g x₂ with
    | inl a₁ =>
      exact clm_fixingIntegerSolutionInOr_A_left k Φ hΦ X hX g ⟨x₂, a₁, hval⟩
        ⟨x₁, fun a h ↦ by cases hx₁.symm.trans h⟩
    | inr a₂ =>
      exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ X hX g ⟨x₂, Or.inr ⟨a₂, hval⟩⟩
    | c1 => exact absurd hval hx₂
    | c2 =>
      exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ X hX g ⟨x₂, Or.inl hval⟩

/-- **Claim A of Lemma 3.13 (`clm:fixingIntegerSolutionInOr-A`, right side)**. -/
theorem clm_fixingIntegerSolutionInOr_A_right {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₁]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (X : Finset B₂) (hX : #X ≤ k)
    (g : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X))
    (hb : ∃ b : orEmbedRight (B₁ := B₁) X, ∃ a₂ : A₂, g b = .inr a₂)
    (hb' : ∃ b' : orEmbedRight (B₁ := B₁) X, ∀ a₂ : A₂, g b' ≠ .inr a₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩, g⟩ = 0 := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
  obtain ⟨y⟩ := ‹Nonempty B₁›
  let Y : Finset (B₁ ⊕ B₂) := insert (Sum.inl y) (orEmbedRight X)
  have hy_not : (Sum.inl y : B₁ ⊕ B₂) ∉ orEmbedRight X := by
    intro h; obtain ⟨_, _, heq⟩ := mem_orEmbedRight.mp h; cases heq
  have hY_card : #Y ≤ k + 1 := by
    rw [Finset.card_insert_of_notMem hy_not]; simpa using hX
  have hsub : orEmbedRight (B₁ := B₁) X ⊆ Y := Finset.subset_insert _ _
  have hΦ_eq := lem_csp_iso_subsets hΦ hY_card hsub g
  rw [← hΦ_eq]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  exfalso
  have hres := (Finset.mem_filter.mp hf).2
  obtain ⟨⟨xb, hxb⟩, a₂, ha₂⟩ := hb
  obtain ⟨⟨xb', hxb'⟩, ha₂'⟩ := hb'
  obtain ⟨b₂, _, rfl⟩ := mem_orEmbedRight.mp hxb
  obtain ⟨b₂', _, rfl⟩ := mem_orEmbedRight.mp hxb'
  have hf_b : f ⟨Sum.inr b₂, Finset.mem_insert_of_mem hxb⟩ = .inr a₂ := by
    have h1 := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
        (orEmbedRight X) ↦ p ⟨Sum.inr b₂, hxb⟩) hres
    exact h1.trans ha₂
  have hf_b' : ∀ a : A₂, f ⟨Sum.inr b₂', Finset.mem_insert_of_mem hxb'⟩ ≠ .inr a := by
    have h1 := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
        (orEmbedRight X) ↦ p ⟨Sum.inr b₂', hxb'⟩) hres
    change f ⟨Sum.inr b₂', Finset.mem_insert_of_mem hxb'⟩ = g ⟨Sum.inr b₂', hxb'⟩ at h1
    rw [h1]; exact ha₂'
  have hs1 := f.map_rel (.sep : (orLang L₁ L₂).Relations 2)
    ![⟨Sum.inl y, Finset.mem_insert_self _ _⟩, ⟨Sum.inr b₂, Finset.mem_insert_of_mem hxb⟩]
    ⟨⟨y, rfl⟩, ⟨b₂, rfl⟩⟩
  have hfy : f ⟨Sum.inl y, Finset.mem_insert_self _ _⟩ = .c1 := by
    rcases hs1 with ⟨_, hc | ⟨_, haW, _⟩⟩ | ⟨hc | ⟨_, haW, _⟩, _⟩
    · have h1 : f ⟨Sum.inr b₂, Finset.mem_insert_of_mem hxb⟩ = .c2 := hc
      cases hf_b.symm.trans h1
    · exact False.elim haW
    · exact hc
    · exact False.elim haW
  have hs2 := f.map_rel (.sep : (orLang L₁ L₂).Relations 2)
    ![⟨Sum.inl y, Finset.mem_insert_self _ _⟩, ⟨Sum.inr b₂', Finset.mem_insert_of_mem hxb'⟩]
    ⟨⟨y, rfl⟩, ⟨b₂', rfl⟩⟩
  rcases hs2 with ⟨⟨a₁, ha₁⟩, _⟩ | ⟨_, ⟨a, ha⟩⟩
  · have h0 : f ⟨Sum.inl y, Finset.mem_insert_self _ _⟩ = .inl a₁ := ha₁
    cases hfy.symm.trans h0
  · exact hf_b' a ha

/-- **Claim B of Lemma 3.13 (`clm:fixingIntegerSolutionInOr-B`, right side)**. -/
theorem clm_fixingIntegerSolutionInOr_B_right {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₁]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (X : Finset B₂) (hX : #X ≤ k)
    (g : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X))
    (hbad : ∃ b : orEmbedRight (B₁ := B₁) X, g b = .c1 ∨ ∃ a₁ : A₁, g b = .inl a₁) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩, g⟩ = 0 := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
  obtain ⟨y⟩ := ‹Nonempty B₁›
  let Y : Finset (B₁ ⊕ B₂) := insert (Sum.inl y) (orEmbedRight X)
  have hy_not : (Sum.inl y : B₁ ⊕ B₂) ∉ orEmbedRight X := by
    intro h; obtain ⟨_, _, heq⟩ := mem_orEmbedRight.mp h; cases heq
  have hY_card : #Y ≤ k + 1 := by
    rw [Finset.card_insert_of_notMem hy_not]; simpa using hX
  have hsub : orEmbedRight (B₁ := B₁) X ⊆ Y := Finset.subset_insert _ _
  have hΦ_eq := lem_csp_iso_subsets hΦ hY_card hsub g
  rw [← hΦ_eq]
  refine Finset.sum_eq_zero fun f hf ↦ ?_
  exfalso
  have hres := (Finset.mem_filter.mp hf).2
  obtain ⟨⟨xb, hxb⟩, hgb⟩ := hbad
  obtain ⟨b₂, _, rfl⟩ := mem_orEmbedRight.mp hxb
  have hfb : f ⟨Sum.inr b₂, Finset.mem_insert_of_mem hxb⟩ = g ⟨Sum.inr b₂, hxb⟩ := by
    have h1 := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
        (orEmbedRight X) ↦ p ⟨Sum.inr b₂, hxb⟩) hres
    exact h1
  have hs := f.map_rel (.sep : (orLang L₁ L₂).Relations 2)
    ![⟨Sum.inl y, Finset.mem_insert_self _ _⟩, ⟨Sum.inr b₂, Finset.mem_insert_of_mem hxb⟩]
    ⟨⟨y, rfl⟩, ⟨b₂, rfl⟩⟩
  rcases hs with ⟨_, hc2 | ⟨_, haW, _⟩⟩ | ⟨_, ⟨a₂, ha₂⟩⟩
  · have h1 : f ⟨Sum.inr b₂, Finset.mem_insert_of_mem hxb⟩ = .c2 := hc2
    rw [hfb] at h1
    rcases hgb with hc1 | ⟨a₁, ha₁⟩
    · cases h1.symm.trans hc1
    · cases h1.symm.trans ha₁
  · exact False.elim haW
  · have h1 : f ⟨Sum.inr b₂, Finset.mem_insert_of_mem hxb⟩ = .inr a₂ := ha₂
    rw [hfb] at h1
    rcases hgb with hc1 | ⟨a₁, ha₁⟩
    · cases h1.symm.trans hc1
    · cases h1.symm.trans ha₁

/-- **Claim C of Lemma 3.13 (`clm:fixingIntegerSolutionInOr-C`, right side)**. -/
theorem clm_fixingIntegerSolutionInOr_C_right {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [DecidableEq B₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₁]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (X : Finset B₂) (hX_ne : X.Nonempty) (hX : #X ≤ k)
    (hzero :
      let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
      let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
      Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩,
        orConstRight ∅ ∅ X⟩ = 0) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    (∀ (b : B₂) (_hb : b ∉ X) (hY : #(insert b X) ≤ k),
      Φ ⟨⟨orEmbedRight (insert b X),
          by rw [card_orEmbedRight]; omega⟩,
        orConstRight ∅ ∅ (insert b X)⟩ = 0) ∧
    (∀ (Y : Finset B₂) (_hY_ne : Y.Nonempty) (hYX : Y ⊆ X),
      Φ ⟨⟨orEmbedRight Y, by
            rw [card_orEmbedRight]
            exact (Finset.card_le_card hYX).trans (by omega)⟩,
        orConstRight ∅ ∅ Y⟩ = 0) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
  have hnonconst_zero : ∀ (Z : Finset B₂) (hZ : #Z ≤ k)
      (f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight Z)),
      (∃ z : orEmbedRight (B₁ := B₁) Z, f z = .c2) →
      f ≠ orConstRight ∅ ∅ Z →
      Φ ⟨⟨orEmbedRight Z, by simpa using (by omega : #Z ≤ k + 1)⟩, f⟩ = 0 := by
    intro Z hZ f ⟨z₁, hz₁⟩ hne
    have hex : ∃ z₂ : orEmbedRight (B₁ := B₁) Z, f z₂ ≠ .c2 := by
      by_contra hall; push Not at hall; exact hne (PartialHom.ext (funext fun z ↦ hall z))
    obtain ⟨z₂, hz₂⟩ := hex
    cases hval : f z₂ with
    | inr a₂ =>
      exact clm_fixingIntegerSolutionInOr_A_right k Φ hΦ Z hZ f ⟨z₂, a₂, hval⟩
        ⟨z₁, fun a h ↦ by cases hz₁.symm.trans h⟩
    | inl a₁ =>
      exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ Z hZ f ⟨z₂, Or.inr ⟨a₁, hval⟩⟩
    | c2 => exact absurd hval hz₂
    | c1 =>
      exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ Z hZ f ⟨z₂, Or.inl hval⟩
  constructor
  · intro b _hb hY
    let Y := insert b X
    have hY_card : #Y ≤ k := hY
    have hsub : orEmbedRight (B₁ := B₁) X ⊆ orEmbedRight Y := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_orEmbedRight.mp hx
      exact mem_orEmbedRight.mpr ⟨y, Finset.mem_insert_of_mem hy, rfl⟩
    have hΦ_eq := lem_csp_iso_subsets hΦ
      (by rw [card_orEmbedRight]; omega : #(orEmbedRight (B₁ := B₁) Y) ≤ k + 1)
      hsub (orConstRight ∅ ∅ X)
    rw [hzero] at hΦ_eq
    rw [← hΦ_eq]
    symm
    refine Finset.sum_eq_single (orConstRight ∅ ∅ Y) (fun f hf hne ↦ ?_) (fun hnot_mem ↦ ?_)
    · obtain ⟨x₀, hx₀⟩ := hX_ne
      have hx₀X : (Sum.inr x₀ : B₁ ⊕ B₂) ∈ orEmbedRight X :=
        mem_orEmbedRight.mpr ⟨x₀, hx₀, rfl⟩
      have hfx₀ : f ⟨Sum.inr x₀, hsub hx₀X⟩ = .c2 := by
        exact congrArg
          (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X) ↦
            p ⟨Sum.inr x₀, hx₀X⟩) (Finset.mem_filter.mp hf).2
      exact hnonconst_zero Y hY f ⟨⟨Sum.inr x₀, hsub hx₀X⟩, hfx₀⟩ hne
    · exfalso; apply hnot_mem
      refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
      ext x; rfl
  · intro Y hY_ne hYX
    have hsub : orEmbedRight (B₁ := B₁) Y ⊆ orEmbedRight X := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_orEmbedRight.mp hx
      exact mem_orEmbedRight.mpr ⟨y, hYX hy, rfl⟩
    have hsub_eq := lem_csp_iso_subsets hΦ
      (by simpa using (by omega : #X ≤ k + 1) :
        #(orEmbedRight (B₁ := B₁) X) ≤ k + 1)
      hsub (orConstRight ∅ ∅ Y)
    rw [← hsub_eq]
    have hsingle :
        ∑ f ∈ (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
            (orEmbedRight X)).filter (fun f ↦ f.restrict hsub = orConstRight ∅ ∅ Y),
          Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩, f⟩ =
        Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩,
          orConstRight ∅ ∅ X⟩ := by
      refine Finset.sum_eq_single (orConstRight ∅ ∅ X) (fun f hf hne ↦ ?_) (fun hnot_mem ↦ ?_)
      · obtain ⟨y₀, hy₀⟩ := hY_ne
        have hy₀Y : (Sum.inr y₀ : B₁ ⊕ B₂) ∈ orEmbedRight Y :=
          mem_orEmbedRight.mpr ⟨y₀, hy₀, rfl⟩
        have hfy₀ : f ⟨Sum.inr y₀, hsub hy₀Y⟩ = .c2 := by
          have hres := congrArg
            (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight Y) ↦
              p ⟨Sum.inr y₀, hy₀Y⟩) (Finset.mem_filter.mp hf).2
          exact hres
        exact hnonconst_zero X hX f ⟨⟨Sum.inr y₀, hsub hy₀Y⟩, hfy₀⟩ hne
      · exfalso; apply hnot_mem
        refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
        ext x; rfl
    exact hsingle.trans hzero

/-- **Lemma 3.13 (`lem:fixingIntegerSolutionInOr`, right side, repaired with `Z.Nonempty`)**. -/
theorem lem_fixingIntegerSolutionInOr_right {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₁]
    {k : ℕ} (hk : 2 ≤ k)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (Z : Finset B₂) (hZ_ne : Z.Nonempty) (hZ : #Z ≤ k)
    (hZ_zero :
      let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
      let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
      ∀ f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight Z),
        (∃ z, f z = .c2) →
        Φ ⟨⟨orEmbedRight Z, by simpa using (by omega : #Z ≤ k + 1)⟩, f⟩ = 0) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    ∀ (X : Finset B₂) (hX : #X ≤ k)
      (g : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X)),
      (∃ x, g x = .c2) →
      Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩, g⟩ = 0 := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  dsimp only
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  have hZc : Φ ⟨⟨orEmbedRight Z, by simpa using (by omega : #Z ≤ k + 1)⟩,
      orConstRight ∅ ∅ Z⟩ = 0 :=
    hZ_zero (orConstRight ∅ ∅ Z) ⟨⟨Sum.inr z₀, mem_orEmbedRight.mpr ⟨z₀, hz₀, rfl⟩⟩, rfl⟩
  have hz0_zero : Φ ⟨⟨orEmbedRight {z₀}, by simp⟩,
      orConstRight ∅ ∅ {z₀}⟩ = 0 :=
    (clm_fixingIntegerSolutionInOr_C_right k Φ hΦ Z ⟨z₀, hz₀⟩ hZ hZc).2
      {z₀} (Finset.singleton_nonempty z₀) (Finset.singleton_subset_iff.mpr hz₀)
  have hsing : ∀ x₀ : B₂,
      Φ ⟨⟨orEmbedRight {x₀}, by simp⟩,
        orConstRight ∅ ∅ {x₀}⟩ = 0 := by
    intro x₀
    by_cases hEq : x₀ = z₀
    · subst hEq; exact hz0_zero
    · have hpair_card : #(insert x₀ {z₀}) ≤ k := by
        rw [Finset.card_insert_of_notMem (by simp [hEq])]; simp; omega
      have hpair_zero := (clm_fixingIntegerSolutionInOr_C_right k Φ hΦ {z₀}
        (Finset.singleton_nonempty z₀) (by simp; omega) hz0_zero).1
        x₀ (by simp [hEq]) hpair_card
      exact (clm_fixingIntegerSolutionInOr_C_right k Φ hΦ (insert x₀ {z₀})
        (Finset.insert_nonempty x₀ {z₀}) hpair_card hpair_zero).2
        {x₀} (Finset.singleton_nonempty x₀) (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_self x₀ {z₀}))
  have hall_const : ∀ (X : Finset B₂), X.Nonempty → (hX : #X ≤ k) →
      Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩,
        orConstRight ∅ ∅ X⟩ = 0 := by
    intro X
    induction X using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert a S ha ih =>
      intro _ hcard
      by_cases hSne : S.Nonempty
      · have hScard : #S ≤ k := (Finset.card_le_card (Finset.subset_insert a S)).trans hcard
        exact (clm_fixingIntegerSolutionInOr_C_right k Φ hΦ S hSne hScard (ih hSne hScard)).1
          a ha hcard
      · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hS_empty
        exact hsing a
  intro X hX g ⟨x₁, hx₁⟩
  by_cases hconst : g = orConstRight ∅ ∅ X
  · subst hconst
    obtain ⟨b₂, hb₂, _⟩ := mem_orEmbedRight.mp x₁.2
    exact hall_const X ⟨b₂, hb₂⟩ hX
  · have hex : ∃ x₂ : orEmbedRight (B₁ := B₁) X, g x₂ ≠ .c2 := by
      by_contra hall; push Not at hall; exact hconst (PartialHom.ext (funext fun z ↦ hall z))
    obtain ⟨x₂, hx₂⟩ := hex
    cases hval : g x₂ with
    | inr a₂ =>
      exact clm_fixingIntegerSolutionInOr_A_right k Φ hΦ X hX g ⟨x₂, a₂, hval⟩
        ⟨x₁, fun a h ↦ by cases hx₁.symm.trans h⟩
    | inl a₁ =>
      exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ X hX g ⟨x₂, Or.inr ⟨a₁, hval⟩⟩
    | c2 => exact absurd hval hx₂
    | c1 =>
      exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ X hX g ⟨x₂, Or.inl hval⟩

end Papers.arxiv_2407_09097
