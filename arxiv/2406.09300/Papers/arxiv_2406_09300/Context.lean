module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Marin, Paaras Padhiar, "Nested
   Sequents for Quasi-transitive Modal Logics", arXiv:2406.09300 (v1),
   https://arxiv.org/abs/2406.09300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09300.Syntax

/-!
# Corresponding Formulas, Single-Hole Contexts, and Context Overlap

This module formalizes Definitions 3–5 of Section 2 of Sonia Marin and
Paaras Padhiar, *"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`),
together with two-hole contexts and structural overlap decomposition for nested sequent contexts:

- The corresponding formula `NestedSequent.form` of a nested sequent (Definition 3) and its
  inductive decomposition relation `NestedSequent.FormRel`.
- Single-hole nested sequent contexts `Context Atm` with hole replacement `Context.fill`, depth
  `Context.depth` (Definitions 4–5), outer/inner sequent addition, context composition, and
  iterated modal box chains `Context.chain` / `Context.emptyChain`.
- Two-hole contexts `BiContext Atm` and the 4-way overlap decomposition `Context.overlap` for
  equations `C₁.fill X₁ = C₂.fill X₂`.

## Main declarations

- `NestedSequent.FormRel`, `NestedSequent.form`, `NestedSequent.formRel_form`.
- `Context`, `Context.depth`, `Context.fill`, `Context.addOuter`, `Context.addInner`,
  `Context.compose`, `Context.chain`, `Context.emptyChain`.
- `BiContext`, `BiContext.fill`, `BiContext.leftContext`, `BiContext.rightContext`,
  `ContextOverlap`, `Context.overlap`.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, lines 147–171):
  - Definition 3 (lines 147–157): `NestedSequent.FormRel`, `NestedSequent.form`.
  - Definition 4 (lines 159–163): `Context`, `Context.fill`.
  - Definition 5 (lines 165–171): `Context.depth`.

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2406_09300

universe u

@[expose] public section

/-! ### Corresponding Formula of a Nested Sequent (Definition 3) -/

namespace NestedSequent

section FormulaTranslation

variable {Atm : Type u} [Inhabited Atm]

/-- Ordered-tree formula translation matching Definition 3 on `RawSequent Atm`. -/
def rawForm : RawSequent Atm → Formula Atm
  | .mk [] [] => Formula.bot
  | .mk (A :: fs) bs => A.or (rawForm (.mk fs bs))
  | .mk [] (b :: bs) => (rawForm (.mk [] bs)).or (rawForm b).box

/-- Definitional expansion of `rawForm`. -/
lemma rawForm_def (r : RawSequent Atm) :
    rawForm r = match r with
      | .mk [] [] => Formula.bot
      | .mk (A :: fs) bs => A.or (rawForm (.mk fs bs))
      | .mk [] (b :: bs) => (rawForm (.mk [] bs)).or (rawForm b).box := by
  cases r with
  | mk fs bs =>
    cases fs <;> cases bs <;> simp [rawForm]

/-- Corresponding formula `form(Γ)` of a nested sequent (Definition 3). -/
noncomputable def form (Γ : NestedSequent Atm) : Formula Atm :=
  rawForm (Quotient.out Γ)

/-- Definitional expansion of `NestedSequent.form`. -/
lemma form_def (Γ : NestedSequent Atm) : Γ.form = rawForm (Quotient.out Γ) := rfl

/-- Inductive correspondence relation capturing all associativity/commutativity choices in
Definition 3: `form(∅) = ⊥`, `form(A, Γ₁) = A ∨ form(Γ₁)`, and
`form(Γ₁, [Γ₂]) = form(Γ₁) ∨ □ form(Γ₂)`. -/
inductive FormRel : NestedSequent Atm → Formula Atm → Prop
  /-- `form(∅) = ⊥`. -/
  | empty : FormRel 0 Formula.bot
  /-- `form(A, Γ₁) = A ∨ form(Γ₁)`. -/
  | singleton_add (A : Formula Atm) {Γ : NestedSequent Atm} {F : Formula Atm} :
      FormRel Γ F → FormRel (singleton A + Γ) (A.or F)
  /-- `form(Γ₁, [Γ₂]) = form(Γ₁) ∨ □ form(Γ₂)`. -/
  | add_box {Γ₁ Γ₂ : NestedSequent Atm} {F₁ F₂ : Formula Atm} :
      FormRel Γ₁ F₁ → FormRel Γ₂ F₂ → FormRel (Γ₁ + box Γ₂) (F₁.or F₂.box)

private theorem rawFormRel :
    (r : RawSequent Atm) → FormRel (Quotient.mk (rawSequentSetoid Atm) r) (rawForm r)
  | .mk [] [] => by
    have h0 : Quotient.mk (rawSequentSetoid Atm) (.mk [] []) = (0 : NestedSequent Atm) := rfl
    rw [h0, rawForm_def]
    exact .empty
  | .mk (A :: fs) bs => by
    let q : RawSequent Atm → NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm)
    have hq : q (.mk (A :: fs) bs) = singleton A + q (.mk fs bs) := rfl
    change FormRel (q (.mk (A :: fs) bs)) (rawForm (.mk (A :: fs) bs))
    rw [hq, rawForm_def]
    exact .singleton_add A (rawFormRel (.mk fs bs))
  | .mk [] (b :: bs) => by
    let q : RawSequent Atm → NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm)
    have hq : q (.mk [] (b :: bs)) = q (.mk [] bs) + box (q b) := by
      have h1 : q (.mk [] (b :: bs)) = box (q b) + q (.mk [] bs) := rfl
      rw [h1, add_comm]
    change FormRel (q (.mk [] (b :: bs))) (rawForm (.mk [] (b :: bs)))
    rw [hq, rawForm_def]
    exact .add_box (rawFormRel (.mk [] bs)) (rawFormRel b)

/-- Every nested sequent `Γ` satisfies `FormRel Γ Γ.form`. -/
theorem formRel_form (Γ : NestedSequent Atm) : FormRel Γ Γ.form := by
  have h := rawFormRel (Quotient.out Γ)
  rwa [Quotient.out_eq Γ] at h

end FormulaTranslation

end NestedSequent

/-! ### Single-Hole Nested Sequent Contexts (Definitions 4 and 5) -/

/-- A single-hole nested sequent context `Γ { }` (Definition 4). -/
inductive Context (Atm : Type u) : Type u
  /-- Root-level hole `Δ, { }`. -/
  | hole (Δ : NestedSequent Atm) : Context Atm
  /-- Boxed hole `Δ, [C { }]`. -/
  | box (Δ : NestedSequent Atm) (C : Context Atm) : Context Atm

namespace Context

section Operations

variable {Atm : Type u}

/-- Default empty context `∅, { }`. -/
instance instInhabited : Inhabited (Context Atm) := ⟨.hole 0⟩

/-- Depth `depth(Γ { })` of a single-hole context (Definition 5). -/
def depth : Context Atm → ℕ
  | .hole _ => 0
  | .box _ C => 1 + C.depth

/-- Definitional expansion of `Context.depth`. -/
lemma depth_def (C : Context Atm) :
    C.depth = match C with | .hole _ => 0 | .box _ C' => 1 + C'.depth := by
  cases C <;> rfl

@[simp, grind =] theorem depth_hole (Δ : NestedSequent Atm) : (hole Δ).depth = 0 := rfl
@[simp, grind =] theorem depth_box (Δ : NestedSequent Atm) (C : Context Atm) :
    (box Δ C).depth = 1 + C.depth := rfl

/-- Hole replacement `Γ { Γ₁ }` (Definition 4). -/
def fill : Context Atm → NestedSequent Atm → NestedSequent Atm
  | .hole Δ, Γ' => Δ + Γ'
  | .box Δ C, Γ' => Δ + NestedSequent.box (C.fill Γ')

/-- Definitional expansion of `Context.fill`. -/
lemma fill_def (C : Context Atm) (Γ' : NestedSequent Atm) :
    C.fill Γ' = match C with
      | .hole Δ => Δ + Γ'
      | .box Δ C' => Δ + NestedSequent.box (C'.fill Γ') := by
  cases C <;> rfl

@[simp, grind =] theorem fill_hole (Δ Γ' : NestedSequent Atm) : (hole Δ).fill Γ' = Δ + Γ' := rfl
@[simp, grind =] theorem fill_box (Δ : NestedSequent Atm) (C : Context Atm)
    (Γ' : NestedSequent Atm) :
    (box Δ C).fill Γ' = Δ + NestedSequent.box (C.fill Γ') := rfl

/-- Injectivity of `C.fill`: if `C.fill Γ₁ = C.fill Γ₂`, then `Γ₁ = Γ₂`. -/
theorem fill_inj (C : Context Atm) {Γ₁ Γ₂ : NestedSequent Atm}
    (h : C.fill Γ₁ = C.fill Γ₂) : Γ₁ = Γ₂ := by
  induction C with
  | hole Δ => exact NestedSequent.add_left_cancel h
  | box Δ C ih =>
    have hb := NestedSequent.add_left_cancel h
    exact ih (NestedSequent.box_inj.mp hb)

/-- Prepend a sequent `Δ` at the outer root of a context. -/
def addOuter (Δ : NestedSequent Atm) : Context Atm → Context Atm
  | .hole Γ => .hole (Δ + Γ)
  | .box Γ C => .box (Δ + Γ) C

@[simp, grind =] theorem depth_addOuter (Δ : NestedSequent Atm) (C : Context Atm) :
    (C.addOuter Δ).depth = C.depth := by
  cases C <;> rfl

@[simp, grind =] theorem fill_addOuter (Δ : NestedSequent Atm) (C : Context Atm)
    (Γ' : NestedSequent Atm) :
    (C.addOuter Δ).fill Γ' = Δ + C.fill Γ' := by
  cases C <;> simp [addOuter, add_assoc]

/-- Append a sequent `Δ` inside the hole of a context so
`(C.addInner Δ).fill Γ' = C.fill (Δ + Γ')`. -/
def addInner (Δ : NestedSequent Atm) : Context Atm → Context Atm
  | .hole Γ => .hole (Γ + Δ)
  | .box Γ C => .box Γ (C.addInner Δ)

@[simp, grind =] theorem depth_addInner (Δ : NestedSequent Atm) (C : Context Atm) :
    (C.addInner Δ).depth = C.depth := by
  induction C <;> simp [addInner, *]

@[simp, grind =] theorem fill_addInner (Δ : NestedSequent Atm) (C : Context Atm)
    (Γ' : NestedSequent Atm) :
    (C.addInner Δ).fill Γ' = C.fill (Δ + Γ') := by
  induction C with
  | hole Γ => simp [addInner, add_assoc]
  | box Γ C ih => simp [addInner, ih]

/-- Composition `C₁ { C₂ { } }` of two single-hole contexts. -/
def compose : Context Atm → Context Atm → Context Atm
  | .hole Δ, C₂ => C₂.addOuter Δ
  | .box Δ C₁, C₂ => .box Δ (C₁.compose C₂)

@[simp, grind =] theorem depth_compose (C₁ C₂ : Context Atm) :
    (C₁.compose C₂).depth = C₁.depth + C₂.depth := by
  induction C₁ with
  | hole Δ => simp [compose]
  | box Δ C₁ ih => simp [compose, ih, add_assoc]

@[simp, grind =] theorem fill_compose (C₁ C₂ : Context Atm) (Γ' : NestedSequent Atm) :
    (C₁.compose C₂).fill Γ' = C₁.fill (C₂.fill Γ') := by
  induction C₁ with
  | hole Δ => simp [compose]
  | box Δ C₁ ih => simp [compose, ih]

/-- Iterated modal box context `[Δ₁, [..., [Δ_k, { }] ...]]` parameterized by `[Δ₁, ..., Δ_k]`. -/
def chain : List (NestedSequent Atm) → Context Atm
  | [] => .hole 0
  | Δ :: Δs => .box 0 ((chain Δs).addOuter Δ)

@[simp, grind =] theorem depth_chain (Δs : List (NestedSequent Atm)) :
    (chain Δs).depth = Δs.length := by
  induction Δs with
  | nil => rfl
  | cons Δ Δs ih =>
    simp only [chain, depth_box, depth_addOuter, ih, List.length_cons]
    omega

@[simp, grind =] theorem fill_chain_nil (Γ' : NestedSequent Atm) :
    (chain ([] : List (NestedSequent Atm))).fill Γ' = Γ' := by
  simp [chain]

@[simp, grind =] theorem fill_chain_cons (Δ : NestedSequent Atm) (Δs : List (NestedSequent Atm))
    (Γ' : NestedSequent Atm) :
    (chain (Δ :: Δs)).fill Γ' = NestedSequent.box (Δ + (chain Δs).fill Γ') := by
  simp [chain]

/-- Empty iterated modal box context `[ ... [ { } ] ... ]` of depth `n`. -/
def emptyChain : ℕ → Context Atm
  | 0 => .hole 0
  | n + 1 => .box 0 (emptyChain n)

@[simp, grind =] theorem depth_emptyChain (n : ℕ) : (emptyChain n : Context Atm).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [emptyChain, depth_box, ih]
    omega

@[simp, grind =] theorem fill_emptyChain_zero (Γ' : NestedSequent Atm) :
    (emptyChain 0).fill Γ' = Γ' := by
  simp [emptyChain]

@[simp, grind =] theorem fill_emptyChain_succ (n : ℕ) (Γ' : NestedSequent Atm) :
    (emptyChain (n + 1)).fill Γ' = NestedSequent.box ((emptyChain n).fill Γ') := by
  simp [emptyChain]

theorem emptyChain_add_depth (m n : ℕ) :
    (emptyChain (m + n) : Context Atm) = (emptyChain m).compose (emptyChain n) := by
  induction m with
  | zero =>
    cases n <;> simp [emptyChain, compose, addOuter]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [emptyChain, compose, ih]

end Operations

end Context

/-! ### Two-Hole Contexts and Structural Overlap Decomposition -/

/-- A two-hole nested sequent context `B { }{ }` with two independent holes. -/
inductive BiContext (Atm : Type u) : Type u
  /-- First hole at current node, second hole inside a boxed child: `Δ + { }₁ + [C₂ { }₂]`. -/
  | hereLeft (Δ : NestedSequent Atm) (C₂ : Context Atm) : BiContext Atm
  /-- First hole inside a boxed child, second hole at current node: `Δ + [C₁ { }₁] + { }₂`. -/
  | hereRight (Δ : NestedSequent Atm) (C₁ : Context Atm) : BiContext Atm
  /-- Both holes inside distinct sibling boxed children: `Δ + [C₁ { }₁] + [C₂ { }₂]`. -/
  | splitBox (Δ : NestedSequent Atm) (C₁ C₂ : Context Atm) : BiContext Atm
  /-- Both holes inside the same boxed child: `Δ + [B { }₁ { }₂]`. -/
  | nestBox (Δ : NestedSequent Atm) (B : BiContext Atm) : BiContext Atm

namespace BiContext

section Operations

variable {Atm : Type u}

/-- Fill both holes of a `BiContext` simultaneously. -/
def fill : BiContext Atm → NestedSequent Atm → NestedSequent Atm → NestedSequent Atm
  | .hereLeft Δ C₂, Y, Z => Δ + Y + NestedSequent.box (C₂.fill Z)
  | .hereRight Δ C₁, Y, Z => Δ + NestedSequent.box (C₁.fill Y) + Z
  | .splitBox Δ C₁ C₂, Y, Z => Δ + NestedSequent.box (C₁.fill Y) + NestedSequent.box (C₂.fill Z)
  | .nestBox Δ B, Y, Z => Δ + NestedSequent.box (B.fill Y Z)

/-- Fix the second hole at `Z` to obtain a single-hole context for the first hole. -/
def leftContext : BiContext Atm → NestedSequent Atm → Context Atm
  | .hereLeft Δ C₂, Z => .hole (Δ + NestedSequent.box (C₂.fill Z))
  | .hereRight Δ C₁, Z => .box (Δ + Z) C₁
  | .splitBox Δ C₁ C₂, Z => .box (Δ + NestedSequent.box (C₂.fill Z)) C₁
  | .nestBox Δ B, Z => .box Δ (B.leftContext Z)

/-- Fix the first hole at `Y` to obtain a single-hole context for the second hole. -/
def rightContext : BiContext Atm → NestedSequent Atm → Context Atm
  | .hereLeft Δ C₂, Y => .box (Δ + Y) C₂
  | .hereRight Δ C₁, Y => .hole (Δ + NestedSequent.box (C₁.fill Y))
  | .splitBox Δ C₁ C₂, Y => .box (Δ + NestedSequent.box (C₁.fill Y)) C₂
  | .nestBox Δ B, Y => .box Δ (B.rightContext Y)

@[simp] theorem fill_leftContext (B : BiContext Atm) (Y Z : NestedSequent Atm) :
    (B.leftContext Z).fill Y = B.fill Y Z := by
  induction B with
  | hereLeft Δ C₂ => simp only [leftContext, fill, Context.fill_hole]; ac_rfl
  | hereRight Δ C₁ => simp only [leftContext, fill, Context.fill_box]; ac_rfl
  | splitBox Δ C₁ C₂ => simp only [leftContext, fill, Context.fill_box]; ac_rfl
  | nestBox Δ B ih => simp only [leftContext, fill, Context.fill_box, ih]

@[simp] theorem fill_rightContext (B : BiContext Atm) (Y Z : NestedSequent Atm) :
    (B.rightContext Y).fill Z = B.fill Y Z := by
  induction B with
  | hereLeft Δ C₂ => simp only [rightContext, fill, Context.fill_box]
  | hereRight Δ C₁ => simp only [rightContext, fill, Context.fill_hole]
  | splitBox Δ C₁ C₂ => simp only [rightContext, fill, Context.fill_box]
  | nestBox Δ B ih => simp only [rightContext, fill, Context.fill_box, ih]

end Operations

end BiContext

/-- Four-way positional decomposition of two context fillings `C₁.fill X₁ = C₂.fill X₂`. -/
inductive ContextOverlap {Atm : Type u} (C₁ C₂ : Context Atm) (X₁ X₂ : NestedSequent Atm) : Prop
  /-- Both holes sit at the exact same sequent node. -/
  | sameNode (C : Context Atm) (Δ₁ Δ₂ : NestedSequent Atm) :
      (∀ Y, C₁.fill Y = C.fill (Δ₁ + Y)) →
      (∀ Z, C₂.fill Z = C.fill (Δ₂ + Z)) →
      Δ₁ + X₁ = Δ₂ + X₂ →
      ContextOverlap C₁ C₂ X₁ X₂
  /-- Hole 1 is a strict ancestor of Hole 2. -/
  | leftAbove (C_out : Context Atm) (Δ Ξ : NestedSequent Atm) (C_in : Context Atm) :
      X₁ = Ξ + NestedSequent.box (C_in.fill X₂) →
      (∀ Y, C₁.fill Y = C_out.fill (Δ + Y)) →
      (∀ Z, C₂.fill Z = C_out.fill (Δ + Ξ + NestedSequent.box (C_in.fill Z))) →
      ContextOverlap C₁ C₂ X₁ X₂
  /-- Hole 2 is a strict ancestor of Hole 1. -/
  | rightAbove (C_out : Context Atm) (Δ Ξ : NestedSequent Atm) (C_in : Context Atm) :
      X₂ = Ξ + NestedSequent.box (C_in.fill X₁) →
      (∀ Y, C₁.fill Y = C_out.fill (Δ + Ξ + NestedSequent.box (C_in.fill Y))) →
      (∀ Z, C₂.fill Z = C_out.fill (Δ + Z)) →
      ContextOverlap C₁ C₂ X₁ X₂
  /-- Holes 1 and 2 lie in disjoint branches of a `BiContext`. -/
  | disjoint (B : BiContext Atm) :
      (∀ Y, C₁.fill Y = B.fill Y X₂) →
      (∀ Z, C₂.fill Z = B.fill X₁ Z) →
      ContextOverlap C₁ C₂ X₁ X₂

namespace Context

/-- Structural overlap theorem for `C₁.fill X₁ = C₂.fill X₂`. -/
theorem overlap {Atm : Type u} (C₁ C₂ : Context Atm) (X₁ X₂ : NestedSequent Atm)
    (h : C₁.fill X₁ = C₂.fill X₂) : ContextOverlap C₁ C₂ X₁ X₂ := by
  induction C₁ generalizing C₂ with
  | hole Δ₁ =>
    cases C₂ with
    | hole Δ₂ =>
      exact .sameNode (.hole 0) Δ₁ Δ₂ (fun Y ↦ by simp) (fun Z ↦ by simp) h
    | box Δ₂ C₂' =>
      simp only [fill_hole, fill_box] at h
      have hmem : C₂'.fill X₂ ∈ Δ₁.boxes + X₁.boxes := by
        have hb := congrArg NestedSequent.boxes h
        simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
        have hm : C₂'.fill X₂ ∈ Δ₂.boxes + {C₂'.fill X₂} := by simp
        rwa [← hb] at hm
      rcases Multiset.mem_add.mp hmem with hΔ₁ | hX₁
      · obtain ⟨Δ₁', hΔ₁'⟩ := NestedSequent.mem_boxes_iff.mp hΔ₁
        have hΔ₂ : Δ₂ = Δ₁' + X₁ := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C₂'.fill X₂))
          calc
            Δ₂ + NestedSequent.box (C₂'.fill X₂) = Δ₁ + X₁ := h.symm
            _ = (NestedSequent.box (C₂'.fill X₂) + Δ₁') + X₁ := by rw [hΔ₁']
            _ = (Δ₁' + X₁) + NestedSequent.box (C₂'.fill X₂) := by ac_rfl
        refine .disjoint (.hereLeft Δ₁' C₂') ?_ ?_
        · intro Y
          simp only [fill_hole, BiContext.fill, hΔ₁']
          ac_rfl
        · intro Z
          simp only [fill_box, BiContext.fill, hΔ₂]
      · obtain ⟨Ξ, hΞ⟩ := NestedSequent.mem_boxes_iff.mp hX₁
        have hΔ₂ : Δ₂ = Δ₁ + Ξ := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C₂'.fill X₂))
          calc
            Δ₂ + NestedSequent.box (C₂'.fill X₂) = Δ₁ + X₁ := h.symm
            _ = Δ₁ + (NestedSequent.box (C₂'.fill X₂) + Ξ) := by rw [hΞ]
            _ = (Δ₁ + Ξ) + NestedSequent.box (C₂'.fill X₂) := by ac_rfl
        refine .leftAbove (.hole 0) Δ₁ Ξ C₂' ?_ ?_ ?_
        · rw [hΞ, add_comm]
        · intro Y; simp
        · intro Z; simp [hΔ₂]
  | box Δ₁ C₁' ih =>
    cases C₂ with
    | hole Δ₂ =>
      simp only [fill_box, fill_hole] at h
      have hmem : C₁'.fill X₁ ∈ Δ₂.boxes + X₂.boxes := by
        have hb := congrArg NestedSequent.boxes h
        simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
        have hm : C₁'.fill X₁ ∈ Δ₁.boxes + {C₁'.fill X₁} := by simp
        rwa [hb] at hm
      rcases Multiset.mem_add.mp hmem with hΔ₂ | hX₂
      · obtain ⟨Δ₂', hΔ₂'⟩ := NestedSequent.mem_boxes_iff.mp hΔ₂
        have hΔ₁ : Δ₁ = Δ₂' + X₂ := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C₁'.fill X₁))
          calc
            Δ₁ + NestedSequent.box (C₁'.fill X₁) = Δ₂ + X₂ := h
            _ = (NestedSequent.box (C₁'.fill X₁) + Δ₂') + X₂ := by rw [hΔ₂']
            _ = (Δ₂' + X₂) + NestedSequent.box (C₁'.fill X₁) := by ac_rfl
        refine .disjoint (.hereRight Δ₂' C₁') ?_ ?_
        · intro Y
          simp only [fill_box, BiContext.fill, hΔ₁]
          ac_rfl
        · intro Z
          simp only [fill_hole, BiContext.fill, hΔ₂']
          ac_rfl
      · obtain ⟨Ξ, hΞ⟩ := NestedSequent.mem_boxes_iff.mp hX₂
        have hΔ₁ : Δ₁ = Δ₂ + Ξ := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C₁'.fill X₁))
          calc
            Δ₁ + NestedSequent.box (C₁'.fill X₁) = Δ₂ + X₂ := h
            _ = Δ₂ + (NestedSequent.box (C₁'.fill X₁) + Ξ) := by rw [hΞ]
            _ = (Δ₂ + Ξ) + NestedSequent.box (C₁'.fill X₁) := by ac_rfl
        refine .rightAbove (.hole 0) Δ₂ Ξ C₁' ?_ ?_ ?_
        · rw [hΞ, add_comm]
        · intro Y; simp [hΔ₁]
        · intro Z; simp
    | box Δ₂ C₂' =>
      simp only [fill_box] at h
      have h' : NestedSequent.box (C₁'.fill X₁) + Δ₁ = NestedSequent.box (C₂'.fill X₂) + Δ₂ := by
        simpa [add_comm] using h
      rcases NestedSequent.box_add_eq_box_add h' with ⟨hin, hΔ⟩ | ⟨Δ, hΔ₁, hΔ₂⟩
      · rcases ih C₂' hin with
          ⟨C, Γ₁, Γ₂, hC₁, hC₂, hΓ⟩ |
          ⟨C_out, Γ, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
          ⟨C_out, Γ, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
          ⟨B, hB₁, hB₂⟩
        · exact .sameNode (.box Δ₁ C) Γ₁ Γ₂
            (fun Y ↦ by simp [hC₁]) (fun Z ↦ by simp [hΔ, hC₂]) hΓ
        · exact .leftAbove (.box Δ₁ C_out) Γ Ξ C_in hX₁
            (fun Y ↦ by simp [hC₁]) (fun Z ↦ by simp [hΔ, hC₂])
        · exact .rightAbove (.box Δ₁ C_out) Γ Ξ C_in hX₂
            (fun Y ↦ by simp [hC₁]) (fun Z ↦ by simp [hΔ, hC₂])
        · exact .disjoint (.nestBox Δ₁ B)
            (fun Y ↦ by simp [BiContext.fill, hB₁]) (fun Z ↦ by simp [BiContext.fill, hΔ, hB₂])
      · refine .disjoint (.splitBox Δ C₁' C₂') ?_ ?_
        · intro Y
          simp only [fill_box, BiContext.fill, hΔ₁]
          ac_rfl
        · intro Z
          simp only [fill_box, BiContext.fill, hΔ₂]
          ac_rfl

end Context

end

end Papers.arxiv_2406_09300
