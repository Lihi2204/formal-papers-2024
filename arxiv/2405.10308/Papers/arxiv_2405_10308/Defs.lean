module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eden Frenkel, Tej Chajed, Oded Padon,
   Sharon Shoham, "Efficient Implementation of an Abstract Domain of Quantified First-Order
   Formulas", arXiv:2405.10308, https://arxiv.org/abs/2405.10308. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# Bounded First-Order Languages and Semantics

This module formalizes Section 2 (Background) and Section 3.1 (Definition 1,
`def:lang` in `main.tex:396-431`) of Eden Frenkel, Tej Chajed, Oded Padon, and Sharon Shoham,
*Efficient Implementation of an Abstract Domain of Quantified First-Order Formulas*
(`arXiv:2405.10308`).

## Main definitions

- `FOState`: finite nonempty first-order structures equipped with a variable assignment
  `μ : V → Univ` (`structs[Σ]` paired with an assignment).
- `Quant`: quantifier tag (`all` / `ex`) with the total order `all < ex` reflecting universal-to-
  existential subsumption.
- `BoundedLang`: the 8 inductive constructors of bounded first-order languages over a Mathlib
  first-order signature `Sig : FirstOrder.Language` and variable set `V`, tracking bound variables
  `bv : Finset V` so nested quantifier blocks bind disjoint variable sets without capture.
- `BoundedLang.Form` and `BoundedLang.bot`: the syntactic formula carrier and bottom element `⊥_L`
  for each bounded language `L`.
- `BoundedLang.permAct`: capture-free action of variable permutations fixing `bv` on `L.Form`.
- `BoundedLang.Realize`, `BoundedLang.toFormula`, `BoundedLang.Entails`: first-order semantics,
  faithful translation into Mathlib's `FirstOrder.Language.Formula`, and semantic entailment.

## Main results

- `BoundedLang.realize_toFormula`: `L.Realize s φ` coincides with Mathlib's
  `FirstOrder.Language.Formula.Realize` on `L.toFormula φ`.
- `BoundedLang.realize_permAct`: `(σ, μ) ⊨ φ π ↔ (σ, μ ∘ π) ⊨ φ`.
- `BoundedLang.not_realize_bot`: no state satisfies `L.bot`.
-/

public section

namespace Papers.arxiv_2405_10308

open FirstOrder

universe u v w s

/-- Updates an assignment `μ : V → U` on a finite set of variables `X` according to `ν : X → U`
(written `μ ←∪ ν` in Section 4.1). -/
@[expose] def updateAssign {V : Type w} {U : Type s} [DecidableEq V]
    (X : Finset V) (μ : V → U) (ν : X → U) (x : V) : U :=
  if hx : x ∈ X then ν ⟨x, hx⟩ else μ x

/-- Extends a permutation `π ∈ 𝔖_X` on `X : Finset V` to a permutation on all of `V` fixing
variables outside `X`. -/
@[expose] def extendPerm {V : Type w} [DecidableEq V] (X : Finset V) (π : Equiv.Perm X) :
    Equiv.Perm V :=
  Equiv.Perm.ofSubtype π

lemma updateAssign_of_mem {V : Type w} {U : Type s} [DecidableEq V]
    {X : Finset V} {μ : V → U} {ν : X → U} {x : V} (hx : x ∈ X) :
    updateAssign X μ ν x = ν ⟨x, hx⟩ := by
  simp [updateAssign, hx]

lemma updateAssign_of_notMem {V : Type w} {U : Type s} [DecidableEq V]
    {X : Finset V} {μ : V → U} {ν : X → U} {x : V} (hx : x ∉ X) :
    updateAssign X μ ν x = μ x := by
  simp [updateAssign, hx]

lemma extendPerm_one {V : Type w} [DecidableEq V] (X : Finset V) :
    extendPerm X 1 = 1 :=
  map_one Equiv.Perm.ofSubtype

lemma extendPerm_mul {V : Type w} [DecidableEq V] (X : Finset V) (π₁ π₂ : Equiv.Perm X) :
    extendPerm X (π₁ * π₂) = extendPerm X π₁ * extendPerm X π₂ :=
  map_mul Equiv.Perm.ofSubtype π₁ π₂

lemma extendPerm_inv {V : Type w} [DecidableEq V] (X : Finset V) (π : Equiv.Perm X) :
    extendPerm X π⁻¹ = (extendPerm X π)⁻¹ :=
  map_inv Equiv.Perm.ofSubtype π

lemma extendPerm_apply_mem {V : Type w} [DecidableEq V] {X : Finset V}
    (π : Equiv.Perm X) {x : V} (hx : x ∈ X) :
    extendPerm X π x = (π ⟨x, hx⟩ : V) :=
  Equiv.Perm.ofSubtype_apply_of_mem π hx

lemma extendPerm_apply_notMem {V : Type w} [DecidableEq V] {X : Finset V}
    (π : Equiv.Perm X) {x : V} (hx : x ∉ X) :
    extendPerm X π x = x :=
  Equiv.Perm.ofSubtype_apply_of_not_mem π hx

lemma extendPerm_fixes_of_disjoint {V : Type w} [DecidableEq V] {X bv : Finset V}
    (hX : Disjoint X bv) (π : Equiv.Perm X) :
    ∀ x ∈ bv, extendPerm X π x = x := fun _ hx =>
  extendPerm_apply_notMem π (Finset.disjoint_right.mp hX hx)

lemma updateAssign_comp_extendPerm {V : Type w} {U : Type s} [DecidableEq V]
    (X : Finset V) (μ : V → U) (ν : X → U) (π : Equiv.Perm X) :
    updateAssign X μ ν ∘ extendPerm X π = updateAssign X μ (ν ∘ π) := by
  funext x
  by_cases hx : x ∈ X
  · simp only [Function.comp_apply, extendPerm_apply_mem π hx]
    rw [updateAssign_of_mem (π ⟨x, hx⟩).2, updateAssign_of_mem hx]
    rfl
  · simp only [Function.comp_apply, extendPerm_apply_notMem π hx, updateAssign_of_notMem hx]

lemma updateAssign_comp_of_fixes {V : Type w} {U : Type s} [DecidableEq V]
    (X : Finset V) (μ : V → U) (ν : X → U) (π : Equiv.Perm V) (hπ : ∀ x ∈ X, π x = x) :
    updateAssign X μ ν ∘ π = updateAssign X (μ ∘ π) ν := by
  funext x
  by_cases hx : x ∈ X
  · simp only [Function.comp_apply, hπ x hx, updateAssign_of_mem hx]
  · have hπx : π x ∉ X := by
      intro hmem
      have hfix := hπ (π x) hmem
      exact hx (π.injective hfix ▸ hmem)
    simp only [Function.comp_apply, updateAssign_of_notMem hπx, updateAssign_of_notMem hx]

/-- A concrete first-order state `(σ, μ)` over signature `Sig` and free variables `V`, where
`σ = (Univ, instStruct)` has a finite nonempty universe (`structs[Σ]` in Section 2). -/
structure FOState (Sig : FirstOrder.Language.{u, v}) (V : Type w) :
    Type (max u v w (s + 1)) where
  /-- The universe of the first-order structure. -/
  Univ : Type s
  /-- Finiteness of the universe. -/
  fintypeUniv : Fintype Univ
  /-- Nonemptiness of the universe (standard first-order logic semantics). -/
  nonemptyUniv : Nonempty Univ
  /-- Interpretation of `Sig` on `Univ`. -/
  instStruct : Sig.Structure Univ
  /-- Assignment mapping variables in `V` into `Univ`. -/
  asgn : V → Univ

namespace FOState

instance instFintypeUniv {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (st : FOState.{u, v, w, s} Sig V) : Fintype st.Univ :=
  st.fintypeUniv

instance instNonemptyUniv {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (st : FOState.{u, v, w, s} Sig V) : Nonempty st.Univ :=
  st.nonemptyUniv

instance instLanguageStructureUniv {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (st : FOState.{u, v, w, s} Sig V) : Sig.Structure st.Univ :=
  st.instStruct

/-- Updates the variable assignment of `st` on `X` according to `ν : X → st.Univ`. -/
@[expose] def update {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]
    (st : FOState.{u, v, w, s} Sig V) (X : Finset V) (ν : X → st.Univ) :
    FOState.{u, v, w, s} Sig V :=
  { st with asgn := updateAssign X st.asgn ν }

/-- Precomposes the variable assignment of `st` with a variable relabeling `π : V → V`. -/
@[expose] def relabel {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (st : FOState.{u, v, w, s} Sig V) (π : V → V) : FOState.{u, v, w, s} Sig V :=
  { st with asgn := st.asgn ∘ π }

lemma update_relabel_of_fixes {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]
    (st : FOState.{u, v, w, s} Sig V) (X : Finset V) (ν : X → st.Univ)
    (π : Equiv.Perm V) (hπ : ∀ x ∈ X, π x = x) :
    (st.update X ν).relabel π = (st.relabel π).update X ν := by
  cases st
  simp only [update, relabel, updateAssign_comp_of_fixes X _ ν π hπ]

lemma update_relabel_extendPerm {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]
    (st : FOState.{u, v, w, s} Sig V) (X : Finset V) (ν : X → st.Univ) (π : Equiv.Perm X) :
    (st.update X ν).relabel (extendPerm X π) = st.update X (ν ∘ π) := by
  cases st
  simp only [update, relabel, updateAssign_comp_extendPerm]

end FOState

/-- Quantifier kind (`∀` or `∃`) used by the mixed quantifier constructor `∃∀_X[L]`. -/
inductive Quant : Type
  /-- Universal quantifier `∀`. -/
  | all
  /-- Existential quantifier `∃`. -/
  | ex
  deriving DecidableEq

namespace Quant

/-- Quantifier subsumption relation: `∀` subsumes both `∀` and `∃`, while `∃` only subsumes `∃`. -/
@[expose] def Subsumes (q₁ q₂ : Quant) : Prop :=
  q₁ = .all ∨ q₂ = .ex

instance : LinearOrder Quant where
  le := Subsumes
  le_refl q := by cases q <;> simp [Subsumes]
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [Subsumes]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [Subsumes]
  le_total a b := by cases a <;> cases b <;> simp [Subsumes]
  toDecidableLE a b := by
    cases a <;> cases b
    · exact isTrue (Or.inl rfl)
    · exact isTrue (Or.inl rfl)
    · exact isFalse (by simp [Subsumes])
    · exact isTrue (Or.inr rfl)

lemma all_le (q : Quant) : Quant.all ≤ q := Or.inl rfl

lemma le_ex (q : Quant) : q ≤ Quant.ex := Or.inr rfl

lemma all_lt_ex : Quant.all < Quant.ex := by
  change Quant.all ≤ Quant.ex ∧ ¬ Quant.ex ≤ Quant.all
  simp [LE.le, Subsumes]

lemma not_subsumes_ex_all : ¬ Quant.Subsumes .ex .all := by
  rintro (h | h) <;> cases h

lemma eq_ex_of_subsumes_ex {q : Quant} (h : Quant.Subsumes .ex q) : q = .ex :=
  h.elim (fun hc => nomatch hc) id

end Quant

/-- Base-language formula in `L_A = A ∪ {⊥}`. -/
@[ext] structure BaseForm (Sig : FirstOrder.Language.{u, v}) (V : Type w)
    (A : Set (Sig.Formula V)) : Type (max u v w) where
  /-- Underlying first-order formula over `Sig` and free variables `V`. -/
  val : Sig.Formula V
  /-- Membership in `A ∪ {⊥}`. -/
  mem : val = ⊥ ∨ val ∈ A

/-- Binary connective formula pair (`φ₁ ∨ φ₂` in `∨[L₁, L₂]` or `φ₁ ∧ φ₂` in `∧[L₁, L₂]`). -/
@[ext] structure BinForm (α β : Type*) where
  /-- Left subformula. -/
  left : α
  /-- Right subformula. -/
  right : β

/-- Bounded homogeneous disjunction `⋁ ⟨φ₁, ..., φ_m⟩` with `m ≤ k` in `∨_k[L]`. -/
@[ext] structure OrKForm (k : ℕ) (α : Type*) where
  /-- Sequence of disjuncts. -/
  disjuncts : List α
  /-- Length bound `|disjuncts| ≤ k`. -/
  length_le : disjuncts.length ≤ k

/-- Unbounded non-empty homogeneous conjunction `⋀ ⟨φ₁, ..., φ_m⟩` (`m ≥ 1`) in `∧_ω[L]`. -/
@[ext] structure AndOmegaForm (α : Type*) where
  /-- Non-empty sequence of conjuncts. -/
  conjuncts : List α
  /-- Non-emptiness constraint `conjuncts ≠ []`. -/
  ne_nil : conjuncts ≠ []

/-- Existentially quantified formula `∃ X. φ` in `∃_X[L]`. -/
@[ext] structure ExistsForm (α : Type*) where
  /-- Matrix formula under `∃ X`. -/
  body : α

/-- Universally quantified formula `∀ X. φ` in `∀_X[L]`. -/
@[ext] structure ForallForm (α : Type*) where
  /-- Matrix formula under `∀ X`. -/
  body : α

/-- Mixed-quantifier formula `Q X. φ` (`Q ∈ {∃, ∀}`) in `∃∀_X[L]`. -/
@[ext] structure ExistsForallForm (α : Type*) where
  /-- Outer quantifier (`∀` or `∃`). -/
  quant : Quant
  /-- Matrix formula under `Q X`. -/
  body : α

/-- Action of a variable permutation `π : Equiv.Perm V` on a Mathlib first-order formula
`Sig.Formula V`. -/
@[expose] def permFormula {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (π : Equiv.Perm V) (φ : Sig.Formula V) : Sig.Formula V :=
  FirstOrder.Language.BoundedFormula.relabelEquiv π φ

lemma permFormula_one {Sig : FirstOrder.Language.{u, v}} {V : Type w} (φ : Sig.Formula V) :
    permFormula (1 : Equiv.Perm V) φ = φ := by
  change FirstOrder.Language.BoundedFormula.relabelEquiv (Equiv.refl V) φ = φ
  simp only [FirstOrder.Language.BoundedFormula.relabelEquiv,
    FirstOrder.Language.BoundedFormula.mapTermRelEquiv_apply, Equiv.sumCongr_refl]
  have hterm : (fun n => (FirstOrder.Language.Term.relabelEquiv
      (Equiv.refl (V ⊕ Fin n)) : Sig.Term _ → Sig.Term _)) = fun _ => id := by
    funext n t
    simp [FirstOrder.Language.Term.relabelEquiv]
  rw [hterm]
  exact FirstOrder.Language.BoundedFormula.mapTermRel_id_id_id φ

lemma permFormula_mul {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (π₁ π₂ : Equiv.Perm V) (φ : Sig.Formula V) :
    permFormula (π₁ * π₂) φ = permFormula π₁ (permFormula π₂ φ) := by
  simp only [permFormula, FirstOrder.Language.BoundedFormula.relabelEquiv,
    FirstOrder.Language.BoundedFormula.mapTermRelEquiv_apply,
    FirstOrder.Language.BoundedFormula.mapTermRel_mapTermRel]
  congr 1
  funext n t
  simp only [Function.comp_apply, FirstOrder.Language.Term.relabelEquiv_apply,
    FirstOrder.Language.Term.relabel_relabel]
  congr 1
  funext x
  cases x <;> rfl

lemma permFormula_bot {Sig : FirstOrder.Language.{u, v}} {V : Type w} (π : Equiv.Perm V) :
    permFormula π (⊥ : Sig.Formula V) = ⊥ :=
  rfl

lemma permFormula_formula₁ {Sig : FirstOrder.Language.{u, v}} {V : Type w}
    (π : Equiv.Perm V) (R : Sig.Relations 1) (x : V) :
    permFormula π (FirstOrder.Language.Relations.formula₁ R (.var x)) =
      FirstOrder.Language.Relations.formula₁ R (.var (π x)) := by
  simp only [permFormula, FirstOrder.Language.Relations.formula₁,
    FirstOrder.Language.Relations.formula, FirstOrder.Language.Relations.boundedFormula,
    FirstOrder.Language.BoundedFormula.relabelEquiv,
    FirstOrder.Language.BoundedFormula.mapTermRelEquiv_apply,
    FirstOrder.Language.BoundedFormula.mapTermRel, Equiv.coe_refl, id_eq]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rfl

lemma realize_permFormula {Sig : FirstOrder.Language.{u, v}} {V : Type w} {M : Type s}
    [Sig.Structure M] (π : Equiv.Perm V) (φ : Sig.Formula V) (μ : V → M) :
    (permFormula π φ).Realize μ ↔ φ.Realize (μ ∘ π) := by
  exact FirstOrder.Language.BoundedFormula.realize_relabelEquiv

/-- Definition 1 (Bounded First-Order Languages, `def:lang` in `main.tex:396-431`).
Inductively defines bounded first-order languages over a signature `Sig` and variable set `V`,
indexed by the finite set `bv : Finset V` of variables bound by quantifiers in the language so
nested quantifier constructors bind disjoint variables without capture. -/
inductive BoundedLang (Sig : FirstOrder.Language.{u, v}) (V : Type w) [DecidableEq V] :
    Finset V → Type (max u v w + 1)
  /-- Base language `L_A = A ∪ {⊥}` for a finite `𝔖_V`-closed set of formulas `A`. -/
  | base (A : Set (Sig.Formula V)) (hfin : A.Finite)
      (hclosed : ∀ φ ∈ A, ∀ π : Equiv.Perm V, permFormula π φ ∈ A) :
      BoundedLang Sig V ∅
  /-- Binary disjunction language `∨[L₁, L₂]`. -/
  | orBin {bv₁ bv₂ : Finset V} (L₁ : BoundedLang Sig V bv₁) (L₂ : BoundedLang Sig V bv₂) :
      BoundedLang Sig V (bv₁ ∪ bv₂)
  /-- Binary conjunction language `∧[L₁, L₂]`. -/
  | andBin {bv₁ bv₂ : Finset V} (L₁ : BoundedLang Sig V bv₁) (L₂ : BoundedLang Sig V bv₂) :
      BoundedLang Sig V (bv₁ ∪ bv₂)
  /-- Bounded homogeneous disjunction language `∨_k[L]`. -/
  | orK (k : ℕ) {bv : Finset V} (L : BoundedLang Sig V bv) : BoundedLang Sig V bv
  /-- Unbounded non-empty homogeneous conjunction language `∧_ω[L]`. -/
  | andOmega {bv : Finset V} (L : BoundedLang Sig V bv) : BoundedLang Sig V bv
  /-- Existential quantification language `∃_X[L]`. -/
  | existsQ (X : Finset V) {bv : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv) :
      BoundedLang Sig V (X ∪ bv)
  /-- Universal quantification language `∀_X[L]`. -/
  | forallQ (X : Finset V) {bv : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv) :
      BoundedLang Sig V (X ∪ bv)
  /-- Mixed quantification language `∃∀_X[L]`. -/
  | existsForallQ (X : Finset V) {bv : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv) :
      BoundedLang Sig V (X ∪ bv)

namespace BoundedLang

variable {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]

/-- The type of syntactic formulas belonging to a bounded first-order language `L`. -/
@[reducible, expose] def Form : ∀ {bv : Finset V}, BoundedLang Sig V bv → Type (max u v w)
  | _, .base A _ _ => BaseForm Sig V A
  | _, .orBin L₁ L₂ => BinForm L₁.Form L₂.Form
  | _, .andBin L₁ L₂ => BinForm L₁.Form L₂.Form
  | _, .orK k L => OrKForm k L.Form
  | _, .andOmega L => AndOmegaForm L.Form
  | _, .existsQ _ L _ => ExistsForm L.Form
  | _, .forallQ _ L _ => ForallForm L.Form
  | _, .existsForallQ _ L _ => ExistsForallForm L.Form

/-- The distinguished bottom element `⊥_L ∈ L` from Definition 1 (`def:lang`). -/
@[expose] def bot : ∀ {bv : Finset V} (L : BoundedLang Sig V bv), L.Form
  | _, .base _ _ _ => ⟨⊥, Or.inl rfl⟩
  | _, .orBin L₁ L₂ => ⟨L₁.bot, L₂.bot⟩
  | _, .andBin L₁ L₂ => ⟨L₁.bot, L₂.bot⟩
  | _, .orK _ _ => ⟨[], Nat.zero_le _⟩
  | _, .andOmega L => ⟨[L.bot], List.cons_ne_nil _ _⟩
  | _, .existsQ _ L _ => ⟨L.bot⟩
  | _, .forallQ _ L _ => ⟨L.bot⟩
  | _, .existsForallQ _ L _ => ⟨.all, L.bot⟩

/-- Applies a variable permutation `π : Equiv.Perm V` fixing all variables bound in `L`
to a formula `φ : L.Form`. -/
@[expose] def permAct : ∀ {bv : Finset V} {L : BoundedLang Sig V bv} (π : Equiv.Perm V),
    (∀ x ∈ bv, π x = x) → L.Form → L.Form
  | _, .base _ _ hclosed, π, _, φ =>
      ⟨permFormula π φ.val, match φ.mem with
        | Or.inl h => Or.inl (by rw [h, permFormula_bot])
        | Or.inr h => Or.inr (hclosed φ.val h π)⟩
  | _, .orBin _ _, π, hπ, φ =>
      ⟨permAct π (fun x hx => hπ x (Finset.mem_union_left _ hx)) φ.left,
       permAct π (fun x hx => hπ x (Finset.mem_union_right _ hx)) φ.right⟩
  | _, .andBin _ _, π, hπ, φ =>
      ⟨permAct π (fun x hx => hπ x (Finset.mem_union_left _ hx)) φ.left,
       permAct π (fun x hx => hπ x (Finset.mem_union_right _ hx)) φ.right⟩
  | _, .orK _ _, π, hπ, φ =>
      ⟨φ.disjuncts.map (permAct π hπ), by simpa using φ.length_le⟩
  | _, .andOmega _, π, hπ, φ =>
      ⟨φ.conjuncts.map (permAct π hπ), by simpa using φ.ne_nil⟩
  | _, .existsQ _ _ _, π, hπ, φ =>
      ⟨permAct π (fun x hx => hπ x (Finset.mem_union_right _ hx)) φ.body⟩
  | _, .forallQ _ _ _, π, hπ, φ =>
      ⟨permAct π (fun x hx => hπ x (Finset.mem_union_right _ hx)) φ.body⟩
  | _, .existsForallQ _ _ _, π, hπ, φ =>
      ⟨φ.quant, permAct π (fun x hx => hπ x (Finset.mem_union_right _ hx)) φ.body⟩

lemma permAct_proof_irrel {bv : Finset V} {L : BoundedLang Sig V bv}
    (π : Equiv.Perm V) (h₁ h₂ : ∀ x ∈ bv, π x = x) (φ : L.Form) :
    L.permAct π h₁ φ = L.permAct π h₂ φ :=
  rfl

lemma permAct_one {bv : Finset V} {L : BoundedLang Sig V bv}
    (h1 : ∀ x ∈ bv, (1 : Equiv.Perm V) x = x) (φ : L.Form) :
    L.permAct 1 h1 φ = φ := by
  induction L with
  | base A hfin hclosed =>
    cases φ
    apply BaseForm.ext
    exact permFormula_one _
  | orBin L₁ L₂ ih₁ ih₂ =>
    cases φ
    apply BinForm.ext
    · exact ih₁ _ _
    · exact ih₂ _ _
  | andBin L₁ L₂ ih₁ ih₂ =>
    cases φ
    apply BinForm.ext
    · exact ih₁ _ _
    · exact ih₂ _ _
  | orK k L ih =>
    cases φ with | mk ds hle =>
    apply OrKForm.ext
    simp only [permAct]
    induction ds with
    | nil => rfl
    | cons d tl ihtl =>
      simp only [List.map_cons, ih h1 d, ihtl (Nat.le_of_succ_le hle)]
  | andOmega L ih =>
    cases φ with | mk cs hne =>
    apply AndOmegaForm.ext
    simp only [permAct]
    induction cs with
    | nil => exact absurd rfl hne
    | cons c tl ihtl =>
      cases tl with
      | nil => simp only [List.map_cons, List.map_nil, ih h1 c]
      | cons c₂ tl₂ =>
        simp only [List.map_cons, ih h1 c, ihtl (List.cons_ne_nil _ _)]
  | existsQ X L hX ih =>
    cases φ
    apply ExistsForm.ext
    exact ih _ _
  | forallQ X L hX ih =>
    cases φ
    apply ForallForm.ext
    exact ih _ _
  | existsForallQ X L hX ih =>
    cases φ
    apply ExistsForallForm.ext
    · rfl
    · exact ih _ _

lemma permAct_mul {bv : Finset V} {L : BoundedLang Sig V bv}
    (π₁ π₂ : Equiv.Perm V)
    (h₁ : ∀ x ∈ bv, π₁ x = x) (h₂ : ∀ x ∈ bv, π₂ x = x)
    (h₁₂ : ∀ x ∈ bv, (π₁ * π₂) x = x) (φ : L.Form) :
    L.permAct (π₁ * π₂) h₁₂ φ = L.permAct π₁ h₁ (L.permAct π₂ h₂ φ) := by
  induction L with
  | base A hfin hclosed =>
    cases φ
    apply BaseForm.ext
    exact permFormula_mul π₁ π₂ _
  | orBin L₁ L₂ ih₁ ih₂ =>
    cases φ
    apply BinForm.ext
    · exact ih₁ _ _ _ _
    · exact ih₂ _ _ _ _
  | andBin L₁ L₂ ih₁ ih₂ =>
    cases φ
    apply BinForm.ext
    · exact ih₁ _ _ _ _
    · exact ih₂ _ _ _ _
  | orK k L ih =>
    cases φ with | mk ds hle =>
    apply OrKForm.ext
    simp only [permAct, List.map_map]
    refine List.map_congr_left fun d _ => ?_
    exact ih h₁ h₂ h₁₂ d
  | andOmega L ih =>
    cases φ with | mk cs hne =>
    apply AndOmegaForm.ext
    simp only [permAct, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    exact ih h₁ h₂ h₁₂ c
  | existsQ X L hX ih =>
    cases φ
    apply ExistsForm.ext
    exact ih _ _ _ _
  | forallQ X L hX ih =>
    cases φ
    apply ForallForm.ext
    exact ih _ _ _ _
  | existsForallQ X L hX ih =>
    cases φ
    apply ExistsForallForm.ext
    · rfl
    · exact ih _ _ _ _

lemma permAct_bot {bv : Finset V} {L : BoundedLang Sig V bv}
    (π : Equiv.Perm V) (hπ : ∀ x ∈ bv, π x = x) :
    L.permAct π hπ L.bot = L.bot := by
  induction L with
  | base =>
    apply BaseForm.ext
    exact permFormula_bot π
  | orBin L₁ L₂ ih₁ ih₂ =>
    apply BinForm.ext
    · exact ih₁ _
    · exact ih₂ _
  | andBin L₁ L₂ ih₁ ih₂ =>
    apply BinForm.ext
    · exact ih₁ _
    · exact ih₂ _
  | orK =>
    apply OrKForm.ext
    rfl
  | andOmega L ih =>
    apply AndOmegaForm.ext
    simp only [bot, permAct, List.map_cons, List.map_nil, ih hπ]
  | existsQ X L hX ih =>
    apply ExistsForm.ext
    exact ih _
  | forallQ X L hX ih =>
    apply ForallForm.ext
    exact ih _
  | existsForallQ X L hX ih =>
    apply ExistsForallForm.ext
    · rfl
    · exact ih _

/-- Satisfaction relation `st ⊨ φ` for a formula `φ : L.Form` in a concrete state `st`. -/
@[expose] def Realize : ∀ {bv : Finset V} (L : BoundedLang Sig V bv),
    FOState.{u, v, w, s} Sig V → L.Form → Prop
  | _, .base _ _ _, st, φ => φ.val.Realize st.asgn
  | _, .orBin L₁ L₂, st, φ => L₁.Realize st φ.left ∨ L₂.Realize st φ.right
  | _, .andBin L₁ L₂, st, φ => L₁.Realize st φ.left ∧ L₂.Realize st φ.right
  | _, .orK _ L, st, φ => ∃ ψ ∈ φ.disjuncts, L.Realize st ψ
  | _, .andOmega L, st, φ => ∀ ψ ∈ φ.conjuncts, L.Realize st ψ
  | _, .existsQ X L _, st, φ => ∃ ν : X → st.Univ, L.Realize (st.update X ν) φ.body
  | _, .forallQ X L _, st, φ => ∀ ν : X → st.Univ, L.Realize (st.update X ν) φ.body
  | _, .existsForallQ X L _, st, φ =>
      match φ.quant with
      | .all => ∀ ν : X → st.Univ, L.Realize (st.update X ν) φ.body
      | .ex => ∃ ν : X → st.Univ, L.Realize (st.update X ν) φ.body

/-- Semantic entailment `φ ⊨ ψ` over all finite nonempty first-order states (`structs[Σ]`). -/
def Entails {bv : Finset V} (L : BoundedLang Sig V bv) (φ ψ : L.Form) : Prop :=
  ∀ st : FOState.{u, v, w, s} Sig V, L.Realize st φ → L.Realize st ψ

lemma entails_iff {bv : Finset V} (L : BoundedLang Sig V bv) (φ ψ : L.Form) :
    L.Entails.{u, v, w, s} φ ψ ↔
      ∀ st : FOState.{u, v, w, s} Sig V, L.Realize st φ → L.Realize st ψ :=
  Iff.rfl

lemma not_realize_bot {bv : Finset V} (L : BoundedLang Sig V bv)
    (st : FOState.{u, v, w, s} Sig V) : ¬ L.Realize st L.bot := by
  induction L generalizing st with
  | base =>
    simp [Realize, bot]
  | orBin L₁ L₂ ih₁ ih₂ =>
    rintro (h | h)
    · exact ih₁ st h
    · exact ih₂ st h
  | andBin L₁ L₂ ih₁ _ =>
    rintro ⟨h, _⟩
    exact ih₁ st h
  | orK =>
    rintro ⟨_, hmem, _⟩
    cases hmem
  | andOmega L ih =>
    intro h
    exact ih st (h L.bot (List.mem_singleton_self _))
  | existsQ X L _ ih =>
    rintro ⟨ν, h⟩
    exact ih (st.update X ν) h
  | forallQ X L _ ih =>
    intro h
    obtain ⟨a⟩ := st.nonemptyUniv
    exact ih (st.update X (fun _ => a)) (h (fun _ => a))
  | existsForallQ X L _ ih =>
    intro h
    obtain ⟨a⟩ := st.nonemptyUniv
    exact ih (st.update X (fun _ => a)) (h (fun _ => a))

lemma realize_permAct {bv : Finset V} (L : BoundedLang Sig V bv)
    (st : FOState.{u, v, w, s} Sig V) (π : Equiv.Perm V) (hπ : ∀ x ∈ bv, π x = x) (φ : L.Form) :
    L.Realize st (L.permAct π hπ φ) ↔ L.Realize (st.relabel π) φ := by
  induction L generalizing st with
  | base =>
    exact realize_permFormula π φ.val st.asgn
  | orBin L₁ L₂ ih₁ ih₂ =>
    exact or_congr (ih₁ st _ φ.left) (ih₂ st _ φ.right)
  | andBin L₁ L₂ ih₁ ih₂ =>
    exact and_congr (ih₁ st _ φ.left) (ih₂ st _ φ.right)
  | orK k L ih =>
    simp only [Realize, permAct, List.mem_map]
    constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, hsat⟩
      exact ⟨ψ, hψ, (ih st hπ ψ).mp hsat⟩
    · rintro ⟨ψ, hψ, hsat⟩
      exact ⟨L.permAct π hπ ψ, ⟨ψ, hψ, rfl⟩, (ih st hπ ψ).mpr hsat⟩
  | andOmega L ih =>
    simp only [Realize, permAct, List.mem_map]
    constructor
    · intro h ψ hψ
      exact (ih st hπ ψ).mp (h _ ⟨ψ, hψ, rfl⟩)
    · rintro h _ ⟨ψ, hψ, rfl⟩
      exact (ih st hπ ψ).mpr (h ψ hψ)
  | existsQ X L hX ih =>
    have hXfix : ∀ x ∈ X, π x = x := fun x hx => hπ x (Finset.mem_union_left _ hx)
    simp only [Realize, permAct]
    refine exists_congr fun ν => ?_
    rw [ih (st.update X ν) _ φ.body, FOState.update_relabel_of_fixes st X ν π hXfix]
  | forallQ X L hX ih =>
    have hXfix : ∀ x ∈ X, π x = x := fun x hx => hπ x (Finset.mem_union_left _ hx)
    simp only [Realize, permAct]
    refine forall_congr' fun ν => ?_
    rw [ih (st.update X ν) _ φ.body, FOState.update_relabel_of_fixes st X ν π hXfix]
  | existsForallQ X L hX ih =>
    have hXfix : ∀ x ∈ X, π x = x := fun x hx => hπ x (Finset.mem_union_left _ hx)
    cases hq : φ.quant
    · simp only [Realize, permAct, hq]
      refine forall_congr' fun ν => ?_
      rw [ih (st.update X ν) _ φ.body, FOState.update_relabel_of_fixes st X ν π hXfix]
    · simp only [Realize, permAct, hq]
      refine exists_congr fun ν => ?_
      rw [ih (st.update X ν) _ φ.body, FOState.update_relabel_of_fixes st X ν π hXfix]

/-- Maps variables in `X` into the right summand (to be bound) and variables outside `X` into the
left summand (remaining free). -/
private def bindVars (X : Finset V) (x : V) : V ⊕ X :=
  if hx : x ∈ X then Sum.inr ⟨x, hx⟩ else Sum.inl x

private lemma sumElim_comp_bindVars {U : Type s} (X : Finset V) (μ : V → U) (ν : X → U) :
    (fun x => Sum.elim μ ν (bindVars X x)) = updateAssign X μ ν := by
  funext x
  by_cases hx : x ∈ X
  · simp [bindVars, updateAssign, hx]
  · simp [bindVars, updateAssign, hx]

/-- Translates a syntactic formula `φ : L.Form` into a Mathlib first-order formula
`Sig.Formula V`. -/
noncomputable def toFormula : ∀ {bv : Finset V} (L : BoundedLang Sig V bv), L.Form → Sig.Formula V
  | _, .base _ _ _, φ => φ.val
  | _, .orBin L₁ L₂, φ => L₁.toFormula φ.left ⊔ L₂.toFormula φ.right
  | _, .andBin L₁ L₂, φ => L₁.toFormula φ.left ⊓ L₂.toFormula φ.right
  | _, .orK _ L, φ => (φ.disjuncts.map L.toFormula).foldr (· ⊔ ·) ⊥
  | _, .andOmega L, φ => (φ.conjuncts.map L.toFormula).foldr (· ⊓ ·) ⊤
  | _, .existsQ X L _, φ =>
      FirstOrder.Language.Formula.iExs X ((L.toFormula φ.body).relabel (bindVars X))
  | _, .forallQ X L _, φ =>
      FirstOrder.Language.Formula.iAlls X ((L.toFormula φ.body).relabel (bindVars X))
  | _, .existsForallQ X L _, φ =>
      match φ.quant with
      | .all => FirstOrder.Language.Formula.iAlls X ((L.toFormula φ.body).relabel (bindVars X))
      | .ex => FirstOrder.Language.Formula.iExs X ((L.toFormula φ.body).relabel (bindVars X))

/-- Compositional semantics `L.Realize st φ` agrees identically with Mathlib's
`FirstOrder.Language.Formula.Realize` on `L.toFormula φ`. -/
theorem realize_toFormula {bv : Finset V} (L : BoundedLang Sig V bv)
    (st : FOState.{u, v, w, s} Sig V) (φ : L.Form) :
    (L.toFormula φ).Realize st.asgn ↔ L.Realize st φ := by
  induction L generalizing st with
  | base =>
    rfl
  | orBin L₁ L₂ ih₁ ih₂ =>
    simp only [toFormula, Realize, FirstOrder.Language.Formula.realize_sup, ih₁, ih₂]
  | andBin L₁ L₂ ih₁ ih₂ =>
    simp only [toFormula, Realize, FirstOrder.Language.Formula.realize_inf, ih₁, ih₂]
  | orK k L ih =>
    simp only [toFormula, Realize]
    change FirstOrder.Language.BoundedFormula.Realize _ st.asgn default ↔ _
    rw [FirstOrder.Language.BoundedFormula.realize_foldr_sup]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, hsat⟩
      exact ⟨ψ, hψ, (ih st ψ).mp hsat⟩
    · rintro ⟨ψ, hψ, hsat⟩
      exact ⟨L.toFormula ψ, ⟨ψ, hψ, rfl⟩, (ih st ψ).mpr hsat⟩
  | andOmega L ih =>
    simp only [toFormula, Realize]
    change FirstOrder.Language.BoundedFormula.Realize _ st.asgn default ↔ _
    rw [FirstOrder.Language.BoundedFormula.realize_foldr_inf]
    simp only [List.mem_map]
    constructor
    · intro h ψ hψ
      exact (ih st ψ).mp (h _ ⟨ψ, hψ, rfl⟩)
    · rintro h _ ⟨ψ, hψ, rfl⟩
      exact (ih st ψ).mpr (h ψ hψ)
  | existsQ X L hX ih =>
    simp only [toFormula, Realize, FirstOrder.Language.Formula.realize_iExs,
      FirstOrder.Language.Formula.realize_relabel]
    refine exists_congr fun ν => ?_
    have hcomp : (fun a => Sum.elim st.asgn ν a) ∘ bindVars X = (st.update X ν).asgn :=
      sumElim_comp_bindVars X st.asgn ν
    rw [hcomp]
    exact ih (st.update X ν) φ.body
  | forallQ X L hX ih =>
    simp only [toFormula, Realize, FirstOrder.Language.Formula.realize_iAlls,
      FirstOrder.Language.Formula.realize_relabel]
    refine forall_congr' fun ν => ?_
    have hcomp : (fun a => Sum.elim st.asgn ν a) ∘ bindVars X = (st.update X ν).asgn :=
      sumElim_comp_bindVars X st.asgn ν
    rw [hcomp]
    exact ih (st.update X ν) φ.body
  | existsForallQ X L hX ih =>
    cases hq : φ.quant
    · simp only [toFormula, Realize, hq, FirstOrder.Language.Formula.realize_iAlls,
        FirstOrder.Language.Formula.realize_relabel]
      refine forall_congr' fun ν => ?_
      have hcomp : (fun a => Sum.elim st.asgn ν a) ∘ bindVars X = (st.update X ν).asgn :=
        sumElim_comp_bindVars X st.asgn ν
      rw [hcomp]
      exact ih (st.update X ν) φ.body
    · simp only [toFormula, Realize, hq, FirstOrder.Language.Formula.realize_iExs,
        FirstOrder.Language.Formula.realize_relabel]
      refine exists_congr fun ν => ?_
      have hcomp : (fun a => Sum.elim st.asgn ν a) ∘ bindVars X = (st.update X ν).asgn :=
        sumElim_comp_bindVars X st.asgn ν
      rw [hcomp]
      exact ih (st.update X ν) φ.body

end BoundedLang

end Papers.arxiv_2405_10308
