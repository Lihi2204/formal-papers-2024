module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Froleyks, Emily Yu, Armin Biere, Keijo
   Heljanko, "Certifying Phase Abstraction", arXiv:2405.04297, https://arxiv.org/abs/2405.04297.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union

/-!
# Foundations for Certifying Phase Abstraction

This module formalizes Section 2 (`Background`, `main.tex`,
lines 220–303) of Froleyks, Yu, Biere, and Heljanko, *Certifying Phase Abstraction*
(`arXiv:2405.04297`): Boolean formulas built on `Cslib.Logic.PL.Proposition`, literals on
`Cslib.Logic.PL.Literal`, non-contradictory cubes, cofactors, semantic equivalence, implication,
and independence (bridged to `Function.DependsOn`), stratified sequential Boolean circuits,
bounded unrollings, safety, inductive invariants, cube simulations, and cube lassos.

## Main definitions

- `Form`, `eval`, `vars`, `relabel`, `cofactor`, `iffForm`, `iteForm`, `finsetAnd`, `finsetOr`
- `SemEquiv`, `SemImp`, `SemIndep`
- `Cube`: non-contradictory finite set of `Cslib.Logic.PL.Literal`s
- `Circuit`: stratified sequential Boolean circuit `C = (I, L, R, F, P)` with disjoint input/latch
  sorts
- `Circuit.Stratified`, `Circuit.resetSubst`, `Circuit.IsResetState`, `Circuit.IsStep`,
  `Circuit.Unrolling`, `Circuit.IsSafe`, `Circuit.InductiveInvariant`
- `CubeSimulation`, `CubeLasso`

## Main results

- `eval_congr`, `semIndep_iff_dependsOn_compl`, `dependsOn_of_forall_semIndep`
- `Circuit.Stratified.exists_reset_extension`, `Circuit.Stratified.exists_resetState`
- `Circuit.InductiveInvariant.isSafe`
-/

public section

namespace Papers.arxiv_2405_04297

open Cslib.Logic
open Cslib.Logic.PL

/-! ### Boolean formulas and semantics -/

/-- Propositional Boolean formulas over variable type `V`, reusing `Cslib.Logic.PL.Proposition`. -/
abbrev Form (V : Type*) : Type _ := Proposition V

/-- Truth-table evaluation of a Boolean formula under a valuation `σ : V → Bool`. -/
def eval {V : Type*} (σ : V → Bool) : Form V → Bool
  | .atom v => σ v
  | .falsum => false
  | .and a b => eval σ a && eval σ b
  | .or a b => eval σ a || eval σ b
  | .imp a b => !eval σ a || eval σ b

@[simp] theorem eval_atom {V : Type*} (σ : V → Bool) (v : V) :
    eval σ (.atom v) = σ v := by rfl

@[simp] theorem eval_falsum {V : Type*} (σ : V → Bool) :
    eval σ (.falsum : Form V) = false := by rfl

@[simp] theorem eval_bot {V : Type*} (σ : V → Bool) :
    eval σ (⊥ : Form V) = false := by rfl

theorem eval_verum {V : Type*} (σ : V → Bool) :
    eval σ (Proposition.verum : Form V) = true := by rfl

@[simp] theorem eval_top {V : Type*} (σ : V → Bool) :
    eval σ (⊤ : Form V) = true := by rfl

@[simp] theorem eval_and {V : Type*} (σ : V → Bool) (a b : Form V) :
    eval σ (.and a b) = (eval σ a && eval σ b) := by rfl

@[simp] theorem eval_or {V : Type*} (σ : V → Bool) (a b : Form V) :
    eval σ (.or a b) = (eval σ a || eval σ b) := by rfl

@[simp] theorem eval_imp {V : Type*} (σ : V → Bool) (a b : Form V) :
    eval σ (.imp a b) = (!eval σ a || eval σ b) := by rfl

theorem eval_neg {V : Type*} (σ : V → Bool) (a : Form V) :
    eval σ (Proposition.neg a) = !eval σ a := by
  change eval σ (.imp a ⊥) = !eval σ a
  simp only [eval_imp, eval_bot, Bool.or_false]

/-- Syntactic biconditional `a ≃ b` encoded as `(a → b) ∧ (b → a)`. -/
def iffForm {V : Type*} (a b : Form V) : Form V :=
  .and (.imp a b) (.imp b a)

@[simp] theorem eval_iffForm {V : Type*} (σ : V → Bool) (a b : Form V) :
    eval σ (iffForm a b) = (eval σ a == eval σ b) := by
  simp only [iffForm, eval_and, eval_imp]
  cases eval σ a <;> cases eval σ b <;> rfl

/-- Syntactic if-then-else `ite(c, t, e)` encoded as `(c ∧ t) ∨ (¬c ∧ e)`. -/
def iteForm {V : Type*} (c t e : Form V) : Form V :=
  .or (.and c t) (.and (Proposition.neg c) e)

@[simp] theorem eval_iteForm {V : Type*} (σ : V → Bool) (c t e : Form V) :
    eval σ (iteForm c t e) = if eval σ c then eval σ t else eval σ e := by
  simp only [iteForm, eval_or, eval_and, eval_neg]
  cases eval σ c <;> simp

/-- Syntactic constant formula `⊤` or `⊥` corresponding to `b : Bool`. -/
def constForm {V : Type*} (b : Bool) : Form V :=
  if b then ⊤ else ⊥

@[simp] theorem eval_constForm {V : Type*} (σ : V → Bool) (b : Bool) :
    eval σ (constForm b) = b := by
  cases b <;> simp [constForm]

/-- Syntactic formula for a single `Cslib.Logic.PL.Literal`. -/
def litForm {V : Type*} (l : Literal V) : Form V :=
  if l.2 then .atom l.1 else Proposition.neg (.atom l.1)

@[simp] theorem eval_litForm {V : Type*} (σ : V → Bool) (l : Literal V) :
    eval σ (litForm l) = Literal.eval σ l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [litForm, Literal.eval]

/-- Finite conjunction over a list of formulas. -/
def listAnd {V : Type*} : List (Form V) → Form V
  | [] => ⊤
  | a :: as => .and a (listAnd as)

@[simp] theorem eval_listAnd_nil {V : Type*} (σ : V → Bool) :
    eval σ (listAnd ([] : List (Form V))) = true := by rfl

@[simp] theorem eval_listAnd_cons {V : Type*} (σ : V → Bool) (a : Form V) (as : List (Form V)) :
    eval σ (listAnd (a :: as)) = (eval σ a && eval σ (listAnd as)) := by rfl

/-- Evaluation characterization of `listAnd`. -/
theorem eval_listAnd_eq_true_iff {V : Type*} (σ : V → Bool) (l : List (Form V)) :
    eval σ (listAnd l) = true ↔ ∀ φ ∈ l, eval σ φ = true := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Finite disjunction over a list of formulas. -/
def listOr {V : Type*} : List (Form V) → Form V
  | [] => ⊥
  | a :: as => .or a (listOr as)

@[simp] theorem eval_listOr_nil {V : Type*} (σ : V → Bool) :
    eval σ (listOr ([] : List (Form V))) = false := by rfl

@[simp] theorem eval_listOr_cons {V : Type*} (σ : V → Bool) (a : Form V) (as : List (Form V)) :
    eval σ (listOr (a :: as)) = (eval σ a || eval σ (listOr as)) := by rfl

/-- Evaluation characterization of `listOr`. -/
theorem eval_listOr_eq_true_iff {V : Type*} (σ : V → Bool) (l : List (Form V)) :
    eval σ (listOr l) = true ↔ ∃ φ ∈ l, eval σ φ = true := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Finite conjunction indexed by a `Finset`. -/
noncomputable def finsetAnd {α V : Type*} (s : Finset α) (f : α → Form V) : Form V :=
  listAnd (s.toList.map f)

/-- Evaluation characterization of `finsetAnd`. -/
theorem eval_finsetAnd_eq_true_iff {α V : Type*} (σ : V → Bool) (s : Finset α)
    (f : α → Form V) :
    eval σ (finsetAnd s f) = true ↔ ∀ a ∈ s, eval σ (f a) = true := by
  simp only [finsetAnd, eval_listAnd_eq_true_iff, List.mem_map, Finset.mem_toList]
  constructor
  · intro h a ha
    exact h (f a) ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

/-- Finite disjunction indexed by a `Finset`. -/
noncomputable def finsetOr {α V : Type*} (s : Finset α) (f : α → Form V) : Form V :=
  listOr (s.toList.map f)

/-- Evaluation characterization of `finsetOr`. -/
theorem eval_finsetOr_eq_true_iff {α V : Type*} (σ : V → Bool) (s : Finset α)
    (f : α → Form V) :
    eval σ (finsetOr s f) = true ↔ ∃ a ∈ s, eval σ (f a) = true := by
  simp only [finsetOr, eval_listOr_eq_true_iff, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hfa⟩
    exact ⟨a, ha, hfa⟩
  · rintro ⟨a, ha, hfa⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, hfa⟩

/-- Set of variables occurring syntactically in a Boolean formula. -/
def vars {V : Type*} [DecidableEq V] : Form V → Finset V
  | .atom v => {v}
  | .falsum => ∅
  | .and a b => vars a ∪ vars b
  | .or a b => vars a ∪ vars b
  | .imp a b => vars a ∪ vars b

@[simp] theorem vars_atom {V : Type*} [DecidableEq V] (v : V) :
    vars (.atom v) = {v} := by rfl

@[simp] theorem vars_falsum {V : Type*} [DecidableEq V] :
    vars (.falsum : Form V) = ∅ := by rfl

@[simp] theorem vars_bot {V : Type*} [DecidableEq V] :
    vars (⊥ : Form V) = ∅ := by rfl

@[simp] theorem vars_top {V : Type*} [DecidableEq V] :
    vars (⊤ : Form V) = ∅ := by
  change vars (.imp .falsum .falsum) = ∅
  simp [vars]

@[simp] theorem vars_and {V : Type*} [DecidableEq V] (a b : Form V) :
    vars (.and a b) = vars a ∪ vars b := by rfl

@[simp] theorem vars_or {V : Type*} [DecidableEq V] (a b : Form V) :
    vars (.or a b) = vars a ∪ vars b := by rfl

@[simp] theorem vars_imp {V : Type*} [DecidableEq V] (a b : Form V) :
    vars (.imp a b) = vars a ∪ vars b := by rfl

theorem vars_neg {V : Type*} [DecidableEq V] (a : Form V) :
    vars (Proposition.neg a) = vars a := by
  change vars (.imp a ⊥) = vars a
  simp only [vars_imp, vars_bot, Finset.union_empty]

@[simp] theorem vars_iffForm {V : Type*} [DecidableEq V] (a b : Form V) :
    vars (iffForm a b) = vars a ∪ vars b := by
  simp [iffForm, Finset.union_comm]

@[simp] theorem vars_iteForm {V : Type*} [DecidableEq V] (c t e : Form V) :
    vars (iteForm c t e) = vars c ∪ vars t ∪ vars e := by
  ext v
  simp only [iteForm, vars_or, vars_and, vars_neg, Finset.mem_union]
  tauto

@[simp] theorem vars_constForm {V : Type*} [DecidableEq V] (b : Bool) :
    vars (constForm b : Form V) = ∅ := by
  cases b <;> simp [constForm]

@[simp] theorem vars_litForm {V : Type*} [DecidableEq V] (l : Literal V) :
    vars (litForm l) = {l.1} := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [litForm]

/-- Variables occurring in `listAnd`. -/
theorem mem_vars_listAnd {V : Type*} [DecidableEq V] {l : List (Form V)} {v : V} :
    v ∈ vars (listAnd l) ↔ ∃ φ ∈ l, v ∈ vars φ := by
  induction l with
  | nil => simp [listAnd]
  | cons a as ih =>
    simp only [listAnd, vars_and, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨φ, hφ, hv⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨φ, Or.inr hφ, hv⟩
    · rintro ⟨φ, rfl | hφ, hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨φ, hφ, hv⟩

/-- Variables occurring in `listOr`. -/
theorem mem_vars_listOr {V : Type*} [DecidableEq V] {l : List (Form V)} {v : V} :
    v ∈ vars (listOr l) ↔ ∃ φ ∈ l, v ∈ vars φ := by
  induction l with
  | nil => simp [listOr]
  | cons a as ih =>
    simp only [listOr, vars_or, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨φ, hφ, hv⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨φ, Or.inr hφ, hv⟩
    · rintro ⟨φ, rfl | hφ, hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨φ, hφ, hv⟩

/-- Variables occurring in `finsetAnd`. -/
theorem mem_vars_finsetAnd {α V : Type*} [DecidableEq V] {s : Finset α}
    {f : α → Form V} {v : V} :
    v ∈ vars (finsetAnd s f) ↔ ∃ a ∈ s, v ∈ vars (f a) := by
  simp only [finsetAnd, mem_vars_listAnd, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, hv⟩

/-- Variables occurring in `finsetOr`. -/
theorem mem_vars_finsetOr {α V : Type*} [DecidableEq V] {s : Finset α}
    {f : α → Form V} {v : V} :
    v ∈ vars (finsetOr s f) ↔ ∃ a ∈ s, v ∈ vars (f a) := by
  simp only [finsetOr, mem_vars_listOr, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, hv⟩

/-- Evaluation of a formula depends only on the values assigned to its syntactic variables. -/
theorem eval_congr {V : Type*} [DecidableEq V] {σ₁ σ₂ : V → Bool} {φ : Form V}
    (h : ∀ v ∈ vars φ, σ₁ v = σ₂ v) : eval σ₁ φ = eval σ₂ φ := by
  induction φ with
  | atom v => exact h v (Finset.mem_singleton_self v)
  | falsum => rfl
  | and a b iha ihb =>
    simp only [eval_and]
    rw [iha (fun v hv => h v (Finset.mem_union_left _ hv)),
        ihb (fun v hv => h v (Finset.mem_union_right _ hv))]
  | or a b iha ihb =>
    simp only [eval_or]
    rw [iha (fun v hv => h v (Finset.mem_union_left _ hv)),
        ihb (fun v hv => h v (Finset.mem_union_right _ hv))]
  | imp a b iha ihb =>
    simp only [eval_imp]
    rw [iha (fun v hv => h v (Finset.mem_union_left _ hv)),
        ihb (fun v hv => h v (Finset.mem_union_right _ hv))]

/-- Evaluation commutes with `Proposition.subst`. -/
theorem eval_subst {V W : Type*} (σ : W → Bool) (f : V → Form W) (φ : Form V) :
    eval σ (φ.subst f) = eval (fun v => eval σ (f v)) φ := by
  induction φ with
  | atom v => rfl
  | falsum => rfl
  | and a b iha ihb =>
    change eval σ (.and (a.subst f) (b.subst f)) = _
    simp [iha, ihb]
  | or a b iha ihb =>
    change eval σ (.or (a.subst f) (b.subst f)) = _
    simp [iha, ihb]
  | imp a b iha ihb =>
    change eval σ (.imp (a.subst f) (b.subst f)) = _
    simp [iha, ihb]

/-- Variables of a substituted formula lie in the union of variables of the replacements. -/
theorem mem_vars_subst {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → Form W} {φ : Form V} {w : W} :
    w ∈ vars (φ.subst f) ↔ ∃ v ∈ vars φ, w ∈ vars (f v) := by
  induction φ with
  | atom v =>
    change w ∈ vars (f v) ↔ _
    simp
  | falsum =>
    change w ∈ vars (⊥ : Form W) ↔ _
    simp
  | and a b iha ihb =>
    change w ∈ vars (.and (a.subst f) (b.subst f)) ↔ _
    simp only [vars_and, Finset.mem_union, iha, ihb]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩
  | or a b iha ihb =>
    change w ∈ vars (.or (a.subst f) (b.subst f)) ↔ _
    simp only [vars_or, Finset.mem_union, iha, ihb]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩
  | imp a b iha ihb =>
    change w ∈ vars (.imp (a.subst f) (b.subst f)) ↔ _
    simp only [vars_imp, Finset.mem_union, iha, ihb]
    constructor
    · rintro (⟨v, hv, hw⟩ | ⟨v, hv, hw⟩)
      · exact ⟨v, Or.inl hv, hw⟩
      · exact ⟨v, Or.inr hv, hw⟩
    · rintro ⟨v, hv | hv, hw⟩
      · exact Or.inl ⟨v, hv, hw⟩
      · exact Or.inr ⟨v, hv, hw⟩

/-- Variable relabeling of a Boolean formula along `f : V → W`. -/
def relabel {V W : Type*} (f : V → W) (φ : Form V) : Form W :=
  φ.subst (fun v => .atom (f v))

@[simp] theorem relabel_atom {V W : Type*} (f : V → W) (v : V) :
    relabel f (.atom v) = .atom (f v) := by rfl

@[simp] theorem eval_relabel {V W : Type*} (σ : W → Bool) (f : V → W) (φ : Form V) :
    eval σ (relabel f φ) = eval (σ ∘ f) φ := by
  simp [relabel, eval_subst, Function.comp_def]

/-- Variables of a relabeled formula are the image of the original variables. -/
theorem mem_vars_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} {φ : Form V} {w : W} :
    w ∈ vars (relabel f φ) ↔ ∃ v ∈ vars φ, f v = w := by
  simp only [relabel, mem_vars_subst, vars_atom, Finset.mem_singleton]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩⟩

/-- Cofactor `φ|_{v ↦ b}` substituting `⊤` (for `b = true`) or `⊥` (for `b = false`) for `v`. -/
def cofactor {V : Type*} [DecidableEq V] (v : V) (b : Bool) (φ : Form V) : Form V :=
  φ.subst (fun u => if u = v then constForm b else .atom u)

@[simp] theorem eval_cofactor {V : Type*} [DecidableEq V] (σ : V → Bool) (v : V) (b : Bool)
    (φ : Form V) :
    eval σ (cofactor v b φ) = eval (Function.update σ v b) φ := by
  rw [cofactor, eval_subst]
  congr 1
  funext u
  by_cases h : u = v
  · subst h
    simp
  · simp [h]

/-! ### Semantic equivalence, implication, and independence -/

/-- Semantic equivalence `φ ≡ ψ` of Boolean formulas (`main.tex:237`). -/
def SemEquiv {V : Type*} (φ ψ : Form V) : Prop :=
  ∀ σ : V → Bool, eval σ φ = eval σ ψ

/-- Semantic implication `φ ⇒ ψ` of Boolean formulas (`main.tex:239`). -/
def SemImp {V : Type*} (φ ψ : Form V) : Prop :=
  ∀ σ : V → Bool, eval σ φ = true → eval σ ψ = true

/-- Semantic independence of `φ` from variable `v`: `φ|_v ≡ φ|_{\neg v}`
(Definition *Semantic independence*, `main.tex:627-634`). -/
def SemIndep {V : Type*} [DecidableEq V] (φ : Form V) (v : V) : Prop :=
  SemEquiv (cofactor v true φ) (cofactor v false φ)

/-- Characterization of semantic equivalence. -/
theorem semEquiv_iff {V : Type*} {φ ψ : Form V} :
    SemEquiv φ ψ ↔ ∀ σ : V → Bool, eval σ φ = eval σ ψ := Iff.rfl

/-- Evaluation equality from `SemEquiv`. -/
theorem SemEquiv.eval_eq {V : Type*} {φ ψ : Form V} (h : SemEquiv φ ψ) (σ : V → Bool) :
    eval σ φ = eval σ ψ := h σ

/-- Characterization of semantic implication. -/
theorem semImp_iff {V : Type*} {φ ψ : Form V} :
    SemImp φ ψ ↔ ∀ σ : V → Bool, eval σ φ = true → eval σ ψ = true := Iff.rfl

/-- Truth preservation from `SemImp`. -/
theorem SemImp.eval_eq_true {V : Type*} {φ ψ : Form V} (h : SemImp φ ψ)
    (σ : V → Bool) (hφ : eval σ φ = true) : eval σ ψ = true := h σ hφ

/-- Characterization of semantic independence. -/
theorem semIndep_iff {V : Type*} [DecidableEq V] {φ : Form V} {v : V} :
    SemIndep φ v ↔
      ∀ σ : V → Bool, eval (Function.update σ v true) φ = eval (Function.update σ v false) φ := by
  simp only [SemIndep, SemEquiv, eval_cofactor]

/-- Reflexivity of `SemEquiv`. -/
theorem SemEquiv.refl {V : Type*} (φ : Form V) : SemEquiv φ φ := fun _ => rfl

/-- Symmetry of `SemEquiv`. -/
theorem SemEquiv.symm {V : Type*} {φ ψ : Form V} (h : SemEquiv φ ψ) : SemEquiv ψ φ :=
  fun σ => (h σ).symm

/-- Transitivity of `SemEquiv`. -/
theorem SemEquiv.trans {V : Type*} {φ ψ χ : Form V}
    (h₁ : SemEquiv φ ψ) (h₂ : SemEquiv ψ χ) : SemEquiv φ χ :=
  fun σ => (h₁ σ).trans (h₂ σ)

/-- Transitivity of `SemImp`. -/
theorem SemImp.trans {V : Type*} {φ ψ χ : Form V}
    (h₁ : SemImp φ ψ) (h₂ : SemImp ψ χ) : SemImp φ χ :=
  fun σ h => h₂ σ (h₁ σ h)

/-- Semantic equivalence implies semantic implication in both directions. -/
theorem SemEquiv.toSemImp {V : Type*} {φ ψ : Form V} (h : SemEquiv φ ψ) : SemImp φ ψ :=
  fun σ hφ => by rw [← h σ]; exact hφ

/-- A formula is semantically independent of any variable not occurring in `vars φ`. -/
theorem semIndep_of_notMem_vars {V : Type*} [DecidableEq V] {φ : Form V} {v : V}
    (hv : v ∉ vars φ) : SemIndep φ v := by
  intro σ
  simp only [eval_cofactor]
  apply eval_congr
  intro u hu
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  simp [huv]

/-- Semantic equivalence preserves semantic independence. -/
theorem SemIndep.of_semEquiv {V : Type*} [DecidableEq V] {φ ψ : Form V} {v : V}
    (heq : SemEquiv φ ψ) (h : SemIndep φ v) : SemIndep ψ v := by
  intro σ
  have hσ := h σ
  simp only [eval_cofactor] at hσ ⊢
  rw [← heq, ← heq]
  exact hσ

/-- Updating a variable of which `φ` is semantically independent leaves `eval` unchanged. -/
theorem eval_update_of_semIndep {V : Type*} [DecidableEq V] {φ : Form V} {v : V}
    (h : SemIndep φ v) (σ : V → Bool) (b : Bool) :
    eval (Function.update σ v b) φ = eval σ φ := by
  have htf : eval (Function.update σ v true) φ = eval (Function.update σ v false) φ := by
    simpa [eval_cofactor] using h σ
  cases hb : σ v <;> cases b
  · rw [← hb, Function.update_eq_self]
  · rw [htf, ← hb, Function.update_eq_self]
  · rw [← htf, ← hb, Function.update_eq_self]
  · rw [← hb, Function.update_eq_self]

/-- Semantic independence from `v` is equivalent to `Function.DependsOn` the complement `{v}ᶜ`. -/
theorem semIndep_iff_dependsOn_compl {V : Type*} [DecidableEq V] (φ : Form V) (v : V) :
    SemIndep φ v ↔ DependsOn (fun σ : V → Bool => eval σ φ) ({v}ᶜ : Set V) := by
  constructor
  · intro h σ₁ σ₂ heq
    have hσ₂ : σ₂ = Function.update σ₁ v (σ₂ v) := by
      funext u
      by_cases huv : u = v
      · subst huv; simp
      · simp only [Function.update_of_ne huv]
        exact (heq u (by simp [huv])).symm
    change eval σ₁ φ = eval σ₂ φ
    rw [hσ₂, eval_update_of_semIndep h]
  · intro h σ
    simp only [eval_cofactor]
    apply h
    intro u hu
    have huv : u ≠ v := by simpa using hu
    simp [huv]

/-- If `φ` is semantically independent of every variable outside `s`, then `eval · φ` depends only
on `s` (in the sense of `Function.DependsOn`). -/
theorem dependsOn_of_forall_semIndep {V : Type*} [DecidableEq V] {φ : Form V} {s : Set V}
    (h : ∀ v, v ∉ s → SemIndep φ v) :
    DependsOn (fun σ : V → Bool => eval σ φ) s := by
  classical
  intro σ₁ σ₂ hAgree
  let diff : Finset V := (vars φ).filter (fun v => v ∉ s)
  suffices ∀ (t : Finset V), (∀ v ∈ t, v ∉ s) →
      ∀ (τ₁ τ₂ : V → Bool), (∀ v ∈ vars φ, v ∉ t → τ₁ v = τ₂ v) →
      eval τ₁ φ = eval τ₂ φ by
    exact this diff (fun v hv => (Finset.mem_filter.mp hv).2) σ₁ σ₂ fun v hv hnot => by
      by_cases hvs : v ∈ s
      · exact hAgree v hvs
      · exact absurd (Finset.mem_filter.mpr ⟨hv, hvs⟩) hnot
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _ τ₁ τ₂ hτ
    exact eval_congr (fun v hv => hτ v hv (Finset.notMem_empty v))
  | insert a t ha ih =>
    intro hnot τ₁ τ₂ hτ
    have ha_nots : a ∉ s := hnot a (Finset.mem_insert_self a t)
    have hτ₁ : eval τ₁ φ = eval (Function.update τ₁ a (τ₂ a)) φ :=
      (eval_update_of_semIndep (h a ha_nots) τ₁ (τ₂ a)).symm
    rw [hτ₁]
    apply ih (fun v hv => hnot v (Finset.mem_insert_of_mem hv))
    intro v hv hvt
    by_cases hva : v = a
    · subst hva; simp
    · rw [Function.update_of_ne hva]
      exact hτ v hv (by simp [hva, hvt])

/-- Semantic independence of `finsetAnd` when every conjunct is semantically independent of `v`. -/
theorem semIndep_finsetAnd {α V : Type*} [DecidableEq V] {s : Finset α}
    {f : α → Form V} {v : V} (h : ∀ a ∈ s, SemIndep (f a) v) :
    SemIndep (finsetAnd s f) v := by
  intro σ
  simp only [eval_cofactor]
  rw [Bool.eq_iff_iff]
  simp only [eval_finsetAnd_eq_true_iff]
  constructor
  · intro hall a ha
    have := h a ha σ
    simp only [eval_cofactor] at this
    rw [← this]
    exact hall a ha
  · intro hall a ha
    have := h a ha σ
    simp only [eval_cofactor] at this
    rw [this]
    exact hall a ha

/-! ### Cubes -/

/-- A non-contradictory finite set of literals over variable type `V` (`main.tex:224-226`),
reusing `Cslib.Logic.PL.Literal`. -/
@[ext]
structure Cube (V : Type*) [DecidableEq V] where
  /-- The finite set of literals in the cube. -/
  lits : Finset (Literal V)
  /-- Non-contradictory condition: no variable appears with both polarities. -/
  consistent : ∀ v : V, ¬((v, true) ∈ lits ∧ (v, false) ∈ lits)

/-- Formula representation of a cube as the conjunction of its literals. -/
noncomputable def Cube.toForm {V : Type*} [DecidableEq V] (c : Cube V) : Form V :=
  finsetAnd c.lits litForm

/-- A valuation `σ` satisfies a cube `c` iff every literal in `c` evaluates to `true`. -/
def Cube.Satisfies {V : Type*} [DecidableEq V] (σ : V → Bool) (c : Cube V) : Prop :=
  ∀ l ∈ c.lits, Literal.eval σ l = true

/-- Characterization of `Cube.Satisfies`. -/
theorem Cube.satisfies_iff {V : Type*} [DecidableEq V] {σ : V → Bool} {c : Cube V} :
    c.Satisfies σ ↔ ∀ l ∈ c.lits, Literal.eval σ l = true := Iff.rfl

/-- Evaluation of `Cube.toForm` matches `Cube.Satisfies`. -/
theorem Cube.eval_toForm_eq_true_iff {V : Type*} [DecidableEq V]
    (σ : V → Bool) (c : Cube V) :
    eval σ c.toForm = true ↔ c.Satisfies σ := by
  have h := eval_finsetAnd_eq_true_iff σ c.lits litForm
  simpa only [Cube.toForm, eval_litForm, Cube.Satisfies] using h

/-- Variables of `Cube.toForm` are the variables of its literals. -/
theorem Cube.mem_vars_toForm {V : Type*} [DecidableEq V] {c : Cube V} {v : V} :
    v ∈ vars c.toForm ↔ ∃ b : Bool, (v, b) ∈ c.lits := by
  simp only [Cube.toForm, mem_vars_finsetAnd, vars_litForm, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, b⟩, hl, rfl⟩
    exact ⟨b, hl⟩
  · rintro ⟨b, hl⟩
    exact ⟨(v, b), hl, rfl⟩

/-- Map a cube along an injective variable embedding `f : V → W`. -/
def Cube.map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (c : Cube V) : Cube W where
  lits := c.lits.image (fun l => (f l.1, l.2))
  consistent w := by
    rintro ⟨h1, h2⟩
    rcases Finset.mem_image.mp h1 with ⟨⟨v1, b1⟩, hv1, heq1⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨v2, b2⟩, hv2, heq2⟩
    simp only [Prod.mk.injEq] at heq1 heq2
    rcases heq1 with ⟨hf1, rfl⟩
    rcases heq2 with ⟨hf2, rfl⟩
    have hv : v1 = v2 := hf (hf1.trans hf2.symm)
    subst hv
    exact c.consistent v1 ⟨hv1, hv2⟩

/-- Literals of a mapped cube are the image of the original literals. -/
@[simp] theorem Cube.lits_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (c : Cube V) :
    (c.map f hf).lits = c.lits.image (fun l => (f l.1, l.2)) := by rfl

/-- Satisfaction of a mapped cube pulls back along `f`. -/
theorem Cube.satisfies_map_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (c : Cube V) (σ : W → Bool) :
    (c.map f hf).Satisfies σ ↔ c.Satisfies (σ ∘ f) := by
  simp only [Cube.Satisfies, Cube.map, Finset.mem_image, Literal.eval_eq_true_iff]
  constructor
  · intro h l hl
    exact h (f l.1, l.2) ⟨l, hl, rfl⟩
  · rintro h _ ⟨l, hl, rfl⟩
    exact h l hl

/-- A cube over latches `L` embedded into circuit variables `ι ⊕ κ`. -/
def Cube.toCircuitCube {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (c : Cube κ) :
    Cube (ι ⊕ κ) :=
  c.map Sum.inr Sum.inr_injective

/-- Literals of `c.toCircuitCube` are the `Sum.inr`-image of `c.lits`. -/
@[simp] theorem Cube.lits_toCircuitCube {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (c : Cube κ) :
    (c.toCircuitCube (ι := ι)).lits = c.lits.image (fun l => (Sum.inr l.1, l.2)) := by rfl

/-- Satisfaction of `c.toCircuitCube` under `σ` depends only on the latch part `σ ∘ Sum.inr`. -/
theorem Cube.satisfies_toCircuitCube_iff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (c : Cube κ) (σ : ι ⊕ κ → Bool) :
    c.toCircuitCube.Satisfies σ ↔ c.Satisfies (σ ∘ Sum.inr) :=
  c.satisfies_map_iff Sum.inr_injective σ

/-! ### Sequential Boolean circuits, stratification, unrolling, and safety -/

/-- A sequential Boolean circuit `C = (I, L, R, F, P)` (Definition 1, `main.tex:248-260`)
over disjoint input variable sort `ι` and latch variable sort `κ`. -/
@[ext]
structure Circuit (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] where
  /-- Finite set of input variables `I`. -/
  inputs : Finset ι
  /-- Finite set of latch variables `L`. -/
  latches : Finset κ
  /-- Reset function `r_l(I, L)` for each latch `l`. -/
  reset : κ → Form (ι ⊕ κ)
  /-- Transition function `f_l(I, L)` for each latch `l`. -/
  trans : κ → Form (ι ⊕ κ)
  /-- Safety property `P(I, L)`. -/
  prop : Form (ι ⊕ κ)
  /-- Reset functions of latches in `L` only mention variables in `I ∪ L`. -/
  reset_vars : ∀ l ∈ latches, ∀ v ∈ vars (reset l),
    match v with
    | .inl i => i ∈ inputs
    | .inr k => k ∈ latches
  /-- Transition functions of latches in `L` only mention variables in `I ∪ L`. -/
  trans_vars : ∀ l ∈ latches, ∀ v ∈ vars (trans l),
    match v with
    | .inl i => i ∈ inputs
    | .inr k => k ∈ latches
  /-- The safety property only mentions variables in `I ∪ L`. -/
  prop_vars : ∀ v ∈ vars prop,
    match v with
    | .inl i => i ∈ inputs
    | .inr k => k ∈ latches

section CircuitDefs

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A concrete state `σ : ι ⊕ κ → Bool` is a reset state of `C` iff `σ(l) = eval σ (r_l)` for
every latch `l ∈ C.latches` (`main.tex:273-276`). -/
def Circuit.IsResetState (C : Circuit ι κ) (σ : ι ⊕ κ → Bool) : Prop :=
  ∀ l ∈ C.latches, σ (.inr l) = eval σ (C.reset l)

/-- Characterization of `Circuit.IsResetState`. -/
theorem Circuit.isResetState_iff {C : Circuit ι κ} {σ : ι ⊕ κ → Bool} :
    C.IsResetState σ ↔ ∀ l ∈ C.latches, σ (.inr l) = eval σ (C.reset l) := Iff.rfl

/-- Applying `Circuit.IsResetState` at a latch. -/
theorem Circuit.IsResetState.apply {C : Circuit ι κ} {σ : ι ⊕ κ → Bool}
    (h : C.IsResetState σ) {l : κ} (hl : l ∈ C.latches) :
    σ (.inr l) = eval σ (C.reset l) := h l hl

/-- Syntactic reset formula `R(K) = ⋀_{l ∈ K} (l ≃ r_l)` restricted to a latch subset `K`. -/
noncomputable def Circuit.resetFormulaOn (C : Circuit ι κ) (K : Finset κ) : Form (ι ⊕ κ) :=
  finsetAnd K (fun l => iffForm (.atom (.inr l)) (C.reset l))

/-- Semantic independence of `C.resetFormulaOn K` from a variable `v` outside `K` when every
latch reset in `K` is semantically independent of `v`. -/
theorem Circuit.semIndep_resetFormulaOn (C : Circuit ι κ) {K : Finset κ} {v : ι ⊕ κ}
    (hvK : ∀ l ∈ K, v ≠ .inr l) (hReset : ∀ l ∈ K, SemIndep (C.reset l) v) :
    SemIndep (C.resetFormulaOn K) v := by
  apply semIndep_finsetAnd
  intro l hl σ
  simp only [eval_cofactor, eval_iffForm, eval_atom]
  have hvne : v ≠ .inr l := hvK l hl
  have h1 : Function.update σ v true (.inr l) = Function.update σ v false (.inr l) := by
    simp [hvne.symm]
  have h2 : eval (Function.update σ v true) (C.reset l) =
      eval (Function.update σ v false) (C.reset l) := by
    simpa [eval_cofactor] using hReset l hl σ
  rw [h1, h2]

/-- Syntactic reset formula `R(L) = ⋀_{l ∈ L} (l ≃ r_l)` (`main.tex:275-276`). -/
noncomputable def Circuit.resetFormula (C : Circuit ι κ) : Form (ι ⊕ κ) :=
  C.resetFormulaOn C.latches

/-- Evaluating `C.resetFormulaOn K` matches checking `σ(l) = eval σ (C.reset l)` on `K`. -/
theorem Circuit.eval_resetFormulaOn_eq_true_iff (C : Circuit ι κ) (K : Finset κ)
    (σ : ι ⊕ κ → Bool) :
    eval σ (C.resetFormulaOn K) = true ↔ ∀ l ∈ K, σ (.inr l) = eval σ (C.reset l) := by
  simp only [Circuit.resetFormulaOn, eval_finsetAnd_eq_true_iff, eval_iffForm, eval_atom,
    beq_iff_eq]

/-- Evaluating `C.resetFormula` characterizes `C.IsResetState`. -/
theorem Circuit.eval_resetFormula_eq_true_iff (C : Circuit ι κ) (σ : ι ⊕ κ → Bool) :
    eval σ C.resetFormula = true ↔ C.IsResetState σ :=
  C.eval_resetFormulaOn_eq_true_iff C.latches σ

/-- Variables of `C.resetFormula` lie in `C.inputs ∪ C.latches`. -/
theorem Circuit.resetFormula_vars (C : Circuit ι κ) :
    ∀ v ∈ vars C.resetFormula,
      match v with
      | .inl i => i ∈ C.inputs
      | .inr k => k ∈ C.latches := by
  intro v hv
  simp only [Circuit.resetFormula, Circuit.resetFormulaOn, mem_vars_finsetAnd, vars_iffForm,
    vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
  rcases hv with ⟨l, hl, rfl | hvr⟩
  · exact hl
  · exact C.reset_vars l hl v hvr

/-- One-step transition relation `σ' ∈ F(σ)`: for every latch `l ∈ C.latches`,
`σ'(l) = eval σ (C.trans l)` (`main.tex:288-289`). -/
def Circuit.IsStep (C : Circuit ι κ) (σ σ' : ι ⊕ κ → Bool) : Prop :=
  ∀ l ∈ C.latches, σ' (.inr l) = eval σ (C.trans l)

/-- Characterization of `Circuit.IsStep`. -/
theorem Circuit.isStep_iff {C : Circuit ι κ} {σ σ' : ι ⊕ κ → Bool} :
    C.IsStep σ σ' ↔ ∀ l ∈ C.latches, σ' (.inr l) = eval σ (C.trans l) := Iff.rfl

/-- Applying `Circuit.IsStep` at a latch. -/
theorem Circuit.IsStep.apply {C : Circuit ι κ} {σ σ' : ι ⊕ κ → Bool}
    (h : C.IsStep σ σ') {l : κ} (hl : l ∈ C.latches) :
    σ' (.inr l) = eval σ (C.trans l) := h l hl

/-- A valid bounded unrolling `U_k` of `C` of length `k` (`main.tex:288-289`): a sequence of
`k + 1` concrete states `s 0, ..., s k` such that each consecutive pair satisfies `C.IsStep`. -/
def Circuit.Unrolling (C : Circuit ι κ) (k : ℕ) (s : Fin (k + 1) → (ι ⊕ κ → Bool)) : Prop :=
  ∀ i : Fin k, C.IsStep (s i.castSucc) (s i.succ)

/-- Characterization of `Circuit.Unrolling`. -/
theorem Circuit.unrolling_iff {C : Circuit ι κ} {k : ℕ} {s : Fin (k + 1) → (ι ⊕ κ → Bool)} :
    C.Unrolling k s ↔ ∀ i : Fin k, C.IsStep (s i.castSucc) (s i.succ) := Iff.rfl

/-- Extracting a single transition step from an unrolling. -/
theorem Circuit.Unrolling.step {C : Circuit ι κ} {k : ℕ} {s : Fin (k + 1) → (ι ⊕ κ → Bool)}
    (h : C.Unrolling k s) (i : Fin k) : C.IsStep (s i.castSucc) (s i.succ) := h i

/-- A circuit `C` is safe (`main.tex:668`) iff every state reachable via a finite unrolling from a
reset state satisfies the safety property `C.prop`. -/
def Circuit.IsSafe (C : Circuit ι κ) : Prop :=
  ∀ (k : ℕ) (s : Fin (k + 1) → (ι ⊕ κ → Bool)),
    C.IsResetState (s 0) → C.Unrolling k s → eval (s (Fin.last k)) C.prop = true

/-- Characterization of `Circuit.IsSafe`. -/
theorem Circuit.isSafe_iff {C : Circuit ι κ} :
    C.IsSafe ↔
      ∀ (k : ℕ) (s : Fin (k + 1) → (ι ⊕ κ → Bool)),
        C.IsResetState (s 0) → C.Unrolling k s → eval (s (Fin.last k)) C.prop = true := Iff.rfl

/-- Applying `Circuit.IsSafe` to a concrete unrolling from reset. -/
theorem Circuit.IsSafe.apply {C : Circuit ι κ} (h : C.IsSafe)
    {k : ℕ} {s : Fin (k + 1) → (ι ⊕ κ → Bool)}
    (hR : C.IsResetState (s 0)) (hU : C.Unrolling k s) :
    eval (s (Fin.last k)) C.prop = true := h k s hR hU

/-- A formula `Q` is an inductive invariant in `C` (`main.tex:691`, `main.tex:983-985`) iff `Q`
holds in all reset states (initiation) and is preserved under one-step transitions (consecution). -/
def Circuit.InductiveInvariant (C : Circuit ι κ) (Q : Form (ι ⊕ κ)) : Prop :=
  (∀ σ, C.IsResetState σ → eval σ Q = true) ∧
  (∀ σ σ', eval σ Q = true → C.IsStep σ σ' → eval σ' Q = true)

/-- Characterization of `Circuit.InductiveInvariant`. -/
theorem Circuit.inductiveInvariant_iff {C : Circuit ι κ} {Q : Form (ι ⊕ κ)} :
    C.InductiveInvariant Q ↔
      (∀ σ, C.IsResetState σ → eval σ Q = true) ∧
      (∀ σ σ', eval σ Q = true → C.IsStep σ σ' → eval σ' Q = true) := Iff.rfl

/-- Initiation part of an inductive invariant. -/
theorem Circuit.InductiveInvariant.init {C : Circuit ι κ} {Q : Form (ι ⊕ κ)}
    (h : C.InductiveInvariant Q) {σ : ι ⊕ κ → Bool} (hR : C.IsResetState σ) :
    eval σ Q = true := h.1 σ hR

/-- Consecution part of an inductive invariant. -/
theorem Circuit.InductiveInvariant.step {C : Circuit ι κ} {Q : Form (ι ⊕ κ)}
    (h : C.InductiveInvariant Q) {σ σ' : ι ⊕ κ → Bool} (hQ : eval σ Q = true)
    (hStep : C.IsStep σ σ') : eval σ' Q = true := h.2 σ σ' hQ hStep

/-- An inductive invariant `Q` implying `C.prop` establishes that `C` is safe. -/
theorem Circuit.InductiveInvariant.isSafe {C : Circuit ι κ} {Q : Form (ι ⊕ κ)}
    (hInv : C.InductiveInvariant Q) (hImp : SemImp Q C.prop) : C.IsSafe := by
  intro k s hReset hUnroll
  suffices ∀ i : Fin (k + 1), eval (s i) Q = true from hImp _ (this (Fin.last k))
  intro ⟨j, hj⟩
  induction j with
  | zero => exact hInv.1 (s 0) hReset
  | succ j ih =>
    have hj' : j < k := Nat.lt_of_succ_lt_succ hj
    exact hInv.2 (s ⟨j, Nat.lt_trans hj' (Nat.lt_succ_self k)⟩) (s ⟨j + 1, hj⟩)
      (ih (Nat.lt_trans hj' (Nat.lt_succ_self k))) (hUnroll ⟨j, hj'⟩)

/-- A circuit `C` is *stratified* (`main.tex:280-283`) iff its reset dependency graph is acyclic
(admitting a natural-number ranking `rank` where every latch `l ∈ C.latches` is either
uninitialized `r_l = l`, as in `def:unfoldwit` (3)(e), or depends only on latches of strictly
smaller rank). -/
def Circuit.Stratified (C : Circuit ι κ) : Prop :=
  ∃ rank : κ → ℕ, ∀ l ∈ C.latches,
    C.reset l = .atom (.inr l) ∨
    ∀ k, Sum.inr k ∈ vars (C.reset l) → rank k < rank l

/-- Characterization of `Circuit.Stratified`. -/
theorem Circuit.stratified_iff {C : Circuit ι κ} :
    C.Stratified ↔
      ∃ rank : κ → ℕ, ∀ l ∈ C.latches,
        C.reset l = .atom (.inr l) ∨
        ∀ k, Sum.inr k ∈ vars (C.reset l) → rank k < rank l := Iff.rfl

/-- Fuel-bounded symbolic evaluation of stratified reset functions for latches outside `fixed`. -/
def Circuit.resetSubstAux (C : Circuit ι κ) (rank : κ → ℕ) (fixed : Finset κ) :
    ℕ → κ → Form (ι ⊕ κ)
  | 0, l => .atom (.inr l)
  | n + 1, l =>
    if l ∈ C.latches ∧ l ∉ fixed then
      if C.reset l = .atom (.inr l) then .falsum
      else (C.reset l).subst fun
        | .inl i => .atom (.inl i)
        | .inr k =>
          if rank k < rank l then C.resetSubstAux rank fixed n k
          else .atom (.inr k)
    else .atom (.inr l)

/-- Symbolic reset substitution for latch `l` fixing latches in `fixed` and assigning `⊥` to
uninitialized latches outside `fixed`. -/
def Circuit.resetSubst (C : Circuit ι κ) (rank : κ → ℕ) (fixed : Finset κ) (l : κ) :
    Form (ι ⊕ κ) :=
  C.resetSubstAux rank fixed (rank l + 1) l

/-- `resetSubstAux` stabilizes once the fuel exceeds `rank l`. -/
private theorem resetSubstAux_eq_of_lt (C : Circuit ι κ) (rank : κ → ℕ) (fixed : Finset κ) :
    ∀ (n m : ℕ) (l : κ), rank l < n → rank l < m →
      C.resetSubstAux rank fixed n l = C.resetSubstAux rank fixed m l
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m + 1, l, hn, hm => by
    simp only [Circuit.resetSubstAux]
    split_ifs with h1 h2
    · rfl
    · refine congrArg (Proposition.subst · (C.reset l)) ?_
      funext v
      cases v with
      | inl i => rfl
      | inr k =>
        dsimp only
        split_ifs with hk
        · exact resetSubstAux_eq_of_lt C rank fixed n m k
            (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ hn))
            (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ hm))
        · rfl
    · rfl

/-- Variables of `resetSubstAux` lie in `C.inputs ∪ fixed` (provided `l ∈ C.latches`). -/
private theorem vars_resetSubstAux_subset (C : Circuit ι κ) (rank : κ → ℕ) (fixed : Finset κ)
    (hRank : ∀ l ∈ C.latches, C.reset l = .atom (.inr l) ∨
      ∀ k, Sum.inr k ∈ vars (C.reset l) → rank k < rank l) :
    ∀ (n : ℕ) (l : κ), l ∈ C.latches → rank l < n →
      ∀ v ∈ vars (C.resetSubstAux rank fixed n l),
        match v with
        | .inl i => i ∈ C.inputs
        | .inr k => k ∈ fixed
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, l, hl, hn, v, hv => by
    simp only [Circuit.resetSubstAux] at hv
    split_ifs at hv with h1 h2
    · simp at hv
    · rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
      have huC := C.reset_vars l hl u hu
      cases u with
      | inl i =>
        simp only [vars_atom, Finset.mem_singleton] at hvu
        subst hvu
        exact huC
      | inr k =>
        have hklt : rank k < rank l := (hRank l hl).resolve_left h2 k hu
        simp only [hklt, ↓reduceIte] at hvu
        exact vars_resetSubstAux_subset C rank fixed hRank n k huC
          (Nat.lt_of_lt_of_le hklt (Nat.le_of_lt_succ hn)) v hvu
    · simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv
      exact Classical.byContradiction fun hnf => h1 ⟨hl, hnf⟩

/-- Variables of `C.resetSubst rank fixed l` for `l ∈ C.latches` lie in `C.inputs ∪ fixed`. -/
theorem Circuit.vars_resetSubst (C : Circuit ι κ) (rank : κ → ℕ) (fixed : Finset κ)
    (hRank : ∀ l ∈ C.latches, C.reset l = .atom (.inr l) ∨
      ∀ k, Sum.inr k ∈ vars (C.reset l) → rank k < rank l)
    {l : κ} (hl : l ∈ C.latches) :
    ∀ v ∈ vars (C.resetSubst rank fixed l),
      match v with
      | .inl i => i ∈ C.inputs
      | .inr k => k ∈ fixed :=
  vars_resetSubstAux_subset C rank fixed hRank (rank l + 1) l hl (Nat.lt_succ_self _)

/-- `resetSubst` is the identity on latches in `fixed`. -/
theorem Circuit.resetSubst_of_mem_fixed (C : Circuit ι κ) (rank : κ → ℕ) (fixed : Finset κ)
    {l : κ} (hl : l ∈ fixed) :
    C.resetSubst rank fixed l = .atom (.inr l) := by
  simp [Circuit.resetSubst, Circuit.resetSubstAux, hl]

/-- Evaluating `resetSubst` on an arbitrary base assignment `σ₀` satisfies all reset equations
outside `fixed`. -/
theorem Circuit.eval_resetSubst_isReset_outside (C : Circuit ι κ) (rank : κ → ℕ)
    (fixed : Finset κ)
    (hRank : ∀ l ∈ C.latches, C.reset l = .atom (.inr l) ∨
      ∀ k, Sum.inr k ∈ vars (C.reset l) → rank k < rank l)
    (σ₀ : ι ⊕ κ → Bool) :
    let σ' : ι ⊕ κ → Bool := fun
      | .inl i => σ₀ (.inl i)
      | .inr l => eval σ₀ (C.resetSubst rank fixed l)
    ∀ l ∈ C.latches, l ∉ fixed → σ' (.inr l) = eval σ' (C.reset l) := by
  intro σ' l hl hnf
  have haux : σ' (.inr l) = eval σ₀ (C.resetSubst rank fixed l) := rfl
  rw [haux, Circuit.resetSubst, Circuit.resetSubstAux]
  simp only [hl, hnf, not_false_eq_true, and_self, ↓reduceIte]
  split_ifs with hself
  · rw [hself, eval_atom]
    change false = eval σ₀ (C.resetSubst rank fixed l)
    rw [Circuit.resetSubst, Circuit.resetSubstAux]
    simp [hl, hnf, hself]
  · rw [eval_subst]
    apply eval_congr
    intro u hu
    cases u with
    | inl i => rfl
    | inr k =>
      have hklt : rank k < rank l := (hRank l hl).resolve_left hself k hu
      simp only [hklt, ↓reduceIte]
      change eval σ₀ (C.resetSubstAux rank fixed (rank l) k) =
        eval σ₀ (C.resetSubstAux rank fixed (rank k + 1) k)
      rw [resetSubstAux_eq_of_lt C rank fixed (rank l) (rank k + 1) k hklt (Nat.lt_succ_self _)]

/-- Every stratified circuit allows extending a partial assignment on `fixed` (whose reset
equations already hold and do not semantically depend on latches outside `fixed`) to a full reset
state agreeing on all inputs and on `fixed`. -/
theorem Circuit.Stratified.exists_reset_extension {C : Circuit ι κ} (hStrat : C.Stratified)
    (fixed : Finset κ) (σ₀ : ι ⊕ κ → Bool)
    (hFixedReset : ∀ l ∈ C.latches, l ∈ fixed → σ₀ (.inr l) = eval σ₀ (C.reset l))
    (hFixedIndep : ∀ l ∈ C.latches, l ∈ fixed →
      ∀ k ∈ C.latches, k ∉ fixed → SemIndep (C.reset l) (.inr k)) :
    ∃ σ' : ι ⊕ κ → Bool,
      C.IsResetState σ' ∧
      (∀ i, σ' (.inl i) = σ₀ (.inl i)) ∧
      (∀ l ∈ fixed, σ' (.inr l) = σ₀ (.inr l)) := by
  rcases hStrat with ⟨rank, hRank⟩
  let σ' : ι ⊕ κ → Bool := fun
    | .inl i => σ₀ (.inl i)
    | .inr l => eval σ₀ (C.resetSubst rank fixed l)
  refine ⟨σ', ?_, fun _ => rfl, ?_⟩
  · intro l hl
    by_cases hlf : l ∈ fixed
    · have hσl : σ' (.inr l) = σ₀ (.inr l) := by
        simp [σ', C.resetSubst_of_mem_fixed rank fixed hlf]
      rw [hσl, hFixedReset l hl hlf]
      have hDep : DependsOn (fun τ : ι ⊕ κ → Bool => eval τ (C.reset l))
          {v | match v with | .inl _ => True | .inr k => k ∉ C.latches ∨ k ∈ fixed} := by
        apply dependsOn_of_forall_semIndep
        intro v hv
        cases v with
        | inl i => exact absurd trivial hv
        | inr k =>
          simp only [Set.mem_ofPred_eq, not_or, not_not] at hv
          exact hFixedIndep l hl hlf k hv.1 hv.2
      symm
      apply hDep
      intro v hv
      cases v with
      | inl i => rfl
      | inr k =>
        simp only [Set.mem_ofPred_eq] at hv
        rcases hv with hnk | hkf
        · simp [σ', Circuit.resetSubst, Circuit.resetSubstAux, hnk]
        · simp [σ', C.resetSubst_of_mem_fixed rank fixed hkf]
    · exact C.eval_resetSubst_isReset_outside rank fixed hRank σ₀ l hl hlf
  · intro l hlf
    simp [σ', C.resetSubst_of_mem_fixed rank fixed hlf]

/-- Every stratified circuit has a reset state for any input assignment (`main.tex:282`). -/
theorem Circuit.Stratified.exists_resetState {C : Circuit ι κ} (hStrat : C.Stratified)
    (σIn : ι → Bool) :
    ∃ σ : ι ⊕ κ → Bool, C.IsResetState σ ∧ ∀ i, σ (.inl i) = σIn i := by
  obtain ⟨σ', hR, hIn, _⟩ := hStrat.exists_reset_extension ∅
    (Sum.elim σIn (fun _ => false))
    (fun _ _ h => absurd h (Finset.notMem_empty _))
    (fun _ _ h => absurd h (Finset.notMem_empty _))
  exact ⟨σ', hR, hIn⟩

/-! ### Cube simulation and cube lassos -/

/-- A cube simulation over latches `L` of `C` of length `len + 1` (`main.tex:291-297`):
a sequence of cubes `c 0, ..., c len` over `C.latches` such that every reset state satisfies `c 0`,
and every step from a state satisfying `c i` lands in a state satisfying `c (i + 1)`. -/
structure CubeSimulation (C : Circuit ι κ) (len : ℕ) where
  /-- Sequence of latch cubes `c_0, ..., c_len`. -/
  cubes : Fin (len + 1) → Cube κ
  /-- Every literal variable in every cube belongs to `C.latches`. -/
  cubes_latches : ∀ i : Fin (len + 1), ∀ l ∈ (cubes i).lits, l.1 ∈ C.latches
  /-- Initiation: `R(L) ⇒ c_0`. -/
  init : ∀ σ, C.IsResetState σ → (cubes 0).Satisfies (σ ∘ Sum.inr)
  /-- Step soundness: `c_i ∧ (L' ≃ F(I, L)) ⇒ c'_{i+1}`. -/
  step : ∀ (i : Fin len) (σ σ' : ι ⊕ κ → Bool),
    (cubes i.castSucc).Satisfies (σ ∘ Sum.inr) → C.IsStep σ σ' →
    (cubes i.succ).Satisfies (σ' ∘ Sum.inr)

/-- A cube lasso with stem length `δ` and loop length `ω` (`main.tex:297-303`): a cube simulation
`c_0, ..., c_{δ + ω}` together with the loop-back condition `c_{δ + ω} ∧ (L' ≃ F) ⇒ c'_δ`. -/
structure CubeLasso (C : Circuit ι κ) (δ ω : ℕ) extends CubeSimulation C (δ + ω) where
  /-- Loop-back condition: `c_{δ + ω} ∧ (L' ≃ F(I, L)) ⇒ c'_δ`. -/
  loopBack : ∀ (σ σ' : ι ⊕ κ → Bool),
    (cubes (Fin.last (δ + ω))).Satisfies (σ ∘ Sum.inr) → C.IsStep σ σ' →
    (cubes ⟨δ, by omega⟩).Satisfies (σ' ∘ Sum.inr)

/-- In a cube simulation, every state reachable at time `t ≤ len` satisfies `cubes t`. -/
theorem CubeSimulation.satisfies_of_unrolling {C : Circuit ι κ} {len : ℕ}
    (sim : CubeSimulation C len) {k : ℕ} (hk : k ≤ len)
    {s : Fin (k + 1) → (ι ⊕ κ → Bool)} (hReset : C.IsResetState (s 0))
    (hUnroll : C.Unrolling k s) :
    (sim.cubes ⟨k, Nat.lt_succ_of_le hk⟩).Satisfies (s (Fin.last k) ∘ Sum.inr) := by
  induction k with
  | zero => exact sim.init (s 0) hReset
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk) (s := fun i => s i.castSucc) hReset
      (fun i => hUnroll i.castSucc)
    have hstep := hUnroll (Fin.last k)
    exact sim.step ⟨k, hk⟩ (s (Fin.last k).castSucc) (s (Fin.last (k + 1))) hprev hstep

/-- Map a circuit along variable maps on inputs and latches. -/
noncomputable def Circuit.map {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂]
    (fI : ι₁ → ι₂) (fL : κ₁ → κ₂) (C : Circuit ι₁ κ₁) : Circuit ι₂ κ₂ where
  inputs := C.inputs.image fI
  latches := C.latches.image fL
  reset l₂ :=
    if h : ∃ l₁ ∈ C.latches, fL l₁ = l₂ then
      relabel (Sum.map fI fL) (C.reset h.choose)
    else ⊥
  trans l₂ :=
    if h : ∃ l₁ ∈ C.latches, fL l₁ = l₂ then
      relabel (Sum.map fI fL) (C.trans h.choose)
    else ⊥
  prop := relabel (Sum.map fI fL) C.prop
  reset_vars l₂ hl₂ v hv := by
    rcases Finset.mem_image.mp hl₂ with ⟨l₁, hl₁, rfl⟩
    have hex : ∃ x ∈ C.latches, fL x = fL l₁ := ⟨l₁, hl₁, rfl⟩
    simp only [hex, ↓reduceDIte] at hv
    rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
    have huC := C.reset_vars hex.choose hex.choose_spec.1 u hu
    cases u with
    | inl i => exact Finset.mem_image_of_mem fI huC
    | inr k => exact Finset.mem_image_of_mem fL huC
  trans_vars l₂ hl₂ v hv := by
    rcases Finset.mem_image.mp hl₂ with ⟨l₁, hl₁, rfl⟩
    have hex : ∃ x ∈ C.latches, fL x = fL l₁ := ⟨l₁, hl₁, rfl⟩
    simp only [hex, ↓reduceDIte] at hv
    rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
    have huC := C.trans_vars hex.choose hex.choose_spec.1 u hu
    cases u with
    | inl i => exact Finset.mem_image_of_mem fI huC
    | inr k => exact Finset.mem_image_of_mem fL huC
  prop_vars v hv := by
    rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
    have huC := C.prop_vars u hu
    cases u with
    | inl i => exact Finset.mem_image_of_mem fI huC
    | inr k => exact Finset.mem_image_of_mem fL huC

/-- Inputs of a mapped circuit. -/
@[simp] theorem Circuit.map_inputs {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂] (fI : ι₁ → ι₂) (fL : κ₁ → κ₂) (C : Circuit ι₁ κ₁) :
    (C.map fI fL).inputs = C.inputs.image fI := by rfl

/-- Latches of a mapped circuit. -/
@[simp] theorem Circuit.map_latches {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂] (fI : ι₁ → ι₂) (fL : κ₁ → κ₂) (C : Circuit ι₁ κ₁) :
    (C.map fI fL).latches = C.latches.image fL := by rfl

/-- Property of a mapped circuit. -/
@[simp] theorem Circuit.map_prop {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂] (fI : ι₁ → ι₂) (fL : κ₁ → κ₂) (C : Circuit ι₁ κ₁) :
    (C.map fI fL).prop = relabel (Sum.map fI fL) C.prop := by rfl

/-- Evaluation of `reset` in a mapped circuit at an image latch `fL l₁`. -/
theorem Circuit.map_reset_eq {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂]
    {fI : ι₁ → ι₂} {fL : κ₁ → κ₂} (hfL : Function.Injective fL)
    {C : Circuit ι₁ κ₁} {l₁ : κ₁} (hl₁ : l₁ ∈ C.latches) :
    (C.map fI fL).reset (fL l₁) = relabel (Sum.map fI fL) (C.reset l₁) := by
  have hex : ∃ x ∈ C.latches, fL x = fL l₁ := ⟨l₁, hl₁, rfl⟩
  simp only [Circuit.map, hex, ↓reduceDIte]
  have hch : hex.choose = l₁ := hfL hex.choose_spec.2
  rw [hch]

/-- Evaluation of `trans` in a mapped circuit at an image latch `fL l₁`. -/
theorem Circuit.map_trans_eq {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂]
    {fI : ι₁ → ι₂} {fL : κ₁ → κ₂} (hfL : Function.Injective fL)
    {C : Circuit ι₁ κ₁} {l₁ : κ₁} (hl₁ : l₁ ∈ C.latches) :
    (C.map fI fL).trans (fL l₁) = relabel (Sum.map fI fL) (C.trans l₁) := by
  have hex : ∃ x ∈ C.latches, fL x = fL l₁ := ⟨l₁, hl₁, rfl⟩
  simp only [Circuit.map, hex, ↓reduceDIte]
  have hch : hex.choose = l₁ := hfL hex.choose_spec.2
  rw [hch]

/-- Injective mapping preserves stratification. -/
theorem Circuit.Stratified.map {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂]
    {fI : ι₁ → ι₂} {fL : κ₁ → κ₂} (hfL : Function.Injective fL)
    {C : Circuit ι₁ κ₁} (hStrat : C.Stratified) :
    (C.map fI fL).Stratified := by
  classical
  rcases hStrat with ⟨rank, hRank⟩
  refine ⟨fun l₂ => if h : ∃ l₁, fL l₁ = l₂ then rank h.choose else 0, ?_⟩
  intro l₂ hl₂
  rcases Finset.mem_image.mp hl₂ with ⟨l₁, hl₁, rfl⟩
  rw [C.map_reset_eq hfL hl₁]
  rcases hRank l₁ hl₁ with hself | hlt
  · left
    rw [hself]
    rfl
  · right
    intro k₂ hk₂
    rcases mem_vars_relabel.mp hk₂ with ⟨u, hu, heq⟩
    cases u with
    | inl i => cases heq
    | inr k₁ =>
      simp only [Sum.map_inr, Sum.inr.injEq] at heq
      subst heq
      have h1 : ∃ x, fL x = fL k₁ := ⟨k₁, rfl⟩
      have h2 : ∃ x, fL x = fL l₁ := ⟨l₁, rfl⟩
      simp only [h1, h2, ↓reduceDIte]
      rw [hfL h1.choose_spec, hfL h2.choose_spec]
      exact hlt k₁ hu

/-- Reset state characterization for a mapped circuit. -/
theorem Circuit.isResetState_map_iff {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂]
    {fI : ι₁ → ι₂} {fL : κ₁ → κ₂} (hfL : Function.Injective fL)
    (C : Circuit ι₁ κ₁) (σ : ι₂ ⊕ κ₂ → Bool) :
    (C.map fI fL).IsResetState σ ↔ C.IsResetState (σ ∘ Sum.map fI fL) := by
  constructor
  · intro h l₁ hl₁
    have := h (fL l₁) (Finset.mem_image_of_mem fL hl₁)
    rw [C.map_reset_eq hfL hl₁, eval_relabel] at this
    exact this
  · intro h l₂ hl₂
    rcases Finset.mem_image.mp hl₂ with ⟨l₁, hl₁, rfl⟩
    rw [C.map_reset_eq hfL hl₁, eval_relabel]
    exact h l₁ hl₁

/-- Step characterization for a mapped circuit. -/
theorem Circuit.isStep_map_iff {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂]
    {fI : ι₁ → ι₂} {fL : κ₁ → κ₂} (hfL : Function.Injective fL)
    (C : Circuit ι₁ κ₁) (σ σ' : ι₂ ⊕ κ₂ → Bool) :
    (C.map fI fL).IsStep σ σ' ↔
      C.IsStep (σ ∘ Sum.map fI fL) (σ' ∘ Sum.map fI fL) := by
  constructor
  · intro h l₁ hl₁
    have := h (fL l₁) (Finset.mem_image_of_mem fL hl₁)
    rw [C.map_trans_eq hfL hl₁, eval_relabel] at this
    exact this
  · intro h l₂ hl₂
    rcases Finset.mem_image.mp hl₂ with ⟨l₁, hl₁, rfl⟩
    rw [C.map_trans_eq hfL hl₁, eval_relabel]
    exact h l₁ hl₁

/-- Safety is preserved and reflected by injective variable mapping. -/
theorem Circuit.isSafe_map_iff {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq κ₁]
    [DecidableEq ι₂] [DecidableEq κ₂]
    {fI : ι₁ → ι₂} (hfI : Function.Injective fI)
    {fL : κ₁ → κ₂} (hfL : Function.Injective fL)
    (C : Circuit ι₁ κ₁) :
    (C.map fI fL).IsSafe ↔ C.IsSafe := by
  classical
  constructor
  · intro hSafe k s hReset hUnroll
    let lift : (ι₁ ⊕ κ₁ → Bool) → (ι₂ ⊕ κ₂ → Bool) := fun σ v =>
      match v with
      | .inl i₂ => if h : ∃ i₁, fI i₁ = i₂ then σ (.inl h.choose) else false
      | .inr l₂ => if h : ∃ l₁, fL l₁ = l₂ then σ (.inr h.choose) else false
    have hLift : ∀ σ, lift σ ∘ Sum.map fI fL = σ := by
      intro σ
      funext v
      cases v with
      | inl i₁ =>
        have hex : ∃ x, fI x = fI i₁ := ⟨i₁, rfl⟩
        simp only [Function.comp_apply, Sum.map_inl, lift, hex, ↓reduceDIte]
        rw [hfI hex.choose_spec]
      | inr l₁ =>
        have hex : ∃ x, fL x = fL l₁ := ⟨l₁, rfl⟩
        simp only [Function.comp_apply, Sum.map_inr, lift, hex, ↓reduceDIte]
        rw [hfL hex.choose_spec]
    have h := hSafe k (fun i => lift (s i))
      ((C.isResetState_map_iff hfL _).mpr (by rw [hLift]; exact hReset))
      (fun i => (C.isStep_map_iff hfL _ _).mpr (by rw [hLift, hLift]; exact hUnroll i))
    simpa [Circuit.map, eval_relabel, hLift] using h
  · intro hSafe k s hReset hUnroll
    have h := hSafe k (fun i => s i ∘ Sum.map fI fL)
      ((C.isResetState_map_iff hfL _).mp hReset)
      (fun i => (C.isStep_map_iff hfL _ _).mp (hUnroll i))
    simpa [Circuit.map, eval_relabel] using h

end CircuitDefs

end Papers.arxiv_2405_04297
