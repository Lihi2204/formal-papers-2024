module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14058.GeneralReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Explication of First-Order Logical Operations and Pluridentity Replacement

This module formalizes the explication procedure for existential graphs and first-order logical
operations from Section 5 of Sergiy Koshkin's
*"Is Peirce's reduction thesis gerrymandered?"* (`arXiv:2406.14058v1`):

1. **Concrete explication equivalence (`explication_figure5_equiv`)**: logical equivalence of the
   example formula in Figure 5 before and after replacing the three-way bound
   junction on `t`, the two-place free identification on `y`, and the single-place quantification
   on `s` by matching pluridentities `I_3`, `I_3`, and `I_1`.
2. **General unexplicated first-order formulas (`UnexplicatedFOL`)**: deep-embedded first-order
   formulas with `∃, ∧, ¬` (and derived `∨, ∀`) with unrestricted argument maps, variable
   occurrence count `varOcc`, triad count `triadCount`, and branch-point-freeness predicates
   `IsBoundBranchPointFree` and `IsBranchPointFree`.
3. **Branch-point-faithful explication (`UnexplicatedFOL.explicate`,
   `UnexplicatedFOL.exists_explicated`)**: constructive translation to a logically equivalent
   explicated formula introducing teridentities `I_3` only at genuine branch points (`≥ 3` bound
   occurrences or `≥ 2` free occurrences) and at most binidentities `I_2` at two-place bound
   self-identifications, preserving `triadCount` and `maxArity ≤ 2` whenever `φ.IsBranchPointFree`.

## Main declarations

- `Papers.arxiv_2406_14058.explication_figure5_equiv`: Figure 5 equivalence.
- `Papers.arxiv_2406_14058.ExplicatedFOL.AllPredsSatisfy`: predicate-class membership on
  `ExplicatedFOL`.
- `Papers.arxiv_2406_14058.UnexplicatedFOL`, `eval`, `maxArity`, `AllPredsSatisfy`, `varOcc`,
  `triadCount`, `IsBoundBranchPointFree`, `IsBranchPointFree`: unrestricted first-order formulas
  and their syntactic metrics.
- `Papers.arxiv_2406_14058.UnexplicatedFOL.explicate`, `isExplicated_explicate`,
  `eval_explicate`, `maxArity_explicate_le`, `allPredsSatisfy_explicate`,
  `triadCount_explicate_of_isBranchPointFree`,
  `maxArity_explicate_le_two_of_isBranchPointFree`, `exists_explicated`: branch-point-faithful
  constructive explication and its syntactic, semantic, and triad-preservation theorems.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 5 (`\label{PRT+}`, Figure 5 `\label{EGexpli}`, `main.tex:223-229`):
    `explication_figure5_equiv`.
  - Section 5 (`\label{PRT+}`, Definition 1 and FOL explication rule, `main.tex:231-236`):
    `UnexplicatedFOL`, `ExplicatedFOL.AllPredsSatisfy`, `UnexplicatedFOL.AllPredsSatisfy`,
    `UnexplicatedFOL.varOcc`, `UnexplicatedFOL.triadCount`,
    `UnexplicatedFOL.IsBoundBranchPointFree`, `UnexplicatedFOL.IsBranchPointFree`,
    `UnexplicatedFOL.explicate`, `UnexplicatedFOL.isExplicated_explicate`,
    `UnexplicatedFOL.eval_explicate`, `UnexplicatedFOL.maxArity_explicate_le`,
    `UnexplicatedFOL.allPredsSatisfy_explicate`,
    `UnexplicatedFOL.triadCount_explicate_of_isBranchPointFree`,
    `UnexplicatedFOL.maxArity_explicate_le_two_of_isBranchPointFree`,
    `UnexplicatedFOL.exists_explicated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14058

universe u

/-! ### Concrete explication equivalence -/

/-- Logical equivalence for explicating a bound three-way branch on `t`, a two-place free variable
identification on `y`, and a single-place existential dot on `s` into explicit pluridentities
`I_3`, `I_3`, and `I_1`. -/
theorem explication_figure5_equiv {D : Type u} (P Q : Relation D 4) (x y z : D) :
    (∃ t : D, P ![t, x, y, t] ∧ ∃ s : D, Q ![y, z, s, t]) ↔
      ∃ t₁ t₂ t₃ y₁ y₂ : D,
        pluridentity D 3 ![t₁, t₂, t₃] ∧
        pluridentity D 3 ![y₁, y, y₂] ∧
        P ![t₁, x, y₁, t₂] ∧
        ∃ s : D, pluridentity D 1 ![s] ∧ Q ![y₂, z, s, t₃] := by
  constructor
  · rintro ⟨t, hP, s, hQ⟩
    refine ⟨t, t, t, y, y, ?_, ?_, hP, s, pluridentity_one D ![s], hQ⟩
    · rw [pluridentity_three_iff]; exact ⟨rfl, rfl⟩
    · rw [pluridentity_three_iff]; exact ⟨rfl, rfl⟩
  · rintro ⟨t₁, t₂, t₃, y₁, y₂, ht, hy, hP, s, _, hQ⟩
    rw [pluridentity_three_iff] at ht hy
    rcases ht with ⟨rfl, rfl⟩
    rcases hy with ⟨rfl, rfl⟩
    exact ⟨t₁, hP, s, hQ⟩

/-! ### Predicate class membership on `ExplicatedFOL` -/

namespace ExplicatedFOL

variable {D : Type u}

/-- Every atomic relation occurring in an `ExplicatedFOL` formula satisfies `Φ`. -/
def AllPredsSatisfy {m : ℕ} (Φ : ∀ k, Relation D k → Prop) : ExplicatedFOL D m → Prop
  | @atom _ _ k P _ _ => Φ k P
  | not φ => φ.AllPredsSatisfy Φ
  | and φ ψ => φ.AllPredsSatisfy Φ ∧ ψ.AllPredsSatisfy Φ
  | exists_ φ => φ.AllPredsSatisfy Φ

@[simp] theorem allPredsSatisfy_atom {m k : ℕ} (Φ : ∀ r, Relation D r → Prop) (P : Relation D k)
    (args : Fin k → Fin m) (hinj : Function.Injective args) :
    (atom P args hinj).AllPredsSatisfy Φ ↔ Φ k P := by rfl

@[simp] theorem allPredsSatisfy_not {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ : ExplicatedFOL D m) : (not φ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_and {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ ψ : ExplicatedFOL D m) :
    (and φ ψ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ ∧ ψ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_or {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ ψ : ExplicatedFOL D m) :
    (or φ ψ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ ∧ ψ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_exists {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ : ExplicatedFOL D (m + 1)) :
    (exists_ φ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_forall {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ : ExplicatedFOL D (m + 1)) :
    (forall_ φ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ := by rfl

end ExplicatedFOL

/-! ### General unexplicated first-order formulas -/

/-- Deep-embedded general (unexplicated) first-order formulas with `m` free variables over
relations on `D`, built from atomic predicates with unrestricted argument maps
`args : Fin k → Fin m`, negation `not`, conjunction `and`, and existential quantification
`exists_`. -/
inductive UnexplicatedFOL (D : Type u) : ℕ → Type (u + 1)
  | atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) : UnexplicatedFOL D m
  | not {m : ℕ} (φ : UnexplicatedFOL D m) : UnexplicatedFOL D m
  | and {m : ℕ} (φ ψ : UnexplicatedFOL D m) : UnexplicatedFOL D m
  | exists_ {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) : UnexplicatedFOL D m

namespace UnexplicatedFOL

variable {D : Type u}

/-- Semantic evaluation of an `UnexplicatedFOL` formula under a variable assignment `Fin m → D`. -/
def eval {m : ℕ} : UnexplicatedFOL D m → (Fin m → D) → Prop
  | atom P args, env => P (fun i ↦ env (args i))
  | not φ, env => ¬ φ.eval env
  | and φ ψ, env => φ.eval env ∧ ψ.eval env
  | exists_ φ, env => ∃ t : D, φ.eval (Fin.cons t env)

/-- Derived disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)` in `UnexplicatedFOL`. -/
def or {m : ℕ} (φ ψ : UnexplicatedFOL D m) : UnexplicatedFOL D m :=
  not (and (not φ) (not ψ))

/-- Derived universal quantification `∀ t, φ := ¬ ∃ t, ¬ φ` in `UnexplicatedFOL`. -/
def forall_ {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) : UnexplicatedFOL D m :=
  not (exists_ (not φ))

@[simp] theorem eval_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) (env : Fin m → D) :
    (atom P args).eval env ↔ P (fun i ↦ env (args i)) := by rfl

@[simp] theorem eval_not {m : ℕ} (φ : UnexplicatedFOL D m) (env : Fin m → D) :
    (not φ).eval env ↔ ¬ φ.eval env := by rfl

@[simp] theorem eval_and {m : ℕ} (φ ψ : UnexplicatedFOL D m) (env : Fin m → D) :
    (and φ ψ).eval env ↔ φ.eval env ∧ ψ.eval env := by rfl

@[simp] theorem eval_exists {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) (env : Fin m → D) :
    (exists_ φ).eval env ↔ ∃ t : D, φ.eval (Fin.cons t env) := by rfl

@[simp] theorem eval_or {m : ℕ} (φ ψ : UnexplicatedFOL D m) (env : Fin m → D) :
    (or φ ψ).eval env ↔ φ.eval env ∨ ψ.eval env := by
  simp only [or, eval_not, eval_and]; tauto

@[simp] theorem eval_forall {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) (env : Fin m → D) :
    (forall_ φ).eval env ↔ ∀ t : D, φ.eval (Fin.cons t env) := by
  simp only [forall_, eval_not, eval_exists, not_exists, not_not]

/-- Maximum predicate arity occurring in an `UnexplicatedFOL` formula. -/
def maxArity {m : ℕ} : UnexplicatedFOL D m → ℕ
  | @atom _ _ k _ _ => k
  | not φ => φ.maxArity
  | and φ ψ => max φ.maxArity ψ.maxArity
  | exists_ φ => φ.maxArity

@[simp] theorem maxArity_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) :
    (atom P args).maxArity = k := by rfl

@[simp] theorem maxArity_not {m : ℕ} (φ : UnexplicatedFOL D m) : (not φ).maxArity = φ.maxArity := by
  rfl

@[simp] theorem maxArity_and {m : ℕ} (φ ψ : UnexplicatedFOL D m) :
    (and φ ψ).maxArity = max φ.maxArity ψ.maxArity := by rfl

@[simp] theorem maxArity_or {m : ℕ} (φ ψ : UnexplicatedFOL D m) :
    (or φ ψ).maxArity = max φ.maxArity ψ.maxArity := by rfl

@[simp] theorem maxArity_exists {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) :
    (exists_ φ).maxArity = φ.maxArity := by rfl

@[simp] theorem maxArity_forall {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) :
    (forall_ φ).maxArity = φ.maxArity := by rfl

/-- Every atomic relation occurring in an `UnexplicatedFOL` formula satisfies `Φ`. -/
def AllPredsSatisfy {m : ℕ} (Φ : ∀ k, Relation D k → Prop) : UnexplicatedFOL D m → Prop
  | @atom _ _ k P _ => Φ k P
  | not φ => φ.AllPredsSatisfy Φ
  | and φ ψ => φ.AllPredsSatisfy Φ ∧ ψ.AllPredsSatisfy Φ
  | exists_ φ => φ.AllPredsSatisfy Φ

@[simp] theorem allPredsSatisfy_atom {m k : ℕ} (Φ : ∀ r, Relation D r → Prop) (P : Relation D k)
    (args : Fin k → Fin m) : (atom P args).AllPredsSatisfy Φ ↔ Φ k P := by rfl

@[simp] theorem allPredsSatisfy_not {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ : UnexplicatedFOL D m) : (not φ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_and {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ ψ : UnexplicatedFOL D m) :
    (and φ ψ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ ∧ ψ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_or {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ ψ : UnexplicatedFOL D m) :
    (or φ ψ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ ∧ ψ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_exists {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ : UnexplicatedFOL D (m + 1)) : (exists_ φ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ := by rfl

@[simp] theorem allPredsSatisfy_forall {m : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (φ : UnexplicatedFOL D (m + 1)) : (forall_ φ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ := by rfl

/-- Number of atomic occurrences of free variable `v : Fin m` in an `UnexplicatedFOL` formula. -/
def varOcc {m : ℕ} : UnexplicatedFOL D m → Fin m → ℕ
  | atom _ args, v => (Finset.univ.filter (fun i ↦ args i = v)).card
  | not φ, v => φ.varOcc v
  | and φ ψ, v => φ.varOcc v + ψ.varOcc v
  | exists_ φ, v => φ.varOcc v.succ

@[simp] theorem varOcc_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) (v : Fin m) :
    (atom P args).varOcc v = (Finset.univ.filter (fun i ↦ args i = v)).card := by rfl

@[simp] theorem varOcc_not {m : ℕ} (φ : UnexplicatedFOL D m) (v : Fin m) :
    (not φ).varOcc v = φ.varOcc v := by rfl

@[simp] theorem varOcc_and {m : ℕ} (φ ψ : UnexplicatedFOL D m) (v : Fin m) :
    (and φ ψ).varOcc v = φ.varOcc v + ψ.varOcc v := by rfl

@[simp] theorem varOcc_or {m : ℕ} (φ ψ : UnexplicatedFOL D m) (v : Fin m) :
    (or φ ψ).varOcc v = φ.varOcc v + ψ.varOcc v := by rfl

@[simp] theorem varOcc_exists {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) (v : Fin m) :
    (exists_ φ).varOcc v = φ.varOcc v.succ := by rfl

@[simp] theorem varOcc_forall {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) (v : Fin m) :
    (forall_ φ).varOcc v = φ.varOcc v.succ := by rfl

/-- Number of triadic (`arity = 3`) atomic predicate occurrences in an `UnexplicatedFOL`
formula. -/
def triadCount {m : ℕ} : UnexplicatedFOL D m → ℕ
  | @atom _ _ k _ _ => if k = 3 then 1 else 0
  | not φ => φ.triadCount
  | and φ ψ => φ.triadCount + ψ.triadCount
  | exists_ φ => φ.triadCount

@[simp] theorem triadCount_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) :
    (atom P args).triadCount = if k = 3 then 1 else 0 := by rfl

@[simp] theorem triadCount_not {m : ℕ} (φ : UnexplicatedFOL D m) :
    (not φ).triadCount = φ.triadCount := by rfl

@[simp] theorem triadCount_and {m : ℕ} (φ ψ : UnexplicatedFOL D m) :
    (and φ ψ).triadCount = φ.triadCount + ψ.triadCount := by rfl

@[simp] theorem triadCount_or {m : ℕ} (φ ψ : UnexplicatedFOL D m) :
    (or φ ψ).triadCount = φ.triadCount + ψ.triadCount := by rfl

@[simp] theorem triadCount_exists {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) :
    (exists_ φ).triadCount = φ.triadCount := by rfl

@[simp] theorem triadCount_forall {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) :
    (forall_ φ).triadCount = φ.triadCount := by rfl

/-- Every existentially bound variable in `φ` occurs in at most two atomic places across its
scope, so no bound variable forms a three-or-higher branch point. -/
def IsBoundBranchPointFree {m : ℕ} : UnexplicatedFOL D m → Prop
  | atom _ _ => True
  | not φ => φ.IsBoundBranchPointFree
  | and φ ψ => φ.IsBoundBranchPointFree ∧ ψ.IsBoundBranchPointFree
  | exists_ φ => φ.varOcc 0 ≤ 2 ∧ φ.IsBoundBranchPointFree

@[simp] theorem isBoundBranchPointFree_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) :
    (atom P args).IsBoundBranchPointFree := by trivial

@[simp] theorem isBoundBranchPointFree_not {m : ℕ} (φ : UnexplicatedFOL D m) :
    (not φ).IsBoundBranchPointFree ↔ φ.IsBoundBranchPointFree := by rfl

@[simp] theorem isBoundBranchPointFree_and {m : ℕ} (φ ψ : UnexplicatedFOL D m) :
    (and φ ψ).IsBoundBranchPointFree ↔ φ.IsBoundBranchPointFree ∧ ψ.IsBoundBranchPointFree := by rfl

@[simp] theorem isBoundBranchPointFree_or {m : ℕ} (φ ψ : UnexplicatedFOL D m) :
    (or φ ψ).IsBoundBranchPointFree ↔ φ.IsBoundBranchPointFree ∧ ψ.IsBoundBranchPointFree := by rfl

@[simp] theorem isBoundBranchPointFree_exists {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) :
    (exists_ φ).IsBoundBranchPointFree ↔ φ.varOcc 0 ≤ 2 ∧ φ.IsBoundBranchPointFree := by rfl

@[simp] theorem isBoundBranchPointFree_forall {m : ℕ} (φ : UnexplicatedFOL D (m + 1)) :
    (forall_ φ).IsBoundBranchPointFree ↔ φ.varOcc 0 ≤ 2 ∧ φ.IsBoundBranchPointFree := by rfl

/-- Syntactic absence of genuine branch points: every bound variable occurs in at most two places
and every free variable occurs in at most one place. -/
def IsBranchPointFree {m : ℕ} (φ : UnexplicatedFOL D m) : Prop :=
  φ.IsBoundBranchPointFree ∧ ∀ v : Fin m, φ.varOcc v ≤ 1

theorem isBranchPointFree_def {m : ℕ} (φ : UnexplicatedFOL D m) :
    φ.IsBranchPointFree ↔ φ.IsBoundBranchPointFree ∧ ∀ v : Fin m, φ.varOcc v ≤ 1 := by rfl

@[simp] theorem isBranchPointFree_iff {m : ℕ} (φ : UnexplicatedFOL D m) :
    φ.IsBranchPointFree ↔ φ.IsBoundBranchPointFree ∧ ∀ v : Fin m, φ.varOcc v ≤ 1 := by rfl

/-! ### Private variable-renaming and pluridentity-atom combinators -/

private def capOf : Bool → ℕ
  | true => 2
  | false => 1

private theorem capOf_pos (b : Bool) : 1 ≤ capOf b := by cases b <;> decide

private theorem capOf_and_le (b c : Bool) : capOf (b && c) ≤ capOf b := by
  cases b <;> cases c <;> decide

private theorem bpf_side_cap {a b : ℕ} {c : Bool} (h : a + b ≤ capOf c) :
    a ≤ capOf (c && decide (b = 0)) := by
  by_cases hb : b = 0
  · simp [hb]; omega
  · simp [hb]; cases c <;> dsimp only [capOf] at h ⊢ <;> omega

private theorem inj_wrap {a b : ℕ} {f : Fin a → Fin b} (hf : Function.Injective f) :
    Function.Injective f := hf

private theorem comp_inj_ex {a b c : ℕ} {g : Fin b → Fin c} {f : Fin a → Fin b}
    (hg : Function.Injective g) (hf : Function.Injective f) :
    Function.Injective (g ∘ f) := hg.comp hf

private theorem succ_succ_inj (m : ℕ) :
    Function.Injective (fun u : Fin m ↦ u.succ.succ) :=
  fun _ _ h ↦ Fin.succ_inj.mp (Fin.succ_inj.mp h)

private theorem splitTwo_pair_inj (m : ℕ) (v : Fin m) :
    Function.Injective ![(0 : Fin (m + 1)), v.succ] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (have := congrArg Fin.val h; dsimp at this; omega)

private theorem splitThree_triple_inj (m : ℕ) (v : Fin m) :
    Function.Injective ![v.succ.succ, (0 : Fin (m + 1)).succ, (0 : Fin (m + 2))] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (have := congrArg Fin.val h; simp at this)

private def splitTwoAtom (m : ℕ) (v : Fin m) : ExplicatedFOL D (m + 1) :=
  ExplicatedFOL.atom (pluridentity D 2) ![(0 : Fin (m + 1)), v.succ] (splitTwo_pair_inj m v)

private theorem varOcc_splitTwoAtom (m : ℕ) (v : Fin m) :
    (splitTwoAtom (D := D) m v).varOcc 0 = 1 ∧
    (splitTwoAtom (D := D) m v).varOcc v.succ = 1 ∧
    ∀ {w : Fin m}, w ≠ v → (splitTwoAtom (D := D) m v).varOcc w.succ = 0 := by
  have heq (z : Fin (m + 1)) : (splitTwoAtom (D := D) m v).varOcc z =
      (if (0 : Fin (m + 1)) = z then 1 else 0) + (if v.succ = z then 1 else 0) := by
    rw [splitTwoAtom, ExplicatedFOL.varOcc_atom, Finset.card_filter, Fin.sum_univ_two]; rfl
  refine ⟨?_, ?_, fun {w} hw ↦ ?_⟩ <;> rw [heq]
  · simp [Fin.succ_ne_zero]
  · simp [(Fin.succ_ne_zero v).symm]
  · simp [(Fin.succ_ne_zero w).symm, Fin.succ_inj, hw.symm]

private theorem eval_splitTwoAtom {m : ℕ} (v : Fin m) (s : D) (env : Fin m → D) :
    (splitTwoAtom (D := D) m v).eval (Fin.cons s env) ↔ s = env v := by
  rw [splitTwoAtom, ExplicatedFOL.eval_atom]
  have hvec : (fun r ↦ (Fin.cons s env : Fin (m + 1) → D) (![(0 : Fin (m + 1)), v.succ] r)) =
      ![s, env v] := by ext r; fin_cases r <;> rfl
  rw [hvec, pluridentity_two_iff]

private def splitThreeAtom (m : ℕ) (v : Fin m) : ExplicatedFOL D (m + 2) :=
  ExplicatedFOL.atom (pluridentity D 3)
    ![v.succ.succ, (0 : Fin (m + 1)).succ, (0 : Fin (m + 2))] (splitThree_triple_inj m v)

private theorem maxArity_splitThreeAtom (m : ℕ) (v : Fin m) :
    (splitThreeAtom (D := D) m v).maxArity = 3 := ExplicatedFOL.maxArity_atom _ _ _

private theorem varOcc_splitThreeAtom_eq (m : ℕ) (v : Fin m) (z : Fin (m + 2)) :
    (splitThreeAtom (D := D) m v).varOcc z =
      (if v.succ.succ = z then 1 else 0) + (if (0 : Fin (m + 1)).succ = z then 1 else 0) +
        (if (0 : Fin (m + 2)) = z then 1 else 0) := by
  rw [splitThreeAtom, ExplicatedFOL.varOcc_atom, Finset.card_filter, Fin.sum_univ_three]; rfl

private theorem varOcc_splitThreeAtom_zero (m : ℕ) (v : Fin m) :
    (splitThreeAtom (D := D) m v).varOcc 0 = 1 := by
  rw [varOcc_splitThreeAtom_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero _)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero _))]; rfl

private theorem varOcc_splitThreeAtom_one (m : ℕ) (v : Fin m) :
    (splitThreeAtom (D := D) m v).varOcc (0 : Fin (m + 1)).succ = 1 := by
  rw [varOcc_splitThreeAtom_eq,
    ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.succ_inj.mp h) (Fin.succ_ne_zero v)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.succ_ne_zero _))]

private theorem varOcc_splitThreeAtom_self (m : ℕ) (v : Fin m) :
    (splitThreeAtom (D := D) m v).varOcc v.succ.succ = 1 := by
  rw [varOcc_splitThreeAtom_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.succ_inj.mp h).symm (Fin.succ_ne_zero v)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.succ_ne_zero _))]

private theorem varOcc_splitThreeAtom_other (m : ℕ) {v w : Fin m} (hw : w ≠ v) :
    (splitThreeAtom (D := D) m v).varOcc w.succ.succ = 0 := by
  rw [varOcc_splitThreeAtom_eq,
    ite_eq_right_iff.mpr (fun h ↦ absurd (succ_succ_inj m h).symm hw),
    ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.succ_inj.mp h).symm (Fin.succ_ne_zero w)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.succ_ne_zero _))]

private theorem eval_splitThreeAtom {m : ℕ} (v : Fin m) (s₁ s₂ : D) (env : Fin m → D) :
    (splitThreeAtom (D := D) m v).eval (Fin.cons s₂ (Fin.cons s₁ env)) ↔
      env v = s₁ ∧ s₁ = s₂ := by
  rw [splitThreeAtom, ExplicatedFOL.eval_atom]
  have hvec : (fun r ↦ (Fin.cons s₂ (Fin.cons s₁ env) : Fin (m + 2) → D)
      (![v.succ.succ, (0 : Fin (m + 1)).succ, (0 : Fin (m + 2))] r)) = ![env v, s₁, s₂] := by
    ext r; fin_cases r <;> rfl
  rw [hvec, pluridentity_three_iff]

private def liftRename {m m' : ℕ} (f : Fin m → Fin m') : Fin (m + 1) → Fin (m' + 1) :=
  Fin.cons 0 (fun i ↦ (f i).succ)

private theorem liftRename_inj {m m' : ℕ} {f : Fin m → Fin m'} (hf : Function.Injective f) :
    Function.Injective (liftRename f) := by
  refine Fin.cases (Fin.cases (fun _ ↦ rfl) fun _ h ↦ absurd h.symm (Fin.succ_ne_zero _))
    fun a ↦ Fin.cases (fun h ↦ absurd h (Fin.succ_ne_zero _)) fun b h ↦ ?_
  exact congrArg Fin.succ (hf (Fin.succ_inj.mp h))

private def renameFree :
    ∀ {m m' : ℕ} (f : Fin m → Fin m') (_hf : Function.Injective f),
      ExplicatedFOL D m → ExplicatedFOL D m'
  | _, _, f, hf, .atom P args hinj => .atom P (f ∘ args) (comp_inj_ex hf hinj)
  | _, _, f, hf, .not φ => .not (renameFree f hf φ)
  | _, _, f, hf, .and φ ψ => .and (renameFree f hf φ) (renameFree f hf ψ)
  | _, _, f, hf, .exists_ φ => .exists_ (renameFree (liftRename f) (liftRename_inj hf) φ)

private theorem eval_renameFree {m m' : ℕ} (f : Fin m → Fin m') (hf : Function.Injective f)
    (φ : ExplicatedFOL D m) (env : Fin m' → D) :
    (renameFree f hf φ).eval env ↔ φ.eval (env ∘ f) := by
  induction φ generalizing m' with
  | atom _ _ _ => simp [renameFree]
  | not φ ih => simp [renameFree, ih f hf env]
  | and φ ψ ihφ ihψ => simp [renameFree, ihφ f hf env, ihψ f hf env]
  | exists_ φ ih =>
    simp only [renameFree, ExplicatedFOL.eval_exists]
    refine exists_congr fun t ↦ (ih (liftRename f) (liftRename_inj hf) (Fin.cons t env)).trans ?_
    have heq : Fin.cons t env ∘ liftRename f = Fin.cons t (env ∘ f) := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [liftRename]
    rw [heq]

private theorem varOcc_renameFree_apply {m m' : ℕ} (f : Fin m → Fin m')
    (hf : Function.Injective f) (φ : ExplicatedFOL D m) (i : Fin m) :
    (renameFree f hf φ).varOcc (f i) = φ.varOcc i := by
  induction φ generalizing m' with
  | atom _ _ _ =>
    simp only [renameFree, ExplicatedFOL.varOcc_atom, Function.comp_apply, hf.eq_iff]
  | not φ ih => simp [renameFree, ih f hf i]
  | and φ ψ ihφ ihψ => simp [renameFree, ihφ f hf i, ihψ f hf i]
  | exists_ φ ih => exact ih (liftRename f) (liftRename_inj hf) i.succ

private theorem varOcc_renameFree_of_forall_ne {m m' : ℕ} (f : Fin m → Fin m')
    (hf : Function.Injective f) (φ : ExplicatedFOL D m) (w : Fin m') (hw : ∀ i, f i ≠ w) :
    (renameFree f hf φ).varOcc w = 0 := by
  induction φ generalizing m' with
  | atom _ args _ =>
    dsimp only [renameFree]
    rw [ExplicatedFOL.varOcc_atom, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ ↦ hw (args j)
  | not φ ih => exact ih f hf w hw
  | and φ ψ ihφ ihψ => simp [renameFree, ihφ f hf w hw, ihψ f hf w hw]
  | exists_ φ ih =>
    exact ih (liftRename f) (liftRename_inj hf) w.succ
      (Fin.cases (Fin.succ_ne_zero w).symm fun i ↦ by simp [liftRename, hw i])

private theorem isBoundExplicated_renameFree {m m' : ℕ} (f : Fin m → Fin m')
    (hf : Function.Injective f) (φ : ExplicatedFOL D m) :
    (renameFree f hf φ).IsBoundExplicated ↔ φ.IsBoundExplicated := by
  induction φ generalizing m' with
  | atom _ _ _ => simp [renameFree]
  | not φ ih => simp [renameFree, ih f hf]
  | and φ ψ ihφ ihψ => simp [renameFree, ihφ f hf, ihψ f hf]
  | exists_ φ ih =>
    have h0 : (renameFree (liftRename f) (liftRename_inj hf) φ).varOcc 0 = φ.varOcc 0 :=
      varOcc_renameFree_apply (liftRename f) (liftRename_inj hf) φ 0
    simp [renameFree, ih (liftRename f) (liftRename_inj hf), h0]

private theorem maxArity_renameFree {m m' : ℕ} (f : Fin m → Fin m') (hf : Function.Injective f)
    (φ : ExplicatedFOL D m) : (renameFree f hf φ).maxArity = φ.maxArity := by
  induction φ generalizing m' with
  | atom _ _ _ => simp [renameFree]
  | not φ ih => simp [renameFree, ih f hf]
  | and φ ψ ihφ ihψ => simp [renameFree, ihφ f hf, ihψ f hf]
  | exists_ φ ih => simp [renameFree, ih (liftRename f) (liftRename_inj hf)]

private theorem allPredsSatisfy_renameFree {m m' : ℕ} (Φ : ∀ r, Relation D r → Prop)
    (f : Fin m → Fin m') (hf : Function.Injective f) (φ : ExplicatedFOL D m) :
    (renameFree f hf φ).AllPredsSatisfy Φ ↔ φ.AllPredsSatisfy Φ := by
  induction φ generalizing m' with
  | atom _ _ _ => rfl
  | not φ ih => exact ih f hf
  | and φ ψ ihφ ihψ => simp [renameFree, ihφ f hf, ihψ f hf]
  | exists_ φ ih => simp [renameFree, ih (liftRename f) (liftRename_inj hf)]

/-! ### Branch-point-faithful atomic explication -/

private def argsOcc {k m : ℕ} (args : Fin k → Fin m) (v : Fin m) : ℕ :=
  (Finset.univ.filter (fun r : Fin k ↦ args r = v)).card

private def dupSlots {k m : ℕ} (args : Fin k → Fin m) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k ↦ ∃ i : Fin k, i ≠ j ∧ args i = args j)

private theorem dupSlots_nonempty {k m : ℕ} {args : Fin k → Fin m}
    (hnotinj : ¬ Function.Injective args) : (dupSlots args).Nonempty := by
  simp only [Function.Injective, not_forall] at hnotinj
  rcases hnotinj with ⟨i, j, heq, hij⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hij, heq⟩⟩

private def pickDupSlot {k m : ℕ} (args : Fin k → Fin m)
    (hnotinj : ¬ Function.Injective args) : Fin k :=
  (dupSlots args).min' (dupSlots_nonempty hnotinj)

private theorem pickDupSlot_mem {k m : ℕ} (args : Fin k → Fin m)
    (hnotinj : ¬ Function.Injective args) : pickDupSlot args hnotinj ∈ dupSlots args :=
  (dupSlots args).min'_mem (dupSlots_nonempty hnotinj)

private theorem two_le_argsOcc_of_mem_dupSlots {k m : ℕ} {args : Fin k → Fin m} {j : Fin k}
    (hj : j ∈ dupSlots args) : 2 ≤ argsOcc args (args j) := by
  rcases (Finset.mem_filter.mp hj).2 with ⟨i, hij, heq⟩
  have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ.filter (fun r ↦ args r = args j) := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rw [Finset.mem_filter]
    rcases hr with rfl | rfl
    · exact ⟨Finset.mem_univ _, heq⟩
    · exact ⟨Finset.mem_univ _, rfl⟩
  exact (Finset.card_pair hij).symm.trans_le (Finset.card_le_card hsub)

private theorem injective_of_le_card_image {k m : ℕ} {args : Fin k → Fin m}
    (hfuel : k ≤ (Finset.univ.image args).card + 0) : Function.Injective args := by
  have hle : (Finset.univ.image args).card ≤ (Finset.univ : Finset (Fin k)).card :=
    Finset.card_image_le
  have hcard : (Finset.univ : Finset (Fin k)).card = k := Finset.card_fin k
  have heq : (Finset.univ.image args).card = (Finset.univ : Finset (Fin k)).card := by omega
  have hinjOn := Finset.card_image_iff.mp heq
  exact fun i j hij ↦ hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij

private def splitTwoArgs {k m : ℕ} (args : Fin k → Fin m) (j : Fin k) (r : Fin k) :
    Fin (m + 1) :=
  if r = j then 0 else (args r).succ

private def allowTwoSplitTwo {m : ℕ} (allowTwo : Fin m → Bool) (v : Fin m) :
    Fin (m + 1) → Bool :=
  Fin.cases false (fun u ↦ if u = v then false else allowTwo u)

private theorem card_image_splitTwoArgs {k m : ℕ} (args : Fin k → Fin m) {j : Fin k}
    (hj : j ∈ dupSlots args) :
    (Finset.univ.image (splitTwoArgs args j)).card = (Finset.univ.image args).card + 1 := by
  rcases (Finset.mem_filter.mp hj).2 with ⟨i, hij, heq⟩
  have himg : Finset.univ.image (splitTwoArgs args j) =
      insert 0 ((Finset.univ.image args).image Fin.succ) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      exists_exists_eq_and]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r = j
      · left; simp [splitTwoArgs, hr]
      · right; exact ⟨r, by simp [splitTwoArgs, hr]⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨j, by simp [splitTwoArgs]⟩
      · by_cases hr : r = j
        · exact ⟨i, by simp [splitTwoArgs, hij, heq, hr]⟩
        · exact ⟨r, by simp [splitTwoArgs, hr]⟩
  have h0not : (0 : Fin (m + 1)) ∉ (Finset.univ.image args).image Fin.succ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, not_exists]
    exact fun r ↦ Fin.succ_ne_zero (args r)
  rw [himg, Finset.card_insert_of_notMem h0not,
    Finset.card_image_of_injective _ (Fin.succ_injective m)]

private theorem hfuel_splitTwo {k m fuel : ℕ} (args : Fin k → Fin m)
    (hnotinj : ¬ Function.Injective args)
    (hfuel : k ≤ (Finset.univ.image args).card + (fuel + 1)) :
    k ≤ (Finset.univ.image (splitTwoArgs args (pickDupSlot args hnotinj))).card + fuel := by
  rw [card_image_splitTwoArgs args (pickDupSlot_mem args hnotinj)]; omega

private theorem argsOcc_splitTwoArgs_zero {k m : ℕ} (args : Fin k → Fin m) (j : Fin k) :
    argsOcc (splitTwoArgs args j) 0 = 1 := by
  have hfilt : Finset.univ.filter (fun r ↦ splitTwoArgs args j r = 0) = {j} := by
    ext r; rw [Finset.mem_filter, Finset.mem_singleton]
    dsimp only [splitTwoArgs]; split_ifs with hr <;> simp [hr, Fin.succ_ne_zero]
  rw [argsOcc, hfilt, Finset.card_singleton]

private theorem argsOcc_splitTwoArgs_self {k m : ℕ} (args : Fin k → Fin m) (j : Fin k) :
    argsOcc (splitTwoArgs args j) (args j).succ = argsOcc args (args j) - 1 := by
  have hfilt : Finset.univ.filter (fun r ↦ splitTwoArgs args j r = (args j).succ) =
      (Finset.univ.filter (fun r ↦ args r = args j)).erase j := by
    ext r; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    dsimp only [splitTwoArgs]; split_ifs with hr
    · subst hr; simp [(Fin.succ_ne_zero (args r)).symm]
    · simp [hr, Fin.succ_inj]
  have hmem : j ∈ Finset.univ.filter (fun r ↦ args r = args j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
  rw [argsOcc, hfilt, Finset.card_erase_of_mem hmem, argsOcc]

private theorem argsOcc_splitTwoArgs_other {k m : ℕ} (args : Fin k → Fin m) (j : Fin k)
    {w : Fin m} (hw : w ≠ args j) :
    argsOcc (splitTwoArgs args j) w.succ = argsOcc args w := by
  have hfilt : Finset.univ.filter (fun r ↦ splitTwoArgs args j r = w.succ) =
      Finset.univ.filter (fun r ↦ args r = w) := by
    ext r; rw [Finset.mem_filter, Finset.mem_filter]
    dsimp only [splitTwoArgs]; split_ifs with hr
    · subst hr; simp [(Fin.succ_ne_zero w).symm, hw.symm]
    · simp [Fin.succ_inj]
  rw [argsOcc, hfilt, argsOcc]

private theorem htwo_of_bpf {k m : ℕ} {allowTwo : Fin m → Bool} {args : Fin k → Fin m}
    (hinj : ¬ Function.Injective args)
    (hbpf : ∀ w : Fin m, argsOcc args w ≤ capOf (allowTwo w)) :
    allowTwo (args (pickDupSlot args hinj)) = true ∧
      argsOcc args (args (pickDupSlot args hinj)) = 2 := by
  have h2 := two_le_argsOcc_of_mem_dupSlots (pickDupSlot_mem args hinj)
  have hle := hbpf (args (pickDupSlot args hinj))
  cases h : allowTwo (args (pickDupSlot args hinj))
  · rw [h] at hle; dsimp only [capOf] at hle; omega
  · rw [h] at hle; dsimp only [capOf] at hle; exact ⟨rfl, by omega⟩

private theorem argsOcc_splitTwoArgs_bpf {k m : ℕ} {allowTwo : Fin m → Bool}
    {args : Fin k → Fin m} {j : Fin k} (hocc2 : argsOcc args (args j) = 2)
    (hbpf : ∀ w : Fin m, argsOcc args w ≤ capOf (allowTwo w)) :
    ∀ z : Fin (m + 1),
      argsOcc (splitTwoArgs args j) z ≤ capOf (allowTwoSplitTwo allowTwo (args j) z) := by
  refine Fin.cases ?_ (fun u ↦ ?_)
  · rw [argsOcc_splitTwoArgs_zero]; rfl
  · by_cases huv : u = args j
    · subst huv; rw [argsOcc_splitTwoArgs_self, hocc2]; simp [allowTwoSplitTwo, capOf]
    · rw [argsOcc_splitTwoArgs_other args j huv]; simpa [allowTwoSplitTwo, huv] using hbpf u

private def splitThreeArgs {k m : ℕ} (args : Fin k → Fin m) (j : Fin k) (r : Fin k) :
    Fin (m + 2) :=
  if r = j then (0 : Fin (m + 1)).succ
  else if args r = args j then 0
  else (args r).succ.succ

private def allowTwoSplitThree {m : ℕ} (allowTwo : Fin m → Bool) (v : Fin m) :
    Fin (m + 2) → Bool :=
  Fin.cases false (Fin.cases false (fun u ↦ if u = v then false else allowTwo u))

private theorem card_image_splitThreeArgs {k m : ℕ} (args : Fin k → Fin m) {j : Fin k}
    (hj : j ∈ dupSlots args) :
    (Finset.univ.image (splitThreeArgs args j)).card = (Finset.univ.image args).card + 1 := by
  rcases (Finset.mem_filter.mp hj).2 with ⟨i, hij, heq⟩
  let S := ((Finset.univ.image args).erase (args j)).image (fun u : Fin m ↦ u.succ.succ)
  have himg : Finset.univ.image (splitThreeArgs args j) =
      insert 0 (insert (0 : Fin (m + 1)).succ S) := by
    ext z
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r = j
      · right; left; simp [splitThreeArgs, hr]
      · by_cases hv : args r = args j
        · left; simp [splitThreeArgs, hr, hv]
        · right; right; exact ⟨args r, ⟨hv, ⟨r, rfl⟩⟩, by simp [splitThreeArgs, hr, hv]⟩
    · rintro (rfl | rfl | ⟨u, ⟨huv, ⟨r, rfl⟩⟩, rfl⟩)
      · exact ⟨i, by simp [splitThreeArgs, hij, heq]⟩
      · exact ⟨j, by simp [splitThreeArgs]⟩
      · have hr : r ≠ j := fun h ↦ huv (congrArg args h)
        exact ⟨r, by simp [splitThreeArgs, hr, huv]⟩
  have h0not : (0 : Fin (m + 2)) ∉ insert (0 : Fin (m + 1)).succ S := by
    simp only [S, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨(Fin.succ_ne_zero 0).symm, fun u _ ↦ Fin.succ_ne_zero u.succ⟩
  have h1not : (0 : Fin (m + 1)).succ ∉ S := by
    simp only [S, Finset.mem_image, not_exists, not_and]
    exact fun u _ h ↦ Fin.succ_ne_zero u (Fin.succ_inj.mp h)
  have hmem : args j ∈ Finset.univ.image args :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hpos : 1 ≤ (Finset.univ.image args).card := Finset.card_pos.mpr ⟨args j, hmem⟩
  rw [himg, Finset.card_insert_of_notMem h0not, Finset.card_insert_of_notMem h1not]
  dsimp only [S]
  rw [Finset.card_image_of_injective _ (succ_succ_inj m), Finset.card_erase_of_mem hmem]; omega

private theorem hfuel_splitThree {k m fuel : ℕ} (args : Fin k → Fin m)
    (hnotinj : ¬ Function.Injective args)
    (hfuel : k ≤ (Finset.univ.image args).card + (fuel + 1)) :
    k ≤ (Finset.univ.image (splitThreeArgs args (pickDupSlot args hnotinj))).card + fuel := by
  rw [card_image_splitThreeArgs args (pickDupSlot_mem args hnotinj)]; omega

private theorem argsOcc_splitThreeArgs_self {k m : ℕ} (args : Fin k → Fin m) (j : Fin k) :
    argsOcc (splitThreeArgs args j) (args j).succ.succ = 0 := by
  rw [argsOcc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _; dsimp only [splitThreeArgs]; split_ifs with hr hv
  · exact fun h ↦ Fin.succ_ne_zero (args j) (Fin.succ_inj.mp h).symm
  · exact (Fin.succ_ne_zero _).symm
  · exact fun h ↦ hv (succ_succ_inj m h)

private theorem argsOcc_splitThreeArgs_other {k m : ℕ} (args : Fin k → Fin m) (j : Fin k)
    {w : Fin m} (hw : w ≠ args j) :
    argsOcc (splitThreeArgs args j) w.succ.succ = argsOcc args w := by
  have hfilt : Finset.univ.filter (fun r ↦ splitThreeArgs args j r = w.succ.succ) =
      Finset.univ.filter (fun r ↦ args r = w) := by
    ext r; rw [Finset.mem_filter, Finset.mem_filter]
    dsimp only [splitThreeArgs]; split_ifs with hr hv
    · subst hr
      exact ⟨fun ⟨_, h⟩ ↦ absurd (Fin.succ_inj.mp h).symm (Fin.succ_ne_zero w),
        fun ⟨_, h⟩ ↦ absurd h.symm hw⟩
    · exact ⟨fun ⟨_, h⟩ ↦ absurd h (Fin.succ_ne_zero _).symm,
        fun ⟨_, h⟩ ↦ absurd (h.symm.trans hv) hw⟩
    · exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, succ_succ_inj m h⟩,
        fun ⟨hu, h⟩ ↦ ⟨hu, congrArg (fun u : Fin m ↦ u.succ.succ) h⟩⟩
  rw [argsOcc, hfilt, argsOcc]

private def explicateAtomFuel :
    ∀ (fuel : ℕ) {m k : ℕ}, (Fin m → Bool) → Relation D k →
      ∀ (args : Fin k → Fin m), k ≤ (Finset.univ.image args).card + fuel → ExplicatedFOL D m
  | 0, _, _, _, P, args, hfuel =>
      ExplicatedFOL.atom P args (injective_of_le_card_image hfuel)
  | fuel + 1, m, _, allowTwo, P, args, hfuel =>
      if hinj : Function.Injective args then
        ExplicatedFOL.atom P args (inj_wrap hinj)
      else
        let j := pickDupSlot args hinj
        if allowTwo (args j) = true ∧ argsOcc args (args j) = 2 then
          ExplicatedFOL.exists_
            (ExplicatedFOL.and (splitTwoAtom m (args j))
              (explicateAtomFuel fuel (allowTwoSplitTwo allowTwo (args j)) P
                (splitTwoArgs args j) (hfuel_splitTwo args hinj hfuel)))
        else
          ExplicatedFOL.exists_
            (ExplicatedFOL.exists_
              (ExplicatedFOL.and (splitThreeAtom m (args j))
                (explicateAtomFuel fuel (allowTwoSplitThree allowTwo (args j)) P
                  (splitThreeArgs args j) (hfuel_splitThree args hinj hfuel))))

private theorem card_filter_le_one_of_injective {k m : ℕ} {args : Fin k → Fin m}
    (hinj : Function.Injective args) (w : Fin m) :
    (Finset.univ.filter (fun r : Fin k ↦ args r = w)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb; rw [Finset.mem_filter] at ha hb; exact hinj (ha.2.trans hb.2.symm)

private theorem explicateAtomFuel_props :
    ∀ (fuel : ℕ) {m k : ℕ} (allowTwo : Fin m → Bool)
      (P : Relation D k) (args : Fin k → Fin m)
      (hfuel : k ≤ (Finset.univ.image args).card + fuel),
      (∀ w : Fin m, argsOcc args w = 0 →
        (explicateAtomFuel fuel allowTwo P args hfuel).varOcc w = 0) ∧
      (∀ w : Fin m,
        (explicateAtomFuel fuel allowTwo P args hfuel).varOcc w ≤ capOf (allowTwo w)) ∧
      (explicateAtomFuel fuel allowTwo P args hfuel).IsBoundExplicated ∧
      (explicateAtomFuel fuel allowTwo P args hfuel).maxArity ≤ max k 3
  | 0, _, _, allowTwo, P, args, hfuel => by
      dsimp only [explicateAtomFuel]
      refine ⟨fun w hw ↦ ?_, fun w ↦ ?_, ExplicatedFOL.isBoundExplicated_atom _ _ _, ?_⟩
      · rw [ExplicatedFOL.varOcc_atom]; exact hw
      · rw [ExplicatedFOL.varOcc_atom]
        exact (card_filter_le_one_of_injective (injective_of_le_card_image hfuel) w).trans
          (capOf_pos (allowTwo w))
      · rw [ExplicatedFOL.maxArity_atom]; omega
  | fuel + 1, m, _, allowTwo, P, args, hfuel => by
      dsimp only [explicateAtomFuel]
      split_ifs with hinj htwo
      · refine ⟨fun w hw ↦ ?_, fun w ↦ ?_, ExplicatedFOL.isBoundExplicated_atom _ _ _, ?_⟩
        · rw [ExplicatedFOL.varOcc_atom]; exact hw
        · rw [ExplicatedFOL.varOcc_atom]
          exact (card_filter_le_one_of_injective hinj w).trans (capOf_pos (allowTwo w))
        · rw [ExplicatedFOL.maxArity_atom]; omega
      · have h2 := two_le_argsOcc_of_mem_dupSlots (pickDupSlot_mem args hinj)
        rcases varOcc_splitTwoAtom (D := D) m (args (pickDupSlot args hinj)) with
          ⟨hA0, hAs, hAo⟩
        rcases explicateAtomFuel_props fuel
          (allowTwoSplitTwo allowTwo (args (pickDupSlot args hinj))) P
          (splitTwoArgs args (pickDupSlot args hinj)) (hfuel_splitTwo args hinj hfuel) with
          ⟨hz, hle, hbnd, hmax⟩
        refine ⟨fun w hw ↦ ?_, fun w ↦ ?_, ?_, ?_⟩
        · have hwv : w ≠ args (pickDupSlot args hinj) := fun h ↦ by rw [← h, hw] at h2; omega
          rw [ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_and, hAo hwv, Nat.zero_add]
          exact hz w.succ (by rw [argsOcc_splitTwoArgs_other args _ hwv, hw])
        · rw [ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_and]
          have hrec := hle w.succ
          by_cases hwv : w = args (pickDupSlot args hinj)
          · rw [hwv] at hrec ⊢; rw [hAs, htwo.1]
            have hallow' : capOf (allowTwoSplitTwo allowTwo (args (pickDupSlot args hinj))
                (args (pickDupSlot args hinj)).succ) = 1 := by simp [allowTwoSplitTwo, capOf]
            rw [hallow'] at hrec; dsimp only [capOf]; omega
          · rw [hAo hwv, Nat.zero_add]
            have hallow' : allowTwoSplitTwo allowTwo (args (pickDupSlot args hinj)) w.succ =
                allowTwo w := by simp [allowTwoSplitTwo, hwv]
            rwa [hallow'] at hrec
        · rw [ExplicatedFOL.isBoundExplicated_exists, ExplicatedFOL.isBoundExplicated_and]
          refine ⟨?_, ExplicatedFOL.isBoundExplicated_atom _ _ _, hbnd⟩
          rw [ExplicatedFOL.varOcc_and, hA0]
          have h0 := hle 0; dsimp only [allowTwoSplitTwo, Fin.cases_zero, capOf] at h0; omega
        · rw [ExplicatedFOL.maxArity_exists, ExplicatedFOL.maxArity_and,
            splitTwoAtom, ExplicatedFOL.maxArity_atom]; omega
      · have h2 := two_le_argsOcc_of_mem_dupSlots (pickDupSlot_mem args hinj)
        rcases explicateAtomFuel_props fuel
          (allowTwoSplitThree allowTwo (args (pickDupSlot args hinj))) P
          (splitThreeArgs args (pickDupSlot args hinj)) (hfuel_splitThree args hinj hfuel) with
          ⟨hz, hle, hbnd, hmax⟩
        refine ⟨fun w hw ↦ ?_, fun w ↦ ?_, ?_, ?_⟩
        · have hwv : w ≠ args (pickDupSlot args hinj) := fun h ↦ by rw [← h, hw] at h2; omega
          rw [ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_exists,
            ExplicatedFOL.varOcc_and, varOcc_splitThreeAtom_other m hwv, Nat.zero_add]
          exact hz w.succ.succ (by rw [argsOcc_splitThreeArgs_other args _ hwv, hw])
        · rw [ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_and]
          by_cases hwv : w = args (pickDupSlot args hinj)
          · rw [hwv, varOcc_splitThreeAtom_self, hz _ (argsOcc_splitThreeArgs_self args _)]
            exact capOf_pos _
          · rw [varOcc_splitThreeAtom_other m hwv, Nat.zero_add]
            have hrec := hle w.succ.succ
            have hallow' : allowTwoSplitThree allowTwo (args (pickDupSlot args hinj))
                w.succ.succ = allowTwo w := by simp [allowTwoSplitThree, hwv]
            rwa [hallow'] at hrec
        · rw [ExplicatedFOL.isBoundExplicated_exists, ExplicatedFOL.isBoundExplicated_exists,
            ExplicatedFOL.isBoundExplicated_and]
          refine ⟨?_, ?_, ExplicatedFOL.isBoundExplicated_atom _ _ _, hbnd⟩
          · rw [ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_and, varOcc_splitThreeAtom_one]
            have h1 := hle (0 : Fin (m + 1)).succ
            dsimp only [allowTwoSplitThree, Fin.cases_succ, Fin.cases_zero, capOf] at h1; omega
          · rw [ExplicatedFOL.varOcc_and, varOcc_splitThreeAtom_zero]
            have h0 := hle 0; dsimp only [allowTwoSplitThree, Fin.cases_zero, capOf] at h0; omega
        · rw [ExplicatedFOL.maxArity_exists, ExplicatedFOL.maxArity_exists,
            ExplicatedFOL.maxArity_and, maxArity_splitThreeAtom]; omega

private theorem eval_explicateAtomFuel :
    ∀ (fuel : ℕ) {m k : ℕ} (allowTwo : Fin m → Bool)
      (P : Relation D k) (args : Fin k → Fin m)
      (hfuel : k ≤ (Finset.univ.image args).card + fuel) (env : Fin m → D),
      (explicateAtomFuel fuel allowTwo P args hfuel).eval env ↔ P (fun r ↦ env (args r))
  | 0, _, _, _, P, args, _, env => ExplicatedFOL.eval_atom P args _ env
  | fuel + 1, m, _, allowTwo, P, args, hfuel, env => by
      dsimp only [explicateAtomFuel]; split_ifs with hinj htwo
      · exact ExplicatedFOL.eval_atom P args _ env
      · have hargs (s : D) (hs : s = env (args (pickDupSlot args hinj))) :
            (fun r ↦ (Fin.cons s env : Fin (m + 1) → D)
              (splitTwoArgs args (pickDupSlot args hinj) r)) = fun r ↦ env (args r) := by
          ext r; dsimp only [splitTwoArgs]; split_ifs with hr <;> [subst hr; skip] <;> simp [hs]
        rw [ExplicatedFOL.eval_exists]
        refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hP ↦ ⟨env (args (pickDupSlot args hinj)), ?_⟩⟩
        · rw [ExplicatedFOL.eval_and, eval_splitTwoAtom, eval_explicateAtomFuel fuel] at hs
          exact hargs s hs.1 ▸ hs.2
        · rw [ExplicatedFOL.eval_and, eval_splitTwoAtom, eval_explicateAtomFuel fuel]
          exact ⟨rfl, (hargs _ rfl).symm ▸ hP⟩
      · have hargs (s₁ s₂ : D) (h₁ : env (args (pickDupSlot args hinj)) = s₁) (h₂ : s₁ = s₂) :
            (fun r ↦ (Fin.cons s₂ (Fin.cons s₁ env) : Fin (m + 2) → D)
              (splitThreeArgs args (pickDupSlot args hinj) r)) = fun r ↦ env (args r) := by
          ext r; dsimp only [splitThreeArgs]; split_ifs with hr hv
          · subst hr; exact h₁.symm
          · rw [hv]; exact (h₁.trans h₂).symm
          · rfl
        rw [ExplicatedFOL.eval_exists]
        refine ⟨fun ⟨s₁, hs₁⟩ ↦ ?_, fun hP ↦ ⟨env (args (pickDupSlot args hinj)),
          (ExplicatedFOL.eval_exists _ _).mpr ⟨env (args (pickDupSlot args hinj)), ?_⟩⟩⟩
        · rw [ExplicatedFOL.eval_exists] at hs₁; rcases hs₁ with ⟨s₂, hs₂⟩
          rw [ExplicatedFOL.eval_and, eval_splitThreeAtom, eval_explicateAtomFuel fuel] at hs₂
          exact hargs s₁ s₂ hs₂.1.1 hs₂.1.2 ▸ hs₂.2
        · rw [ExplicatedFOL.eval_and, eval_splitThreeAtom, eval_explicateAtomFuel fuel]
          exact ⟨⟨rfl, rfl⟩, (hargs _ _ rfl rfl).symm ▸ hP⟩

private theorem allPredsSatisfy_explicateAtomFuel (Φ : ∀ r, Relation D r → Prop)
    (hI : ∀ r, Φ r (pluridentity D r)) :
    ∀ (fuel : ℕ) {m k : ℕ} (allowTwo : Fin m → Bool)
      (P : Relation D k) (args : Fin k → Fin m)
      (hfuel : k ≤ (Finset.univ.image args).card + fuel),
      Φ k P → (explicateAtomFuel fuel allowTwo P args hfuel).AllPredsSatisfy Φ
  | 0, _, _, _, _, _, _, hP => hP
  | fuel + 1, _, _, allowTwo, P, args, hfuel, hP => by
      dsimp only [explicateAtomFuel]; split_ifs with hinj htwo
      · exact hP
      · rw [ExplicatedFOL.allPredsSatisfy_exists, ExplicatedFOL.allPredsSatisfy_and,
          splitTwoAtom, ExplicatedFOL.allPredsSatisfy_atom]
        exact ⟨hI 2, allPredsSatisfy_explicateAtomFuel Φ hI fuel _ P _ _ hP⟩
      · rw [ExplicatedFOL.allPredsSatisfy_exists, ExplicatedFOL.allPredsSatisfy_exists,
          ExplicatedFOL.allPredsSatisfy_and, splitThreeAtom, ExplicatedFOL.allPredsSatisfy_atom]
        exact ⟨hI 3, allPredsSatisfy_explicateAtomFuel Φ hI fuel _ P _ _ hP⟩

private theorem bpf_explicateAtomFuel :
    ∀ (fuel : ℕ) {m k : ℕ} (allowTwo : Fin m → Bool)
      (P : Relation D k) (args : Fin k → Fin m)
      (hfuel : k ≤ (Finset.univ.image args).card + fuel),
      (∀ w : Fin m, argsOcc args w ≤ capOf (allowTwo w)) →
      (explicateAtomFuel fuel allowTwo P args hfuel).triadCount = (if k = 3 then 1 else 0) ∧
      (k ≤ 2 → (explicateAtomFuel fuel allowTwo P args hfuel).maxArity ≤ 2)
  | 0, _, _, _, P, args, _, _ => by
      dsimp only [explicateAtomFuel]
      rw [ExplicatedFOL.triadCount_atom, ExplicatedFOL.maxArity_atom]; exact ⟨rfl, id⟩
  | fuel + 1, _, _, allowTwo, P, args, hfuel, hbpf => by
      dsimp only [explicateAtomFuel]
      by_cases hinj : Function.Injective args
      · simp only [hinj, ↓reduceDIte]
        rw [ExplicatedFOL.triadCount_atom, ExplicatedFOL.maxArity_atom]; exact ⟨rfl, id⟩
      · have htwo := htwo_of_bpf hinj hbpf
        simp only [hinj, ↓reduceDIte, htwo.1, htwo.2, and_self, ↓reduceIte]
        have hrec := bpf_explicateAtomFuel fuel
          (allowTwoSplitTwo allowTwo (args (pickDupSlot args hinj))) P
          (splitTwoArgs args (pickDupSlot args hinj)) (hfuel_splitTwo args hinj hfuel)
          (argsOcc_splitTwoArgs_bpf htwo.2 hbpf)
        rw [ExplicatedFOL.triadCount_exists, ExplicatedFOL.triadCount_and,
          splitTwoAtom, ExplicatedFOL.triadCount_atom, ExplicatedFOL.maxArity_exists,
          ExplicatedFOL.maxArity_and, ExplicatedFOL.maxArity_atom]
        refine ⟨by simpa using hrec.1, fun hk ↦ ?_⟩
        have h2 := hrec.2 hk; omega

private def explicateAtomAux {m k : ℕ} (allowTwo : Fin m → Bool)
    (P : Relation D k) (args : Fin k → Fin m) : ExplicatedFOL D m :=
  explicateAtomFuel k allowTwo P args (Nat.le_add_left k _)

/-! ### Branch-point-faithful conjunction via selective teridentity splitting -/

private def subLeft {m : ℕ} (v : Fin m) (w : Fin m) : Fin (m + 2) :=
  if w = v then (0 : Fin (m + 1)).succ else w.succ.succ

private def subRight {m : ℕ} (v : Fin m) (w : Fin m) : Fin (m + 2) :=
  if w = v then 0 else w.succ.succ

private theorem subLeft_inj {m : ℕ} (v : Fin m) : Function.Injective (subLeft v) := by
  intro a b h; dsimp only [subLeft] at h; split_ifs at h with ha hb
  · exact ha.trans hb.symm
  · exact absurd (Fin.succ_inj.mp h).symm (Fin.succ_ne_zero b)
  · exact absurd (Fin.succ_inj.mp h) (Fin.succ_ne_zero a)
  · exact succ_succ_inj m h

private theorem subRight_inj {m : ℕ} (v : Fin m) : Function.Injective (subRight v) := by
  intro a b h; dsimp only [subRight] at h; split_ifs at h with ha hb
  · exact ha.trans hb.symm
  · exact absurd h.symm (Fin.succ_ne_zero _)
  · exact absurd h (Fin.succ_ne_zero _)
  · exact succ_succ_inj m h

private theorem varOcc_rename_subLeft {m : ℕ} (v : Fin m) (α : ExplicatedFOL D m) :
    (renameFree (subLeft v) (subLeft_inj v) α).varOcc 0 = 0 ∧
    (renameFree (subLeft v) (subLeft_inj v) α).varOcc (0 : Fin (m + 1)).succ = α.varOcc v ∧
    (renameFree (subLeft v) (subLeft_inj v) α).varOcc v.succ.succ = 0 ∧
    ∀ {w : Fin m}, w ≠ v →
      (renameFree (subLeft v) (subLeft_inj v) α).varOcc w.succ.succ = α.varOcc w := by
  refine ⟨?_, ?_, ?_, fun {w} hw ↦ ?_⟩
  · refine varOcc_renameFree_of_forall_ne _ _ α 0 fun u ↦ ?_
    dsimp only [subLeft]; split_ifs <;> exact Fin.succ_ne_zero _
  · have h : subLeft v v = (0 : Fin (m + 1)).succ := by simp [subLeft]
    rw [← h, varOcc_renameFree_apply]
  · refine varOcc_renameFree_of_forall_ne _ _ α v.succ.succ fun u ↦ ?_
    dsimp only [subLeft]; split_ifs with hu
    · exact fun h ↦ Fin.succ_ne_zero v (Fin.succ_inj.mp h).symm
    · exact fun h ↦ hu (succ_succ_inj m h)
  · have h : subLeft v w = w.succ.succ := by simp [subLeft, hw]
    rw [← h, varOcc_renameFree_apply]

private theorem varOcc_rename_subRight {m : ℕ} (v : Fin m) (β : ExplicatedFOL D m) :
    (renameFree (subRight v) (subRight_inj v) β).varOcc 0 = β.varOcc v ∧
    (renameFree (subRight v) (subRight_inj v) β).varOcc (0 : Fin (m + 1)).succ = 0 ∧
    (renameFree (subRight v) (subRight_inj v) β).varOcc v.succ.succ = 0 ∧
    ∀ {w : Fin m}, w ≠ v →
      (renameFree (subRight v) (subRight_inj v) β).varOcc w.succ.succ = β.varOcc w := by
  refine ⟨?_, ?_, ?_, fun {w} hw ↦ ?_⟩
  · have h : subRight v v = 0 := by simp [subRight]
    rw [← h, varOcc_renameFree_apply]
  · refine varOcc_renameFree_of_forall_ne _ _ β _ fun u ↦ ?_
    dsimp only [subRight]; split_ifs
    · exact (Fin.succ_ne_zero _).symm
    · exact fun h ↦ Fin.succ_ne_zero u (Fin.succ_inj.mp h)
  · refine varOcc_renameFree_of_forall_ne _ _ β v.succ.succ fun u ↦ ?_
    dsimp only [subRight]; split_ifs with hu
    · exact (Fin.succ_ne_zero _).symm
    · exact fun h ↦ hu (succ_succ_inj m h)
  · have h : subRight v w = w.succ.succ := by simp [subRight, hw]
    rw [← h, varOcc_renameFree_apply]

private theorem emb_castSucc_inj {k' m : ℕ} {emb : Fin (k' + 1) → Fin m}
    (hemb : Function.Injective emb) :
    Function.Injective (fun i : Fin k' ↦ emb i.castSucc) :=
  fun _ _ h ↦ Fin.castSucc_injective k' (hemb h)

private theorem emb_succ_succ_inj {k' m : ℕ} {emb : Fin (k' + 1) → Fin m}
    (hemb : Function.Injective emb) :
    Function.Injective (fun i : Fin k' ↦ (emb i.castSucc).succ.succ) :=
  (succ_succ_inj m).comp (emb_castSucc_inj hemb)

private def joinCandidates :
    ∀ {k m : ℕ} (emb : Fin k → Fin m) (_hemb : Function.Injective emb),
      (Fin k → Bool) → ExplicatedFOL D m → ExplicatedFOL D m → ExplicatedFOL D m
  | 0, _, _, _, _, α, β => ExplicatedFOL.and α β
  | k' + 1, m, emb, hemb, split, α, β =>
      if split (Fin.last k') then
        let v := emb (Fin.last k')
        let α' := ExplicatedFOL.and (splitThreeAtom m v)
          (renameFree (subLeft v) (subLeft_inj v) α)
        let β' := renameFree (subRight v) (subRight_inj v) β
        ExplicatedFOL.exists_
          (ExplicatedFOL.exists_
            (joinCandidates (fun i ↦ (emb i.castSucc).succ.succ) (emb_succ_succ_inj hemb)
              (fun i ↦ split i.castSucc) α' β'))
      else
        joinCandidates (fun i ↦ emb i.castSucc) (emb_castSucc_inj hemb)
          (fun i ↦ split i.castSucc) α β

private theorem joinCandidates_of_forall_false :
    ∀ {k m : ℕ} (emb : Fin k → Fin m) (hemb : Function.Injective emb)
      (split : Fin k → Bool) (α β : ExplicatedFOL D m),
      (∀ i : Fin k, split i = false) →
      joinCandidates emb hemb split α β = ExplicatedFOL.and α β
  | 0, _, _, _, _, _, _, _ => rfl
  | k' + 1, _, emb, hemb, split, α, β, hfalse => by
      dsimp only [joinCandidates]
      rw [hfalse (Fin.last k')]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact joinCandidates_of_forall_false _ _ _ α β (fun i ↦ hfalse i.castSucc)

private theorem varOcc_joinCandidates :
    ∀ {k m : ℕ} (emb : Fin k → Fin m) (hemb : Function.Injective emb)
      (split : Fin k → Bool) (α β : ExplicatedFOL D m) (w : Fin m),
      (joinCandidates emb hemb split α β).varOcc w =
        if ∃ i : Fin k, emb i = w ∧ split i = true then 1 else α.varOcc w + β.varOcc w
  | 0, _, emb, _, split, α, β, w => by
      dsimp only [joinCandidates]; rw [ExplicatedFOL.varOcc_and]
      have hno : ¬ ∃ i : Fin 0, emb i = w ∧ split i = true := fun ⟨i, _⟩ ↦ Fin.elim0 i
      simp only [hno, ↓reduceIte]
  | k' + 1, m, emb, hemb, split, α, β, w => by
      dsimp only [joinCandidates]
      cases hlast : split (Fin.last k')
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [varOcc_joinCandidates]
        have heq_ex : (∃ i : Fin k', emb i.castSucc = w ∧ split i.castSucc = true) ↔
            (∃ j : Fin (k' + 1), emb j = w ∧ split j = true) := by
          rw [Fin.exists_fin_succ']; simp [hlast]
        simp only [heq_ex]
      · simp only [↓reduceIte]
        rw [ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_exists, varOcc_joinCandidates]
        rcases varOcc_rename_subLeft (emb (Fin.last k')) α with ⟨_, _, hLs, hLo⟩
        rcases varOcc_rename_subRight (emb (Fin.last k')) β with ⟨_, _, hRs, hRo⟩
        by_cases hwv : w = emb (Fin.last k')
        · rw [hwv]
          have hno' : ¬ ∃ i : Fin k',
              (emb i.castSucc).succ.succ = (emb (Fin.last k')).succ.succ ∧
              split i.castSucc = true :=
            fun ⟨i, hi, _⟩ ↦ (Fin.castSucc_lt_last i).ne (hemb (succ_succ_inj m hi))
          have hyes : ∃ j : Fin (k' + 1), emb j = emb (Fin.last k') ∧ split j = true :=
            ⟨Fin.last k', rfl, hlast⟩
          simp only [hno', hyes, ↓reduceIte]
          rw [ExplicatedFOL.varOcc_and, varOcc_splitThreeAtom_self, hLs, hRs]
        · have heq_ex : (∃ i : Fin k',
              (emb i.castSucc).succ.succ = w.succ.succ ∧ split i.castSucc = true) ↔
              (∃ j : Fin (k' + 1), emb j = w ∧ split j = true) := by
            rw [Fin.exists_fin_succ']
            exact ⟨fun ⟨i, hi, hs⟩ ↦ Or.inl ⟨i, succ_succ_inj m hi, hs⟩,
              fun h ↦ h.elim (fun ⟨i, hi, hs⟩ ↦
                ⟨i, congrArg (fun u : Fin m ↦ u.succ.succ) hi, hs⟩)
                fun ⟨heq, _⟩ ↦ absurd heq.symm hwv⟩
          rw [ExplicatedFOL.varOcc_and, varOcc_splitThreeAtom_other m hwv,
            hLo hwv, hRo hwv, Nat.zero_add]
          simp only [heq_ex]

private theorem isBoundExplicated_joinCandidates :
    ∀ {k m : ℕ} (emb : Fin k → Fin m) (hemb : Function.Injective emb)
      (split : Fin k → Bool) {α β : ExplicatedFOL D m},
      α.IsBoundExplicated → β.IsBoundExplicated →
      (∀ i : Fin k, split i = true → α.varOcc (emb i) ≤ 1 ∧ β.varOcc (emb i) ≤ 1) →
      (joinCandidates emb hemb split α β).IsBoundExplicated
  | 0, _, _, _, _, _, _, hα, hβ, _ => by
      dsimp only [joinCandidates]; rw [ExplicatedFOL.isBoundExplicated_and]; exact ⟨hα, hβ⟩
  | k' + 1, m, emb, hemb, split, α, β, hα, hβ, hcap => by
      dsimp only [joinCandidates]; split_ifs with hlast
      · have hv := hcap (Fin.last k') hlast
        rcases varOcc_rename_subLeft (emb (Fin.last k')) α with ⟨hL0, hL1, _, hLo⟩
        rcases varOcc_rename_subRight (emb (Fin.last k')) β with ⟨hR0, hR1, _, hRo⟩
        rw [ExplicatedFOL.isBoundExplicated_exists, ExplicatedFOL.isBoundExplicated_exists]
        refine ⟨?_, ?_, isBoundExplicated_joinCandidates _ _ _ ?_ ?_ ?_⟩
        · rw [ExplicatedFOL.varOcc_exists, varOcc_joinCandidates]
          have hno : ¬ ∃ i : Fin k',
              (emb i.castSucc).succ.succ = (0 : Fin (m + 1)).succ ∧ split i.castSucc = true :=
            fun ⟨i, hi, _⟩ ↦ Fin.succ_ne_zero (emb i.castSucc) (Fin.succ_inj.mp hi)
          simp only [hno, ↓reduceIte, ExplicatedFOL.varOcc_and,
            varOcc_splitThreeAtom_one, hL1, hR1]; omega
        · rw [varOcc_joinCandidates]
          have hno : ¬ ∃ i : Fin k',
              (emb i.castSucc).succ.succ = 0 ∧ split i.castSucc = true :=
            fun ⟨_, hi, _⟩ ↦ Fin.succ_ne_zero _ hi
          simp only [hno, ↓reduceIte, ExplicatedFOL.varOcc_and,
            varOcc_splitThreeAtom_zero, hL0, hR0]; omega
        · rw [ExplicatedFOL.isBoundExplicated_and, isBoundExplicated_renameFree]
          exact ⟨ExplicatedFOL.isBoundExplicated_atom _ _ _, hα⟩
        · rw [isBoundExplicated_renameFree]; exact hβ
        · intro i hi
          have hne : emb i.castSucc ≠ emb (Fin.last k') :=
            fun h ↦ (Fin.castSucc_lt_last i).ne (hemb h)
          rw [ExplicatedFOL.varOcc_and, varOcc_splitThreeAtom_other m hne,
            hLo hne, hRo hne, Nat.zero_add]
          exact hcap i.castSucc hi
      · exact isBoundExplicated_joinCandidates _ _ _ hα hβ (fun i hi ↦ hcap i.castSucc hi)

private theorem eval_joinCandidates :
    ∀ {k m : ℕ} (emb : Fin k → Fin m) (hemb : Function.Injective emb)
      (split : Fin k → Bool) (α β : ExplicatedFOL D m) (env : Fin m → D),
      (joinCandidates emb hemb split α β).eval env ↔ α.eval env ∧ β.eval env
  | 0, _, _, _, _, α, β, env => ExplicatedFOL.eval_and α β env
  | k' + 1, _, emb, hemb, split, α, β, env => by
      dsimp only [joinCandidates]; split_ifs with hlast
      · let v := emb (Fin.last k')
        have heqL (s₁ s₂ : D) (h₁ : env v = s₁) :
            Fin.cons s₂ (Fin.cons s₁ env) ∘ subLeft v = env := by
          ext u; dsimp only [Function.comp_apply, subLeft]; split_ifs with hu <;>
            [subst hu; skip] <;> simp [h₁]
        have heqR (s₁ s₂ : D) (h₁ : env v = s₁) (h₂ : s₁ = s₂) :
            Fin.cons s₂ (Fin.cons s₁ env) ∘ subRight v = env := by
          ext u; dsimp only [Function.comp_apply, subRight]; split_ifs with hu
          · subst hu; exact (h₁.trans h₂).symm
          · rfl
        rw [ExplicatedFOL.eval_exists]
        refine ⟨fun ⟨s₁, hs₁⟩ ↦ ?_,
          fun ⟨hα, hβ⟩ ↦ ⟨env v, (ExplicatedFOL.eval_exists _ _).mpr ⟨env v, ?_⟩⟩⟩
        · rw [ExplicatedFOL.eval_exists] at hs₁; rcases hs₁ with ⟨s₂, hs₂⟩
          rw [eval_joinCandidates, ExplicatedFOL.eval_and, eval_splitThreeAtom,
            eval_renameFree, eval_renameFree] at hs₂
          rcases hs₂ with ⟨⟨hI, hα⟩, hβ⟩
          rw [heqL s₁ s₂ hI.1] at hα; rw [heqR s₁ s₂ hI.1 hI.2] at hβ; exact ⟨hα, hβ⟩
        · rw [eval_joinCandidates, ExplicatedFOL.eval_and, eval_splitThreeAtom,
            eval_renameFree, eval_renameFree, heqL _ _ rfl, heqR _ _ rfl rfl]
          exact ⟨⟨⟨rfl, rfl⟩, hα⟩, hβ⟩
      · exact eval_joinCandidates _ _ _ α β env

private theorem maxArity_joinCandidates_le :
    ∀ {k m : ℕ} (emb : Fin k → Fin m) (hemb : Function.Injective emb)
      (split : Fin k → Bool) (α β : ExplicatedFOL D m),
      (joinCandidates emb hemb split α β).maxArity ≤ max (max α.maxArity β.maxArity) 3
  | 0, _, _, _, _, α, β => by
      dsimp only [joinCandidates]; rw [ExplicatedFOL.maxArity_and]; exact le_max_left _ 3
  | k' + 1, m, emb, hemb, split, α, β => by
      dsimp only [joinCandidates]; split_ifs with hlast
      · rw [ExplicatedFOL.maxArity_exists, ExplicatedFOL.maxArity_exists]
        have hrec := maxArity_joinCandidates_le
          (fun i ↦ (emb i.castSucc).succ.succ) (emb_succ_succ_inj hemb) (fun i ↦ split i.castSucc)
          (ExplicatedFOL.and (splitThreeAtom m (emb (Fin.last k')))
            (renameFree (subLeft (emb (Fin.last k'))) (subLeft_inj _) α))
          (renameFree (subRight (emb (Fin.last k'))) (subRight_inj _) β)
        rw [ExplicatedFOL.maxArity_and, maxArity_splitThreeAtom,
          maxArity_renameFree, maxArity_renameFree] at hrec; omega
      · exact maxArity_joinCandidates_le _ _ _ α β

private theorem allPredsSatisfy_joinCandidates (Φ : ∀ r, Relation D r → Prop)
    (hI : ∀ r, Φ r (pluridentity D r)) :
    ∀ {k m : ℕ} (emb : Fin k → Fin m) (hemb : Function.Injective emb)
      (split : Fin k → Bool) {α β : ExplicatedFOL D m},
      α.AllPredsSatisfy Φ → β.AllPredsSatisfy Φ →
      (joinCandidates emb hemb split α β).AllPredsSatisfy Φ
  | 0, _, _, _, _, _, _, hα, hβ => ⟨hα, hβ⟩
  | k' + 1, _, emb, hemb, split, α, β, hα, hβ => by
      dsimp only [joinCandidates]; split_ifs with hlast
      · rw [ExplicatedFOL.allPredsSatisfy_exists, ExplicatedFOL.allPredsSatisfy_exists]
        refine allPredsSatisfy_joinCandidates Φ hI _ _ _ ?_ ?_
        · rw [ExplicatedFOL.allPredsSatisfy_and, splitThreeAtom,
            ExplicatedFOL.allPredsSatisfy_atom, allPredsSatisfy_renameFree]
          exact ⟨hI 3, hα⟩
        · rw [allPredsSatisfy_renameFree]; exact hβ
      · exact allPredsSatisfy_joinCandidates Φ hI _ _ _ hα hβ

/-! ### Context-aware explication operator and main theorems -/

private def allowTwoLeft {m : ℕ} (allowTwo : Fin m → Bool) (ψ : UnexplicatedFOL D m)
    (v : Fin m) : Bool := allowTwo v && decide (ψ.varOcc v = 0)

private def allowTwoRight {m : ℕ} (allowTwo : Fin m → Bool) (φ : UnexplicatedFOL D m)
    (v : Fin m) : Bool := allowTwo v && decide (φ.varOcc v = 0)

private def explicateAux :
    ∀ {m : ℕ}, (Fin m → Bool) → UnexplicatedFOL D m → ExplicatedFOL D m
  | _, allowTwo, atom P args => explicateAtomAux allowTwo P args
  | _, allowTwo, not φ => ExplicatedFOL.not (explicateAux allowTwo φ)
  | _, allowTwo, and φ ψ =>
      let α := explicateAux (allowTwoLeft allowTwo ψ) φ
      let β := explicateAux (allowTwoRight allowTwo φ) ψ
      let split : Fin _ → Bool := fun v ↦ decide (α.varOcc v + β.varOcc v > capOf (allowTwo v))
      joinCandidates id Function.injective_id split α β
  | _, allowTwo, exists_ φ => ExplicatedFOL.exists_ (explicateAux (Fin.cases true allowTwo) φ)

private theorem explicateAux_props :
    ∀ {m : ℕ} (allowTwo : Fin m → Bool) (φ : UnexplicatedFOL D m),
      (∀ v : Fin m, φ.varOcc v = 0 → (explicateAux allowTwo φ).varOcc v = 0) ∧
      (∀ v : Fin m, (explicateAux allowTwo φ).varOcc v ≤ capOf (allowTwo v)) ∧
      (explicateAux allowTwo φ).IsBoundExplicated ∧
      (explicateAux allowTwo φ).maxArity ≤ max φ.maxArity 3
  | _, allowTwo, atom P args => explicateAtomFuel_props _ allowTwo P args _
  | _, allowTwo, not φ => by
      dsimp only [explicateAux]
      rcases explicateAux_props allowTwo φ with ⟨hz, hle, hbnd, hmax⟩
      refine ⟨fun v hv ↦ ?_, fun v ↦ ?_, ?_, ?_⟩
      · rw [ExplicatedFOL.varOcc_not]; exact hz v hv
      · rw [ExplicatedFOL.varOcc_not]; exact hle v
      · rw [ExplicatedFOL.isBoundExplicated_not]; exact hbnd
      · rw [ExplicatedFOL.maxArity_not, maxArity_not]; exact hmax
  | _, allowTwo, and φ ψ => by
      dsimp only [explicateAux]
      rcases explicateAux_props (allowTwoLeft allowTwo ψ) φ with ⟨hzα, hleα, hbndα, hmaxα⟩
      rcases explicateAux_props (allowTwoRight allowTwo φ) ψ with ⟨hzβ, hleβ, hbndβ, hmaxβ⟩
      set α := explicateAux (allowTwoLeft allowTwo ψ) φ
      set β := explicateAux (allowTwoRight allowTwo φ) ψ
      refine ⟨fun v hv ↦ ?_, fun v ↦ ?_, ?_, ?_⟩
      · rw [varOcc_and] at hv
        have hα := hzα v (by omega); have hβ := hzβ v (by omega)
        rw [varOcc_joinCandidates]
        have hno : ¬ ∃ i : Fin _, id i = v ∧
            decide (α.varOcc i + β.varOcc i > capOf (allowTwo i)) = true := by
          rintro ⟨i, rfl, hi⟩; dsimp only [id_eq] at hα hβ hi
          rw [decide_eq_true_eq, hα, hβ] at hi
          have := capOf_pos (allowTwo i); omega
        simp only [hno, ↓reduceIte, hα, hβ]
      · rw [varOcc_joinCandidates]; split_ifs with hex
        · exact capOf_pos (allowTwo v)
        · have hnot : ¬ (α.varOcc v + β.varOcc v > capOf (allowTwo v)) :=
            fun hgt ↦ hex ⟨v, rfl, decide_eq_true hgt⟩
          omega
      · refine isBoundExplicated_joinCandidates _ _ _ hbndα hbndβ ?_
        intro v hsplit; dsimp only [id_eq] at hsplit ⊢; rw [decide_eq_true_eq] at hsplit
        have hα_le := hleα v; have hβ_le := hleβ v
        have hψ_ne : ψ.varOcc v ≠ 0 := fun h0 ↦ by
          have := hzβ v h0; have := capOf_and_le (allowTwo v) (decide (ψ.varOcc v = 0))
          dsimp only [allowTwoLeft] at hα_le; omega
        have hφ_ne : φ.varOcc v ≠ 0 := fun h0 ↦ by
          have := hzα v h0; have := capOf_and_le (allowTwo v) (decide (φ.varOcc v = 0))
          dsimp only [allowTwoRight] at hβ_le; omega
        have hLf : allowTwoLeft allowTwo ψ v = false := by simp [allowTwoLeft, hψ_ne]
        have hRf : allowTwoRight allowTwo φ v = false := by simp [allowTwoRight, hφ_ne]
        rw [hLf] at hα_le; rw [hRf] at hβ_le; exact ⟨hα_le, hβ_le⟩
      · have h := maxArity_joinCandidates_le id Function.injective_id
          (fun v ↦ decide (α.varOcc v + β.varOcc v > capOf (allowTwo v))) α β
        rw [maxArity_and]; omega
  | _, allowTwo, exists_ φ => by
      dsimp only [explicateAux]
      rcases explicateAux_props (Fin.cases true allowTwo) φ with ⟨hz, hle, hbnd, hmax⟩
      refine ⟨fun v hv ↦ ?_, fun v ↦ ?_, ?_, ?_⟩
      · rw [ExplicatedFOL.varOcc_exists]; exact hz v.succ hv
      · rw [ExplicatedFOL.varOcc_exists]; exact hle v.succ
      · rw [ExplicatedFOL.isBoundExplicated_exists]; exact ⟨hle 0, hbnd⟩
      · rw [ExplicatedFOL.maxArity_exists, maxArity_exists]; exact hmax

private theorem eval_explicateAux :
    ∀ {m : ℕ} (allowTwo : Fin m → Bool) (φ : UnexplicatedFOL D m) (env : Fin m → D),
      (explicateAux allowTwo φ).eval env ↔ φ.eval env
  | _, allowTwo, atom P args, env => eval_explicateAtomFuel _ allowTwo P args _ env
  | _, allowTwo, not φ, env => not_congr (eval_explicateAux allowTwo φ env)
  | _, _, and φ ψ, env =>
      (eval_joinCandidates _ _ _ _ _ env).trans
        (and_congr (eval_explicateAux _ φ env) (eval_explicateAux _ ψ env))
  | _, allowTwo, exists_ φ, env =>
      exists_congr fun t ↦ eval_explicateAux (Fin.cases true allowTwo) φ (Fin.cons t env)

private theorem allPredsSatisfy_explicateAux (Φ : ∀ k, Relation D k → Prop)
    (hI : ∀ r, Φ r (pluridentity D r)) :
    ∀ {m : ℕ} (allowTwo : Fin m → Bool) (φ : UnexplicatedFOL D m),
      φ.AllPredsSatisfy Φ → (explicateAux allowTwo φ).AllPredsSatisfy Φ
  | _, allowTwo, atom P args, hΦ =>
      allPredsSatisfy_explicateAtomFuel Φ hI _ allowTwo P args _ hΦ
  | _, allowTwo, not φ, hΦ => allPredsSatisfy_explicateAux Φ hI allowTwo φ hΦ
  | _, allowTwo, and φ ψ, hΦ =>
      allPredsSatisfy_joinCandidates Φ hI _ _ _
        (allPredsSatisfy_explicateAux Φ hI (allowTwoLeft allowTwo ψ) φ hΦ.1)
        (allPredsSatisfy_explicateAux Φ hI (allowTwoRight allowTwo φ) ψ hΦ.2)
  | _, allowTwo, exists_ φ, hΦ => by
      dsimp only [explicateAux]
      exact allPredsSatisfy_explicateAux Φ hI (Fin.cases true allowTwo) φ hΦ

private theorem bpf_and_aux {m : ℕ} (allowTwo : Fin m → Bool) (φ ψ : UnexplicatedFOL D m)
    (hocc : ∀ v : Fin m, (and φ ψ).varOcc v ≤ capOf (allowTwo v)) :
    (∀ v : Fin m, φ.varOcc v ≤ capOf (allowTwoLeft allowTwo ψ v)) ∧
    (∀ v : Fin m, ψ.varOcc v ≤ capOf (allowTwoRight allowTwo φ v)) ∧
    (∀ v : Fin m,
      decide ((explicateAux (allowTwoLeft allowTwo ψ) φ).varOcc v +
        (explicateAux (allowTwoRight allowTwo φ) ψ).varOcc v > capOf (allowTwo v)) = false) := by
  refine ⟨fun v ↦ bpf_side_cap (hocc v),
    fun v ↦ bpf_side_cap (by have := hocc v; rw [varOcc_and] at this; omega), fun v ↦ ?_⟩
  rw [decide_eq_false_iff_not]
  have hv := hocc v; rw [varOcc_and] at hv
  rcases explicateAux_props (allowTwoLeft allowTwo ψ) φ with ⟨hzα, hleα, _, _⟩
  rcases explicateAux_props (allowTwoRight allowTwo φ) ψ with ⟨hzβ, hleβ, _, _⟩
  have hα_le := hleα v; have hβ_le := hleβ v
  by_cases hψ : ψ.varOcc v = 0
  · have hβ0 := hzβ v hψ
    have hL : allowTwoLeft allowTwo ψ v = allowTwo v := by simp [allowTwoLeft, hψ]
    rw [hL] at hα_le; omega
  · by_cases hφ : φ.varOcc v = 0
    · have hα0 := hzα v hφ
      have hR : allowTwoRight allowTwo φ v = allowTwo v := by simp [allowTwoRight, hφ]
      rw [hR] at hβ_le; omega
    · have hL : allowTwoLeft allowTwo ψ v = false := by simp [allowTwoLeft, hψ]
      have hR : allowTwoRight allowTwo φ v = false := by simp [allowTwoRight, hφ]
      rw [hL] at hα_le; rw [hR] at hβ_le; dsimp only [capOf] at hα_le hβ_le
      cases h : allowTwo v <;> rw [h] at hv <;> dsimp only [capOf] at hv ⊢ <;> omega

private theorem bpf_explicateAux :
    ∀ {m : ℕ} (allowTwo : Fin m → Bool) (φ : UnexplicatedFOL D m),
      φ.IsBoundBranchPointFree →
      (∀ v : Fin m, φ.varOcc v ≤ capOf (allowTwo v)) →
      (explicateAux allowTwo φ).triadCount = φ.triadCount ∧
      (φ.maxArity ≤ 2 → (explicateAux allowTwo φ).maxArity ≤ 2)
  | _, allowTwo, atom P args, _, hocc =>
      bpf_explicateAtomFuel _ allowTwo P args _ hocc
  | _, allowTwo, not φ, hb, hocc => by
      dsimp only [explicateAux]
      rw [ExplicatedFOL.triadCount_not, triadCount_not, ExplicatedFOL.maxArity_not]
      exact bpf_explicateAux allowTwo φ hb hocc
  | _, allowTwo, and φ ψ, hb, hocc => by
      dsimp only [explicateAux]
      rcases bpf_and_aux allowTwo φ ψ hocc with ⟨hoccL, hoccR, hfalse⟩
      have hφ := bpf_explicateAux (allowTwoLeft allowTwo ψ) φ hb.1 hoccL
      have hψ := bpf_explicateAux (allowTwoRight allowTwo φ) ψ hb.2 hoccR
      rw [joinCandidates_of_forall_false _ _ _ _ _ hfalse, ExplicatedFOL.triadCount_and,
        triadCount_and, ExplicatedFOL.maxArity_and, maxArity_and, max_le_iff, max_le_iff]
      exact ⟨by rw [hφ.1, hψ.1], fun h ↦ ⟨hφ.2 h.1, hψ.2 h.2⟩⟩
  | _, allowTwo, exists_ φ, hb, hocc => by
      dsimp only [explicateAux]
      rw [ExplicatedFOL.triadCount_exists, triadCount_exists, ExplicatedFOL.maxArity_exists]
      exact bpf_explicateAux (Fin.cases true allowTwo) φ hb.2 (Fin.cases hb.1 hocc)

/-- Constructively translates an arbitrary `UnexplicatedFOL` formula into a logically equivalent
`ExplicatedFOL` formula by replacing genuine branch points (`≥ 3` occurrences of a bound variable
or `≥ 2` occurrences of a free variable) with teridentities `I_3` and two-place bound
self-identifications with binidentities `I_2`. -/
def explicate : ∀ {n : ℕ}, UnexplicatedFOL D n → ExplicatedFOL D n
  | _, φ => explicateAux (fun _ ↦ false) φ

/-- Every formula produced by `UnexplicatedFOL.explicate` satisfies the syntactic explication
condition `ExplicatedFOL.IsExplicated`. -/
theorem isExplicated_explicate {n : ℕ} (φ : UnexplicatedFOL D n) :
    φ.explicate.IsExplicated := by
  rcases explicateAux_props (fun _ ↦ false) φ with ⟨_, hle, hbnd, _⟩
  exact ⟨hbnd, hle⟩

/-- `UnexplicatedFOL.explicate` preserves semantic evaluation on every assignment `Fin n → D`. -/
theorem eval_explicate {n : ℕ} (φ : UnexplicatedFOL D n) :
    φ.explicate.eval = φ.eval := by
  ext env
  exact eval_explicateAux (fun _ ↦ false) φ env

/-- `UnexplicatedFOL.explicate` increases maximum atomic arity to at most `max φ.maxArity 3`. -/
theorem maxArity_explicate_le {n : ℕ} (φ : UnexplicatedFOL D n) :
    φ.explicate.maxArity ≤ max φ.maxArity 3 := by
  exact (explicateAux_props (fun _ ↦ false) φ).2.2.2

/-- `UnexplicatedFOL.explicate` introduces no atomic predicates other than pluridentities `I_r`. -/
theorem allPredsSatisfy_explicate {n : ℕ} (φ : UnexplicatedFOL D n)
    (Φ : ∀ k, Relation D k → Prop) (hI : ∀ r, Φ r (pluridentity D r))
    (hΦ : φ.AllPredsSatisfy Φ) : φ.explicate.AllPredsSatisfy Φ := by
  exact allPredsSatisfy_explicateAux Φ hI (fun _ ↦ false) φ hΦ

/-- When `φ` has no bound variable with `≥ 3` occurrences and no free variable with `≥ 2`
occurrences (`φ.IsBranchPointFree`), `UnexplicatedFOL.explicate` introduces zero teridentities and
preserves `triadCount`. -/
theorem triadCount_explicate_of_isBranchPointFree {n : ℕ} (φ : UnexplicatedFOL D n)
    (hbpf : φ.IsBranchPointFree) :
    φ.explicate.triadCount = φ.triadCount := by
  exact (bpf_explicateAux (fun _ ↦ false) φ hbpf.1 hbpf.2).1

/-- When `φ` is branch-point-free and all atomic predicates in `φ` have arity at most `2`,
`φ.explicate` also has maximum atomic arity at most `2`. -/
theorem maxArity_explicate_le_two_of_isBranchPointFree {n : ℕ} (φ : UnexplicatedFOL D n)
    (hbpf : φ.IsBranchPointFree) (hmax : φ.maxArity ≤ 2) :
    φ.explicate.maxArity ≤ 2 := by
  exact (bpf_explicateAux (fun _ ↦ false) φ hbpf.1 hbpf.2).2 hmax

/-- Every unrestricted first-order formula `φ : UnexplicatedFOL D n` admits a logically equivalent
explicated formula `ψ : ExplicatedFOL D n` of arity at most `max φ.maxArity 3` whose atomic
predicates belong to any predicate class containing all pluridentities and all atoms of `φ`. -/
theorem exists_explicated {n : ℕ} (φ : UnexplicatedFOL D n) :
    ∃ ψ : ExplicatedFOL D n,
      ψ.IsExplicated ∧
      ψ.eval = φ.eval ∧
      ψ.maxArity ≤ max φ.maxArity 3 ∧
      ∀ (Φ : ∀ k, Relation D k → Prop),
        (∀ r, Φ r (pluridentity D r)) → φ.AllPredsSatisfy Φ → ψ.AllPredsSatisfy Φ := by
  exact ⟨φ.explicate, φ.isExplicated_explicate, φ.eval_explicate, φ.maxArity_explicate_le,
    φ.allPredsSatisfy_explicate⟩

end UnexplicatedFOL

end Papers.arxiv_2406_14058
