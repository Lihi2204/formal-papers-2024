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

public import Papers.arxiv_2406_14058.PositiveReduction
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Explicated First-Order Logic, Partitioned Normal Forms, and Disconnected Relations

This module formalizes Sections 7 and 8 of Sergiy Koshkin's
*"Is Peirce's reduction thesis gerrymandered?"* (`arXiv:2406.14058v1`), together with general
ternarity from Section 9:

1. **Explicated first-order formulas (`ExplicatedFOL`, `ExplicatedFOL.IsExplicated`,
   `ExplicatedFOL.IsExistentialAndOr`)**: deep embedding of first-order logic over arbitrary
   predicates using `∃, ∧, ¬` (and derived `∨, ∀`, plus the negation-free `∃, ∧, ∨` fragment
   `IsExistentialAndOr`) in which self-identifications inside atoms are excluded
   (`Function.Injective args`), each free variable occurs at most once (`varOcc v ≤ 1`), and each
   bound variable occurs at most twice (`varOcc 0 ≤ 2`).
2. **Partitioned Disjunctive and Conjunctive Forms (`PartitionedFOL`, `IsInPDF`, `IsInPCF`)**:
   semantic normal forms `\eqref{oranddec}` and `\eqref{distrib}` over nontrivial bipartitions,
   constructive conversion of every disconnected formula to PDF and PCF
   (`PartitionedFOL.exists_pdf`, `PartitionedFOL.exists_pcf`), and the two-disjunct
   distributivity equivalence `pdf_to_pcf_two` (`\eqref{distrib}`).
3. **Disconnected relations (`IsDisconnectedRelation`)**: equivalence with PDF/PCF existence and
   inclusion of multiplicatively and additively degenerate relations.

## Main declarations

- `Papers.arxiv_2406_14058.ExplicatedFOL`: deep-embedded first-order formulas over `D`.
- `Papers.arxiv_2406_14058.ExplicatedFOL.IsExplicated`: syntactic explication condition.
- `Papers.arxiv_2406_14058.ExplicatedFOL.IsExistentialAndOr`: negation-free `∃, ∧, ∨` fragment.
- `Papers.arxiv_2406_14058.IsGenerallyReducibleTo`: general explicated representability.
- `Papers.arxiv_2406_14058.generalTernarity`: minimal triad count `ter(R)` over all explicated
  subtrivalent representations.
- `Papers.arxiv_2406_14058.IsInPDF`, `Papers.arxiv_2406_14058.IsInPCF`: partitioned disjunctive
  and conjunctive normal forms.
- `Papers.arxiv_2406_14058.IsDisconnectedRelation`: disconnected relations.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 5 (`\label{PRT+}`, Definition 1): `ExplicatedFOL.IsExplicated`.
  - Section 7 (`\label{neg}`, Definition 4): `ExplicatedFOL`, `PartitionedFOL`,
    `IsDisconnectedRelation`, `IsDegenerate.isDisconnectedRelation`,
    `IsAdditivelyDegenerate.isDisconnectedRelation`.
  - Section 8 (`\label{IPRTGen}`, Definition 5, `\eqref{oranddec}`, `\eqref{distrib}`):
    `ExplicatedFOL.IsExistentialAndOr`, `IsGenerallyReducibleTo`, `IsInPDF`, `IsInPCF`,
    `pdf_to_pcf_two`, `isInPDF_iff_isInPCF`, `PartitionedFOL.exists_pdf`,
    `PartitionedFOL.exists_pcf`, `IsDisconnectedRelation.exists_isInPDF`,
    `isDisconnectedRelation_of_isInPDF`.
  - Section 9: `ExplicatedFOL.triadCount`, `ExplicatedFOL.IsSubtrivalent`,
    `generalTernarity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_14058

universe u

/-! ### Explicated first-order logic with `∃, ∧, ¬` -/

/-- Deep-embedded first-order formulas with `m` free variables over arbitrary relations on `D`,
built from atomic predicates with distinct argument places (`Function.Injective args`), negation
`not`, conjunction `and`, and existential quantification `exists_`. -/
inductive ExplicatedFOL (D : Type u) : ℕ → Type (u + 1)
  | atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) (hinj : Function.Injective args) :
      ExplicatedFOL D m
  | not {m : ℕ} (φ : ExplicatedFOL D m) : ExplicatedFOL D m
  | and {m : ℕ} (φ ψ : ExplicatedFOL D m) : ExplicatedFOL D m
  | exists_ {m : ℕ} (φ : ExplicatedFOL D (m + 1)) : ExplicatedFOL D m

namespace ExplicatedFOL

variable {D : Type u}

/-- Semantic evaluation of an `ExplicatedFOL` formula under a variable assignment `Fin m → D`. -/
def eval {m : ℕ} : ExplicatedFOL D m → (Fin m → D) → Prop
  | atom P args _, env => P (fun i ↦ env (args i))
  | not φ, env => ¬ φ.eval env
  | and φ ψ, env => φ.eval env ∧ ψ.eval env
  | exists_ φ, env => ∃ t : D, φ.eval (Fin.cons t env)

/-- Derived disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def or {m : ℕ} (φ ψ : ExplicatedFOL D m) : ExplicatedFOL D m :=
  not (and (not φ) (not ψ))

/-- Derived universal quantification `∀ t, φ := ¬ ∃ t, ¬ φ`. -/
def forall_ {m : ℕ} (φ : ExplicatedFOL D (m + 1)) : ExplicatedFOL D m :=
  not (exists_ (not φ))

@[simp]
theorem eval_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m)
    (hinj : Function.Injective args) (env : Fin m → D) :
    (atom P args hinj).eval env ↔ P (fun i ↦ env (args i)) :=
  Iff.rfl

@[simp]
theorem eval_not {m : ℕ} (φ : ExplicatedFOL D m) (env : Fin m → D) :
    (not φ).eval env ↔ ¬ φ.eval env :=
  Iff.rfl

@[simp]
theorem eval_and {m : ℕ} (φ ψ : ExplicatedFOL D m) (env : Fin m → D) :
    (and φ ψ).eval env ↔ φ.eval env ∧ ψ.eval env :=
  Iff.rfl

@[simp]
theorem eval_exists {m : ℕ} (φ : ExplicatedFOL D (m + 1)) (env : Fin m → D) :
    (exists_ φ).eval env ↔ ∃ t : D, φ.eval (Fin.cons t env) :=
  Iff.rfl

@[simp]
theorem eval_or {m : ℕ} (φ ψ : ExplicatedFOL D m) (env : Fin m → D) :
    (or φ ψ).eval env ↔ φ.eval env ∨ ψ.eval env := by
  simp only [or, eval_not, eval_and]
  tauto

@[simp]
theorem eval_forall {m : ℕ} (φ : ExplicatedFOL D (m + 1)) (env : Fin m → D) :
    (forall_ φ).eval env ↔ ∀ t : D, φ.eval (Fin.cons t env) := by
  simp only [forall_, eval_not, eval_exists, not_exists, not_not]

/-- Number of atomic occurrences of free variable `v : Fin m` in `φ`. -/
def varOcc {m : ℕ} : ExplicatedFOL D m → Fin m → ℕ
  | atom _ args _, v => (Finset.univ.filter (fun i ↦ args i = v)).card
  | not φ, v => φ.varOcc v
  | and φ ψ, v => φ.varOcc v + ψ.varOcc v
  | exists_ φ, v => φ.varOcc v.succ

@[simp]
theorem varOcc_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m)
    (hinj : Function.Injective args) (v : Fin m) :
    (atom P args hinj).varOcc v = (Finset.univ.filter (fun i ↦ args i = v)).card :=
  rfl

@[simp]
theorem varOcc_not {m : ℕ} (φ : ExplicatedFOL D m) (v : Fin m) :
    (not φ).varOcc v = φ.varOcc v :=
  rfl

@[simp]
theorem varOcc_and {m : ℕ} (φ ψ : ExplicatedFOL D m) (v : Fin m) :
    (and φ ψ).varOcc v = φ.varOcc v + ψ.varOcc v :=
  rfl

@[simp]
theorem varOcc_or {m : ℕ} (φ ψ : ExplicatedFOL D m) (v : Fin m) :
    (or φ ψ).varOcc v = φ.varOcc v + ψ.varOcc v :=
  rfl

@[simp]
theorem varOcc_exists {m : ℕ} (φ : ExplicatedFOL D (m + 1)) (v : Fin m) :
    (exists_ φ).varOcc v = φ.varOcc v.succ :=
  rfl

/-- Every bound variable introduced by `exists_` occurs at most twice inside its scope. -/
def IsBoundExplicated {m : ℕ} : ExplicatedFOL D m → Prop
  | atom _ _ _ => True
  | not φ => φ.IsBoundExplicated
  | and φ ψ => φ.IsBoundExplicated ∧ ψ.IsBoundExplicated
  | exists_ φ => φ.varOcc 0 ≤ 2 ∧ φ.IsBoundExplicated

@[simp]
theorem isBoundExplicated_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m)
    (hinj : Function.Injective args) : (atom P args hinj).IsBoundExplicated :=
  trivial

@[simp]
theorem isBoundExplicated_not {m : ℕ} (φ : ExplicatedFOL D m) :
    (not φ).IsBoundExplicated ↔ φ.IsBoundExplicated :=
  Iff.rfl

@[simp]
theorem isBoundExplicated_and {m : ℕ} (φ ψ : ExplicatedFOL D m) :
    (and φ ψ).IsBoundExplicated ↔ φ.IsBoundExplicated ∧ ψ.IsBoundExplicated :=
  Iff.rfl

@[simp]
theorem isBoundExplicated_or {m : ℕ} (φ ψ : ExplicatedFOL D m) :
    (or φ ψ).IsBoundExplicated ↔ φ.IsBoundExplicated ∧ ψ.IsBoundExplicated :=
  Iff.rfl

@[simp]
theorem isBoundExplicated_exists {m : ℕ} (φ : ExplicatedFOL D (m + 1)) :
    (exists_ φ).IsBoundExplicated ↔ φ.varOcc 0 ≤ 2 ∧ φ.IsBoundExplicated :=
  Iff.rfl

/-- Syntactic explication condition: every bound variable occurs in at most two places and every
free variable occurs in at most one place across the formula. -/
def IsExplicated {m : ℕ} (φ : ExplicatedFOL D m) : Prop :=
  φ.IsBoundExplicated ∧ ∀ v : Fin m, φ.varOcc v ≤ 1

/-- Maximum predicate arity occurring in `φ`. -/
def maxArity {m : ℕ} : ExplicatedFOL D m → ℕ
  | @atom _ _ k _ _ _ => k
  | not φ => φ.maxArity
  | and φ ψ => max φ.maxArity ψ.maxArity
  | exists_ φ => φ.maxArity

@[simp]
theorem maxArity_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m)
    (hinj : Function.Injective args) : (atom P args hinj).maxArity = k :=
  rfl

@[simp]
theorem maxArity_not {m : ℕ} (φ : ExplicatedFOL D m) : (not φ).maxArity = φ.maxArity :=
  rfl

@[simp]
theorem maxArity_and {m : ℕ} (φ ψ : ExplicatedFOL D m) :
    (and φ ψ).maxArity = max φ.maxArity ψ.maxArity :=
  rfl

@[simp]
theorem maxArity_or {m : ℕ} (φ ψ : ExplicatedFOL D m) :
    (or φ ψ).maxArity = max φ.maxArity ψ.maxArity :=
  rfl

@[simp]
theorem maxArity_exists {m : ℕ} (φ : ExplicatedFOL D (m + 1)) :
    (exists_ φ).maxArity = φ.maxArity :=
  rfl

/-- Number of triadic (`arity = 3`) predicate occurrences in `φ`. -/
def triadCount {m : ℕ} : ExplicatedFOL D m → ℕ
  | @atom _ _ k _ _ _ => if k = 3 then 1 else 0
  | not φ => φ.triadCount
  | and φ ψ => φ.triadCount + ψ.triadCount
  | exists_ φ => φ.triadCount

@[simp]
theorem triadCount_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m)
    (hinj : Function.Injective args) :
    (atom P args hinj).triadCount = if k = 3 then 1 else 0 :=
  rfl

@[simp]
theorem triadCount_not {m : ℕ} (φ : ExplicatedFOL D m) : (not φ).triadCount = φ.triadCount :=
  rfl

@[simp]
theorem triadCount_and {m : ℕ} (φ ψ : ExplicatedFOL D m) :
    (and φ ψ).triadCount = φ.triadCount + ψ.triadCount :=
  rfl

@[simp]
theorem triadCount_or {m : ℕ} (φ ψ : ExplicatedFOL D m) :
    (or φ ψ).triadCount = φ.triadCount + ψ.triadCount :=
  rfl

@[simp]
theorem triadCount_exists {m : ℕ} (φ : ExplicatedFOL D (m + 1)) :
    (exists_ φ).triadCount = φ.triadCount :=
  rfl

/-- An `ExplicatedFOL` formula is *subtrivalent* if all its atomic predicates have arity at most
`3`. -/
def IsSubtrivalent {m : ℕ} (φ : ExplicatedFOL D m) : Prop :=
  φ.maxArity ≤ 3

theorem isSubtrivalent_def {m : ℕ} (φ : ExplicatedFOL D m) :
    φ.IsSubtrivalent ↔ φ.maxArity ≤ 3 :=
  Iff.rfl

@[simp]
theorem isSubtrivalent_iff {m : ℕ} (φ : ExplicatedFOL D m) :
    φ.IsSubtrivalent ↔ φ.maxArity ≤ 3 :=
  Iff.rfl

/-- The negation-free existential-conjunctive-disjunctive fragment (`∃, ∧, ∨`) of
`ExplicatedFOL`, generated inductively by atomic formulas, conjunction `and`, derived disjunction
`or`, and existential quantification `exists_`. -/
inductive IsExistentialAndOr : ∀ {m : ℕ}, ExplicatedFOL D m → Prop
  | atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m) (hinj : Function.Injective args) :
      IsExistentialAndOr (atom P args hinj)
  | and {m : ℕ} {φ ψ : ExplicatedFOL D m} :
      IsExistentialAndOr φ → IsExistentialAndOr ψ → IsExistentialAndOr (and φ ψ)
  | or {m : ℕ} {φ ψ : ExplicatedFOL D m} :
      IsExistentialAndOr φ → IsExistentialAndOr ψ → IsExistentialAndOr (or φ ψ)
  | exists_ {m : ℕ} {φ : ExplicatedFOL D (m + 1)} :
      IsExistentialAndOr φ → IsExistentialAndOr (exists_ φ)

end ExplicatedFOL

/-- An `n`-ary relation `R` is *generally reducible* to predicates of arity at most `k` if it is
represented by an explicated first-order formula whose atomic predicates all have arity `≤ k`. -/
def IsGenerallyReducibleTo {D : Type u} {n : ℕ} (R : Relation D n) (k : ℕ) : Prop :=
  ∃ φ : ExplicatedFOL D n, φ.IsExplicated ∧ φ.maxArity ≤ k ∧ φ.eval = R

/-- General ternarity `ter(R)`: the minimal number of triads in any subtrivalent explicated
first-order representation of `R`. -/
noncomputable def generalTernarity {D : Type u} {n : ℕ} (R : Relation D n) : ℕ :=
  sInf {t : ℕ | ∃ φ : ExplicatedFOL D n,
    φ.IsExplicated ∧ φ.IsSubtrivalent ∧ φ.eval = R ∧ φ.triadCount = t}

theorem generalTernarity_def {D : Type u} {n : ℕ} (R : Relation D n) :
    generalTernarity R =
      sInf {t : ℕ | ∃ φ : ExplicatedFOL D n,
        φ.IsExplicated ∧ φ.IsSubtrivalent ∧ φ.eval = R ∧ φ.triadCount = t} :=
  rfl

/-! ### Partitioned formulas, PDF, PCF, and disconnected relations -/

/-- A first-order formula whose free and bound variables are partitioned into a left cluster
`Fin mL` and a right cluster `Fin mR` with no atomic predicate mixing variables from the two
clusters. -/
inductive PartitionedFOL (D : Type u) : ℕ → ℕ → Type (u + 1)
  | atomL {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mL) : PartitionedFOL D mL mR
  | atomR {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mR) : PartitionedFOL D mL mR
  | not {mL mR : ℕ} (φ : PartitionedFOL D mL mR) : PartitionedFOL D mL mR
  | and {mL mR : ℕ} (φ ψ : PartitionedFOL D mL mR) : PartitionedFOL D mL mR
  | existsL {mL mR : ℕ} (φ : PartitionedFOL D (mL + 1) mR) : PartitionedFOL D mL mR
  | existsR {mL mR : ℕ} (φ : PartitionedFOL D mL (mR + 1)) : PartitionedFOL D mL mR

namespace PartitionedFOL

variable {D : Type u}

/-- Semantic evaluation of a partitioned formula on left and right variable assignments. -/
def eval {mL mR : ℕ} : PartitionedFOL D mL mR → (Fin mL → D) → (Fin mR → D) → Prop
  | atomL P args, xL, _ => P (fun i ↦ xL (args i))
  | atomR P args, _, xR => P (fun i ↦ xR (args i))
  | not φ, xL, xR => ¬ φ.eval xL xR
  | and φ ψ, xL, xR => φ.eval xL xR ∧ ψ.eval xL xR
  | existsL φ, xL, xR => ∃ t : D, φ.eval (Fin.cons t xL) xR
  | existsR φ, xL, xR => ∃ t : D, φ.eval xL (Fin.cons t xR)

@[simp]
theorem eval_atomL {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mL)
    (xL : Fin mL → D) (xR : Fin mR → D) :
    (atomL P args : PartitionedFOL D mL mR).eval xL xR ↔ P (fun i ↦ xL (args i)) :=
  Iff.rfl

@[simp]
theorem eval_atomR {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mR)
    (xL : Fin mL → D) (xR : Fin mR → D) :
    (atomR P args : PartitionedFOL D mL mR).eval xL xR ↔ P (fun i ↦ xR (args i)) :=
  Iff.rfl

@[simp]
theorem eval_not {mL mR : ℕ} (φ : PartitionedFOL D mL mR) (xL : Fin mL → D) (xR : Fin mR → D) :
    (not φ).eval xL xR ↔ ¬ φ.eval xL xR :=
  Iff.rfl

@[simp]
theorem eval_and {mL mR : ℕ} (φ ψ : PartitionedFOL D mL mR)
    (xL : Fin mL → D) (xR : Fin mR → D) :
    (and φ ψ).eval xL xR ↔ φ.eval xL xR ∧ ψ.eval xL xR :=
  Iff.rfl

@[simp]
theorem eval_existsL {mL mR : ℕ} (φ : PartitionedFOL D (mL + 1) mR)
    (xL : Fin mL → D) (xR : Fin mR → D) :
    (existsL φ).eval xL xR ↔ ∃ t : D, φ.eval (Fin.cons t xL) xR :=
  Iff.rfl

@[simp]
theorem eval_existsR {mL mR : ℕ} (φ : PartitionedFOL D mL (mR + 1))
    (xL : Fin mL → D) (xR : Fin mR → D) :
    (existsR φ).eval xL xR ↔ ∃ t : D, φ.eval xL (Fin.cons t xR) :=
  Iff.rfl

private theorem forall_fin_or_iff_exists_bool {k : ℕ} (A B : Fin k → Prop) :
    (∀ i : Fin k, A i ∨ B i) ↔
      ∃ s : Fin k → Bool, (∀ i : Fin k, s i = true → A i) ∧ (∀ i : Fin k, s i = false → B i) := by
  classical
  constructor
  · intro h
    refine ⟨fun i ↦ decide (A i), fun i hi ↦ of_decide_eq_true hi, fun i hi ↦ ?_⟩
    exact (h i).resolve_left (of_decide_eq_false hi)
  · rintro ⟨s, hA, hB⟩ i
    cases hs : s i with
    | true => exact Or.inl (hA i hs)
    | false => exact Or.inr (hB i hs)

/-- **Partitioned Disjunctive Form Theorem**: every partitioned first-order formula is equivalent
to a finite disjunction of conjunctions of left-cluster and right-cluster predicates. -/
theorem exists_pdf {mL mR : ℕ} (φ : PartitionedFOL D mL mR) :
    ∃ (k : ℕ) (P : Fin k → (Fin mL → D) → Prop) (Q : Fin k → (Fin mR → D) → Prop),
      ∀ (xL : Fin mL → D) (xR : Fin mR → D), φ.eval xL xR ↔ ∃ i : Fin k, P i xL ∧ Q i xR := by
  induction φ with
  | atomL P args =>
    refine ⟨1, fun _ xL ↦ P (fun i ↦ xL (args i)), fun _ _ ↦ True, fun xL xR ↦ ?_⟩
    simp
  | atomR P args =>
    refine ⟨1, fun _ _ ↦ True, fun _ xR ↦ P (fun i ↦ xR (args i)), fun xL xR ↦ ?_⟩
    simp
  | not φ ih =>
    obtain ⟨k, P, Q, hPQ⟩ := ih
    let e : Fin (2 ^ k) ≃ (Fin k → Bool) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨2 ^ k,
      fun idx xL ↦ ∀ i : Fin k, e idx i = true → ¬ P i xL,
      fun idx xR ↦ ∀ i : Fin k, e idx i = false → ¬ Q i xR,
      fun xL xR ↦ ?_⟩
    simp only [eval_not, hPQ, not_exists, not_and_or, forall_fin_or_iff_exists_bool]
    constructor
    · rintro ⟨s, hL, hR⟩
      refine ⟨e.symm s, ?_, ?_⟩
      · intro i hi; rw [e.apply_symm_apply] at hi; exact hL i hi
      · intro i hi; rw [e.apply_symm_apply] at hi; exact hR i hi
    · rintro ⟨idx, hL, hR⟩
      exact ⟨e idx, hL, hR⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨k₁, P₁, Q₁, h₁⟩ := ihφ
    obtain ⟨k₂, P₂, Q₂, h₂⟩ := ihψ
    let e : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨k₁ * k₂,
      fun idx xL ↦ P₁ (e idx).1 xL ∧ P₂ (e idx).2 xL,
      fun idx xR ↦ Q₁ (e idx).1 xR ∧ Q₂ (e idx).2 xR,
      fun xL xR ↦ ?_⟩
    simp only [eval_and, h₁, h₂]
    constructor
    · rintro ⟨⟨i, hPi, hQi⟩, ⟨j, hPj, hQj⟩⟩
      refine ⟨e.symm (i, j), ?_, ?_⟩
      · rw [e.apply_symm_apply]; exact ⟨hPi, hPj⟩
      · rw [e.apply_symm_apply]; exact ⟨hQi, hQj⟩
    · rintro ⟨idx, ⟨hPi, hPj⟩, ⟨hQi, hQj⟩⟩
      exact ⟨⟨(e idx).1, hPi, hQi⟩, ⟨(e idx).2, hPj, hQj⟩⟩
  | existsL φ ih =>
    obtain ⟨k, P, Q, hPQ⟩ := ih
    refine ⟨k, fun i xL ↦ ∃ t : D, P i (Fin.cons t xL), Q, fun xL xR ↦ ?_⟩
    simp only [eval_existsL, hPQ]
    constructor
    · rintro ⟨t, i, hP, hQ⟩; exact ⟨i, ⟨t, hP⟩, hQ⟩
    · rintro ⟨i, ⟨t, hP⟩, hQ⟩; exact ⟨t, i, hP, hQ⟩
  | existsR φ ih =>
    obtain ⟨k, P, Q, hPQ⟩ := ih
    refine ⟨k, P, fun i xR ↦ ∃ t : D, Q i (Fin.cons t xR), fun xL xR ↦ ?_⟩
    simp only [eval_existsR, hPQ]
    constructor
    · rintro ⟨t, i, hP, hQ⟩; exact ⟨i, hP, ⟨t, hQ⟩⟩
    · rintro ⟨i, hP, ⟨t, hQ⟩⟩; exact ⟨t, i, hP, hQ⟩

/-- **Partitioned Conjunctive Form Theorem**: every partitioned first-order formula is also
equivalent to a finite conjunction of disjunctions over the same partition. -/
theorem exists_pcf {mL mR : ℕ} (φ : PartitionedFOL D mL mR) :
    ∃ (k : ℕ) (P : Fin k → (Fin mL → D) → Prop) (Q : Fin k → (Fin mR → D) → Prop),
      ∀ (xL : Fin mL → D) (xR : Fin mR → D), φ.eval xL xR ↔ ∀ i : Fin k, P i xL ∨ Q i xR := by
  obtain ⟨k, A, B, hAB⟩ := (not φ).exists_pdf
  refine ⟨k, fun i xL ↦ ¬ A i xL, fun i xR ↦ ¬ B i xR, fun xL xR ↦ ?_⟩
  have h : ¬ φ.eval xL xR ↔ ∃ i : Fin k, A i xL ∧ B i xR := hAB xL xR
  constructor
  · intro hφ i
    by_contra hnot
    push Not at hnot
    exact h.mpr ⟨i, hnot⟩ hφ
  · intro hall
    by_contra hnotφ
    obtain ⟨i, hA, hB⟩ := h.mp hnotφ
    rcases hall i with hnA | hnB
    · exact hnA hA
    · exact hnB hB

/-- Number of left-cluster atomic occurrences of left variable `v : Fin mL` in `φ`. -/
def varOccL {mL mR : ℕ} : PartitionedFOL D mL mR → Fin mL → ℕ
  | atomL _ args, v => (Finset.univ.filter (fun i ↦ args i = v)).card
  | atomR _ _, _ => 0
  | not φ, v => φ.varOccL v
  | and φ ψ, v => φ.varOccL v + ψ.varOccL v
  | existsL φ, v => φ.varOccL v.succ
  | existsR φ, v => φ.varOccL v

@[simp]
theorem varOccL_atomL {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mL) (v : Fin mL) :
    (atomL P args : PartitionedFOL D mL mR).varOccL v =
      (Finset.univ.filter (fun i ↦ args i = v)).card :=
  rfl

@[simp]
theorem varOccL_atomR {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mR) (v : Fin mL) :
    (atomR P args : PartitionedFOL D mL mR).varOccL v = 0 :=
  rfl

@[simp]
theorem varOccL_not {mL mR : ℕ} (φ : PartitionedFOL D mL mR) (v : Fin mL) :
    (not φ).varOccL v = φ.varOccL v :=
  rfl

@[simp]
theorem varOccL_and {mL mR : ℕ} (φ ψ : PartitionedFOL D mL mR) (v : Fin mL) :
    (and φ ψ).varOccL v = φ.varOccL v + ψ.varOccL v :=
  rfl

@[simp]
theorem varOccL_existsL {mL mR : ℕ} (φ : PartitionedFOL D (mL + 1) mR) (v : Fin mL) :
    (existsL φ).varOccL v = φ.varOccL v.succ :=
  rfl

@[simp]
theorem varOccL_existsR {mL mR : ℕ} (φ : PartitionedFOL D mL (mR + 1)) (v : Fin mL) :
    (existsR φ).varOccL v = φ.varOccL v :=
  rfl

/-- Syntactic explication and subdyadic arity invariant on the left cluster of a `PartitionedFOL`
formula: every left atomic predicate has arity at most `2` with injective variable arguments, and
every left existentially bound variable occurs in at most `2` places inside its scope. -/
def IsLeftSubdyadicBound {mL mR : ℕ} : PartitionedFOL D mL mR → Prop
  | @atomL _ _ _ k _ args => k ≤ 2 ∧ Function.Injective args
  | atomR _ _ => True
  | not φ => φ.IsLeftSubdyadicBound
  | and φ ψ => φ.IsLeftSubdyadicBound ∧ ψ.IsLeftSubdyadicBound
  | existsL φ => φ.varOccL 0 ≤ 2 ∧ φ.IsLeftSubdyadicBound
  | existsR φ => φ.IsLeftSubdyadicBound

@[simp]
theorem isLeftSubdyadicBound_atomL {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mL) :
    (atomL P args : PartitionedFOL D mL mR).IsLeftSubdyadicBound ↔
      k ≤ 2 ∧ Function.Injective args :=
  Iff.rfl

@[simp]
theorem isLeftSubdyadicBound_atomR {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mR) :
    (atomR P args : PartitionedFOL D mL mR).IsLeftSubdyadicBound :=
  trivial

@[simp]
theorem isLeftSubdyadicBound_not {mL mR : ℕ} (φ : PartitionedFOL D mL mR) :
    (not φ).IsLeftSubdyadicBound ↔ φ.IsLeftSubdyadicBound :=
  Iff.rfl

@[simp]
theorem isLeftSubdyadicBound_and {mL mR : ℕ} (φ ψ : PartitionedFOL D mL mR) :
    (and φ ψ).IsLeftSubdyadicBound ↔ φ.IsLeftSubdyadicBound ∧ ψ.IsLeftSubdyadicBound :=
  Iff.rfl

@[simp]
theorem isLeftSubdyadicBound_existsL {mL mR : ℕ} (φ : PartitionedFOL D (mL + 1) mR) :
    (existsL φ).IsLeftSubdyadicBound ↔ φ.varOccL 0 ≤ 2 ∧ φ.IsLeftSubdyadicBound :=
  Iff.rfl

@[simp]
theorem isLeftSubdyadicBound_existsR {mL mR : ℕ} (φ : PartitionedFOL D mL (mR + 1)) :
    (existsR φ).IsLeftSubdyadicBound ↔ φ.IsLeftSubdyadicBound :=
  Iff.rfl

end PartitionedFOL

/-- Partitioned Disjunctive Form (PDF) representation of an `n`-ary relation `R` over a nontrivial
bipartition `bp`: `R(x) ↔ ∃ i : Fin k, P i (x|_L) ∧ Q i (x|_R)`. -/
def IsInPDF {D : Type u} {n : ℕ} (R : Relation D n) (bp : NontrivialBipartition n) : Prop :=
  ∃ (k : ℕ) (P : Fin k → (bp.left → D) → Prop) (Q : Fin k → (bp.right → D) → Prop),
    ∀ x : Fin n → D, R x ↔ ∃ i : Fin k, P i (fun a ↦ x a.1) ∧ Q i (fun b ↦ x b.1)

/-- Partitioned Conjunctive Form (PCF) representation of an `n`-ary relation `R` over a nontrivial
bipartition `bp`: `R(x) ↔ ∀ i : Fin k, P i (x|_L) ∨ Q i (x|_R)`. -/
def IsInPCF {D : Type u} {n : ℕ} (R : Relation D n) (bp : NontrivialBipartition n) : Prop :=
  ∃ (k : ℕ) (P : Fin k → (bp.left → D) → Prop) (Q : Fin k → (bp.right → D) → Prop),
    ∀ x : Fin n → D, R x ↔ ∀ i : Fin k, P i (fun a ↦ x a.1) ∨ Q i (fun b ↦ x b.1)

/-- Two-disjunct PDF-to-PCF distributivity equivalence:
`(P₁(x_L) ∧ Q₁(x_R)) ∨ (P₂(x_L) ∧ Q₂(x_R)) ↔
  (P₁(x_L) ∨ P₂(x_L)) ∧ (Q₁(x_R) ∨ Q₂(x_R)) ∧ (P₁(x_L) ∨ Q₂(x_R)) ∧ (P₂(x_L) ∨ Q₁(x_R))`. -/
theorem pdf_to_pcf_two {α β : Type*} (P₁ P₂ : α → Prop) (Q₁ Q₂ : β → Prop) (x : α) (y : β) :
    ((P₁ x ∧ Q₁ y) ∨ (P₂ x ∧ Q₂ y)) ↔
      (P₁ x ∨ P₂ x) ∧ (Q₁ y ∨ Q₂ y) ∧ (P₁ x ∨ Q₂ y) ∧ (P₂ x ∨ Q₁ y) := by
  tauto

/-- Every relation admitting a PDF over `bp` also admits a PCF over `bp`, and vice versa. -/
theorem isInPDF_iff_isInPCF {D : Type u} {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) :
    IsInPDF R bp ↔ IsInPCF R bp := by
  constructor
  · rintro ⟨k, P, Q, hPQ⟩
    let e : Fin (2 ^ k) ≃ (Fin k → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨2 ^ k,
      fun idx u ↦ ∃ i : Fin k, e idx i = true ∧ P i u,
      fun idx v ↦ ∃ i : Fin k, e idx i = false ∧ Q i v,
      fun x ↦ ?_⟩
    rw [hPQ]
    constructor
    · rintro ⟨i, hP, hQ⟩ idx
      cases hs : e idx i with
      | true => exact Or.inl ⟨i, hs, hP⟩
      | false => exact Or.inr ⟨i, hs, hQ⟩
    · intro hall
      by_contra hnot
      push Not at hnot
      classical
      let s : Fin k → Bool := fun i ↦ !decide (P i (fun a ↦ x a.1))
      obtain hL | hR := hall (e.symm s)
      · obtain ⟨i, hi, hP⟩ := hL
        rw [e.apply_symm_apply] at hi
        simp [s, hP] at hi
      · obtain ⟨i, hi, hQ⟩ := hR
        rw [e.apply_symm_apply] at hi
        simp only [s, Bool.not_eq_false', decide_eq_true_eq] at hi
        exact hnot i hi hQ
  · rintro ⟨k, P, Q, hPQ⟩
    let e : Fin (2 ^ k) ≃ (Fin k → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨2 ^ k,
      fun idx u ↦ ∀ i : Fin k, e idx i = true → P i u,
      fun idx v ↦ ∀ i : Fin k, e idx i = false → Q i v,
      fun x ↦ ?_⟩
    rw [hPQ]
    have hbool := PartitionedFOL.forall_fin_or_iff_exists_bool
      (fun i : Fin k ↦ P i (fun a ↦ x a.1)) (fun i : Fin k ↦ Q i (fun b ↦ x b.1))
    rw [hbool]
    constructor
    · rintro ⟨s, hP, hQ⟩
      refine ⟨e.symm s, ?_, ?_⟩
      · intro i hi; rw [e.apply_symm_apply] at hi; exact hP i hi
      · intro i hi; rw [e.apply_symm_apply] at hi; exact hQ i hi
    · rintro ⟨idx, hP, hQ⟩
      exact ⟨e idx, hP, hQ⟩

/-- A relation `R : Relation D n` is *disconnected* if its variable places split across a
nontrivial bipartition `bp` into two independent clusters represented by a partitioned first-order
formula (equivalently, admitting a PDF over `bp`). -/
def IsDisconnectedRelation {D : Type u} {n : ℕ} (R : Relation D n) : Prop :=
  ∃ (bp : NontrivialBipartition n) (ψ : PartitionedFOL D bp.left.card bp.right.card),
    ∀ x : Fin n → D, R x ↔
      ψ.eval (fun i : Fin bp.left.card ↦ x (bp.left.equivFin.symm i).1)
        (fun j : Fin bp.right.card ↦ x (bp.right.equivFin.symm j).1)

/-- Every disconnected relation admits a Partitioned Disjunctive Form over some nontrivial
bipartition. -/
theorem IsDisconnectedRelation.exists_isInPDF {D : Type u} {n : ℕ} {R : Relation D n}
    (hdisc : IsDisconnectedRelation R) :
    ∃ bp : NontrivialBipartition n, IsInPDF R bp := by
  obtain ⟨bp, ψ, hψ⟩ := hdisc
  obtain ⟨k, P, Q, hPQ⟩ := ψ.exists_pdf
  refine ⟨bp, k,
    fun i u ↦ P i (fun a : Fin bp.left.card ↦ u (bp.left.equivFin.symm a)),
    fun i v ↦ Q i (fun b : Fin bp.right.card ↦ v (bp.right.equivFin.symm b)),
    fun x ↦ (hψ x).trans (hPQ _ _)⟩

/-- Every relation admitting a PDF over `bp` is disconnected. -/
theorem isDisconnectedRelation_of_isInPDF {D : Type u} {n : ℕ} {R : Relation D n}
    {bp : NontrivialBipartition n} (hpdf : IsInPDF R bp) :
    IsDisconnectedRelation R := by
  obtain ⟨k, P, Q, hPQ⟩ := hpdf
  let step : ℕ → PartitionedFOL D bp.left.card bp.right.card →
      PartitionedFOL D bp.left.card bp.right.card :=
    fun r acc ↦
      if hr : r < k then
        PartitionedFOL.not
          (PartitionedFOL.and
            (PartitionedFOL.not
              (PartitionedFOL.and
                (PartitionedFOL.atomL (fun u ↦ P ⟨r, hr⟩
                  (fun a ↦ u (bp.left.equivFin a))) id)
                (PartitionedFOL.atomR (fun v ↦ Q ⟨r, hr⟩
                  (fun b ↦ v (bp.right.equivFin b))) id)))
            (PartitionedFOL.not acc))
      else acc
  let base : PartitionedFOL D bp.left.card bp.right.card :=
    PartitionedFOL.not (PartitionedFOL.atomL (fun _ : Fin 0 → D ↦ True) Fin.elim0)
  have heval : ∀ (m : ℕ) (hm : m ≤ k) (uL : Fin bp.left.card → D) (uR : Fin bp.right.card → D),
      (Nat.rec (motive := fun _ ↦ PartitionedFOL D bp.left.card bp.right.card) base step m).eval
        uL uR ↔
        ∃ r : Fin k, r.1 < m ∧
          P r (fun a ↦ uL (bp.left.equivFin a)) ∧
          Q r (fun b ↦ uR (bp.right.equivFin b)) := by
    intro m
    induction m with
    | zero =>
      intro _ uL uR
      simp [base]
    | succ r ih =>
      intro hm uL uR
      have hr : r < k := by omega
      dsimp only [step]
      rw [dite_eq_left hr]
      simp only [PartitionedFOL.eval_not, PartitionedFOL.eval_and, PartitionedFOL.eval_atomL,
        PartitionedFOL.eval_atomR, id_eq]
      rw [ih (by omega)]
      constructor
      · intro h
        by_cases hnow : P ⟨r, hr⟩ (fun a ↦ uL (bp.left.equivFin a)) ∧
            Q ⟨r, hr⟩ (fun b ↦ uR (bp.right.equivFin b))
        · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, hnow⟩
        · have hold : ∃ j : Fin k, j.1 < r ∧
              P j (fun a ↦ uL (bp.left.equivFin a)) ∧
              Q j (fun b ↦ uR (bp.right.equivFin b)) := by
            by_contra hnot
            exact h ⟨hnow, hnot⟩
          obtain ⟨j, hjr, hPj, hQj⟩ := hold
          exact ⟨j, Nat.lt_succ_of_lt hjr, hPj, hQj⟩
      · rintro ⟨j, hjr, hPj, hQj⟩ ⟨hnot1, hnot2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjr with hlt | heq
        · exact hnot2 ⟨j, hlt, hPj, hQj⟩
        · have hj : j = ⟨r, hr⟩ := Fin.ext heq
          subst hj
          exact hnot1 ⟨hPj, hQj⟩
  refine ⟨bp, Nat.rec (motive := fun _ ↦ PartitionedFOL D bp.left.card bp.right.card) base step k,
    fun x ↦ (hPQ x).trans ?_⟩
  rw [heval k (le_refl k)]
  constructor
  · rintro ⟨i, hP, hQ⟩
    refine ⟨i, i.2, ?_, ?_⟩
    · convert hP using 2; simp
    · convert hQ using 2; simp
  · rintro ⟨i, _, hP, hQ⟩
    refine ⟨i, ?_, ?_⟩
    · convert hP using 2; simp
    · convert hQ using 2; simp

/-- Multiplicatively degenerate relations are disconnected. -/
theorem IsDegenerate.isDisconnectedRelation {D : Type u} {n : ℕ} {R : Relation D n}
    (hdeg : IsDegenerate R) : IsDisconnectedRelation R := by
  obtain ⟨bp, P, Q, hPQ⟩ := hdeg
  exact @isDisconnectedRelation_of_isInPDF D n R bp
    ⟨1, fun _ ↦ P, fun _ ↦ Q, fun x ↦ (hPQ x).trans ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩

/-- Additively degenerate relations are disconnected. -/
theorem IsAdditivelyDegenerate.isDisconnectedRelation {D : Type u} {n : ℕ} {R : Relation D n}
    (hadd : IsAdditivelyDegenerate R) : IsDisconnectedRelation R := by
  obtain ⟨bp, P, Q, hPQ⟩ := hadd
  refine @isDisconnectedRelation_of_isInPDF D n R bp ⟨2,
    fun i u ↦ if i = 0 then P u else True,
    fun i v ↦ if i = 0 then True else Q v,
    fun x ↦ (hPQ x).trans ?_⟩
  constructor
  · rintro (hP | hQ)
    · exact ⟨0, by simp [hP]⟩
    · exact ⟨1, by simp [hQ]⟩
  · rintro ⟨i, hP, hQ⟩
    fin_cases i
    · exact Or.inl (by simpa using hP)
    · exact Or.inr (by simpa using hQ)

/-! ### Incidence graph of an explicated FOL formula and general irreducibility -/

namespace ExplicatedFOL

variable {D : Type u}

/-- Index type of atomic predicate occurrences in an `ExplicatedFOL` formula. -/
abbrev AtomNode {m : ℕ} : ExplicatedFOL D m → Type
  | atom _ _ _ => Unit
  | not φ => AtomNode φ
  | and φ ψ => AtomNode φ ⊕ AtomNode ψ
  | exists_ φ => AtomNode φ

/-- Index type of bound-variable nodes (`exists_`) in an `ExplicatedFOL` formula. -/
abbrev BoundNode {m : ℕ} : ExplicatedFOL D m → Type
  | atom _ _ _ => Empty
  | not φ => BoundNode φ
  | and φ ψ => BoundNode φ ⊕ BoundNode ψ
  | exists_ φ => Unit ⊕ BoundNode φ

/-- `Fintype` instance for `AtomNode φ`. -/
@[instance_reducible]
def instFintypeAtomNode {m : ℕ} : (φ : ExplicatedFOL D m) → Fintype (AtomNode φ)
  | atom _ _ _ => inferInstanceAs (Fintype Unit)
  | not φ => instFintypeAtomNode φ
  | and φ ψ => @instFintypeSum _ _ (instFintypeAtomNode φ) (instFintypeAtomNode ψ)
  | exists_ φ => instFintypeAtomNode φ

/-- `DecidableEq` instance for `AtomNode φ`. -/
@[instance_reducible]
def instDecidableEqAtomNode {m : ℕ} : (φ : ExplicatedFOL D m) → DecidableEq (AtomNode φ)
  | atom _ _ _ => inferInstanceAs (DecidableEq Unit)
  | not φ => instDecidableEqAtomNode φ
  | and φ ψ => @instDecidableEqSum _ _ (instDecidableEqAtomNode φ) (instDecidableEqAtomNode ψ)
  | exists_ φ => instDecidableEqAtomNode φ

/-- `Fintype` instance for `BoundNode φ`. -/
@[instance_reducible]
def instFintypeBoundNode {m : ℕ} : (φ : ExplicatedFOL D m) → Fintype (BoundNode φ)
  | atom _ _ _ => inferInstanceAs (Fintype Empty)
  | not φ => instFintypeBoundNode φ
  | and φ ψ => @instFintypeSum _ _ (instFintypeBoundNode φ) (instFintypeBoundNode ψ)
  | exists_ φ => @instFintypeSum _ _ inferInstance (instFintypeBoundNode φ)

/-- `DecidableEq` instance for `BoundNode φ`. -/
@[instance_reducible]
def instDecidableEqBoundNode {m : ℕ} : (φ : ExplicatedFOL D m) → DecidableEq (BoundNode φ)
  | atom _ _ _ => inferInstanceAs (DecidableEq Empty)
  | not φ => instDecidableEqBoundNode φ
  | and φ ψ => @instDecidableEqSum _ _ (instDecidableEqBoundNode φ) (instDecidableEqBoundNode ψ)
  | exists_ φ => @instDecidableEqSum _ _ inferInstance (instDecidableEqBoundNode φ)

attribute [local instance] instFintypeAtomNode instDecidableEqAtomNode
  instFintypeBoundNode instDecidableEqBoundNode

/-- Arity of each atomic predicate occurrence in `φ`. -/
def atomArity {m : ℕ} (φ : ExplicatedFOL D m) : AtomNode φ → ℕ :=
  match φ with
  | @atom _ _ k _ _ _ => fun _ ↦ k
  | not φ => fun u ↦ φ.atomArity u
  | and φ ψ => fun u ↦ match u with
    | Sum.inl u => φ.atomArity u
    | Sum.inr u => ψ.atomArity u
  | exists_ φ => fun u ↦ φ.atomArity u

@[simp]
theorem atomArity_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m)
    (hinj : Function.Injective args) (u : Unit) :
    (atom P args hinj).atomArity u = k :=
  rfl

@[simp]
theorem atomArity_not {m : ℕ} (φ : ExplicatedFOL D m) (u : AtomNode φ) :
    (not φ).atomArity u = φ.atomArity u :=
  rfl

@[simp]
theorem atomArity_and_inl {m : ℕ} (φ ψ : ExplicatedFOL D m) (u : AtomNode φ) :
    (and φ ψ).atomArity (Sum.inl u) = φ.atomArity u :=
  rfl

@[simp]
theorem atomArity_and_inr {m : ℕ} (φ ψ : ExplicatedFOL D m) (u : AtomNode ψ) :
    (and φ ψ).atomArity (Sum.inr u) = ψ.atomArity u :=
  rfl

@[simp]
theorem atomArity_exists {m : ℕ} (φ : ExplicatedFOL D (m + 1)) (u : AtomNode φ) :
    (exists_ φ).atomArity u = φ.atomArity u :=
  rfl

theorem atomArity_le_maxArity {m : ℕ} (φ : ExplicatedFOL D m) (u : AtomNode φ) :
    φ.atomArity u ≤ φ.maxArity := by
  induction φ with
  | atom _ _ _ => exact le_refl _
  | not φ ih => exact ih u
  | and φ ψ ihφ ihψ =>
    cases u with
    | inl u => exact (ihφ u).trans (le_max_left _ _)
    | inr u => exact (ihψ u).trans (le_max_right _ _)
  | exists_ φ ih => exact ih u

/-- Variable (free `Fin m` or bound `BoundNode φ`) attached to place `j` of atom `u`. -/
def atomVar {m : ℕ} (φ : ExplicatedFOL D m) : (u : AtomNode φ) →
    Fin (φ.atomArity u) → Fin m ⊕ BoundNode φ :=
  match φ with
  | atom _ args _ => fun _ j ↦ Sum.inl (args j)
  | not φ => fun u j ↦ φ.atomVar u j
  | and φ ψ => fun u ↦ match u with
    | Sum.inl u => fun j ↦ Sum.map id (Sum.inl : BoundNode φ → BoundNode φ ⊕ BoundNode ψ)
        (φ.atomVar u j)
    | Sum.inr u => fun j ↦ Sum.map id (Sum.inr : BoundNode ψ → BoundNode φ ⊕ BoundNode ψ)
        (ψ.atomVar u j)
  | exists_ φ => fun u j ↦
    match φ.atomVar u j with
    | Sum.inl v =>
      Fin.cases (Sum.inr (Sum.inl ())) (fun v' ↦ Sum.inl v') v
    | Sum.inr b => Sum.inr (Sum.inr b)

@[simp]
theorem atomVar_atom {m k : ℕ} (P : Relation D k) (args : Fin k → Fin m)
    (hinj : Function.Injective args) (u : Unit) (j : Fin k) :
    (atom P args hinj).atomVar u j = Sum.inl (args j) :=
  rfl

@[simp]
theorem atomVar_not {m : ℕ} (φ : ExplicatedFOL D m) (u : AtomNode φ) (j : Fin (φ.atomArity u)) :
    (not φ).atomVar u j = φ.atomVar u j :=
  rfl

@[simp]
theorem atomVar_and_inl {m : ℕ} (φ ψ : ExplicatedFOL D m) (u : AtomNode φ)
    (j : Fin (φ.atomArity u)) :
    (and φ ψ).atomVar (Sum.inl u) j =
      Sum.map id (Sum.inl : BoundNode φ → BoundNode φ ⊕ BoundNode ψ) (φ.atomVar u j) :=
  rfl

@[simp]
theorem atomVar_and_inr {m : ℕ} (φ ψ : ExplicatedFOL D m) (u : AtomNode ψ)
    (j : Fin (ψ.atomArity u)) :
    (and φ ψ).atomVar (Sum.inr u) j =
      Sum.map id (Sum.inr : BoundNode ψ → BoundNode φ ⊕ BoundNode ψ) (ψ.atomVar u j) :=
  rfl

@[simp]
theorem atomVar_exists {m : ℕ} (φ : ExplicatedFOL D (m + 1)) (u : AtomNode φ)
    (j : Fin (φ.atomArity u)) :
    (exists_ φ).atomVar u j =
      match φ.atomVar u j with
      | Sum.inl v => Fin.cases (Sum.inr (Sum.inl ())) (fun v' ↦ Sum.inl v') v
      | Sum.inr b => Sum.inr (Sum.inr b) :=
  rfl

theorem atomVar_injective {m : ℕ} (φ : ExplicatedFOL D m) (u : AtomNode φ) :
    Function.Injective (φ.atomVar u) := by
  induction φ with
  | atom _ _ hinj =>
    intro j₁ j₂ h
    dsimp only [atomVar] at h
    exact hinj (Sum.inl.inj h)
  | not φ ih => exact ih u
  | and φ ψ ihφ ihψ =>
    cases u with
    | inl u =>
      intro j₁ j₂ h
      dsimp only [atomVar] at h
      exact ihφ u ((Sum.map_injective (f := id)
        (g := (Sum.inl : BoundNode φ → BoundNode φ ⊕ BoundNode ψ))).mpr
        ⟨Function.injective_id, Sum.inl_injective⟩ h)
    | inr u =>
      intro j₁ j₂ h
      dsimp only [atomVar] at h
      exact ihψ u ((Sum.map_injective (f := id)
        (g := (Sum.inr : BoundNode ψ → BoundNode φ ⊕ BoundNode ψ))).mpr
        ⟨Function.injective_id, Sum.inr_injective⟩ h)
  | exists_ φ ih =>
    intro j₁ j₂ h
    dsimp only [atomVar] at h
    apply ih u
    cases h₁ : φ.atomVar u j₁ with
    | inl v₁ =>
      cases h₂ : φ.atomVar u j₂ with
      | inl v₂ =>
        rw [h₁, h₂] at h
        dsimp only at h
        revert h
        refine Fin.cases ?_ (fun v₁' ↦ ?_) v₁ <;> refine Fin.cases ?_ (fun v₂' ↦ ?_) v₂
        · intro _; rfl
        · intro h; simp only [Fin.cases_zero, Fin.cases_succ, reduceCtorEq] at h
        · intro h; simp only [Fin.cases_zero, Fin.cases_succ, reduceCtorEq] at h
        · intro h; simp only [Fin.cases_succ, Sum.inl.injEq] at h; rw [h]
      | inr b₂ =>
        rw [h₁, h₂] at h
        dsimp only at h
        revert h
        refine Fin.cases ?_ (fun v₁' ↦ ?_) v₁
        · intro h; simp only [Fin.cases_zero, Sum.inr.injEq, reduceCtorEq] at h
        · intro h; simp only [Fin.cases_succ, reduceCtorEq] at h
    | inr b₁ =>
      cases h₂ : φ.atomVar u j₂ with
      | inl v₂ =>
        rw [h₁, h₂] at h
        dsimp only at h
        revert h
        refine Fin.cases ?_ (fun v₂' ↦ ?_) v₂
        · intro h; simp only [Fin.cases_zero, Sum.inr.injEq, reduceCtorEq] at h
        · intro h; simp only [Fin.cases_succ, reduceCtorEq] at h
      | inr b₂ =>
        rw [h₁, h₂] at h
        simp only [Sum.inr.injEq] at h
        rw [h]

lemma card_places_free_eq_varOcc {m : ℕ} (φ : ExplicatedFOL D m) (v : Fin m) :
    (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
      φ.atomVar p.1 p.2 = Sum.inl v)).card = φ.varOcc v := by
  classical
  induction φ with
  | @atom _ k P args hinj =>
    rw [varOcc_atom]
    let e : (Σ u : AtomNode (atom P args hinj), Fin ((atom P args hinj).atomArity u)) ≃ Fin k :=
      { toFun := fun p ↦ p.2
        invFun := fun j ↦ ⟨(), j⟩
        left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      dsimp only [atomVar] at hp
      exact Sum.inl.inj hp
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [atomVar]
      exact congrArg Sum.inl hj
  | not φ ih => exact ih v
  | and φ ψ ihφ ihψ =>
    rw [varOcc_and, ← ihφ v, ← ihψ v]
    let sL := Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
      φ.atomVar p.1 p.2 = Sum.inl v)
    let sR := Finset.univ.filter (fun p : Σ u : AtomNode ψ, Fin (ψ.atomArity u) ↦
      ψ.atomVar p.1 p.2 = Sum.inl v)
    let fL : (Σ u : AtomNode φ, Fin (φ.atomArity u)) →
        (Σ u : AtomNode (and φ ψ), Fin ((and φ ψ).atomArity u)) :=
      fun p ↦ ⟨Sum.inl p.1, p.2⟩
    let fR : (Σ u : AtomNode ψ, Fin (ψ.atomArity u)) →
        (Σ u : AtomNode (and φ ψ), Fin ((and φ ψ).atomArity u)) :=
      fun p ↦ ⟨Sum.inr p.1, p.2⟩
    have hfL : Function.Injective fL := by
      rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h
      have hu : u₁ = u₂ := Sum.inl.inj (Sigma.mk.inj_iff.mp h).1
      subst hu
      have hj : j₁ = j₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst hj; rfl
    have hfR : Function.Injective fR := by
      rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h
      have hu : u₁ = u₂ := Sum.inr.inj (Sigma.mk.inj_iff.mp h).1
      subst hu
      have hj : j₁ = j₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst hj; rfl
    have hdisj : Disjoint (sL.image fL) (sR.image fR) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, fL, fR]
      rintro _ ⟨p₁, _, rfl⟩ ⟨p₂, _, h⟩
      cases (Sigma.mk.inj_iff.mp h).1
    have hcL : (sL.image fL).card = sL.card := Finset.card_image_of_injective sL hfL
    have hcR : (sR.image fR).card = sR.card := Finset.card_image_of_injective sR hfR
    change _ = sL.card + sR.card
    rw [← hcL, ← hcR, ← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ⟨u | u, j⟩
    · simp only [sL, sR, fL, fR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      dsimp only [atomVar]
      constructor
      · intro hp
        cases h : φ.atomVar u j with
        | inl w =>
          rw [h] at hp; simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hp; subst hp
          exact Or.inl ⟨⟨u, j⟩, h, rfl⟩
        | inr b => rw [h] at hp; cases hp
      · rintro (⟨⟨u', j'⟩, h, heq⟩ | ⟨⟨u', j'⟩, _, heq⟩)
        · have hu : u' = u := Sum.inl.inj (Sigma.mk.inj_iff.mp heq).1
          subst hu
          have hj : j' = j := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          subst hj
          rw [h]; rfl
        · cases (Sigma.mk.inj_iff.mp heq).1
    · simp only [sL, sR, fL, fR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      dsimp only [atomVar]
      constructor
      · intro hp
        cases h : ψ.atomVar u j with
        | inl w =>
          rw [h] at hp; simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hp; subst hp
          exact Or.inr ⟨⟨u, j⟩, h, rfl⟩
        | inr b => rw [h] at hp; cases hp
      · rintro (⟨⟨u', j'⟩, _, heq⟩ | ⟨⟨u', j'⟩, h, heq⟩)
        · cases (Sigma.mk.inj_iff.mp heq).1
        · have hu : u' = u := Sum.inr.inj (Sigma.mk.inj_iff.mp heq).1
          subst hu
          have hj : j' = j := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          subst hj
          rw [h]; rfl
  | exists_ φ ih =>
    rw [varOcc_exists, ← ih v.succ]
    refine congrArg Finset.card
      (Finset.ext fun (p : Σ u : AtomNode φ, Fin (φ.atomArity u)) ↦ ?_)
    change (p ∈ Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
      (exists_ φ).atomVar p.1 p.2 = Sum.inl v)) ↔
      (p ∈ Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
        φ.atomVar p.1 p.2 = Sum.inl v.succ))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine (and_iff_right (Finset.mem_univ _)).trans ?_
    dsimp only [atomVar]
    cases φ.atomVar p.1 p.2 with
    | inl w =>
      refine Fin.cases ?_ (fun w' ↦ ?_) w
      · simp only [Fin.cases_zero, reduceCtorEq, Sum.inl.injEq]
        exact iff_of_false id (Fin.succ_ne_zero _).symm
      · simp only [Fin.cases_succ, Sum.inl.injEq, Fin.succ_inj]
    | inr b =>
      simp only [reduceCtorEq]

lemma card_places_bound_le_two {m : ℕ} (φ : ExplicatedFOL D m)
    (hb : φ.IsBoundExplicated) (b : BoundNode φ) :
    (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
      φ.atomVar p.1 p.2 = Sum.inr b)).card ≤ 2 := by
  classical
  induction φ with
  | atom _ _ _ => exact Empty.elim b
  | not φ ih => exact ih hb b
  | and φ ψ ihφ ihψ =>
    cases b with
    | inl b₁ =>
      have hcard : (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
          φ.atomVar p.1 p.2 = Sum.inr b₁)).card =
          (Finset.univ.filter (fun p : Σ u : AtomNode (and φ ψ),
            Fin ((and φ ψ).atomArity u) ↦
            (and φ ψ).atomVar p.1 p.2 = Sum.inr (Sum.inl b₁))).card := by
        refine Finset.card_bij (fun p _ ↦ (⟨Sum.inl p.1, p.2⟩ :
            Σ u : AtomNode (and φ ψ), Fin ((and φ ψ).atomArity u))) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          dsimp only [atomVar]
          rw [hp]; rfl
        · rintro ⟨u₁, j₁⟩ _ ⟨u₂, j₂⟩ _ h
          have hu : u₁ = u₂ := Sum.inl.inj (Sigma.mk.inj_iff.mp h).1
          subst hu
          have hj : j₁ = j₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          subst hj; rfl
        · rintro ⟨u | u, j⟩ hp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            dsimp only [atomVar] at hp
            cases h : φ.atomVar u j with
            | inl w => rw [h] at hp; cases hp
            | inr b' =>
              rw [h] at hp; simp only [Sum.map_inr, Sum.inr.injEq, Sum.inl.injEq] at hp
              subst hp
              refine ⟨⟨u, j⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            dsimp only [atomVar] at hp
            revert hp
            rcases ψ.atomVar u j with w | b' <;> intro hp <;> cases hp
      rw [← hcard]
      exact ihφ hb.1 b₁
    | inr b₂ =>
      have hcard : (Finset.univ.filter (fun p : Σ u : AtomNode ψ, Fin (ψ.atomArity u) ↦
          ψ.atomVar p.1 p.2 = Sum.inr b₂)).card =
          (Finset.univ.filter (fun p : Σ u : AtomNode (and φ ψ),
            Fin ((and φ ψ).atomArity u) ↦
            (and φ ψ).atomVar p.1 p.2 = Sum.inr (Sum.inr b₂))).card := by
        refine Finset.card_bij (fun p _ ↦ (⟨Sum.inr p.1, p.2⟩ :
            Σ u : AtomNode (and φ ψ), Fin ((and φ ψ).atomArity u))) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          dsimp only [atomVar]
          rw [hp]; rfl
        · rintro ⟨u₁, j₁⟩ _ ⟨u₂, j₂⟩ _ h
          have hu : u₁ = u₂ := Sum.inr.inj (Sigma.mk.inj_iff.mp h).1
          subst hu
          have hj : j₁ = j₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          subst hj; rfl
        · rintro ⟨u | u, j⟩ hp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            dsimp only [atomVar] at hp
            revert hp
            rcases φ.atomVar u j with w | b' <;> intro hp <;> cases hp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            dsimp only [atomVar] at hp
            cases h : ψ.atomVar u j with
            | inl w => rw [h] at hp; cases hp
            | inr b' =>
              rw [h] at hp; simp only [Sum.map_inr, Sum.inr.injEq] at hp
              subst hp
              refine ⟨⟨u, j⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
      rw [← hcard]
      exact ihψ hb.2 b₂
  | exists_ φ ih =>
    rcases b with ⟨⟩ | b'
    · have hcard : (Finset.univ.filter (fun p : Σ u : AtomNode (exists_ φ),
          Fin ((exists_ φ).atomArity u) ↦
          (exists_ φ).atomVar p.1 p.2 = Sum.inr (Sum.inl ()))).card =
          (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
            φ.atomVar p.1 p.2 = Sum.inl 0)).card := by
        refine congrArg Finset.card
          (Finset.ext fun (p : Σ u : AtomNode φ, Fin (φ.atomArity u)) ↦ ?_)
        change (p ∈ Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
          (exists_ φ).atomVar p.1 p.2 = Sum.inr (Sum.inl ()))) ↔
          (p ∈ Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
            φ.atomVar p.1 p.2 = Sum.inl 0))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine (and_iff_right (Finset.mem_univ _)).trans ?_
        dsimp only [atomVar]
        cases φ.atomVar p.1 p.2 with
        | inl w =>
          refine Fin.cases ?_ (fun w' ↦ ?_) w
          · simp only [Fin.cases_zero]
          · simp only [Fin.cases_succ, reduceCtorEq, Sum.inl.injEq, Fin.succ_ne_zero]
        | inr b' =>
          simp only [Sum.inr.injEq, reduceCtorEq]
      rw [hcard, card_places_free_eq_varOcc]
      exact hb.1
    · have hcard : (Finset.univ.filter (fun p : Σ u : AtomNode (exists_ φ),
          Fin ((exists_ φ).atomArity u) ↦
          (exists_ φ).atomVar p.1 p.2 = Sum.inr (Sum.inr b'))).card =
          (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
            φ.atomVar p.1 p.2 = Sum.inr b')).card := by
        refine congrArg Finset.card
          (Finset.ext fun (p : Σ u : AtomNode φ, Fin (φ.atomArity u)) ↦ ?_)
        change (p ∈ Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
          (exists_ φ).atomVar p.1 p.2 = Sum.inr (Sum.inr b'))) ↔
          (p ∈ Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
            φ.atomVar p.1 p.2 = Sum.inr b'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine (and_iff_right (Finset.mem_univ _)).trans ?_
        dsimp only [atomVar]
        cases φ.atomVar p.1 p.2 with
        | inl w =>
          refine Fin.cases ?_ (fun w' ↦ ?_) w
          · simp only [Fin.cases_zero, Sum.inr.injEq, reduceCtorEq]
          · simp only [Fin.cases_succ, reduceCtorEq]
        | inr b'' =>
          simp only [Sum.inr.injEq]
      rw [hcard]
      exact ih hb.2 b'

end ExplicatedFOL

end Papers.arxiv_2406_14058
