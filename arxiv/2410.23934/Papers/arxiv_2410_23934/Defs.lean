module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Marie George, Nic Wilson, Barry
   O'Sullivan, "Towards Fast Algorithms for the Preference Consistency Problem Based on
   Hierarchical Models", arXiv:2410.23934, https://arxiv.org/abs/2410.23934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.SocialChoice.Ranking
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise

/-!
# Hierarchical Constraint Linear Program (HCLP) Structures, Models, and Preference Statements

This module formalizes the foundational definitions from Section 2 of Anne-Marie George,
Nic Wilson, and Barry O'Sullivan, *Towards Fast Algorithms for the Preference Consistency
Problem Based on Hierarchical Models* (`arXiv:2410.23934`, `main.tex:186-269`):

* HCLP structures (`HCLPStructure`, `main.tex:193-199`), generalized to any linearly ordered
  evaluation codomain `D` (with `ℚ≥0` as the paper's default specialization);
* Level-set combinations via an adjoined-identity `WithBot D` fold (`withBotOp`, `combineSet`)
  and the induced level-set weak order `levelWeakRanking` (`main.tex:207`);
* HCLP models (`HCLPModel`, `main.tex:209-210`), bounded level-size classes `InClassOn`
  (`main.tex:222`), non-commutative model combination `combine` (`main.tex:430`), and the
  induced lexicographic weak order `toWeakRanking` (`main.tex:213-220`) using
  `Cslib.GameTheory.SocialChoice.WeakRanking`;
* Preference statements (`PrefStmt`), satisfaction (`Satisfies`, `SatisfiesSet`), and
  consistency (`Consistent`, `main.tex:252-263`).

## Main definitions

* `Papers.«arxiv-2410.23934».HCLPStructure`: an HCLP structure `⟨A, ⊕, C⟩` with a strictly
  monotonic associative commutative operator `⊕`.
* `Papers.«arxiv-2410.23934».HCLPModel`: an ordered sequence of pairwise disjoint finite
  sets of evaluation indices.
* `Papers.«arxiv-2410.23934».PrefStmt`: strict (`α < β`) and non-strict (`α ≤ β`)
  preference statements on alternatives.
* `Papers.«arxiv-2410.23934».HCLPStructure.Consistent`: `C(t)`-consistency of a set of
  preference statements.
-/

public section

namespace Papers.arxiv_2410_23934

open Cslib.GameTheory.SocialChoice

universe u v w

/-! ### Adjoined-identity semigroup fold on `WithBot D` -/

/-- Lift a binary operation `op : D → D → D` to `WithBot D` by adjoining `⊥` as a
two-sided identity element. This allows folding any associative commutative semigroup
operation over finite sets without requiring an identity element in `D`. -/
def withBotOp {D : Type w} (op : D → D → D) : WithBot D → WithBot D → WithBot D
  | ⊥, y => y
  | x, ⊥ => x
  | (x : D), (y : D) => (op x y : D)

@[simp]
theorem withBotOp_bot_left {D : Type w} (op : D → D → D) (y : WithBot D) :
    withBotOp op ⊥ y = y := by
  rfl

@[simp]
theorem withBotOp_bot_right {D : Type w} (op : D → D → D) (x : WithBot D) :
    withBotOp op x ⊥ = x := by
  cases x <;> rfl

@[simp]
theorem withBotOp_coe_coe {D : Type w} (op : D → D → D) (x y : D) :
    withBotOp op (x : WithBot D) (y : WithBot D) = (op x y : D) := by
  rfl

theorem withBotOp_assoc {D : Type w} {op : D → D → D}
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z)) (x y z : WithBot D) :
    withBotOp op (withBotOp op x y) z = withBotOp op x (withBotOp op y z) := by
  cases x <;> cases y <;> cases z <;> simp [withBotOp, hassoc] <;> rfl

theorem withBotOp_comm {D : Type w} {op : D → D → D}
    (hcomm : ∀ x y, op x y = op y x) (x y : WithBot D) :
    withBotOp op x y = withBotOp op y x := by
  cases x <;> cases y <;> simp [withBotOp, hcomm] <;> rfl

theorem withBotOp_eq_bot_iff {D : Type w} (op : D → D → D) (x y : WithBot D) :
    withBotOp op x y = ⊥ ↔ x = ⊥ ∧ y = ⊥ := by
  cases x <;> cases y <;> simp [withBotOp]

theorem withBotOp_lt_iff {D : Type w} [LinearOrder D] {op : D → D → D}
    (hstrict : ∀ x y z : D, op x y < op z y ↔ x < z)
    {u v : WithBot D} (w : WithBot D) (huv : u = ⊥ ↔ v = ⊥) :
    withBotOp op u w < withBotOp op v w ↔ u < v := by
  cases u with
  | bot =>
    cases v with
    | bot => simp
    | coe _ => simp at huv
  | coe x =>
    cases v with
    | bot => simp at huv
    | coe y =>
      cases w with
      | bot => simp
      | coe z => simp [hstrict]

theorem withBotOp_le_iff {D : Type w} [LinearOrder D] {op : D → D → D}
    (hstrict : ∀ x y z : D, op x y < op z y ↔ x < z)
    {u v : WithBot D} (w : WithBot D) (huv : u = ⊥ ↔ v = ⊥) :
    withBotOp op u w ≤ withBotOp op v w ↔ u ≤ v := by
  rw [← not_lt, ← not_lt, withBotOp_lt_iff hstrict w huv.symm]

theorem withBotOp_eq_iff {D : Type w} [LinearOrder D] {op : D → D → D}
    (hstrict : ∀ x y z : D, op x y < op z y ↔ x < z)
    {u v : WithBot D} (w : WithBot D) (huv : u = ⊥ ↔ v = ⊥) :
    withBotOp op u w = withBotOp op v w ↔ u = v := by
  rw [le_antisymm_iff, le_antisymm_iff, withBotOp_le_iff hstrict w huv,
    withBotOp_le_iff hstrict w huv.symm]

/-! ### HCLP Structures (Definition 2.1, `main.tex:193-199`) -/

/-- An HCLP structure `⟨A, ⊕, C⟩` (`main.tex:193-199`), parameterized over a type of
alternatives `A`, an evaluation-index type `I` with finite evaluation set `evals : Finset I`,
and a linearly ordered value domain `D` (canonically `ℚ≥0`, `ℤ`, or `ℚ>0`). The combining
operator `op` is associative, commutative, and strictly monotonic in its left argument. -/
@[ext]
structure HCLPStructure (A : Type u) (I : Type v) (D : Type w) [LinearOrder D] where
  /-- The finite set `C` of available evaluation indices. -/
  evals : Finset I
  /-- The rating `eval c a` of alternative `a` under evaluation `c`. -/
  eval : I → A → D
  /-- The combining operator `⊕` on `D`. -/
  op : D → D → D
  /-- Associativity of `⊕`. -/
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  /-- Commutativity of `⊕`. -/
  comm : ∀ x y, op x y = op y x
  /-- Strict monotonicity of `⊕`: `x ⊕ y < z ⊕ y ↔ x < z`. -/
  strictMono_left : ∀ {x y z}, op x y < op z y ↔ x < z

/-- HCLP structure over the paper's canonical domain `ℚ≥0` (`main.tex:196`). -/
abbrev NNRatHCLPStructure (A : Type u) (I : Type v) := HCLPStructure A I NNRat

/-- Construct an additive HCLP structure on any linearly ordered cancellative additive
commutative monoid (such as `ℚ≥0`, `ℤ`, `ℚ`, or `ℕ`). -/
def HCLPStructure.ofAdd {A : Type u} {I : Type v} {D : Type w}
    [AddCommMonoid D] [LinearOrder D] [AddRightStrictMono D] [AddRightReflectLT D]
    (evals : Finset I) (eval : I → A → D) : HCLPStructure A I D where
  evals := evals
  eval := eval
  op := (· + ·)
  assoc := add_assoc
  comm := add_comm
  strictMono_left := by intros x y z; exact add_lt_add_iff_right y

@[simp]
theorem HCLPStructure.ofAdd_evals {A : Type u} {I : Type v} {D : Type w}
    [AddCommMonoid D] [LinearOrder D] [AddRightStrictMono D] [AddRightReflectLT D]
    (evals : Finset I) (eval : I → A → D) :
    (HCLPStructure.ofAdd evals eval).evals = evals := by rfl

@[simp]
theorem HCLPStructure.ofAdd_eval {A : Type u} {I : Type v} {D : Type w}
    [AddCommMonoid D] [LinearOrder D] [AddRightStrictMono D] [AddRightReflectLT D]
    (evals : Finset I) (eval : I → A → D) (c : I) (a : A) :
    (HCLPStructure.ofAdd evals eval).eval c a = eval c a := by rfl

@[simp]
theorem HCLPStructure.ofAdd_op {A : Type u} {I : Type v} {D : Type w}
    [AddCommMonoid D] [LinearOrder D] [AddRightStrictMono D] [AddRightReflectLT D]
    (evals : Finset I) (eval : I → A → D) (x y : D) :
    (HCLPStructure.ofAdd evals eval).op x y = x + y := by rfl

namespace HCLPStructure

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D]

/-- Strict monotonicity of `⊕` in its right argument. -/
theorem strictMono_right (S : HCLPStructure A I D) {x y z : D} :
    S.op x y < S.op x z ↔ y < z := by
  rw [S.comm x y, S.comm x z, S.strictMono_left]

/-- Non-strict monotonicity of `⊕` in its left argument. -/
theorem mono_left_iff (S : HCLPStructure A I D) {x y z : D} :
    S.op x y ≤ S.op z y ↔ x ≤ z := by
  rw [← not_lt, ← not_lt, S.strictMono_left]

/-- Right cancellation of `⊕` derived from strict monotonicity. -/
theorem op_right_cancel_iff (S : HCLPStructure A I D) {x y z : D} :
    S.op x y = S.op z y ↔ x = z := by
  rw [le_antisymm_iff, le_antisymm_iff, S.mono_left_iff, S.mono_left_iff]

/-- Combine the evaluations in a finite set `C` on alternative `a` using `⊕`.
Returns `⊥` when `C = ∅`, and `↑(⨁_{c ∈ C} c(a))` when `C` is nonempty. -/
def combineSet (S : HCLPStructure A I D) (C : Finset I) (a : A) : WithBot D :=
  let : Std.Associative (withBotOp S.op) := ⟨withBotOp_assoc S.assoc⟩
  let : Std.Commutative (withBotOp S.op) := ⟨withBotOp_comm S.comm⟩
  C.fold (withBotOp S.op) ⊥ (fun c ↦ (S.eval c a : WithBot D))

@[simp]
theorem combineSet_empty (S : HCLPStructure A I D) (a : A) :
    S.combineSet ∅ a = ⊥ := by
  simp [combineSet]

@[simp]
theorem combineSet_singleton (S : HCLPStructure A I D) (c : I) (a : A) :
    S.combineSet {c} a = (S.eval c a : WithBot D) := by
  simp [combineSet]

theorem combineSet_insert [DecidableEq I] (S : HCLPStructure A I D) {c : I} {C : Finset I}
    (hc : c ∉ C) (a : A) :
    S.combineSet (insert c C) a =
      withBotOp S.op (S.eval c a : WithBot D) (S.combineSet C a) := by
  let : Std.Associative (withBotOp S.op) := ⟨withBotOp_assoc S.assoc⟩
  let : Std.Commutative (withBotOp S.op) := ⟨withBotOp_comm S.comm⟩
  exact Finset.fold_insert hc

theorem combineSet_disjUnion (S : HCLPStructure A I D) {X Y : Finset I}
    (hXY : Disjoint X Y) (a : A) :
    S.combineSet (X.disjUnion Y hXY) a =
      withBotOp S.op (S.combineSet X a) (S.combineSet Y a) := by
  let : Std.Associative (withBotOp S.op) := ⟨withBotOp_assoc S.assoc⟩
  let : Std.Commutative (withBotOp S.op) := ⟨withBotOp_comm S.comm⟩
  simpa [combineSet] using
    (Finset.fold_disjUnion (op := withBotOp S.op) (b₁ := ⊥) (b₂ := ⊥)
      (f := fun c ↦ (S.eval c a : WithBot D)) hXY)

theorem combineSet_union [DecidableEq I] (S : HCLPStructure A I D) {X Y : Finset I}
    (hXY : Disjoint X Y) (a : A) :
    S.combineSet (X ∪ Y) a = withBotOp S.op (S.combineSet X a) (S.combineSet Y a) := by
  rw [← Finset.disjUnion_eq_union X Y hXY, S.combineSet_disjUnion hXY]

theorem combineSet_eq_bot_iff (S : HCLPStructure A I D) (C : Finset I) (a : A) :
    S.combineSet C a = ⊥ ↔ C = ∅ := by
  classical
  induction C using Finset.induction with
  | empty => simp
  | insert c C hc _ =>
    rw [S.combineSet_insert hc, withBotOp_eq_bot_iff]
    simp

theorem combineSet_eq_bot_iff_eq_bot (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.combineSet C a = ⊥ ↔ S.combineSet C b = ⊥ := by
  rw [S.combineSet_eq_bot_iff, S.combineSet_eq_bot_iff]

theorem combineSet_congr (S : HCLPStructure A I D) (C : Finset I) {a b : A}
    (h : ∀ c ∈ C, S.eval c a = S.eval c b) :
    S.combineSet C a = S.combineSet C b := by
  let : Std.Associative (withBotOp S.op) := ⟨withBotOp_assoc S.assoc⟩
  let : Std.Commutative (withBotOp S.op) := ⟨withBotOp_comm S.comm⟩
  exact Finset.fold_congr fun c hc ↦ congrArg (WithBot.some) (h c hc)

/-- For additive HCLP structures, `combineSet` agrees with `Finset.sum` on nonempty sets. -/
theorem combineSet_ofAdd_of_nonempty {D' : Type w} [AddCommMonoid D'] [LinearOrder D']
    [AddRightStrictMono D'] [AddRightReflectLT D'] (evals : Finset I) (eval : I → A → D')
    {C : Finset I} (hC : C.Nonempty) (a : A) :
    (HCLPStructure.ofAdd evals eval).combineSet C a = WithBot.some (∑ c ∈ C, eval c a) := by
  classical
  induction C using Finset.induction with
  | empty => exact absurd hC Finset.not_nonempty_empty
  | insert c C hc ih =>
    rw [combineSet_insert _ hc, Finset.sum_insert hc]
    by_cases hC' : C.Nonempty
    · rw [ih hC']
      rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hC']
      simp [HCLPStructure.ofAdd]

/-! ### Level-set weak order (`main.tex:207`) -/

/-- The non-strict level-set preference relation `a ≼_C^⊕ b` (`main.tex:207`). -/
def levelLe (S : HCLPStructure A I D) (C : Finset I) (a b : A) : Prop :=
  S.combineSet C a ≤ S.combineSet C b

/-- The strict level-set preference relation `a ≺_C^⊕ b` (`main.tex:207`). -/
def levelLt (S : HCLPStructure A I D) (C : Finset I) (a b : A) : Prop :=
  S.combineSet C a < S.combineSet C b

/-- The level-set indifference relation `a ≡_C^⊕ b` (`main.tex:207`). -/
def levelEquiv (S : HCLPStructure A I D) (C : Finset I) (a b : A) : Prop :=
  S.combineSet C a = S.combineSet C b

theorem levelLe_iff_combineSet (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelLe C a b ↔ S.combineSet C a ≤ S.combineSet C b := by rfl

theorem levelLt_iff_combineSet (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelLt C a b ↔ S.combineSet C a < S.combineSet C b := by rfl

theorem levelEquiv_iff_combineSet (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelEquiv C a b ↔ S.combineSet C a = S.combineSet C b := by rfl

instance instDecidableLevelLe (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    Decidable (S.levelLe C a b) :=
  decidable_of_iff (S.combineSet C a ≤ S.combineSet C b) (S.levelLe_iff_combineSet C a b).symm

instance instDecidableLevelLt (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    Decidable (S.levelLt C a b) :=
  decidable_of_iff (S.combineSet C a < S.combineSet C b) (S.levelLt_iff_combineSet C a b).symm

instance instDecidableLevelEquiv (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    Decidable (S.levelEquiv C a b) :=
  decidable_of_iff (S.combineSet C a = S.combineSet C b) (S.levelEquiv_iff_combineSet C a b).symm

@[simp]
theorem levelLe_empty (S : HCLPStructure A I D) (a b : A) :
    S.levelLe ∅ a b := by
  simp [levelLe]

@[simp]
theorem not_levelLt_empty (S : HCLPStructure A I D) (a b : A) :
    ¬ S.levelLt ∅ a b := by
  simp [levelLt]

@[simp]
theorem levelEquiv_empty (S : HCLPStructure A I D) (a b : A) :
    S.levelEquiv ∅ a b := by
  simp [levelEquiv]

@[simp]
theorem levelLe_singleton_iff (S : HCLPStructure A I D) (c : I) (a b : A) :
    S.levelLe {c} a b ↔ S.eval c a ≤ S.eval c b := by
  simp [levelLe]

@[simp]
theorem levelLt_singleton_iff (S : HCLPStructure A I D) (c : I) (a b : A) :
    S.levelLt {c} a b ↔ S.eval c a < S.eval c b := by
  simp [levelLt]

@[simp]
theorem levelEquiv_singleton_iff (S : HCLPStructure A I D) (c : I) (a b : A) :
    S.levelEquiv {c} a b ↔ S.eval c a = S.eval c b := by
  simp [levelEquiv]

theorem levelLe_refl (S : HCLPStructure A I D) (C : Finset I) (a : A) :
    S.levelLe C a a := by
  exact le_rfl

theorem levelLe_trans (S : HCLPStructure A I D) (C : Finset I) {a b c : A}
    (hab : S.levelLe C a b) (hbc : S.levelLe C b c) : S.levelLe C a c := by
  exact le_trans hab hbc

theorem levelLe_total (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelLe C a b ∨ S.levelLe C b a := by
  exact le_total _ _

theorem levelLt_iff_le_and_not_le (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelLt C a b ↔ S.levelLe C a b ∧ ¬ S.levelLe C b a := by
  exact lt_iff_le_not_ge

theorem levelLt_iff_not_le (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelLt C a b ↔ ¬ S.levelLe C b a := by
  exact not_le.symm

theorem levelEquiv_iff_le_and_le (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelEquiv C a b ↔ S.levelLe C a b ∧ S.levelLe C b a := by
  exact le_antisymm_iff

theorem levelLe_iff_lt_or_equiv (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    S.levelLe C a b ↔ S.levelLt C a b ∨ S.levelEquiv C a b := by
  exact le_iff_lt_or_eq

theorem levelEquiv_symm (S : HCLPStructure A I D) {C : Finset I} {a b : A}
    (h : S.levelEquiv C a b) : S.levelEquiv C b a := by
  exact h.symm

theorem levelEquiv_of_forall_eval_eq (S : HCLPStructure A I D) {C : Finset I} {a b : A}
    (h : ∀ c ∈ C, S.eval c a = S.eval c b) : S.levelEquiv C a b :=
  S.combineSet_congr C h

/-- The weak order `≼_C^⊕` induced by a set of evaluations `C`, packaged as a
`Cslib.GameTheory.SocialChoice.WeakRanking` (`main.tex:207`). -/
def levelWeakRanking (S : HCLPStructure A I D) (C : Finset I) : WeakRanking A where
  AtLeast := S.levelLe C
  total := S.levelLe_total C
  trans _ _ _ := S.levelLe_trans C

@[simp]
theorem levelWeakRanking_atLeast_iff (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    (S.levelWeakRanking C).AtLeast a b ↔ S.levelLe C a b := by rfl

@[simp]
theorem levelWeakRanking_prefers_iff (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    (S.levelWeakRanking C).Prefers a b ↔ S.levelLt C a b :=
  (S.levelLt_iff_not_le C a b).symm

/-- For additive HCLP structures, `levelLe` coincides with `∑ c ∈ C, eval c a ≤ ∑ c ∈ C, eval c b`
for every `C` (empty or nonempty). -/
theorem levelLe_ofAdd_iff {D' : Type w} [AddCommMonoid D'] [LinearOrder D']
    [AddRightStrictMono D'] [AddRightReflectLT D'] (evals : Finset I) (eval : I → A → D')
    (C : Finset I) (a b : A) :
    (HCLPStructure.ofAdd evals eval).levelLe C a b ↔
      ∑ c ∈ C, eval c a ≤ ∑ c ∈ C, eval c b := by
  by_cases hC : C.Nonempty
  · simp [levelLe, combineSet_ofAdd_of_nonempty _ _ hC]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
    simp

theorem levelLt_ofAdd_iff {D' : Type w} [AddCommMonoid D'] [LinearOrder D']
    [AddRightStrictMono D'] [AddRightReflectLT D'] (evals : Finset I) (eval : I → A → D')
    (C : Finset I) (a b : A) :
    (HCLPStructure.ofAdd evals eval).levelLt C a b ↔
      ∑ c ∈ C, eval c a < ∑ c ∈ C, eval c b := by
  rw [levelLt_iff_not_le, levelLe_ofAdd_iff, not_le]

theorem levelEquiv_ofAdd_iff {D' : Type w} [AddCommMonoid D'] [LinearOrder D']
    [AddRightStrictMono D'] [AddRightReflectLT D'] (evals : Finset I) (eval : I → A → D')
    (C : Finset I) (a b : A) :
    (HCLPStructure.ofAdd evals eval).levelEquiv C a b ↔
      ∑ c ∈ C, eval c a = ∑ c ∈ C, eval c b := by
  rw [levelEquiv_iff_le_and_le, levelLe_ofAdd_iff, levelLe_ofAdd_iff, ← le_antisymm_iff]

end HCLPStructure

/-! ### HCLP Models (Definition 2.2, `main.tex:209-223`) -/

/-- An HCLP model `H = (C_1, ..., C_k)` (`main.tex:209-210`) is an ordered sequence of
pairwise disjoint (possibly empty) finite sets of evaluations. -/
@[ext]
structure HCLPModel (I : Type v) where
  /-- The ordered sequence of level sets `(C_1, ..., C_k)`. -/
  levels : List (Finset I)
  /-- The level sets are pairwise disjoint. -/
  pairwise_disjoint : levels.Pairwise Disjoint

namespace HCLPModel

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D]

/-- The empty HCLP model `H = ()` (`main.tex:209`). -/
def empty : HCLPModel I where
  levels := []
  pairwise_disjoint := List.Pairwise.nil

instance : Inhabited (HCLPModel I) := ⟨empty⟩

@[simp]
theorem empty_levels : (empty : HCLPModel I).levels = [] := by rfl

/-- The support `σ(H) = ⋃_{i=1}^k C_i` of an HCLP model (`main.tex:209`). -/
def support [DecidableEq I] (H : HCLPModel I) : Finset I :=
  H.levels.foldr (· ∪ ·) ∅

@[simp]
theorem support_empty [DecidableEq I] : (empty : HCLPModel I).support = ∅ := by rfl

theorem mem_support_iff [DecidableEq I] (H : HCLPModel I) {c : I} :
    c ∈ H.support ↔ ∃ C ∈ H.levels, c ∈ C := by
  unfold support
  induction H.levels with
  | nil => simp
  | cons C rest ih => simp [ih]

theorem subset_support_of_mem [DecidableEq I] (H : HCLPModel I) {C : Finset I}
    (hC : C ∈ H.levels) : C ⊆ H.support :=
  fun _ hc ↦ (H.mem_support_iff).mpr ⟨C, hC, hc⟩

theorem support_subset_iff [DecidableEq I] (H : HCLPModel I) {U : Finset I} :
    H.support ⊆ U ↔ ∀ C ∈ H.levels, C ⊆ U := by
  constructor
  · intro h C hC
    exact (H.subset_support_of_mem hC).trans h
  · intro h c hc
    obtain ⟨C, hC, hcC⟩ := H.mem_support_iff.mp hc
    exact h C hC hcC

/-- Membership of an HCLP model in the class `C(t)` restricted to available evaluations
`avail` (`main.tex:222`): every level set is contained in `avail` and has cardinality `≤ t`. -/
def InClassOn (H : HCLPModel I) (avail : Finset I) (t : ℕ) : Prop :=
  (∀ C ∈ H.levels, C ⊆ avail) ∧ ∀ C ∈ H.levels, C.card ≤ t

/-- Membership in `C(t)` for a given HCLP structure `S` (`main.tex:222`). -/
def InClass (H : HCLPModel I) (S : HCLPStructure A I D) (t : ℕ) : Prop :=
  H.InClassOn S.evals t

/-- Semantic characterization of `InClassOn`. -/
theorem inClassOn_iff (H : HCLPModel I) (avail : Finset I) (t : ℕ) :
    H.InClassOn avail t ↔ (∀ C ∈ H.levels, C ⊆ avail) ∧ ∀ C ∈ H.levels, C.card ≤ t := by rfl

/-- `InClass` unfolds to `InClassOn` on `S.evals`. -/
theorem inClass_iff_inClassOn (H : HCLPModel I) (S : HCLPStructure A I D) (t : ℕ) :
    H.InClass S t ↔ H.InClassOn S.evals t := by rfl

/-- Extract the subset inclusion property from `InClassOn`. -/
theorem InClassOn.subset_avail {H : HCLPModel I} {avail : Finset I} {t : ℕ}
    (hH : H.InClassOn avail t) {C : Finset I} (hC : C ∈ H.levels) : C ⊆ avail :=
  hH.1 C hC

/-- Extract the cardinality bound from `InClassOn`. -/
theorem InClassOn.card_le {H : HCLPModel I} {avail : Finset I} {t : ℕ}
    (hH : H.InClassOn avail t) {C : Finset I} (hC : C ∈ H.levels) : C.card ≤ t :=
  hH.2 C hC

theorem inClassOn_iff_support [DecidableEq I] (H : HCLPModel I) (avail : Finset I) (t : ℕ) :
    H.InClassOn avail t ↔ H.support ⊆ avail ∧ ∀ C ∈ H.levels, C.card ≤ t := by
  rw [InClassOn, H.support_subset_iff]

@[simp]
theorem empty_inClassOn (avail : Finset I) (t : ℕ) :
    (empty : HCLPModel I).InClassOn avail t := by
  simp [InClassOn]

/-- Monotonicity of model classes: `C(s) ⊆ C(t)` for `s ≤ t` (`main.tex:222`). -/
theorem InClassOn.mono_bound {H : HCLPModel I} {avail : Finset I} {s t : ℕ}
    (hH : H.InClassOn avail s) (hst : s ≤ t) : H.InClassOn avail t :=
  ⟨hH.1, fun C hC ↦ (hH.2 C hC).trans hst⟩

theorem InClassOn.mono_avail {H : HCLPModel I} {avail₁ avail₂ : Finset I} {t : ℕ}
    (hH : H.InClassOn avail₁ t) (hsub : avail₁ ⊆ avail₂) : H.InClassOn avail₂ t :=
  ⟨fun C hC ↦ (hH.1 C hC).trans hsub, hH.2⟩

/-- Append two HCLP models whose level sets are mutually disjoint. -/
def append (H₁ H₂ : HCLPModel I)
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂) : HCLPModel I where
  levels := H₁.levels ++ H₂.levels
  pairwise_disjoint :=
    List.pairwise_append.mpr ⟨H₁.pairwise_disjoint, H₂.pairwise_disjoint, hdisj⟩

@[simp]
theorem append_levels (H₁ H₂ : HCLPModel I)
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂) :
    (H₁.append H₂ hdisj).levels = H₁.levels ++ H₂.levels := by rfl

theorem append_support [DecidableEq I] (H₁ H₂ : HCLPModel I)
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂) :
    (H₁.append H₂ hdisj).support = H₁.support ∪ H₂.support := by
  ext c
  simp [mem_support_iff, or_and_right, exists_or]

theorem append_inClassOn {H₁ H₂ : HCLPModel I} {avail : Finset I} {t : ℕ}
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂)
    (h₁ : H₁.InClassOn avail t) (h₂ : H₂.InClassOn avail t) :
    (H₁.append H₂ hdisj).InClassOn avail t := by
  refine ⟨fun C hC ↦ ?_, fun C hC ↦ ?_⟩
  · rcases List.mem_append.mp hC with hC | hC
    · exact h₁.1 C hC
    · exact h₂.1 C hC
  · rcases List.mem_append.mp hC with hC | hC
    · exact h₁.2 C hC
    · exact h₂.2 C hC

/-- A single-level HCLP model `(C)`. -/
def singletonLevel (C : Finset I) : HCLPModel I where
  levels := [C]
  pairwise_disjoint := List.pairwise_singleton _ _

@[simp]
theorem singletonLevel_levels (C : Finset I) : (singletonLevel C).levels = [C] := by rfl

@[simp]
theorem singletonLevel_support [DecidableEq I] (C : Finset I) :
    (singletonLevel C).support = C := by
  simp [support, singletonLevel]

/-- Single-level membership in `C(t)` on `avail`. -/
theorem singletonLevel_inClassOn_iff (C avail : Finset I) (t : ℕ) :
    (singletonLevel C).InClassOn avail t ↔ C ⊆ avail ∧ C.card ≤ t := by
  simp [InClassOn, singletonLevel]

/-- Drop all empty level sets from an HCLP model (`main.tex:220`). -/
def removeEmpty (H : HCLPModel I) : HCLPModel I where
  levels := H.levels.filter (fun C ↦ decide C.Nonempty)
  pairwise_disjoint := H.pairwise_disjoint.filter _

@[simp]
theorem removeEmpty_levels (H : HCLPModel I) :
    H.removeEmpty.levels = H.levels.filter (fun C ↦ decide C.Nonempty) := by rfl

theorem removeEmpty_inClassOn {H : HCLPModel I} {avail : Finset I} {t : ℕ}
    (hH : H.InClassOn avail t) : H.removeEmpty.InClassOn avail t :=
  ⟨fun C hC ↦ hH.1 C (List.mem_of_mem_filter hC),
    fun C hC ↦ hH.2 C (List.mem_of_mem_filter hC)⟩

theorem removeEmpty_nonempty {H : HCLPModel I} {C : Finset I}
    (hC : C ∈ H.removeEmpty.levels) : C.Nonempty := by
  have h := (List.mem_filter.mp hC).2
  simpa using h

/-- Support is preserved when removing empty level sets. -/
theorem removeEmpty_support [DecidableEq I] (H : HCLPModel I) :
    H.removeEmpty.support = H.support := by
  ext c
  simp only [mem_support_iff, removeEmpty_levels, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨C, ⟨hC, _⟩, hc⟩
    exact ⟨C, hC, hc⟩
  · rintro ⟨C, hC, hc⟩
    exact ⟨C, ⟨hC, ⟨c, hc⟩⟩, hc⟩

/-- The non-commutative combination `H ∘ H'` of two HCLP models (`main.tex:430`):
`H ∘ H' = (C_1, ..., C_l, C'_1 \ σ(H), ..., C'_k \ σ(H))`. -/
def combine [DecidableEq I] (H H' : HCLPModel I) : HCLPModel I where
  levels := H.levels ++ H'.levels.map (· \ H.support)
  pairwise_disjoint := by
    refine List.pairwise_append.mpr ⟨H.pairwise_disjoint, ?_, ?_⟩
    · refine List.pairwise_map.mpr ?_
      exact H'.pairwise_disjoint.imp fun h ↦ h.mono Finset.sdiff_subset Finset.sdiff_subset
    · intro C₁ hC₁ C₂ hC₂
      obtain ⟨C', _, rfl⟩ := List.mem_map.mp hC₂
      exact Disjoint.mono_left (H.subset_support_of_mem hC₁) disjoint_sdiff_self_right

@[simp]
theorem combine_levels [DecidableEq I] (H H' : HCLPModel I) :
    (H.combine H').levels = H.levels ++ H'.levels.map (· \ H.support) := by rfl

theorem combine_prefix [DecidableEq I] (H H' : HCLPModel I) :
    H.levels <+: (H.combine H').levels :=
  ⟨H'.levels.map (· \ H.support), by rfl⟩

/-- `H ∘ H'` belongs to `C(t)` whenever `H` and `H'` belong to `C(t)` (`main.tex:431`). -/
theorem combine_inClassOn [DecidableEq I] {H H' : HCLPModel I} {avail : Finset I} {t : ℕ}
    (hH : H.InClassOn avail t) (hH' : H'.InClassOn avail t) :
    (H.combine H').InClassOn avail t := by
  refine ⟨fun C hC ↦ ?_, fun C hC ↦ ?_⟩
  · rcases List.mem_append.mp hC with hC | hC
    · exact hH.1 C hC
    · obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
      exact Finset.sdiff_subset.trans (hH'.1 C' hC')
  · rcases List.mem_append.mp hC with hC | hC
    · exact hH.2 C hC
    · obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
      exact (Finset.card_le_card Finset.sdiff_subset).trans (hH'.2 C' hC')

/-- Take a prefix of an HCLP model. -/
def take (H : HCLPModel I) (k : ℕ) : HCLPModel I where
  levels := H.levels.take k
  pairwise_disjoint := H.pairwise_disjoint.sublist (List.take_sublist k H.levels)

@[simp]
theorem take_levels (H : HCLPModel I) (k : ℕ) : (H.take k).levels = H.levels.take k := by rfl

/-- Take a suffix of an HCLP model. -/
def drop (H : HCLPModel I) (k : ℕ) : HCLPModel I where
  levels := H.levels.drop k
  pairwise_disjoint := H.pairwise_disjoint.sublist (List.drop_sublist k H.levels)

@[simp]
theorem drop_levels (H : HCLPModel I) (k : ℕ) : (H.drop k).levels = H.levels.drop k := by rfl

/-! ### Induced lexicographic weak order (`main.tex:213-220`) -/

/-- Recursive lexicographic strict relation `a ≺_L^⊕ b` along a list of level sets. -/
def listLt (S : HCLPStructure A I D) : List (Finset I) → A → A → Prop
  | [], _, _ => False
  | C :: rest, a, b => S.levelLt C a b ∨ (S.levelEquiv C a b ∧ listLt S rest a b)

/-- Recursive lexicographic indifference relation `a ≡_L^⊕ b` along a list of level sets. -/
def listEquiv (S : HCLPStructure A I D) : List (Finset I) → A → A → Prop
  | [], _, _ => True
  | C :: rest, a, b => S.levelEquiv C a b ∧ listEquiv S rest a b

/-- Recursive lexicographic non-strict relation `a ≼_L^⊕ b` along a list of level sets. -/
def listLe (S : HCLPStructure A I D) : List (Finset I) → A → A → Prop
  | [], _, _ => True
  | C :: rest, a, b => S.levelLt C a b ∨ (S.levelEquiv C a b ∧ listLe S rest a b)

@[simp]
theorem listLt_nil_iff (S : HCLPStructure A I D) (a b : A) :
    listLt S [] a b ↔ False := by rfl

theorem listLt_cons_iff (S : HCLPStructure A I D) (C : Finset I) (rest : List (Finset I))
    (a b : A) :
    listLt S (C :: rest) a b ↔ S.levelLt C a b ∨ (S.levelEquiv C a b ∧ listLt S rest a b) := by
  rfl

@[simp]
theorem listEquiv_nil_iff (S : HCLPStructure A I D) (a b : A) :
    listEquiv S [] a b ↔ True := by rfl

theorem listEquiv_cons_iff (S : HCLPStructure A I D) (C : Finset I) (rest : List (Finset I))
    (a b : A) :
    listEquiv S (C :: rest) a b ↔ S.levelEquiv C a b ∧ listEquiv S rest a b := by
  rfl

@[simp]
theorem listLe_nil_iff (S : HCLPStructure A I D) (a b : A) :
    listLe S [] a b ↔ True := by rfl

theorem listLe_cons_iff (S : HCLPStructure A I D) (C : Finset I) (rest : List (Finset I))
    (a b : A) :
    listLe S (C :: rest) a b ↔ S.levelLt C a b ∨ (S.levelEquiv C a b ∧ listLe S rest a b) := by
  rfl

instance instDecidableListLt (S : HCLPStructure A I D) :
    ∀ (L : List (Finset I)) (a b : A), Decidable (listLt S L a b)
  | [], a, b => decidable_of_iff False (listLt_nil_iff S a b).symm
  | C :: rest, a, b =>
    let _ := instDecidableListLt S rest a b
    decidable_of_iff (S.levelLt C a b ∨ (S.levelEquiv C a b ∧ listLt S rest a b))
      (listLt_cons_iff S C rest a b).symm

instance instDecidableListEquiv (S : HCLPStructure A I D) :
    ∀ (L : List (Finset I)) (a b : A), Decidable (listEquiv S L a b)
  | [], a, b => decidable_of_iff True (listEquiv_nil_iff S a b).symm
  | C :: rest, a, b =>
    let _ := instDecidableListEquiv S rest a b
    decidable_of_iff (S.levelEquiv C a b ∧ listEquiv S rest a b)
      (listEquiv_cons_iff S C rest a b).symm

instance instDecidableListLe (S : HCLPStructure A I D) :
    ∀ (L : List (Finset I)) (a b : A), Decidable (listLe S L a b)
  | [], a, b => decidable_of_iff True (listLe_nil_iff S a b).symm
  | C :: rest, a, b =>
    let _ := instDecidableListLe S rest a b
    decidable_of_iff (S.levelLt C a b ∨ (S.levelEquiv C a b ∧ listLe S rest a b))
      (listLe_cons_iff S C rest a b).symm

theorem listEquiv_iff_forall (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listEquiv S L a b ↔ ∀ C ∈ L, S.levelEquiv C a b := by
  induction L with
  | nil => simp [listEquiv]
  | cons C rest ih => simp [listEquiv, ih]

theorem listLe_iff_lt_or_equiv (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listLe S L a b ↔ listLt S L a b ∨ listEquiv S L a b := by
  induction L with
  | nil => simp [listLe, listLt, listEquiv]
  | cons C rest ih =>
    simp only [listLe, listLt, listEquiv, ih]
    tauto

/-- Two lists of level sets of equal length with pointwise equivalent `levelEquiv`
induce the same `listEquiv`. -/
theorem listEquiv_congr (S : HCLPStructure A I D) {L₁ L₂ : List (Finset I)} {a b : A}
    (hlen : L₁.length = L₂.length)
    (heq : ∀ (i : Fin L₁.length),
      S.levelEquiv L₁[i] a b ↔ S.levelEquiv (L₂[i.val]'(hlen ▸ i.isLt)) a b) :
    listEquiv S L₁ a b ↔ listEquiv S L₂ a b := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => simp [listEquiv]
    | cons _ _ => simp at hlen
  | cons C₁ r₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons C₂ r₂ =>
      have hlen' : r₁.length = r₂.length := Nat.succ.inj hlen
      simp only [listEquiv]
      exact and_congr (heq ⟨0, Nat.zero_lt_succ _⟩)
        (ih hlen' fun i ↦ heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Pointwise congruence for `listLt` on equal-length lists of level sets. -/
theorem listLt_congr (S : HCLPStructure A I D) {L₁ L₂ : List (Finset I)} {a b : A}
    (hlen : L₁.length = L₂.length)
    (hlt : ∀ (i : Fin L₁.length),
      S.levelLt L₁[i] a b ↔ S.levelLt (L₂[i.val]'(hlen ▸ i.isLt)) a b)
    (heq : ∀ (i : Fin L₁.length),
      S.levelEquiv L₁[i] a b ↔ S.levelEquiv (L₂[i.val]'(hlen ▸ i.isLt)) a b) :
    listLt S L₁ a b ↔ listLt S L₂ a b := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => simp [listLt]
    | cons _ _ => simp at hlen
  | cons C₁ r₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons C₂ r₂ =>
      have hlen' : r₁.length = r₂.length := Nat.succ.inj hlen
      simp only [listLt]
      exact or_congr (hlt ⟨0, Nat.zero_lt_succ _⟩)
        (and_congr (heq ⟨0, Nat.zero_lt_succ _⟩)
          (ih hlen' (fun i ↦ hlt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (fun i ↦ heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))

/-- Pointwise congruence for `listLe` on equal-length lists of level sets. -/
theorem listLe_congr (S : HCLPStructure A I D) {L₁ L₂ : List (Finset I)} {a b : A}
    (hlen : L₁.length = L₂.length)
    (hlt : ∀ (i : Fin L₁.length),
      S.levelLt L₁[i] a b ↔ S.levelLt (L₂[i.val]'(hlen ▸ i.isLt)) a b)
    (heq : ∀ (i : Fin L₁.length),
      S.levelEquiv L₁[i] a b ↔ S.levelEquiv (L₂[i.val]'(hlen ▸ i.isLt)) a b) :
    listLe S L₁ a b ↔ listLe S L₂ a b := by
  rw [listLe_iff_lt_or_equiv, listLe_iff_lt_or_equiv]
  exact or_congr (listLt_congr S hlen hlt heq) (listEquiv_congr S hlen heq)

theorem listEquiv_symm (S : HCLPStructure A I D) {L : List (Finset I)} {a b : A}
    (h : listEquiv S L a b) : listEquiv S L b a := by
  rw [listEquiv_iff_forall] at h ⊢
  exact fun C hC ↦ (h C hC).symm

theorem listLt_iff_not_le (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listLt S L a b ↔ ¬ listLe S L b a := by
  induction L with
  | nil => simp [listLt, listLe]
  | cons C rest ih =>
    simp only [listLt, listLe, ih]
    change (S.combineSet C a < S.combineSet C b ∨
      S.combineSet C a = S.combineSet C b ∧ ¬ listLe S rest b a) ↔
      ¬ (S.combineSet C b < S.combineSet C a ∨
        S.combineSet C b = S.combineSet C a ∧ listLe S rest b a)
    rcases lt_trichotomy (S.combineSet C a) (S.combineSet C b) with hlt | heq | hgt
    · simp [hlt, not_lt_of_gt hlt, ne_of_gt hlt]
    · simp [heq]
    · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt]

theorem listLe_total (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listLe S L a b ∨ listLe S L b a := by
  by_cases h : listLe S L b a
  · exact Or.inr h
  · exact Or.inl ((listLe_iff_lt_or_equiv S L a b).mpr
      (Or.inl ((listLt_iff_not_le S L a b).mpr h)))

theorem listLe_trans (S : HCLPStructure A I D) (L : List (Finset I)) {a b c : A}
    (hab : listLe S L a b) (hbc : listLe S L b c) : listLe S L a c := by
  induction L with
  | nil => trivial
  | cons C rest ih =>
    rcases hab with habLt | ⟨habEq, habRest⟩
    · rcases hbc with hbcLt | ⟨hbcEq, _⟩
      · exact Or.inl (lt_trans habLt hbcLt)
      · exact Or.inl (show S.combineSet C a < S.combineSet C c from hbcEq ▸ habLt)
    · rcases hbc with hbcLt | ⟨hbcEq, hbcRest⟩
      · exact Or.inl (show S.combineSet C a < S.combineSet C c from habEq.symm ▸ hbcLt)
      · exact Or.inr ⟨habEq.trans hbcEq, ih habRest hbcRest⟩

theorem listEquiv_iff_le_and_le (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listEquiv S L a b ↔ listLe S L a b ∧ listLe S L b a := by
  induction L with
  | nil => simp [listEquiv, listLe]
  | cons C rest ih =>
    simp only [listEquiv, listLe, ih]
    change (S.combineSet C a = S.combineSet C b ∧ listLe S rest a b ∧ listLe S rest b a) ↔
      (S.combineSet C a < S.combineSet C b ∨
        S.combineSet C a = S.combineSet C b ∧ listLe S rest a b) ∧
      (S.combineSet C b < S.combineSet C a ∨
        S.combineSet C b = S.combineSet C a ∧ listLe S rest b a)
    rcases lt_trichotomy (S.combineSet C a) (S.combineSet C b) with hlt | heq | hgt
    · simp [ne_of_lt hlt, ne_of_gt hlt, not_lt_of_gt hlt]
    · simp [heq]
    · simp [ne_of_gt hgt, ne_of_lt hgt, not_lt_of_gt hgt]

theorem listEquiv_append (S : HCLPStructure A I D) (L₁ L₂ : List (Finset I)) (a b : A) :
    listEquiv S (L₁ ++ L₂) a b ↔ listEquiv S L₁ a b ∧ listEquiv S L₂ a b := by
  simp [listEquiv_iff_forall, or_imp, forall_and]

theorem listLt_append (S : HCLPStructure A I D) (L₁ L₂ : List (Finset I)) (a b : A) :
    listLt S (L₁ ++ L₂) a b ↔ listLt S L₁ a b ∨ (listEquiv S L₁ a b ∧ listLt S L₂ a b) := by
  induction L₁ with
  | nil => simp [listLt, listEquiv]
  | cons C rest ih =>
    simp only [List.cons_append, listLt, listEquiv, ih]
    tauto

theorem listLe_append (S : HCLPStructure A I D) (L₁ L₂ : List (Finset I)) (a b : A) :
    listLe S (L₁ ++ L₂) a b ↔ listLt S L₁ a b ∨ (listEquiv S L₁ a b ∧ listLe S L₂ a b) := by
  rw [listLe_iff_lt_or_equiv, listLt_append, listEquiv_append, listLe_iff_lt_or_equiv]
  tauto

theorem listEquiv_filter_nonempty (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listEquiv S (L.filter (fun C ↦ decide C.Nonempty)) a b ↔ listEquiv S L a b := by
  induction L with
  | nil => simp [listEquiv]
  | cons C rest ih =>
    by_cases hC : C.Nonempty
    · simp [hC, listEquiv, ih]
    · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      simp [hCe, listEquiv, ih]

theorem listLt_filter_nonempty (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listLt S (L.filter (fun C ↦ decide C.Nonempty)) a b ↔ listLt S L a b := by
  induction L with
  | nil => simp [listLt]
  | cons C rest ih =>
    by_cases hC : C.Nonempty
    · simp [hC, listLt, ih]
    · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      simp [hCe, listLt, ih]

theorem listLe_filter_nonempty (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listLe S (L.filter (fun C ↦ decide C.Nonempty)) a b ↔ listLe S L a b := by
  rw [listLe_iff_lt_or_equiv, listLe_iff_lt_or_equiv,
    listLt_filter_nonempty, listEquiv_filter_nonempty]

/-- Indexed characterization of `listEquiv` matching Condition (I) of `main.tex:215`. -/
theorem listEquiv_iff_indexed (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listEquiv S L a b ↔ ∀ i : Fin L.length, S.levelEquiv L[i] a b := by
  rw [listEquiv_iff_forall]
  constructor
  · intro h i
    exact h L[i] (List.getElem_mem i.isLt)
  · intro h C hC
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
    exact h ⟨i, hi⟩

/-- Indexed characterization of `listLt` matching Condition (II) of `main.tex:216-217`. -/
theorem listLt_iff_indexed (S : HCLPStructure A I D) (L : List (Finset I)) (a b : A) :
    listLt S L a b ↔
      ∃ i : Fin L.length, S.levelLt L[i] a b ∧ ∀ j : Fin L.length, j < i →
        S.levelEquiv L[j] a b := by
  induction L with
  | nil => simp [listLt]
  | cons C rest ih =>
    constructor
    · intro h
      rcases h with hlt | ⟨heq, hrest⟩
      · refine ⟨⟨0, Nat.zero_lt_succ _⟩, hlt, ?_⟩
        intro j hj
        exact absurd hj (Nat.not_lt_zero _)
      · obtain ⟨i, hlt, hprev⟩ := ih.mp hrest
        refine ⟨i.succ, hlt, ?_⟩
        intro j
        refine Fin.cases (fun _ ↦ heq) (fun j' hj ↦ ?_) j
        exact hprev j' (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hlt, hprev⟩
      refine Fin.cases ?_ ?_ i hlt hprev
      · intro hlt _
        exact Or.inl hlt
      · intro i' hlt hprev
        refine Or.inr ⟨hprev ⟨0, Nat.zero_lt_succ _⟩ (Fin.succ_pos i'), ih.mpr ⟨i', hlt, ?_⟩⟩
        intro j' hj'
        exact hprev j'.succ (Fin.succ_lt_succ_iff.mpr hj')

/-- The non-strict weak order `a ≼_H^⊕ b` induced by an HCLP model `H` (`main.tex:213-218`). -/
def preceq (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) : Prop :=
  listLe S H.levels a b

/-- The strict weak order `a ≺_H^⊕ b` induced by an HCLP model `H` (`main.tex:219`). -/
def prec (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) : Prop :=
  listLt S H.levels a b

/-- The indifference relation `a ≡_H^⊕ b` induced by an HCLP model `H` (`main.tex:219`). -/
def equiv (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) : Prop :=
  listEquiv S H.levels a b

theorem preceq_iff_listLe (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.preceq S a b ↔ listLe S H.levels a b := by rfl

theorem prec_iff_listLt (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.prec S a b ↔ listLt S H.levels a b := by rfl

theorem equiv_iff_listEquiv (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.equiv S a b ↔ listEquiv S H.levels a b := by rfl

instance instDecidablePreceq (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    Decidable (H.preceq S a b) :=
  decidable_of_iff (listLe S H.levels a b) (H.preceq_iff_listLe S a b).symm

instance instDecidablePrec (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    Decidable (H.prec S a b) :=
  decidable_of_iff (listLt S H.levels a b) (H.prec_iff_listLt S a b).symm

instance instDecidableEquiv (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    Decidable (H.equiv S a b) :=
  decidable_of_iff (listEquiv S H.levels a b) (H.equiv_iff_listEquiv S a b).symm

/-- The weak order `≼_H^⊕` packaged as a `Cslib.GameTheory.SocialChoice.WeakRanking`
(`main.tex:213`). -/
def toWeakRanking (H : HCLPModel I) (S : HCLPStructure A I D) : WeakRanking A where
  AtLeast := H.preceq S
  total := listLe_total S H.levels
  trans _ _ _ := listLe_trans S H.levels

@[simp]
theorem toWeakRanking_atLeast_iff (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    (H.toWeakRanking S).AtLeast a b ↔ H.preceq S a b := by rfl

@[simp]
theorem toWeakRanking_prefers_iff (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    (H.toWeakRanking S).Prefers a b ↔ H.prec S a b :=
  (listLt_iff_not_le S H.levels a b).symm

/-- Exact correspondence with Conditions (I) and (II) of `main.tex:214-218`. -/
theorem preceq_iff_paper (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.preceq S a b ↔
      (∀ i : Fin H.levels.length, S.levelEquiv H.levels[i] a b) ∨
      (∃ i : Fin H.levels.length, S.levelLt H.levels[i] a b ∧
        ∀ j : Fin H.levels.length, j < i → S.levelEquiv H.levels[j] a b) := by
  rw [preceq, listLe_iff_lt_or_equiv, listLt_iff_indexed, listEquiv_iff_indexed, or_comm]

theorem prec_iff_not_preceq (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.prec S a b ↔ ¬ H.preceq S b a :=
  listLt_iff_not_le S H.levels a b

theorem prec_iff_preceq_and_not_preceq (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.prec S a b ↔ H.preceq S a b ∧ ¬ H.preceq S b a := by
  rw [prec_iff_not_preceq]
  exact ⟨fun h ↦ ⟨(listLe_total S H.levels a b).resolve_right h, h⟩, fun h ↦ h.2⟩

theorem equiv_iff_preceq_and_preceq (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.equiv S a b ↔ H.preceq S a b ∧ H.preceq S b a :=
  listEquiv_iff_le_and_le S H.levels a b

theorem preceq_iff_prec_or_equiv (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.preceq S a b ↔ H.prec S a b ∨ H.equiv S a b :=
  listLe_iff_lt_or_equiv S H.levels a b

theorem prec_append_iff (H₁ H₂ : HCLPModel I)
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂)
    (S : HCLPStructure A I D) (a b : A) :
    (H₁.append H₂ hdisj).prec S a b ↔
      H₁.prec S a b ∨ (H₁.equiv S a b ∧ H₂.prec S a b) :=
  listLt_append S H₁.levels H₂.levels a b

theorem preceq_append_iff (H₁ H₂ : HCLPModel I)
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂)
    (S : HCLPStructure A I D) (a b : A) :
    (H₁.append H₂ hdisj).preceq S a b ↔
      H₁.prec S a b ∨ (H₁.equiv S a b ∧ H₂.preceq S a b) :=
  listLe_append S H₁.levels H₂.levels a b

theorem equiv_append_iff (H₁ H₂ : HCLPModel I)
    (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ H₂.levels, Disjoint C₁ C₂)
    (S : HCLPStructure A I D) (a b : A) :
    (H₁.append H₂ hdisj).equiv S a b ↔ H₁.equiv S a b ∧ H₂.equiv S a b :=
  listEquiv_append S H₁.levels H₂.levels a b

@[simp]
theorem empty_preceq (S : HCLPStructure A I D) (a b : A) :
    (empty : HCLPModel I).preceq S a b := by
  simp [preceq, empty]

@[simp]
theorem not_empty_prec (S : HCLPStructure A I D) (a b : A) :
    ¬ (empty : HCLPModel I).prec S a b := by
  simp [prec, empty]

@[simp]
theorem empty_equiv (S : HCLPStructure A I D) (a b : A) :
    (empty : HCLPModel I).equiv S a b := by
  simp [equiv, empty]

@[simp]
theorem preceq_singletonLevel_iff (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    (singletonLevel C).preceq S a b ↔ S.levelLe C a b := by
  simp [preceq, singletonLevel, listLe, S.levelLe_iff_lt_or_equiv]

@[simp]
theorem prec_singletonLevel_iff (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    (singletonLevel C).prec S a b ↔ S.levelLt C a b := by
  simp [prec, singletonLevel, listLt]

@[simp]
theorem equiv_singletonLevel_iff (S : HCLPStructure A I D) (C : Finset I) (a b : A) :
    (singletonLevel C).equiv S a b ↔ S.levelEquiv C a b := by
  simp [equiv, singletonLevel, listEquiv]

/-- Empty level sets do not affect `≼_H^⊕`, `≺_H^⊕`, or `≡_H^⊕` (`main.tex:220`). -/
theorem preceq_removeEmpty_iff (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.removeEmpty.preceq S a b ↔ H.preceq S a b :=
  listLe_filter_nonempty S H.levels a b

theorem prec_removeEmpty_iff (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.removeEmpty.prec S a b ↔ H.prec S a b :=
  listLt_filter_nonempty S H.levels a b

theorem equiv_removeEmpty_iff (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.removeEmpty.equiv S a b ↔ H.equiv S a b :=
  listEquiv_filter_nonempty S H.levels a b

end HCLPModel

/-! ### Preference Statements, Satisfaction, and Consistency (`main.tex:252-263`) -/

/-- A preference statement `φ ∈ L^A = L_≤^A ∪ L_<^A` (`main.tex:252`).
When `isStrict = false`, it represents `lhs ≤ rhs`; when `isStrict = true`, it represents
`lhs < rhs`. -/
@[ext]
structure PrefStmt (A : Type u) where
  /-- The preferred alternative `α_φ`. -/
  lhs : A
  /-- The less-preferred alternative `β_φ`. -/
  rhs : A
  /-- Whether the preference statement is strict (`true` for `<`, `false` for `≤`). -/
  isStrict : Bool
  deriving DecidableEq

namespace PrefStmt

variable {A : Type u}

/-- Non-strict preference statement `a ≤ b` in `L_≤^A`. -/
def le (a b : A) : PrefStmt A := ⟨a, b, false⟩

/-- Strict preference statement `a < b` in `L_<^A`. -/
def lt (a b : A) : PrefStmt A := ⟨a, b, true⟩

/-- Non-strict relaxation `α_φ ≤ β_φ` of a preference statement `φ` (`main.tex:252`). -/
def toNonStrict (φ : PrefStmt A) : PrefStmt A := ⟨φ.lhs, φ.rhs, false⟩

/-- Logical negation `¬φ` of a preference statement (`main.tex:296`):
`¬(α ≤ β) = (β < α)` and `¬(α < β) = (β ≤ α)`. -/
def neg (φ : PrefStmt A) : PrefStmt A := ⟨φ.rhs, φ.lhs, !φ.isStrict⟩

@[simp]
theorem le_lhs (a b : A) : (le a b).lhs = a := by rfl

@[simp]
theorem le_rhs (a b : A) : (le a b).rhs = b := by rfl

@[simp]
theorem le_isStrict (a b : A) : (le a b).isStrict = false := by rfl

@[simp]
theorem lt_lhs (a b : A) : (lt a b).lhs = a := by rfl

@[simp]
theorem lt_rhs (a b : A) : (lt a b).rhs = b := by rfl

@[simp]
theorem lt_isStrict (a b : A) : (lt a b).isStrict = true := by rfl

@[simp]
theorem toNonStrict_lhs (φ : PrefStmt A) : φ.toNonStrict.lhs = φ.lhs := by rfl

@[simp]
theorem toNonStrict_rhs (φ : PrefStmt A) : φ.toNonStrict.rhs = φ.rhs := by rfl

@[simp]
theorem toNonStrict_isStrict (φ : PrefStmt A) : φ.toNonStrict.isStrict = false := by rfl

@[simp]
theorem neg_lhs (φ : PrefStmt A) : φ.neg.lhs = φ.rhs := by rfl

@[simp]
theorem neg_rhs (φ : PrefStmt A) : φ.neg.rhs = φ.lhs := by rfl

@[simp]
theorem neg_isStrict (φ : PrefStmt A) : φ.neg.isStrict = !φ.isStrict := by rfl

@[simp]
theorem neg_le (a b : A) : (le a b).neg = lt b a := by rfl

@[simp]
theorem neg_lt (a b : A) : (lt a b).neg = le b a := by rfl

@[simp]
theorem neg_neg (φ : PrefStmt A) : φ.neg.neg = φ := by
  cases φ
  simp [neg]

end PrefStmt

/-- The non-strict version `Γ^(≤) = {α_φ ≤ β_φ | φ ∈ Γ}` of a set of preference statements
(`main.tex:252`). -/
def destrict {A : Type u} (Γ : Set (PrefStmt A)) : Set (PrefStmt A) :=
  PrefStmt.toNonStrict '' Γ

/-- Membership characterization for `destrict`. -/
theorem mem_destrict_iff {A : Type u} {Γ : Set (PrefStmt A)} {ψ : PrefStmt A} :
    ψ ∈ destrict Γ ↔ ∃ φ ∈ Γ, φ.toNonStrict = ψ := by rfl

/-- The non-strict version `Γ^(≤)` for a `Finset` of preference statements. -/
def destrictFinset {A : Type u} [DecidableEq A] (Γ : Finset (PrefStmt A)) :
    Finset (PrefStmt A) :=
  Γ.image PrefStmt.toNonStrict

/-- Coercion of `destrictFinset` to `Set` equals `destrict`. -/
theorem coe_destrictFinset {A : Type u} [DecidableEq A] (Γ : Finset (PrefStmt A)) :
    (destrictFinset Γ : Set (PrefStmt A)) = destrict (Γ : Set (PrefStmt A)) := by
  simp [destrictFinset, destrict]

namespace HCLPModel

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D]

/-- Satisfaction `H ⊨^⊕ φ` of a single preference statement (Definition 2.3, `main.tex:254-258`). -/
def Satisfies (H : HCLPModel I) (S : HCLPStructure A I D) (φ : PrefStmt A) : Prop :=
  if φ.isStrict then H.prec S φ.lhs φ.rhs else H.preceq S φ.lhs φ.rhs

theorem satisfies_iff (H : HCLPModel I) (S : HCLPStructure A I D) (φ : PrefStmt A) :
    H.Satisfies S φ ↔ if φ.isStrict then H.prec S φ.lhs φ.rhs else H.preceq S φ.lhs φ.rhs := by
  rfl

instance instDecidableSatisfies (H : HCLPModel I) (S : HCLPStructure A I D) (φ : PrefStmt A) :
    Decidable (H.Satisfies S φ) :=
  decidable_of_iff (if φ.isStrict then H.prec S φ.lhs φ.rhs else H.preceq S φ.lhs φ.rhs)
    (H.satisfies_iff S φ).symm

@[simp]
theorem satisfies_le_iff (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.Satisfies S (PrefStmt.le a b) ↔ H.preceq S a b := by rfl

@[simp]
theorem satisfies_lt_iff (H : HCLPModel I) (S : HCLPStructure A I D) (a b : A) :
    H.Satisfies S (PrefStmt.lt a b) ↔ H.prec S a b := by rfl

@[simp]
theorem satisfies_toNonStrict_iff (H : HCLPModel I) (S : HCLPStructure A I D) (φ : PrefStmt A) :
    H.Satisfies S φ.toNonStrict ↔ H.preceq S φ.lhs φ.rhs := by rfl

theorem satisfies_neg_iff (H : HCLPModel I) (S : HCLPStructure A I D) (φ : PrefStmt A) :
    H.Satisfies S φ.neg ↔ ¬ H.Satisfies S φ := by
  rcases φ with ⟨a, b, s⟩
  cases s
  · simp [Satisfies, PrefStmt.neg, prec_iff_not_preceq]
  · simp [Satisfies, PrefStmt.neg, prec_iff_not_preceq]

theorem satisfies_of_prec (H : HCLPModel I) (S : HCLPStructure A I D) {φ : PrefStmt A}
    (h : H.prec S φ.lhs φ.rhs) : H.Satisfies S φ := by
  unfold Satisfies
  split_ifs
  · exact h
  · exact (H.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mpr (Or.inl h)

theorem preceq_of_satisfies (H : HCLPModel I) (S : HCLPStructure A I D) {φ : PrefStmt A}
    (h : H.Satisfies S φ) : H.preceq S φ.lhs φ.rhs := by
  unfold Satisfies at h
  split_ifs at h
  · exact (H.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mpr (Or.inl h)
  · exact h

/-- Satisfaction `H ⊨^⊕ Γ` of a set of preference statements (Definition 2.3,
`main.tex:259-260`). -/
def SatisfiesSet (H : HCLPModel I) (S : HCLPStructure A I D) (Γ : Set (PrefStmt A)) : Prop :=
  ∀ φ ∈ Γ, H.Satisfies S φ

/-- Semantic characterization of `SatisfiesSet`. -/
theorem satisfiesSet_iff (H : HCLPModel I) (S : HCLPStructure A I D) (Γ : Set (PrefStmt A)) :
    H.SatisfiesSet S Γ ↔ ∀ φ ∈ Γ, H.Satisfies S φ := by rfl

/-- Monotonicity of `SatisfiesSet` under subset inclusion. -/
theorem SatisfiesSet.mono {H : HCLPModel I} {S : HCLPStructure A I D}
    {Γ₁ Γ₂ : Set (PrefStmt A)} (h : H.SatisfiesSet S Γ₂) (hsub : Γ₁ ⊆ Γ₂) :
    H.SatisfiesSet S Γ₁ :=
  fun φ hφ ↦ h φ (hsub hφ)

theorem satisfiesSet_destrict_iff (H : HCLPModel I) (S : HCLPStructure A I D)
    (Γ : Set (PrefStmt A)) :
    H.SatisfiesSet S (destrict Γ) ↔ ∀ φ ∈ Γ, H.preceq S φ.lhs φ.rhs := by
  constructor
  · intro h φ hφ
    exact h φ.toNonStrict ⟨φ, hφ, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

theorem satisfiesSet_destrict_of_satisfiesSet {H : HCLPModel I} {S : HCLPStructure A I D}
    {Γ : Set (PrefStmt A)} (h : H.SatisfiesSet S Γ) :
    H.SatisfiesSet S (destrict Γ) :=
  (H.satisfiesSet_destrict_iff S Γ).mpr fun φ hφ ↦ H.preceq_of_satisfies S (h φ hφ)

theorem satisfiesSet_removeEmpty_iff (H : HCLPModel I) (S : HCLPStructure A I D)
    (Γ : Set (PrefStmt A)) :
    H.removeEmpty.SatisfiesSet S Γ ↔ H.SatisfiesSet S Γ := by
  refine forall₂_congr fun φ _ ↦ ?_
  unfold Satisfies
  split_ifs
  · exact H.prec_removeEmpty_iff S φ.lhs φ.rhs
  · exact H.preceq_removeEmpty_iff S φ.lhs φ.rhs

end HCLPModel

namespace HCLPStructure

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D]

/-- `C(t)`-consistency of a set of preference statements `Γ` restricted to available
evaluations `avail` (Definition 2.4, `main.tex:262-263`). -/
def ConsistentOn (S : HCLPStructure A I D) (avail : Finset I) (t : ℕ)
    (Γ : Set (PrefStmt A)) : Prop :=
  ∃ H : HCLPModel I, H.InClassOn avail t ∧ H.SatisfiesSet S Γ

/-- `C(t)`-consistency of `Γ` with respect to an HCLP structure `S` (Definition 2.4,
`main.tex:262-263`). -/
def Consistent (S : HCLPStructure A I D) (t : ℕ) (Γ : Set (PrefStmt A)) : Prop :=
  S.ConsistentOn S.evals t Γ

/-- Semantic characterization of `ConsistentOn`. -/
theorem consistentOn_iff (S : HCLPStructure A I D) (avail : Finset I) (t : ℕ)
    (Γ : Set (PrefStmt A)) :
    S.ConsistentOn avail t Γ ↔ ∃ H : HCLPModel I, H.InClassOn avail t ∧ H.SatisfiesSet S Γ := by
  rfl

/-- `Consistent` unfolds to `ConsistentOn` on `S.evals`. -/
theorem consistent_iff_consistentOn (S : HCLPStructure A I D) (t : ℕ) (Γ : Set (PrefStmt A)) :
    S.Consistent t Γ ↔ S.ConsistentOn S.evals t Γ := by rfl

/-- Semantic characterization of `Consistent`. -/
theorem consistent_iff (S : HCLPStructure A I D) (t : ℕ) (Γ : Set (PrefStmt A)) :
    S.Consistent t Γ ↔ ∃ H : HCLPModel I, H.InClass S t ∧ H.SatisfiesSet S Γ := by rfl

end HCLPStructure

end Papers.arxiv_2410_23934
