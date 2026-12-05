module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Semirings, Elementwise Mappings, and Semantic Operators

This module formalizes the commutative semirings, elementwise mappings, variable assignments,
and semantic operators of *"A Compositional Atlas for Algebraic Circuits"* (`arXiv:2412.05481`,
Sections 2–4):

- Concrete commutative semirings: `BoolSemiring` ($\mathcal{B}$) and `MaxTimesSemiring`
  ($\mathcal{M}$), complementing Mathlib's `ℝ≥0` ($\mathcal{P}$), `ℕ`, `ℕ × ℕ`, `ℝ≥0 × ℝ≥0`,
  and `MaxTropical`.
- Elementwise mappings: `supportMap` (`defn:support_mapping`), `invMap` ($\tau_{-1}$),
  and `powMap` ($\tau_\beta$).
- Variable assignments (`Assign`, `override`, `restrict`) and semantic operators (`aggFn`,
  `prodFn`, `mapFn`, `factorizedFn`, `amcValue`, `twoAMCValue`).
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal BigOperators

/-! ## Concrete Commutative Semirings -/

/-- The Boolean commutative semiring `({⊥, ⊤}, ∨, ∧, ⊥, ⊤)` (`main.tex:295`). -/
@[ext]
structure BoolSemiring where
  /-- The underlying Boolean truth value. -/
  val : Bool
  deriving DecidableEq, Fintype

namespace BoolSemiring

/-- The Boolean semiring is a commutative semiring. -/
instance : CommSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  add_assoc a b c := by cases a; cases b; cases c; apply BoolSemiring.ext; exact Bool.or_assoc ..
  zero_add a := by cases a; apply BoolSemiring.ext; exact Bool.false_or _
  add_zero a := by cases a; apply BoolSemiring.ext; exact Bool.or_false _
  nsmul n a := if n = 0 then ⟨false⟩ else a
  nsmul_zero a := rfl
  nsmul_succ n a := by
    cases n with
    | zero =>
      cases a with
      | mk b => cases b <;> rfl
    | succ m =>
      cases a with
      | mk b => cases b <;> rfl
  add_comm a b := by cases a; cases b; apply BoolSemiring.ext; exact Bool.or_comm ..
  left_distrib a b c := by
    cases a; cases b; cases c; apply BoolSemiring.ext; exact Bool.and_or_distrib_left ..
  right_distrib a b c := by
    cases a; cases b; cases c; apply BoolSemiring.ext; exact Bool.and_or_distrib_right ..
  zero_mul a := by
    cases a with
    | mk b => apply BoolSemiring.ext; exact Bool.false_and b
  mul_zero a := by
    cases a with
    | mk b => apply BoolSemiring.ext; exact Bool.and_false b
  mul_assoc a b c := by cases a; cases b; cases c; apply BoolSemiring.ext; exact Bool.and_assoc ..
  one_mul a := by
    cases a with
    | mk b => apply BoolSemiring.ext; exact Bool.true_and b
  mul_one a := by
    cases a with
    | mk b => apply BoolSemiring.ext; exact Bool.and_true b
  npow n a := if n = 0 then ⟨true⟩ else a
  npow_zero a := rfl
  npow_succ n a := by
    cases n with
    | zero =>
      cases a with
      | mk b => cases b <;> rfl
    | succ m =>
      cases a with
      | mk b => cases b <;> rfl
  natCast n := if n = 0 then ⟨false⟩ else ⟨true⟩
  natCast_zero := rfl
  natCast_succ n := by cases n <;> rfl
  mul_comm a b := by cases a; cases b; apply BoolSemiring.ext; exact Bool.and_comm ..

@[simp] theorem zero_val : (0 : BoolSemiring).val = false := rfl
@[simp] theorem one_val : (1 : BoolSemiring).val = true := rfl
@[simp] theorem add_val (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := rfl
@[simp] theorem mul_val (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := rfl

instance : NoZeroDivisors BoolSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    cases a with
    | mk va =>
      cases b with
      | mk vb =>
        cases va <;> cases vb
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (Bool.noConfusion (congrArg BoolSemiring.val h))

/-- In `BoolSemiring`, a sum is zero iff both summands are zero (zero-sum-free). -/
theorem add_eq_zero_iff (a b : BoolSemiring) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  cases a with
  | mk va =>
    cases b with
    | mk vb =>
      cases va <;> cases vb <;> simp [BoolSemiring.ext_iff]

/-- The Boolean semiring is idempotent (`1 ⊕ 1 = 1`). -/
@[simp]
theorem one_add_one : (1 : BoolSemiring) + 1 = 1 := rfl

/-- `1 ≠ 0` in `BoolSemiring`. -/
theorem one_ne_zero : (1 : BoolSemiring) ≠ 0 := by
  intro h
  exact Bool.noConfusion (congrArg BoolSemiring.val h)

/-- A finite sum in `BoolSemiring` is `1` iff some term is `1`. -/
theorem sum_eq_one_iff {α : Type*} (s : Finset α) (f : α → BoolSemiring) :
    (∑ a ∈ s, f a) = 1 ↔ ∃ a ∈ s, f a = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BoolSemiring.ext_iff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    cases hfa : (f a).val <;> cases hsum : (∑ x ∈ s, f x).val
    · have h2 : ∑ x ∈ s, f x ≠ 1 := fun h ↦ by
        have := congrArg BoolSemiring.val h
        rw [hsum] at this
        exact Bool.noConfusion this
      have h3 : ∀ x ∈ s, f x ≠ 1 := fun x hx hfx ↦ h2 (ih.mpr ⟨x, hx, hfx⟩)
      constructor
      · intro h
        have hv := congrArg BoolSemiring.val h
        simp [hfa, hsum] at hv
      · rintro ⟨x, hx, hfx⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · have hv := congrArg BoolSemiring.val hfx
          rw [hfa] at hv
          exact Bool.noConfusion hv
        · exact (h3 x hx' hfx).elim
    · have h2 : ∑ x ∈ s, f x = 1 := BoolSemiring.ext hsum
      obtain ⟨x, hx, hfx⟩ := ih.mp h2
      refine iff_of_true (BoolSemiring.ext (by simp [hfa, hsum]))
        ⟨x, Finset.mem_insert_of_mem hx, hfx⟩
    · refine iff_of_true (BoolSemiring.ext (by simp [hfa, hsum]))
        ⟨a, Finset.mem_insert_self a s, BoolSemiring.ext hfa⟩
    · refine iff_of_true (BoolSemiring.ext (by simp [hfa, hsum]))
        ⟨a, Finset.mem_insert_self a s, BoolSemiring.ext hfa⟩

/-- A finite sum in `BoolSemiring` is `0` iff all terms are `0`. -/
theorem sum_eq_zero_iff {α : Type*} (s : Finset α) (f : α → BoolSemiring) :
    (∑ a ∈ s, f a) = 0 ↔ ∀ a ∈ s, f a = 0 := by
  have hne : ∀ x : BoolSemiring, x = 0 ↔ x ≠ 1 := by
    rintro ⟨b⟩; cases b <;> simp [BoolSemiring.ext_iff]
  rw [hne, ne_eq, sum_eq_one_iff]
  push Not
  exact forall₂_congr fun a _ ↦ (hne (f a)).symm

/-- A finite product in `BoolSemiring` is `1` iff all factors are `1`. -/
theorem prod_eq_one_iff {α : Type*} (s : Finset α) (f : α → BoolSemiring) :
    (∏ a ∈ s, f a) = 1 ↔ ∀ a ∈ s, f a = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases hfa : (f a).val <;> cases hprod : (∏ x ∈ s, f x).val
    · refine iff_of_false (fun h ↦ by
        have hv := congrArg BoolSemiring.val h; simp [hfa] at hv) (fun h ↦ by
        have hv := congrArg BoolSemiring.val (h a (Finset.mem_insert_self a s))
        rw [hfa] at hv; exact Bool.noConfusion hv)
    · refine iff_of_false (fun h ↦ by
        have hv := congrArg BoolSemiring.val h; simp [hfa] at hv) (fun h ↦ by
        have hv := congrArg BoolSemiring.val (h a (Finset.mem_insert_self a s))
        rw [hfa] at hv; exact Bool.noConfusion hv)
    · refine iff_of_false (fun h ↦ by
        have hv := congrArg BoolSemiring.val h; simp [hprod] at hv) (fun h ↦ by
        have h1 : ∏ x ∈ s, f x = 1 := ih.mpr fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
        have hv := congrArg BoolSemiring.val h1
        rw [hprod] at hv; exact Bool.noConfusion hv)
    · have h2 : ∀ x ∈ s, f x = 1 := ih.mp (BoolSemiring.ext hprod)
      refine iff_of_true (BoolSemiring.ext (by simp [hfa, hprod])) fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact BoolSemiring.ext hfa
      · exact h2 x hx'

end BoolSemiring

/-- The `(max, ·)` commutative semiring `(ℝ≥0, max, ·, 0, 1)` (`main.tex:295`). -/
@[ext]
structure MaxTimesSemiring where
  /-- The underlying nonnegative real value. -/
  val : ℝ≥0

namespace MaxTimesSemiring

/-- The `(max, ·)` semiring over `ℝ≥0` is a commutative semiring. -/
noncomputable instance : CommSemiring MaxTimesSemiring where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨max a.val b.val⟩
  mul a b := ⟨a.val * b.val⟩
  add_assoc a b c := by apply MaxTimesSemiring.ext; exact max_assoc a.val b.val c.val
  zero_add a := by apply MaxTimesSemiring.ext; exact max_eq_right zero_le
  add_zero a := by apply MaxTimesSemiring.ext; exact max_eq_left zero_le
  nsmul n a := if n = 0 then ⟨0⟩ else a
  nsmul_zero a := rfl
  nsmul_succ n a := by
    cases n with
    | zero => apply MaxTimesSemiring.ext; exact (max_eq_right zero_le).symm
    | succ m => apply MaxTimesSemiring.ext; exact (max_self a.val).symm
  add_comm a b := by apply MaxTimesSemiring.ext; exact max_comm a.val b.val
  left_distrib a b c := by
    apply MaxTimesSemiring.ext
    exact mul_max_of_nonneg b.val c.val zero_le
  right_distrib a b c := by
    apply MaxTimesSemiring.ext
    exact max_mul_of_nonneg a.val b.val zero_le
  zero_mul a := by apply MaxTimesSemiring.ext; exact zero_mul a.val
  mul_zero a := by apply MaxTimesSemiring.ext; exact mul_zero a.val
  mul_assoc a b c := by apply MaxTimesSemiring.ext; exact mul_assoc a.val b.val c.val
  one_mul a := by apply MaxTimesSemiring.ext; exact one_mul a.val
  mul_one a := by apply MaxTimesSemiring.ext; exact mul_one a.val
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := by apply MaxTimesSemiring.ext; exact pow_zero a.val
  npow_succ n a := by apply MaxTimesSemiring.ext; exact pow_succ a.val n
  natCast n := if n = 0 then ⟨0⟩ else ⟨1⟩
  natCast_zero := rfl
  natCast_succ n := by
    cases n with
    | zero => apply MaxTimesSemiring.ext; exact (max_eq_right zero_le).symm
    | succ m => apply MaxTimesSemiring.ext; exact (max_self (1 : ℝ≥0)).symm
  mul_comm a b := by apply MaxTimesSemiring.ext; exact mul_comm a.val b.val

@[simp] theorem zero_val : (0 : MaxTimesSemiring).val = 0 := rfl
@[simp] theorem one_val : (1 : MaxTimesSemiring).val = 1 := rfl
@[simp] theorem add_val (a b : MaxTimesSemiring) : (a + b).val = max a.val b.val := rfl
@[simp] theorem mul_val (a b : MaxTimesSemiring) : (a * b).val = a.val * b.val := rfl

instance : NoZeroDivisors MaxTimesSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hval : a.val * b.val = 0 := congrArg MaxTimesSemiring.val h
    rcases mul_eq_zero.mp hval with ha | hb
    · exact Or.inl (MaxTimesSemiring.ext ha)
    · exact Or.inr (MaxTimesSemiring.ext hb)

/-- The `(max, ·)` semiring is idempotent (`1 ⊕ 1 = 1`). -/
@[simp]
theorem one_add_one : (1 : MaxTimesSemiring) + 1 = 1 := by
  apply MaxTimesSemiring.ext; exact max_self 1

/-- A finite sum in `MaxTimesSemiring` equals the `Finset.sup` of underlying `ℝ≥0` values. -/
theorem val_sum_eq_sup {α : Type*} (s : Finset α) (f : α → MaxTimesSemiring) :
    (∑ a ∈ s, f a).val = s.sup (fun a ↦ (f a).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, add_val, ih]

/-- A finite product in `MaxTimesSemiring` has value equal to the product of underlying values. -/
theorem val_prod {α : Type*} (s : Finset α) (f : α → MaxTimesSemiring) :
    (∏ a ∈ s, f a).val = ∏ a ∈ s, (f a).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_val, ih]

end MaxTimesSemiring

/-! ## Elementwise Mappings -/

/-- The support mapping `⟦·⟧_{S → S'}` (`defn:support_mapping`, `main.tex:460-462`), mapping
`0_S` to `0_{S'}` and every nonzero element of `S` to `1_{S'}`. -/
noncomputable def supportMap {S S' : Type*} [Zero S] [Zero S'] [One S'] (a : S) : S' := by
  classical
  exact if a = 0 then 0 else 1

@[simp]
theorem supportMap_zero {S S' : Type*} [Zero S] [Zero S'] [One S'] :
    supportMap (S := S) (S' := S') (0 : S) = 0 := by
  classical
  simp [supportMap]

theorem supportMap_of_ne_zero {S S' : Type*} [Zero S] [Zero S'] [One S'] {a : S} (ha : a ≠ 0) :
    supportMap (S := S) (S' := S') a = 1 := by
  classical
  simp [supportMap, ha]

theorem supportMap_mem_zero_one {S S' : Type*} [Zero S] [Zero S'] [One S'] (a : S) :
    supportMap (S := S) (S' := S') a = 0 ∨ supportMap (S := S) (S' := S') a = 1 := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  · exact Or.inr (supportMap_of_ne_zero ha)

/-- When `S` has no zero divisors, `supportMap` is a multiplicative homomorphism. -/
theorem supportMap_mul {S S' : Type*} [MulZeroOneClass S] [NoZeroDivisors S]
    [MulZeroOneClass S'] (a b : S) :
    supportMap (S := S) (S' := S') (a * b) =
      supportMap (S := S) (S' := S') a * supportMap (S := S) (S' := S') b := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp [supportMap_of_ne_zero ha, supportMap_of_ne_zero hb, supportMap_of_ne_zero hab]

/-- When `S` is zero-sum-free and `S'` satisfies `1 + 1 = 1`, `supportMap` is additive. -/
theorem supportMap_add {S S' : Type*} [AddCommMonoid S] [AddCommMonoid S'] [One S']
    (hzsf : ∀ x y : S, x + y = 0 → x = 0 ∧ y = 0)
    (hidem : (1 : S') + 1 = 1) (a b : S) :
    supportMap (S := S) (S' := S') (a + b) =
      supportMap (S := S) (S' := S') a + supportMap (S := S) (S' := S') b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hab : a + b ≠ 0 := fun h ↦ ha (hzsf a b h).1
      rw [supportMap_of_ne_zero hab, supportMap_of_ne_zero ha, supportMap_of_ne_zero hb, hidem]

/-- The reciprocal elementwise mapping `τ_{-1}` on the probability semiring `ℝ≥0`
(`main.tex:805-808`): `a⁻¹` if `a ≠ 0` and `0` if `a = 0`. In Mathlib, `NNReal.inv`
already satisfies `0⁻¹ = 0`. -/
noncomputable def invMap (a : ℝ≥0) : ℝ≥0 := a⁻¹

@[simp]
theorem invMap_zero : invMap 0 = 0 := by
  unfold invMap; exact inv_zero

@[simp]
theorem invMap_one : invMap 1 = 1 := by
  unfold invMap; exact inv_one

theorem invMap_mul (a b : ℝ≥0) : invMap (a * b) = invMap a * invMap b := by
  unfold invMap; exact mul_inv (a := a) (b := b)

theorem invMap_eq_inv (a : ℝ≥0) : invMap a = a⁻¹ := by
  unfold invMap; rfl

/-- The power elementwise mapping `τ_β` on `ℝ≥0` (`main.tex:576`): `a ^ β` if `a ≠ 0`,
and `0` if `a = 0`. -/
noncomputable def powMap (β : ℝ) (a : ℝ≥0) : ℝ≥0 := by
  classical
  exact if a = 0 then 0 else a ^ β

@[simp]
theorem powMap_zero (β : ℝ) : powMap β 0 = 0 := by
  classical
  simp [powMap]

theorem powMap_of_ne_zero (β : ℝ) {a : ℝ≥0} (ha : a ≠ 0) : powMap β a = a ^ β := by
  classical
  simp [powMap, ha]

theorem powMap_mul (β : ℝ) (a b : ℝ≥0) : powMap β (a * b) = powMap β a * powMap β b := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      rw [powMap_of_ne_zero β hab, powMap_of_ne_zero β ha, powMap_of_ne_zero β hb,
        NNReal.mul_rpow]

/-! ## Assignments and Semantic Operators -/

/-- A partial assignment to a finite set `W` of variables (`Assign(W)` in `main.tex:283`). -/
abbrev Assign {ι : Type*} (Dom : ι → Type*) (W : Finset ι) : Type _ :=
  ∀ i : ↥W, Dom i.1

/-- Overwrite a total assignment `x` on variables in `W` with the partial assignment `w`. -/
def override {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} {W : Finset ι}
    (x : ∀ i, Dom i) (w : Assign Dom W) : ∀ i, Dom i :=
  fun i ↦ if h : i ∈ W then w ⟨i, h⟩ else x i

/-- Restrict a total assignment `x` to a variable subset `W`. -/
def restrict {ι : Type*} {Dom : ι → Type*} (W : Finset ι) (x : ∀ i, Dom i) : Assign Dom W :=
  fun i ↦ x i.1

theorem restrict_eval {ι : Type*} {Dom : ι → Type*} (W : Finset ι) (x : ∀ i, Dom i) (i : ↥W) :
    restrict W x i = x i.1 := by
  unfold restrict; rfl

@[simp]
theorem override_mem {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} {W : Finset ι}
    (x : ∀ i, Dom i) (w : Assign Dom W) {i : ι} (hi : i ∈ W) :
    override x w i = w ⟨i, hi⟩ := by
  simp [override, hi]

@[simp]
theorem override_not_mem {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} {W : Finset ι}
    (x : ∀ i, Dom i) (w : Assign Dom W) {i : ι} (hi : i ∉ W) :
    override x w i = x i := by
  simp [override, hi]

@[simp]
theorem override_empty {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    (x : ∀ i, Dom i) (w : Assign Dom (∅ : Finset ι)) :
    override x w = x := by
  funext i
  exact override_not_mem x w (Finset.notMem_empty i)

/-- Equivalence splitting an assignment to `W₁ ∪ W₂` into assignments on disjoint `W₁` and `W₂`. -/
def assignUnionEquiv {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    {W₁ W₂ : Finset ι} (hd : Disjoint W₁ W₂) :
    Assign Dom (W₁ ∪ W₂) ≃ Assign Dom W₁ × Assign Dom W₂ where
  toFun w :=
    (fun i ↦ w ⟨i.1, Finset.mem_union_left W₂ i.2⟩,
     fun j ↦ w ⟨j.1, Finset.mem_union_right W₁ j.2⟩)
  invFun p := fun k ↦
    if h1 : k.1 ∈ W₁ then p.1 ⟨k.1, h1⟩
    else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left h1⟩
  left_inv w := by
    funext ⟨k, hk⟩
    dsimp only
    split_ifs with h1 <;> rfl
  right_inv p := by
    ext ⟨k, hk⟩
    · simp [hk]
    · have hk1 : k ∉ W₁ := Finset.disjoint_right.mp hd hk
      simp [hk1]

/-- Equivalence between `Assign Dom W` and `Assign Dom W'` when `W = W'`. -/
def assignCongr {ι : Type*} {Dom : ι → Type*} {W W' : Finset ι} (h : W = W') :
    Assign Dom W ≃ Assign Dom W' where
  toFun w i := w ⟨i.1, h ▸ i.2⟩
  invFun w i := w ⟨i.1, h.symm ▸ i.2⟩
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl

theorem assignCongr_eval {ι : Type*} {Dom : ι → Type*} {W W' : Finset ι} (h : W = W')
    (w : Assign Dom W) (i : ↥W') :
    assignCongr h w i = w ⟨i.1, h ▸ i.2⟩ := by
  unfold assignCongr; rfl

theorem override_assignUnionEquiv_symm {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    {W₁ W₂ : Finset ι} (hd : Disjoint W₁ W₂) (x : ∀ i, Dom i)
    (w₁ : Assign Dom W₁) (w₂ : Assign Dom W₂) :
    override x ((assignUnionEquiv hd).symm (w₁, w₂)) = override (override x w₂) w₁ := by
  funext i
  by_cases h1 : i ∈ W₁
  · have hu : i ∈ W₁ ∪ W₂ := Finset.mem_union_left W₂ h1
    simp [override, hu, h1, assignUnionEquiv]
  · by_cases h2 : i ∈ W₂
    · have hu : i ∈ W₁ ∪ W₂ := Finset.mem_union_right W₁ h2
      simp [override, hu, h1, h2, assignUnionEquiv]
    · have hu : i ∉ W₁ ∪ W₂ := by simp [h1, h2]
      simp [override, hu, h1, h2]

/-- Semantic aggregation operator (`main.tex:432-436`): `⨁_{w ∈ Assign(W)} f(x[W := w])`. -/
def aggFn {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} [∀ i, Fintype (Dom i)]
    {S : Type*} [AddCommMonoid S] (f : (∀ i, Dom i) → S) (W : Finset ι)
    (x : ∀ i, Dom i) : S :=
  ∑ w : Assign Dom W, f (override x w)

theorem aggFn_eq_sum {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} [∀ i, Fintype (Dom i)]
    {S : Type*} [AddCommMonoid S] (f : (∀ i, Dom i) → S) (W : Finset ι)
    (x : ∀ i, Dom i) :
    aggFn f W x = ∑ w : Assign Dom W, f (override x w) := by
  unfold aggFn; rfl

/-- Semantic product operator (`main.tex:441-446`): `(f ⊗ g)(x) = f(x) * g(x)`. -/
def prodFn {ι : Type*} {Dom : ι → Type*} {S : Type*} [Mul S]
    (f g : (∀ i, Dom i) → S) (x : ∀ i, Dom i) : S :=
  f x * g x

theorem prodFn_eq {ι : Type*} {Dom : ι → Type*} {S : Type*} [Mul S]
    (f g : (∀ i, Dom i) → S) (x : ∀ i, Dom i) :
    prodFn f g x = f x * g x := by
  unfold prodFn; rfl

/-- Semantic elementwise mapping operator (`main.tex:452-456`): `(τ ∘ f)(x) = τ(f(x))`. -/
def mapFn {ι : Type*} {Dom : ι → Type*} {S S' : Type*}
    (τ : S → S') (f : (∀ i, Dom i) → S) (x : ∀ i, Dom i) : S' :=
  τ (f x)

theorem mapFn_eq {ι : Type*} {Dom : ι → Type*} {S S' : Type*}
    (τ : S → S') (f : (∀ i, Dom i) → S) (x : ∀ i, Dom i) :
    mapFn τ f x = τ (f x) := by
  unfold mapFn; rfl

@[simp]
theorem aggFn_empty {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} [∀ i, Fintype (Dom i)]
    {S : Type*} [AddCommMonoid S] (f : (∀ i, Dom i) → S) (x : ∀ i, Dom i) :
    aggFn f ∅ x = f x := by
  let _ : Unique (Assign Dom (∅ : Finset ι)) :=
    { default := fun i ↦ (Finset.notMem_empty i.1 i.2).elim
      uniq := fun w ↦ funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim }
  unfold aggFn
  rw [Fintype.sum_unique]
  simp

/-- Aggregating a function that depends only on `V` over `W` produces a function depending
only on `V \ W`. -/
theorem aggFn_congr {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} [∀ i, Fintype (Dom i)]
    {S : Type*} [AddCommMonoid S] {f : (∀ i, Dom i) → S} {V W : Finset ι}
    (hf : ∀ x y, (∀ i ∈ V, x i = y i) → f x = f y)
    {x y : ∀ i, Dom i} (hxy : ∀ i ∈ V \ W, x i = y i) :
    aggFn f W x = aggFn f W y := by
  apply Finset.sum_congr rfl
  intro w _
  apply hf
  intro i hi
  by_cases hiW : i ∈ W
  · simp [hiW]
  · simp only [override_not_mem _ _ hiW]
    exact hxy i (Finset.mem_sdiff.mpr ⟨hi, hiW⟩)

/-- Aggregating over `W₁ ∪ W₂` (disjoint) iterates aggregation over `W₂` then `W₁`. -/
theorem aggFn_union {ι : Type*} [DecidableEq ι] {Dom : ι → Type*} [∀ i, Fintype (Dom i)]
    {S : Type*} [AddCommMonoid S] (f : (∀ i, Dom i) → S)
    {W₁ W₂ : Finset ι} (hd : Disjoint W₁ W₂) (x : ∀ i, Dom i) :
    aggFn f (W₁ ∪ W₂) x = aggFn (aggFn f W₂) W₁ x := by
  unfold aggFn
  rw [Fintype.sum_equiv (assignUnionEquiv hd)
      (fun w ↦ f (override x w))
      (fun p ↦ f (override x ((assignUnionEquiv hd).symm p)))
      (fun w ↦ by simp)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w₁ _
  apply Finset.sum_congr rfl
  intro w₂ _
  rw [override_assignUnionEquiv_symm hd]
  congr 1
  funext i
  by_cases h1 : i ∈ W₁
  · have h2 : i ∉ W₂ := Finset.disjoint_left.mp hd h1
    simp [h1, h2]
  · by_cases h2 : i ∈ W₂ <;> simp [h1, h2]

/-- Aggregating a product of functions with disjoint scopes factors across `W ∩ V₁` and
`W ∩ V₂`. -/
theorem aggFn_mul_of_disjoint {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    [∀ i, Fintype (Dom i)] {S : Type*} [CommSemiring S]
    {f g : (∀ i, Dom i) → S} {V₁ V₂ W : Finset ι}
    (hf : ∀ x y, (∀ i ∈ V₁, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∈ V₂, x i = y i) → g x = g y)
    (hd : Disjoint V₁ V₂) (hW : W ⊆ V₁ ∪ V₂) (x : ∀ i, Dom i) :
    aggFn (prodFn f g) W x = aggFn f (W ∩ V₁) x * aggFn g (W ∩ V₂) x := by
  have hpart : W = (W ∩ V₁) ∪ (W ∩ V₂) := by
    rw [← Finset.inter_union_distrib_left]
    exact (Finset.inter_eq_left.mpr hW).symm
  have hdW : Disjoint (W ∩ V₁) (W ∩ V₂) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  have heq : aggFn (prodFn f g) W x = aggFn (prodFn f g) ((W ∩ V₁) ∪ (W ∩ V₂)) x := by
    unfold aggFn
    exact Fintype.sum_equiv (assignCongr hpart) _ _ fun w ↦ by
      congr 1; funext i
      by_cases hi : i ∈ W
      · have hi' : i ∈ (W ∩ V₁) ∪ (W ∩ V₂) := hpart ▸ hi
        simp [override, hi, hi', assignCongr]
      · have hi' : i ∉ (W ∩ V₁) ∪ (W ∩ V₂) := hpart ▸ hi
        simp [override, hi, hi']
  rw [heq, aggFn_union _ hdW]
  unfold aggFn prodFn
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w₂ _
  congr 1
  · apply hf
    intro i hi
    have hi2 : i ∉ W ∩ V₂ := fun h ↦
      Finset.disjoint_left.mp hd hi (Finset.mem_inter.mp h).2
    by_cases hi1 : i ∈ W ∩ V₁ <;> simp [hi1, hi2]
  · apply hg
    intro i hi
    have hi1 : i ∉ W ∩ V₁ := fun h ↦
      Finset.disjoint_right.mp hd hi (Finset.mem_inter.mp h).2
    by_cases hi2 : i ∈ W ∩ V₂ <;> simp [hi1, hi2]

/-- Aggregation distributes over finite sums of functions. -/
theorem aggFn_finset_sum {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    [∀ i, Fintype (Dom i)] {S : Type*} [AddCommMonoid S] {α : Type*}
    (s : Finset α) (f : α → (∀ i, Dom i) → S) (W : Finset ι) (x : ∀ i, Dom i) :
    aggFn (fun y ↦ ∑ a ∈ s, f a y) W x = ∑ a ∈ s, aggFn (f a) W x := by
  unfold aggFn
  exact Finset.sum_comm

/-- Aggregation distributes over list sums of functions. -/
theorem aggFn_list_sum {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    [∀ i, Fintype (Dom i)] {S : Type*} [AddCommMonoid S] {α : Type*}
    (l : List α) (f : α → (∀ i, Dom i) → S) (W : Finset ι) (x : ∀ i, Dom i) :
    aggFn (fun y ↦ (l.map fun a ↦ f a y).sum) W x = (l.map fun a ↦ aggFn (f a) W x).sum := by
  induction l with
  | nil => simp [aggFn]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hadd : aggFn (fun y ↦ f a y + (l.map fun b ↦ f b y).sum) W x =
        aggFn (f a) W x + aggFn (fun y ↦ (l.map fun b ↦ f b y).sum) W x := by
      unfold aggFn
      exact Finset.sum_add_distrib
    rw [hadd, ih]

/-- A fully factorized function `ω(W)(x) = ∏_{v ∈ W} ω_v(x v)`. -/
def factorizedFn {ι : Type*} {Dom : ι → Type*} {S : Type*} [CommMonoid S]
    (W : Finset ι) (ω : ∀ i, Dom i → S) (x : ∀ i, Dom i) : S :=
  ∏ i ∈ W, ω i (x i)

theorem factorizedFn_eq_prod {ι : Type*} {Dom : ι → Type*} {S : Type*} [CommMonoid S]
    (W : Finset ι) (ω : ∀ i, Dom i → S) (x : ∀ i, Dom i) :
    factorizedFn W ω x = ∏ i ∈ W, ω i (x i) := by
  unfold factorizedFn; rfl

@[simp]
theorem factorizedFn_empty {ι : Type*} {Dom : ι → Type*} {S : Type*} [CommMonoid S]
    (ω : ∀ i, Dom i → S) (x : ∀ i, Dom i) :
    factorizedFn (∅ : Finset ι) ω x = 1 := by
  simp [factorizedFn]

theorem factorizedFn_union {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    {S : Type*} [CommMonoid S] {W₁ W₂ : Finset ι} (hd : Disjoint W₁ W₂)
    (ω : ∀ i, Dom i → S) (x : ∀ i, Dom i) :
    factorizedFn (W₁ ∪ W₂) ω x = factorizedFn W₁ ω x * factorizedFn W₂ ω x := by
  simp [factorizedFn, Finset.prod_union hd]

/-- Semantic Algebraic Model Counting (AMC) value (`main.tex:666`):
`⨁_{v ∈ Assign(V)} ⟦φ(v)⟧_{B → S} ⊗ ω(v)`. -/
noncomputable def amcValue {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    [∀ i, Fintype (Dom i)] {S : Type*} [CommSemiring S]
    (V : Finset ι) (φ : (∀ i, Dom i) → BoolSemiring) (ω : ∀ i, Dom i → S)
    (x₀ : ∀ i, Dom i) : S :=
  aggFn (prodFn (mapFn (supportMap (S := BoolSemiring) (S' := S)) φ) (factorizedFn V ω)) V x₀

/-- Semantic Second-Level Algebraic Model Counting (2AMC) value (`main.tex:671-673`):
`⨁_{x ∈ Assign(X)} (τ(⨁_{y ∈ Assign(Y)} ⟦φ(x,y)⟧_{B → S_Y} ⊗ ω_Y(y)) ⊗ ω_X(x))`. -/
noncomputable def twoAMCValue {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    [∀ i, Fintype (Dom i)] {SY SX : Type*} [CommSemiring SY] [CommSemiring SX]
    (X Y : Finset ι) (φ : (∀ i, Dom i) → BoolSemiring)
    (ωY : ∀ i, Dom i → SY) (ωX : ∀ i, Dom i → SX) (τ : SY → SX)
    (x₀ : ∀ i, Dom i) : SX :=
  aggFn
    (prodFn
      (mapFn τ
        (aggFn
          (prodFn (mapFn (supportMap (S := BoolSemiring) (S' := SY)) φ)
            (factorizedFn Y ωY))
          Y))
      (factorizedFn X ωX))
    X x₀

/-- Explicit sum formula for `amcValue` (`main.tex:666`). -/
theorem amcValue_eq_sum {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    [∀ i, Fintype (Dom i)] {S : Type*} [CommSemiring S]
    (V : Finset ι) (φ : (∀ i, Dom i) → BoolSemiring) (ω : ∀ i, Dom i → S)
    (x₀ : ∀ i, Dom i) :
    amcValue V φ ω x₀ =
      ∑ w : Assign Dom V,
        supportMap (S := BoolSemiring) (S' := S) (φ (override x₀ w)) *
          ∏ i ∈ V, ω i (override x₀ w i) := by
  simp only [amcValue, aggFn_eq_sum, prodFn_eq, mapFn_eq, factorizedFn_eq_prod]

/-- Explicit nested-sum formula for `twoAMCValue` (`main.tex:671-673`). -/
theorem twoAMCValue_eq_sum {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
    [∀ i, Fintype (Dom i)] {SY SX : Type*} [CommSemiring SY] [CommSemiring SX]
    (X Y : Finset ι) (φ : (∀ i, Dom i) → BoolSemiring)
    (ωY : ∀ i, Dom i → SY) (ωX : ∀ i, Dom i → SX) (τ : SY → SX)
    (x₀ : ∀ i, Dom i) :
    twoAMCValue X Y φ ωY ωX τ x₀ =
      ∑ wX : Assign Dom X,
        τ (∑ wY : Assign Dom Y,
            supportMap (S := BoolSemiring) (S' := SY) (φ (override (override x₀ wX) wY)) *
              ∏ j ∈ Y, ωY j (override (override x₀ wX) wY j)) *
          ∏ i ∈ X, ωX i (override x₀ wX i) := by
  simp only [twoAMCValue, aggFn_eq_sum, prodFn_eq, mapFn_eq, factorizedFn_eq_prod]

end Papers.arxiv_2412_05481
