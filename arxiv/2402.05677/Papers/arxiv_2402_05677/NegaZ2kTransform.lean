module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2402_05677.BooleanBent4
public import Papers.arxiv_2402_05677.CyclotomicRigidity

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Nega-`ℤ_{2^k}`-Hadamard Transform, Twisted Character Group, and Nega-`ℤ_{2^k}`-Bent Functions

This module formalizes Section 3.1 of Anbar, Kudin, Meidl, Pasalic, and Polujan
(`arXiv:2402.05677v1`), establishing the group structure and complex character group of
`G = (𝔽_{2^n} × ℤ_{2^k}, +_⋆)`, the nega-`ℤ_{2^k}`-Hadamard transform `𝒦_f(c, u)`, the modified
directional derivative `D_z f`, and the three-way characterization of nega-`ℤ_{2^k}`-bent
functions via flat complex spectrum, balanced modified derivatives, and relative difference sets.

## Main declarations

* `NegaZ2kGroup`, `negaZ2kGroupEquivProd`, `two_pow_nsmul_negaZ2kGroup`,
  `negaZ2kGroupSplitEquiv`, `negaZ2kGroupFinEquiv`: the twisted abelian group
  `G = (E × ZMod (2 ^ k), +_⋆)`, `2 ^ ℓ`-multiples,
  and splitting isomorphism `G ≃+ (Fin n → ZMod 2) × ZMod (2 ^ k)` for `2 ≤ k`.
* `addOrderOf_mk_zero_negaZ2kGroup_one`,
  `not_nonempty_negaZ2kGroup_one_addEquiv_prod_zmod2`,
  `nonempty_negaZ2kGroup_one_addEquiv_prod_zmod4`: non-isomorphism with `ℤ_2^n × ℤ_2` and
  isomorphism `G ≃+ ℤ_2^{n - 1} × ℤ_4` for `k = 1`.
* `negaZ2kChar`, `negaZ2kChar_inj`, `negaZ2kChar_equiv`: complete complex character group of
  `NegaZ2kGroup E k`.
* `negaZ2kTransform`, `IsNegaZ2kBent`, `negaModifiedDeriv`,
  `negaZ2kTransform_one_eq_univariateNegaTransform`, `isNegaZ2kBent_one_iff_isUnivariateBent4`,
  `negaModifiedDeriv_one_apply`: nega-`ℤ_{2^k}`-Hadamard transform, modified
  derivative, and specialization at `k = 1`.
* `negaZ2kForbiddenSubgroup`, `negaZ2kGraphFinset`, `IsNegaZ2kBent.le_finrank`,
  `isNegaZ2kBent_iff_isBalanced_negaModifiedDeriv`, `isNegaZ2kBent_iff_isRelativeDifferenceSet`,
  `isNegaZ2kBent_tfae`, `not_addClosed_snd_eq_zero_negaZ2kGroup`,
  `map_negaZ2kForbiddenSubgroup_splitEquiv`, `map_negaZ2kForbiddenSubgroup_finEquiv`,
  `exists_isCompl_negaZ2kForbiddenSubgroup`, `not_exists_isCompl_negaZ2kForbiddenSubgroup_one`:
  three-way characterization of nega-`ℤ_{2^k}`-bent functions,
  non-closure of `E × {0}`, splitting of `N` for `k ≥ 2`, and non-splitting of `N` for `k = 1`.

## Source correspondence

* Section 3.1 (`\label{eq:operation2}`, lines 545–586): `NegaZ2kGroup`,
  `two_pow_nsmul_negaZ2kGroup`, `negaZ2kGroupSplitEquiv`, `negaZ2kGroupFinEquiv`,
  `addOrderOf_mk_zero_negaZ2kGroup_one`, `not_nonempty_negaZ2kGroup_one_addEquiv_prod_zmod2`,
  `nonempty_negaZ2kGroup_one_addEquiv_prod_zmod4`.
* Section 3.1 (`\label{C-group}`, lines 615–671): `negaZ2kChar`,
  `negaZ2kChar_inj`, `negaZ2kChar_equiv`.
* Section 3.1 (`\label{negaZbe}`, lines 676–872):
  `negaZ2kTransform`, `IsNegaZ2kBent`, `negaModifiedDeriv`,
  `negaZ2kTransform_one_eq_univariateNegaTransform`, `isNegaZ2kBent_one_iff_isUnivariateBent4`,
  `negaModifiedDeriv_one_apply`, `negaZ2kForbiddenSubgroup`, `negaZ2kGraphFinset`,
  `IsNegaZ2kBent.le_finrank`, `isNegaZ2kBent_tfae`, `not_addClosed_snd_eq_zero_negaZ2kGroup`,
  `map_negaZ2kForbiddenSubgroup_splitEquiv`, `map_negaZ2kForbiddenSubgroup_finEquiv`,
  `exists_isCompl_negaZ2kForbiddenSubgroup`, `not_exists_isCompl_negaZ2kForbiddenSubgroup_one`.

## Formalization Notes

* **Erratum 4 (Remark after Theorem `\label{thm:negabent}`, lines 865–872)**: claims that `N` is
  also non-splitting for `k > 1` and maps to a subgroup other than `{0} × Z_{2^k}` under
  componentwise addition; disproved for all `2 ≤ k` by `exists_isCompl_negaZ2kForbiddenSubgroup`,
  `map_negaZ2kForbiddenSubgroup_splitEquiv`, and `map_negaZ2kForbiddenSubgroup_finEquiv`,
  contrasted with `k = 1` via `not_exists_isCompl_negaZ2kForbiddenSubgroup_one`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset Function

/-! ### 1. Twisted Group `NegaZ2kGroup E k` and `2`-Power Multiples -/

private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma two_mul_two_pow_sub_one (k : ℕ) :
    (2 : ZMod (2 ^ k)) * (2 ^ (k - 1) : ZMod (2 ^ k)) = 0 := by
  cases k with
  | zero => decide
  | succ k =>
    have hpow : (2 : ZMod (2 ^ (k + 1))) * 2 ^ k = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) := by
      push_cast; ring
    simp [hpow]

private lemma two_pow_sub_one_mul_zmod2_add (k : ℕ) (a b : ZMod 2) :
    (2 ^ (k - 1) : ZMod (2 ^ k)) * ((a + b).val : ZMod (2 ^ k)) =
      (2 ^ (k - 1) : ZMod (2 ^ k)) * (a.val : ZMod (2 ^ k)) +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * (b.val : ZMod (2 ^ k)) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, ← two_mul, two_mul_two_pow_sub_one]

private lemma zmod2_val_add_add_two_mul_val_mul (a b : ZMod 2) :
    (a + b).val + 2 * (a * b).val = a.val + b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma charP_two_of_algebra (E : Type*) [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

private lemma trace_sq_eq_self {E : Type*} [Field E] [Algebra (ZMod 2) E] (x : E) :
    Algebra.trace (ZMod 2) E (x ^ 2) = Algebra.trace (ZMod 2) E x := by
  by_cases hbas : ∃ s : Finset E, Nonempty (Module.Basis s (ZMod 2) E)
  · rcases hbas with ⟨s, ⟨b⟩⟩
    let _ : Finite E := Finite.of_equiv _ b.equivFun.toEquiv.symm
    exact trace_pow_two x
  · rw [Algebra.trace_eq_zero_of_not_exists_basis (R := ZMod 2) (S := E) hbas]; rfl

/-- Underlying carrier of the twisted group `G = (E × ℤ_{2^k}, +_⋆)`. -/
@[ext]
structure NegaZ2kGroup (E : Type*) (k : ℕ) where
  /-- First (`𝔽_{2^n}`) coordinate. -/
  fst : E
  /-- Second (`ℤ_{2^k}`) coordinate. -/
  snd : ZMod (2 ^ k)

/-- Canonical set-level equivalence between `NegaZ2kGroup E k` and `E × ZMod (2 ^ k)`. -/
@[expose]
def negaZ2kGroupEquivProd (E : Type*) (k : ℕ) : NegaZ2kGroup E k ≃ E × ZMod (2 ^ k) where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

theorem negaZ2kGroupEquivProd_def (E : Type*) (k : ℕ) :
    (negaZ2kGroupEquivProd E k : NegaZ2kGroup E k → E × ZMod (2 ^ k)) =
      fun p ↦ (p.fst, p.snd) := by rfl

@[simp, grind =]
theorem negaZ2kGroupEquivProd_apply {E : Type*} {k : ℕ} (p : NegaZ2kGroup E k) :
    negaZ2kGroupEquivProd E k p = (p.fst, p.snd) := by rfl

@[simp, grind =]
theorem negaZ2kGroupEquivProd_symm_apply {E : Type*} {k : ℕ} (q : E × ZMod (2 ^ k)) :
    (negaZ2kGroupEquivProd E k).symm q = ⟨q.1, q.2⟩ := by rfl

instance instDecidableEqNegaZ2kGroup {E : Type*} [DecidableEq E] {k : ℕ} :
    DecidableEq (NegaZ2kGroup E k) :=
  (negaZ2kGroupEquivProd E k).decidableEq

instance instFiniteNegaZ2kGroup {E : Type*} [Finite E] {k : ℕ} :
    Finite (NegaZ2kGroup E k) :=
  Finite.of_equiv _ (negaZ2kGroupEquivProd E k).symm

instance instFintypeNegaZ2kGroup {E : Type*} [Fintype E] {k : ℕ} :
    Fintype (NegaZ2kGroup E k) :=
  Fintype.ofEquiv _ (negaZ2kGroupEquivProd E k).symm

@[simp, grind =]
theorem card_negaZ2kGroup (E : Type*) [Fintype E] (k : ℕ) :
    Fintype.card (NegaZ2kGroup E k) = Fintype.card E * 2 ^ k := by
  rw [Fintype.card_congr (negaZ2kGroupEquivProd E k), Fintype.card_prod, ZMod.card]

@[simp, grind =]
theorem natCard_negaZ2kGroup (E : Type*) (k : ℕ) :
    Nat.card (NegaZ2kGroup E k) = Nat.card E * 2 ^ k := by
  rw [Nat.card_congr (negaZ2kGroupEquivProd E k), Nat.card_prod, Nat.card_zmod]

section GroupLaw

variable {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}

instance instZeroNegaZ2kGroup : Zero (NegaZ2kGroup E k) := ⟨⟨0, 0⟩⟩

noncomputable instance instAddNegaZ2kGroup : Add (NegaZ2kGroup E k) where
  add p q :=
    ⟨p.fst + q.fst,
      p.snd + q.snd +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E (p.fst * q.fst)).val⟩

noncomputable instance instNegNegaZ2kGroup : Neg (NegaZ2kGroup E k) where
  neg p := ⟨p.fst, -p.snd + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E p.fst).val⟩

omit [Algebra (ZMod 2) E] in
@[simp, grind =]
theorem NegaZ2kGroup.zero_fst : (0 : NegaZ2kGroup E k).fst = 0 := by rfl

omit [Algebra (ZMod 2) E] in
@[simp, grind =]
theorem NegaZ2kGroup.zero_snd : (0 : NegaZ2kGroup E k).snd = 0 := by rfl

omit [Algebra (ZMod 2) E] in
@[simp, grind =]
theorem NegaZ2kGroup.mk_zero_zero : (⟨0, 0⟩ : NegaZ2kGroup E k) = 0 := by rfl

@[simp, grind =]
theorem NegaZ2kGroup.add_fst (p q : NegaZ2kGroup E k) : (p + q).fst = p.fst + q.fst := by rfl

@[simp, grind =]
theorem NegaZ2kGroup.add_snd (p q : NegaZ2kGroup E k) :
    (p + q).snd =
      p.snd + q.snd +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E (p.fst * q.fst)).val := by rfl

@[simp, grind =]
theorem NegaZ2kGroup.mk_add_mk (x₁ x₂ : E) (y₁ y₂ : ZMod (2 ^ k)) :
    (⟨x₁, y₁⟩ : NegaZ2kGroup E k) + ⟨x₂, y₂⟩ =
      ⟨x₁ + x₂,
        y₁ + y₂ + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E (x₁ * x₂)).val⟩ := by
  rfl

@[simp, grind =]
theorem NegaZ2kGroup.neg_fst (p : NegaZ2kGroup E k) : (-p).fst = p.fst := by rfl

@[simp, grind =]
theorem NegaZ2kGroup.neg_snd (p : NegaZ2kGroup E k) :
    (-p).snd = -p.snd + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E p.fst).val := by
  rfl

@[simp, grind =]
theorem NegaZ2kGroup.neg_mk (x : E) (y : ZMod (2 ^ k)) :
    -(⟨x, y⟩ : NegaZ2kGroup E k) =
      ⟨x, -y + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E x).val⟩ := by rfl

/-- Twisted abelian group structure `(E × ℤ_{2^k}, +_⋆)`
(`\label{eq:operation2}`, lines 545–553). -/
noncomputable instance instAddCommGroupNegaZ2kGroup : AddCommGroup (NegaZ2kGroup E k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc p q r := by
    ext
    · exact add_assoc p.fst q.fst r.fst
    · simp only [NegaZ2kGroup.add_fst, NegaZ2kGroup.add_snd, add_mul, mul_add, map_add,
        two_pow_sub_one_mul_zmod2_add]
      ring
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  neg_add_cancel p := by
    have : CharP E 2 := charP_two_of_algebra E
    ext
    · exact CharTwo.add_self_eq_zero p.fst
    · simp only [NegaZ2kGroup.add_snd, NegaZ2kGroup.neg_fst, NegaZ2kGroup.neg_snd, ← sq,
        trace_sq_eq_self, NegaZ2kGroup.zero_snd]
      have h2 := two_mul_two_pow_sub_one k
      linear_combination (Algebra.trace (ZMod 2) E p.fst).val * h2
  add_comm p q := by
    ext
    · exact add_comm p.fst q.fst
    · simp only [NegaZ2kGroup.add_snd, mul_comm p.fst q.fst]; ring

@[simp, grind =]
theorem NegaZ2kGroup.sub_fst (p q : NegaZ2kGroup E k) : (p - q).fst = p.fst + q.fst := by
  rw [sub_eq_add_neg]; rfl

@[simp, grind =]
theorem NegaZ2kGroup.sub_snd (p q : NegaZ2kGroup E k) :
    (p - q).snd =
      p.snd - q.snd +
        (2 ^ (k - 1) : ZMod (2 ^ k)) *
          (Algebra.trace (ZMod 2) E (p.fst * q.fst + q.fst)).val := by
  rw [sub_eq_add_neg, NegaZ2kGroup.add_snd, NegaZ2kGroup.neg_fst, NegaZ2kGroup.neg_snd,
    map_add, two_pow_sub_one_mul_zmod2_add]
  ring

/-- Base case `ℓ = 0` of Equation `(3.3)`: `(2 ^ 0) • ⟨x, y⟩ = ⟨x, y⟩`. -/
theorem two_pow_zero_nsmul_negaZ2kGroup (x : E) (y : ZMod (2 ^ k)) :
    (2 ^ 0) • (⟨x, y⟩ : NegaZ2kGroup E k) = ⟨x, y⟩ := by simp

/-- Case `ℓ = 1` of Equation `(3.3)`:
`2 • ⟨x, y⟩ = ⟨0, 2 * y + 2^{k - 1} Tr(x)⟩`. -/
theorem two_nsmul_negaZ2kGroup (x : E) (y : ZMod (2 ^ k)) :
    2 • (⟨x, y⟩ : NegaZ2kGroup E k) =
      ⟨0, 2 * y + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E x).val⟩ := by
  have : CharP E 2 := charP_two_of_algebra E
  rw [two_nsmul, NegaZ2kGroup.mk_add_mk, CharTwo.add_self_eq_zero, ← sq, trace_sq_eq_self, two_mul]

/-- Case `ℓ ≥ 2` of Equation `(3.3)`:
`(2 ^ ℓ) • ⟨x, y⟩ = ⟨0, (2 ^ ℓ) * y⟩`. -/
theorem two_pow_nsmul_negaZ2kGroup_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : E) (y : ZMod (2 ^ k)) :
    (2 ^ ℓ) • (⟨x, y⟩ : NegaZ2kGroup E k) = ⟨0, (2 ^ ℓ : ZMod (2 ^ k)) * y⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  clear hℓ
  induction m with
  | zero =>
    rw [add_zero, show (2 ^ 2 : ℕ) = 2 * 2 by rfl, mul_nsmul', two_nsmul_negaZ2kGroup,
      two_nsmul_negaZ2kGroup]
    ext
    · rfl
    · simp only [map_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, mul_add]
      have h2 := two_mul_two_pow_sub_one k
      linear_combination (Algebra.trace (ZMod 2) E x).val * h2
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ, mul_comm (2 ^ (2 + m)) 2,
      mul_nsmul', ih, two_nsmul_negaZ2kGroup]
    ext
    · rfl
    · simp only [map_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
      ring

/-- Unified `2 ^ ℓ`-multiple formula in `NegaZ2kGroup E k` (`\label{eq:order}`, lines 564–572). -/
theorem two_pow_nsmul_negaZ2kGroup (ℓ : ℕ) (x : E) (y : ZMod (2 ^ k)) :
    (2 ^ ℓ) • (⟨x, y⟩ : NegaZ2kGroup E k) =
      if ℓ = 0 then ⟨x, y⟩
      else if ℓ = 1 then
        ⟨0, 2 * y + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E x).val⟩
      else ⟨0, (2 ^ ℓ : ZMod (2 ^ k)) * y⟩ := by
  rcases ℓ with _ | _ | m
  · simp
  · simpa using two_nsmul_negaZ2kGroup x y
  · simpa using two_pow_nsmul_negaZ2kGroup_of_two_le (by omega) x y

/-- For `2 ≤ k`, every element of `NegaZ2kGroup E k` is killed by `2 ^ k` (line 573). -/
theorem two_pow_nsmul_negaZ2kGroup_eq_zero (hk : 2 ≤ k) (p : NegaZ2kGroup E k) :
    (2 ^ k) • p = 0 := by
  rcases p with ⟨x, y⟩
  rw [two_pow_nsmul_negaZ2kGroup_of_two_le hk]
  have h0 : (2 ^ k : ZMod (2 ^ k)) = 0 := by
    rw [show (2 ^ k : ZMod (2 ^ k)) = ((2 ^ k : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
      ZMod.natCast_self]
  simp [h0]

end GroupLaw

/-- Canonical injective additive homomorphism `y ↦ ⟨0, y⟩` from `ZMod (2 ^ k)` into
`NegaZ2kGroup E k`. -/
def negaZ2kInrHom (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    ZMod (2 ^ k) →+ NegaZ2kGroup E k where
  toFun y := ⟨0, y⟩
  map_zero' := rfl
  map_add' y₁ y₂ := by simp

theorem negaZ2kInrHom_def (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    (negaZ2kInrHom E k : ZMod (2 ^ k) → NegaZ2kGroup E k) = fun y ↦ ⟨0, y⟩ := by rfl

@[simp, grind =]
theorem negaZ2kInrHom_apply {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}
    (y : ZMod (2 ^ k)) :
    negaZ2kInrHom E k y = ⟨0, y⟩ := by rfl

/-- The element `⟨0, 1⟩` in `NegaZ2kGroup E k` has additive order `2 ^ k` (line 573). -/
theorem addOrderOf_zero_one_negaZ2kGroup (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    addOrderOf (⟨(0 : E), (1 : ZMod (2 ^ k))⟩ : NegaZ2kGroup E k) = 2 ^ k := by
  have hinj : Injective (negaZ2kInrHom E k) := fun _ _ h ↦ congrArg NegaZ2kGroup.snd h
  rw [← negaZ2kInrHom_apply, addOrderOf_injective (negaZ2kInrHom E k) hinj, ZMod.addOrderOf_one]

/-! ### 2. Group Structure Isomorphisms: `k ≥ 2` Splitting and `k = 1` Remark -/

section StructureIsomorphisms

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

private noncomputable def negaSplitTheta {k : ℕ} (x : E) : ZMod (2 ^ k) :=
  (2 ^ (k - 1) : ZMod (2 ^ k)) * (sigmaBool 1 x).val +
    (2 ^ (k - 2) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E x).val

private lemma negaSplitTheta_add {k : ℕ} (hk : 2 ≤ k) (x₁ x₂ : E) :
    negaSplitTheta (k := k) (x₁ + x₂) =
      negaSplitTheta (k := k) x₁ + negaSplitTheta (k := k) x₂ +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E (x₁ * x₂)).val := by
  dsimp only [negaSplitTheta]
  have hsig : sigmaBool 1 (x₁ + x₂) =
      sigmaBool 1 x₁ + sigmaBool 1 x₂ +
        Algebra.trace (ZMod 2) E x₁ * Algebra.trace (ZMod 2) E x₂ +
        Algebra.trace (ZMod 2) E (x₁ * x₂) := by simpa using sigmaBool_add (1 : E) x₁ x₂
  rw [hsig, two_pow_sub_one_mul_zmod2_add, two_pow_sub_one_mul_zmod2_add,
    two_pow_sub_one_mul_zmod2_add, map_add]
  set a := Algebra.trace (ZMod 2) E x₁
  set b := Algebra.trace (ZMod 2) E x₂
  have hab_nat := congrArg (Nat.cast : ℕ → ZMod (2 ^ k)) (zmod2_val_add_add_two_mul_val_mul a b)
  push_cast at hab_nat
  have hpow : (2 ^ (k - 2) : ZMod (2 ^ k)) * 2 = (2 ^ (k - 1) : ZMod (2 ^ k)) := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  have hquad : (2 ^ (k - 1) : ZMod (2 ^ k)) * ((a * b).val : ZMod (2 ^ k)) +
      (2 ^ (k - 2) : ZMod (2 ^ k)) * ((a + b).val : ZMod (2 ^ k)) =
      (2 ^ (k - 2) : ZMod (2 ^ k)) * (a.val : ZMod (2 ^ k)) +
        (2 ^ (k - 2) : ZMod (2 ^ k)) * (b.val : ZMod (2 ^ k)) := by
    rw [← hpow, show (2 ^ (k - 2) : ZMod (2 ^ k)) * 2 * ((a * b).val : ZMod (2 ^ k)) +
      (2 ^ (k - 2) : ZMod (2 ^ k)) * ((a + b).val : ZMod (2 ^ k)) =
      (2 ^ (k - 2) : ZMod (2 ^ k)) * (((a + b).val : ZMod (2 ^ k)) +
        2 * ((a * b).val : ZMod (2 ^ k))) by ring, hab_nat, mul_add]
  linear_combination hquad

/-- **Proposition 3.5 (coordinate-free splitting)**: for `2 ≤ k`, `NegaZ2kGroup E k` is isomorphic
as an additive group to `E × ZMod (2 ^ k)` via
`⟨x, y⟩ ↦ (x, y - (2^{k - 1} σ(1, x) + 2^{k - 2} Tr(x)))`. -/
noncomputable def negaZ2kGroupSplitEquiv {k : ℕ} (hk : 2 ≤ k) :
    NegaZ2kGroup E k ≃+ E × ZMod (2 ^ k) where
  toFun p := (p.fst, p.snd - negaSplitTheta p.fst)
  invFun q := ⟨q.1, q.2 + negaSplitTheta q.1⟩
  left_inv p := by cases p; simp
  right_inv q := by cases q; simp
  map_add' p q := by
    ext
    · rfl
    · simp only [NegaZ2kGroup.add_fst, NegaZ2kGroup.add_snd, negaSplitTheta_add hk, Prod.snd_add]
      ring

theorem negaZ2kGroupSplitEquiv_def {k : ℕ} (hk : 2 ≤ k) :
    (negaZ2kGroupSplitEquiv hk : NegaZ2kGroup E k → E × ZMod (2 ^ k)) =
      fun p ↦
        (p.fst,
          p.snd -
            ((2 ^ (k - 1) : ZMod (2 ^ k)) * (sigmaBool 1 p.fst).val +
              (2 ^ (k - 2) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E p.fst).val)) := by rfl

@[simp, grind =]
theorem negaZ2kGroupSplitEquiv_apply {k : ℕ} (hk : 2 ≤ k) (p : NegaZ2kGroup E k) :
    negaZ2kGroupSplitEquiv hk p =
      (p.fst,
        p.snd -
          ((2 ^ (k - 1) : ZMod (2 ^ k)) * (sigmaBool 1 p.fst).val +
            (2 ^ (k - 2) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E p.fst).val)) := by rfl

@[simp, grind =]
theorem negaZ2kGroupSplitEquiv_symm_apply {k : ℕ} (hk : 2 ≤ k) (q : E × ZMod (2 ^ k)) :
    (negaZ2kGroupSplitEquiv hk).symm q =
      ⟨q.1,
        q.2 +
          ((2 ^ (k - 1) : ZMod (2 ^ k)) * (sigmaBool 1 q.1).val +
            (2 ^ (k - 2) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E q.1).val)⟩ := by rfl

/-- **Proposition 3.5** (lines 555–579): for `2 ≤ k`, `NegaZ2kGroup E k` is isomorphic as an
additive group to `(Fin (Module.finrank (ZMod 2) E) → ZMod 2) × ZMod (2 ^ k)`. -/
noncomputable def negaZ2kGroupFinEquiv {k : ℕ} (hk : 2 ≤ k) :
    NegaZ2kGroup E k ≃+ (Fin (Module.finrank (ZMod 2) E) → ZMod 2) × ZMod (2 ^ k) :=
  (negaZ2kGroupSplitEquiv hk).trans
    (AddEquiv.prodCongr
      (Module.finBasis (ZMod 2) E).equivFun.toAddEquiv
      (AddEquiv.refl (ZMod (2 ^ k))))

theorem negaZ2kGroupFinEquiv_def {k : ℕ} (hk : 2 ≤ k) :
    negaZ2kGroupFinEquiv (E := E) hk =
      (negaZ2kGroupSplitEquiv hk).trans
        (AddEquiv.prodCongr
          (Module.finBasis (ZMod 2) E).equivFun.toAddEquiv
          (AddEquiv.refl (ZMod (2 ^ k)))) := by rfl

@[simp, grind =]
theorem negaZ2kGroupFinEquiv_apply {k : ℕ} (hk : 2 ≤ k) (p : NegaZ2kGroup E k) :
    negaZ2kGroupFinEquiv hk p =
      ((Module.finBasis (ZMod 2) E).equivFun p.fst,
        p.snd -
          ((2 ^ (k - 1) : ZMod (2 ^ k)) * (sigmaBool 1 p.fst).val +
            (2 ^ (k - 2) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E p.fst).val)) := by rfl

end StructureIsomorphisms

/-- Every finite extension field `E` of `𝔽₂` admits an element of absolute trace `1`. -/
theorem exists_trace_eq_one (E : Type*) [Field E] [Finite E] [Algebra (ZMod 2) E] :
    ∃ x : E, Algebra.trace (ZMod 2) E x = 1 := by
  let _ := Fintype.ofFinite E
  exact FiniteField.trace_surjective (K := ZMod 2) (L := E) 1

/-- **Remark (lines 581–584)**: for `k = 1` and any `x : E` with `Tr(x) = 1`, the element
`⟨x, 0⟩ : NegaZ2kGroup E 1` has additive order `4`. -/
theorem addOrderOf_mk_zero_negaZ2kGroup_one {E : Type*} [Field E] [Algebra (ZMod 2) E] {x : E}
    (hx : Algebra.trace (ZMod 2) E x = 1) :
    addOrderOf (⟨x, 0⟩ : NegaZ2kGroup E 1) = 4 := by
  set p : NegaZ2kGroup E 1 := ⟨x, 0⟩
  have hp2 : 2 • p = ⟨0, 1⟩ := by
    change 2 • (⟨x, 0⟩ : NegaZ2kGroup E 1) = ⟨0, 1⟩
    rw [two_nsmul_negaZ2kGroup, hx]; simp
  have hp2_ne : 2 • p ≠ 0 := by
    rw [hp2]; intro h
    exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) (congrArg NegaZ2kGroup.snd h)
  have hp4 : 4 • p = 0 := by
    change (2 ^ 2) • (⟨x, 0⟩ : NegaZ2kGroup E 1) = 0
    rw [two_pow_nsmul_negaZ2kGroup_of_two_le (by omega)]; simp
  have hdvd : addOrderOf p ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp4
  have hpos : 0 < addOrderOf p := addOrderOf_pos_iff.mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by omega, hp4⟩)
  have hle : addOrderOf p ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hndvd2 : ¬ (addOrderOf p ∣ 2) := fun h2 ↦
    hp2_ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp h2)
  have hne1 : addOrderOf p ≠ 1 := fun h1 ↦ hndvd2 (by rw [h1]; omega)
  have hne2 : addOrderOf p ≠ 2 := fun h2 ↦ hndvd2 (by rw [h2])
  have hne3 : addOrderOf p ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; omega
  omega

/-- **Remark (lines 581–585)**: for `k = 1`, `NegaZ2kGroup E 1` is not isomorphic to
`(Fin (Module.finrank (ZMod 2) E) → ZMod 2) × ZMod 2`. -/
theorem not_nonempty_negaZ2kGroup_one_addEquiv_prod_zmod2
    (E : Type*) [Field E] [Finite E] [Algebra (ZMod 2) E] :
    ¬ Nonempty
      (NegaZ2kGroup E 1 ≃+ (Fin (Module.finrank (ZMod 2) E) → ZMod 2) × ZMod 2) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := exists_trace_eq_one E
  let p : NegaZ2kGroup E 1 := ⟨x, 0⟩
  have hord := addOrderOf_mk_zero_negaZ2kGroup_one hx
  have htwo_target : ∀ q : (Fin (Module.finrank (ZMod 2) E) → ZMod 2) × ZMod 2, 2 • q = 0 := by
    intro q; rw [two_nsmul]; ext i
    · exact CharTwo.add_self_eq_zero (q.1 i)
    · exact CharTwo.add_self_eq_zero q.2
  have hp2_zero : 2 • p = 0 := e.injective (by rw [map_nsmul, htwo_target, map_zero])
  have hdvd : addOrderOf p ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp2_zero
  rw [hord] at hdvd; omega

/-- **Remark (lines 584–586)**: for `k = 1`, `NegaZ2kGroup E 1` is isomorphic to
`(Fin (Module.finrank (ZMod 2) E - 1) → ZMod 2) × ZMod 4`. -/
theorem nonempty_negaZ2kGroup_one_addEquiv_prod_zmod4
    (E : Type*) [Field E] [Finite E] [Algebra (ZMod 2) E] :
    Nonempty
      (NegaZ2kGroup E 1 ≃+ (Fin (Module.finrank (ZMod 2) E - 1) → ZMod 2) × ZMod 4) := by
  classical
  let _ := Fintype.ofFinite E
  obtain ⟨x₀, hx₀⟩ := exists_trace_eq_one E
  let g₀ : NegaZ2kGroup E 1 := ⟨x₀, 0⟩
  have hg₀_two : 2 • g₀ = ⟨0, 1⟩ := by
    change 2 • (⟨x₀, 0⟩ : NegaZ2kGroup E 1) = ⟨0, 1⟩
    rw [two_nsmul_negaZ2kGroup, hx₀]; simp
  have hg₀_four : 4 • g₀ = 0 := by
    change (2 ^ 2) • (⟨x₀, 0⟩ : NegaZ2kGroup E 1) = 0
    rw [two_pow_nsmul_negaZ2kGroup_of_two_le (by omega)]; simp
  let trHom : NegaZ2kGroup E 1 →+ ZMod 2 :=
    { toFun := fun p ↦ Algebra.trace (ZMod 2) E p.fst
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [map_add] }
  let H : AddSubgroup (NegaZ2kGroup E 1) := trHom.ker
  have hH_two : ∀ h : H, 2 • h = 0 := by
    rintro ⟨⟨x, y⟩, hx⟩
    have htr : Algebra.trace (ZMod 2) E x = 0 := hx
    have hy2 : (2 : ZMod (2 ^ 1)) * y = 0 := by
      have h0 : (2 : ZMod (2 ^ 1)) = 0 := by decide
      rw [h0, zero_mul]
    apply Subtype.ext
    change 2 • (⟨x, y⟩ : NegaZ2kGroup E 1) = 0
    rw [two_nsmul_negaZ2kGroup, htr]; simp [hy2]
  let _ : Module (ZMod 2) H := AddCommGroup.zmodModule hH_two
  let e₀ : H := ⟨⟨0, 1⟩, by change Algebra.trace (ZMod 2) E 0 = 0; simp⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦
    (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) (congrArg (fun z : H ↦ z.1.snd) h)
  let L : Submodule (ZMod 2) H := Submodule.span (ZMod 2) {e₀}
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  let cycHom : ZMod 4 →+ NegaZ2kGroup E 1 :=
    { toFun := fun t ↦ t.val • g₀
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [ZMod.val_add]
        calc
          ((a.val + b.val) % 4) • g₀ =
              ((a.val + b.val) % 4) • g₀ + ((a.val + b.val) / 4) • (4 • g₀) := by
                rw [hg₀_four, smul_zero, add_zero]
          _ = a.val • g₀ + b.val • g₀ := by
                rw [← mul_nsmul', mul_comm _ 4, add_comm, ← add_nsmul, Nat.div_add_mod,
                  add_nsmul] }
  let Φ : W × ZMod 4 →+ NegaZ2kGroup E 1 :=
    { toFun := fun q ↦ q.1.1.1 + cycHom q.2
      map_zero' := by simp
      map_add' := fun q₁ q₂ ↦ by
        change (q₁.1 + q₂.1).1.1 + cycHom (q₁.2 + q₂.2) = _
        rw [map_add]
        change (q₁.1.1.1 + q₂.1.1.1) + (cycHom q₁.2 + cycHom q₂.2) = _; abel }
  have hΦ_inj : Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, t⟩ hzero
    have htr : trHom (Φ (w, t)) = 0 := by rw [hzero, map_zero]
    have htr_w : trHom w.1.1 = 0 := w.1.2
    have htr_g : trHom g₀ = 1 := hx₀
    have ht_tr : t.val • (1 : ZMod 2) = 0 := by
      simpa [Φ, cycHom, map_add, map_nsmul, htr_w, htr_g] using htr
    have ht_cases : t = 0 ∨ t = 2 := by
      fin_cases t
      · left; rfl
      · exfalso; revert ht_tr; decide
      · right; rfl
      · exfalso; revert ht_tr; decide
    rcases ht_cases with rfl | rfl
    · exact Prod.ext (Subtype.ext (Subtype.ext (by simpa [Φ, cycHom] using hzero))) rfl
    · exfalso
      have hcyc2 : cycHom (2 : ZMod 4) = e₀.1 := by
        change (2 : ZMod 4).val • g₀ = ⟨0, 1⟩
        rw [show (2 : ZMod 4).val = 2 by decide, hg₀_two]
      have hwe : w.1 + e₀ = 0 := Subtype.ext (by simpa [Φ, hcyc2] using hzero)
      have hw_eq : w.1 = e₀ := by
        have h2 : e₀ + e₀ = 0 := two_nsmul e₀ ▸ hH_two e₀
        calc w.1 = (w.1 + e₀) + e₀ := by rw [add_assoc, h2, add_zero]
          _ = e₀ := by rw [hwe, zero_add]
      have hw0 : w.1 = 0 := (Submodule.mem_bot (R := ZMod 2)).mp
        (hLW.inf_eq_bot ▸ ⟨hw_eq ▸ Submodule.subset_span (Set.mem_singleton e₀), w.2⟩)
      exact he₀_ne (hw_eq.symm.trans hw0)
  have hΦ_surj : Surjective Φ := by
    intro p
    let b : ZMod 2 := trHom p
    have hp' : p - b.val • g₀ ∈ H := by
      change trHom (p - b.val • g₀) = 0
      rw [map_sub, map_nsmul, show trHom g₀ = 1 from hx₀]
      rcases zmod2_eq_zero_or_one b with hb | hb <;> simp [b, hb]
    have htop : (⟨p - b.val • g₀, hp'⟩ : H) ∈ L ⊔ W := hLW.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨u, huL, w, hwW, huw⟩
    rcases Submodule.mem_span_singleton.mp huL with ⟨c, rfl⟩
    have hce : (c • e₀).1 = (2 * c.val) • g₀ := by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul, ZMod.val_one, mul_one]; exact hg₀_two.symm
    let t : ZMod 4 := (2 * c.val + b.val : ℕ)
    have hcyc_t : cycHom t = (2 * c.val) • g₀ + b.val • g₀ := by
      have ht_eq : t = (2 * c.val + b.val) • (1 : ZMod 4) := by simp [t]
      have h1 : cycHom 1 = g₀ := by
        change (1 : ZMod 4).val • g₀ = g₀
        rw [show (1 : ZMod 4).val = 1 by decide, one_smul]
      rw [ht_eq, map_nsmul, h1, add_nsmul]
    refine ⟨(⟨w, hwW⟩, t), ?_⟩
    change w.1 + cycHom t = p
    have huw1 : (c • e₀).1 + w.1 = p - b.val • g₀ := congrArg Subtype.val huw
    rw [hce] at huw1
    rw [hcyc_t, show w.1 + ((2 * c.val) • g₀ + b.val • g₀) =
      ((2 * c.val) • g₀ + w.1) + b.val • g₀ by abel, huw1, sub_add_cancel]
  let e₁ : W × ZMod 4 ≃+ NegaZ2kGroup E 1 := AddEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let _ : Fintype W := Fintype.ofFinite W
  have hcardW : Fintype.card W * 4 = 2 ^ Module.finrank (ZMod 2) E * 2 := by
    have hc := Fintype.card_congr e₁.toEquiv
    rwa [Fintype.card_prod, ZMod.card, card_negaZ2kGroup, card_eq_two_pow_finrank (E := E),
      pow_one] at hc
  have hn_pos : 1 ≤ Module.finrank (ZMod 2) E := Module.finrank_pos
  have hW_pow : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W),
      Nat.card_zmod]
  have hrank : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) E - 1 := by
    have h1 : 2 ^ (Module.finrank (ZMod 2) W + 2) = 2 ^ (Module.finrank (ZMod 2) E + 1) := by
      rw [pow_add, pow_succ, ← hW_pow]; exact hcardW
    have hinj := Nat.pow_right_injective (by omega : 1 < 2) h1
    omega
  let eW : W ≃+ (Fin (Module.finrank (ZMod 2) E - 1) → ZMod 2) :=
    (Module.finBasis (ZMod 2) W).equivFun.toAddEquiv.trans
      { toEquiv := Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (finCongr hrank)
        map_add' := fun _ _ ↦ rfl }
  exact ⟨e₁.symm.trans (AddEquiv.prodCongr eW (AddEquiv.refl (ZMod 4)))⟩

/-! ### 3. Character Group of `NegaZ2kGroup E k` (Proposition 3.7) -/

section CharacterGroup

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}

private lemma neg_one_pow_mul_I_pow_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a * b).val * Complex.I ^ (a + b).val =
      Complex.I ^ a.val * Complex.I ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma stdAddChar_mul_two_pow_sub_one_zmod2 (c : ZMod (2 ^ k)) (t : ZMod 2) :
    ZMod.stdAddChar (c * ((2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)))) =
      if c.val % 2 = 1 then (-1 : ℂ) ^ t.val else 1 := by
  rcases Nat.mod_two_eq_zero_or_one c.val with hceven | hcodd
  · rw [ite_eq_right_iff.mpr (by omega)]
    have hc2 : c = 2 * ((c.val / 2 : ℕ) : ZMod (2 ^ k)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.div_add_mod c.val 2, hceven, add_zero]
      push_cast; ring
    have hzero : c * ((2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k))) = 0 := by
      rw [hc2]
      have h2 := two_mul_two_pow_sub_one k
      linear_combination ((c.val / 2 : ℕ) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) * h2
    rw [hzero, ZMod.stdAddChar.map_zero_eq_one]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcodd).elim]
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      have hlt : c.val < 1 := ZMod.val_lt c
      omega
    have hc2 : c = 2 * ((c.val / 2 : ℕ) : ZMod (2 ^ k)) + 1 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.div_add_mod c.val 2, hcodd]
      push_cast; ring
    have hprod : c * ((2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k))) =
        (2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) := by
      rw [hc2]
      have h2 := two_mul_two_pow_sub_one k
      linear_combination ((c.val / 2 : ℕ) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) * h2
    rw [hprod]
    rcases zmod2_eq_zero_or_one t with rfl | rfl
    · simp [ZMod.stdAddChar.map_zero_eq_one]
    · rw [ZMod.val_one, Nat.cast_one, mul_one, pow_one,
        show (2 ^ (k - 1) : ZMod (2 ^ k)) = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
        ← zetaTwoPow_pow_eq_stdAddChar_natCast, zetaTwoPow_pow_half hk]

omit [Finite E] in
private lemma ite_odd_trace_val_eq (c : ZMod (2 ^ k)) (x : E) :
    (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E x).val else 0) =
      (Algebra.trace (ZMod 2) E (((c.val % 2 : ℕ) : E) * x)).val := by
  rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;> simp [hc]

/-- Additive character `χ_{u, c} : NegaZ2kGroup E k → ℂˣ` (`\label{eq:charac}`, Proposition 3.7):
`χ_{u, c}(x, y) = (-1)^{Tr(u x) + σ(c, x)} ζ_{2^k}^{c y} i^{Tr(c₀ x)}`, where `c₀ ≡ c (mod 2)`. -/
noncomputable def negaZ2kChar (u : E) (c : ZMod (2 ^ k)) : AddChar (NegaZ2kGroup E k) ℂ where
  toFun p :=
    (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * p.fst) + sigmaZMod c p.fst).val *
      zetaTwoPow k ^ (c.val * p.snd.val) *
      Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E p.fst).val else 0)
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    simp only [NegaZ2kGroup.add_fst, NegaZ2kGroup.add_snd,
      zetaTwoPow_pow_val_mul_val_eq_stdAddChar]
    rw [mul_add c, mul_add c, ZMod.stdAddChar.map_add_eq_mul, ZMod.stdAddChar.map_add_eq_mul,
      stdAddChar_mul_two_pow_sub_one_zmod2, mul_add u, map_add, neg_one_pow_zmod2_add,
      neg_one_pow_zmod2_add (Algebra.trace (ZMod 2) E (u * p.fst)),
      neg_one_pow_zmod2_add (Algebra.trace (ZMod 2) E (u * q.fst)),
      neg_one_pow_zmod2_add (Algebra.trace (ZMod 2) E (u * p.fst))]
    rcases Nat.mod_two_eq_zero_or_one c.val with hceven | hcodd
    · simp only [sigmaZMod_of_even hceven, hceven, show ¬ (0 = 1) by decide, ↓reduceIte,
        ZMod.val_zero, pow_zero, mul_one]; ring
    · simp only [sigmaZMod_of_odd hcodd, hcodd, ↓reduceIte]
      have hsig : sigmaBool 1 (p.fst + q.fst) =
          (sigmaBool 1 p.fst + sigmaBool 1 q.fst +
            Algebra.trace (ZMod 2) E p.fst * Algebra.trace (ZMod 2) E q.fst) +
            Algebra.trace (ZMod 2) E (p.fst * q.fst) := by
        simpa [add_assoc] using sigmaBool_add (1 : E) p.fst q.fst
      rw [hsig, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add,
        map_add (Algebra.trace (ZMod 2) E) p.fst q.fst]
      have hcancel : (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (p.fst * q.fst)).val *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (p.fst * q.fst)).val = 1 := by
        rw [← neg_one_pow_zmod2_add, CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero]
      have hI := neg_one_pow_mul_I_pow_add
        (Algebra.trace (ZMod 2) E p.fst) (Algebra.trace (ZMod 2) E q.fst)
      linear_combination
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * p.fst)).val *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * q.fst)).val *
          (-1 : ℂ) ^ (sigmaBool 1 p.fst).val * (-1 : ℂ) ^ (sigmaBool 1 q.fst).val *
          ZMod.stdAddChar (c * p.snd) * ZMod.stdAddChar (c * q.snd) *
          (Complex.I ^ (Algebra.trace (ZMod 2) E p.fst + Algebra.trace (ZMod 2) E q.fst).val *
            (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E p.fst * Algebra.trace (ZMod 2) E q.fst).val *
              hcancel + hI)

theorem negaZ2kChar_def (u : E) (c : ZMod (2 ^ k)) :
    (negaZ2kChar u c : NegaZ2kGroup E k → ℂ) = fun p ↦
      (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * p.fst) + sigmaZMod c p.fst).val *
        zetaTwoPow k ^ (c.val * p.snd.val) *
        Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E p.fst).val else 0) := by rfl

@[simp, grind =]
theorem negaZ2kChar_apply (u : E) (c : ZMod (2 ^ k)) (p : NegaZ2kGroup E k) :
    negaZ2kChar u c p =
      (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * p.fst) + sigmaZMod c p.fst).val *
        zetaTwoPow k ^ (c.val * p.snd.val) *
        Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E p.fst).val else 0) := by rfl

@[simp, grind =]
theorem negaZ2kChar_zero_zero : negaZ2kChar (0 : E) (0 : ZMod (2 ^ k)) = 1 := by ext p; simp

theorem negaZ2kChar_zero_fst (u : E) (c : ZMod (2 ^ k)) (y : ZMod (2 ^ k)) :
    negaZ2kChar u c ⟨0, y⟩ = zetaTwoPow k ^ (c.val * y.val) := by simp

/-- **Proposition 3.7 (injectivity, line 670)**: `negaZ2kChar u c = negaZ2kChar v d` if and only if
`u = v` and `c = d`. -/
theorem negaZ2kChar_inj {u v : E} {c d : ZMod (2 ^ k)} :
    negaZ2kChar u c = negaZ2kChar v d ↔ u = v ∧ c = d := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hc⟩ ↦ by subst hu hc; rfl⟩
  have hc : c = d := by
    apply AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar (2 ^ k))
    ext t
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply]
    have h0t := congrArg (fun χ : AddChar (NegaZ2kGroup E k) ℂ ↦ χ ⟨0, t⟩) h
    simpa only [negaZ2kChar_zero_fst, zetaTwoPow_pow_val_mul_val_eq_stdAddChar] using h0t
  subst hc
  refine ⟨?_, rfl⟩
  by_contra huv
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
  obtain ⟨a, ha⟩ := exists_trace_eq_one E
  let x : E := (u - v)⁻¹ * a
  have hx_eq := congrArg (fun χ : AddChar (NegaZ2kGroup E k) ℂ ↦ χ ⟨x, 0⟩) h
  simp only [negaZ2kChar_apply, ZMod.val_zero, mul_zero, pow_zero, mul_one] at hx_eq
  have hI_ne : Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E x).val else 0) ≠ 0 :=
    pow_ne_zero _ Complex.I_ne_zero
  have hs_ne : (-1 : ℂ) ^ (sigmaZMod c x).val ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow_eq := mul_right_cancel₀ hI_ne hx_eq
  rw [neg_one_pow_zmod2_add, neg_one_pow_zmod2_add] at hpow_eq
  have htr_pow := mul_right_cancel₀ hs_ne hpow_eq
  have htr_diff : Algebra.trace (ZMod 2) E (u * x) - Algebra.trace (ZMod 2) E (v * x) = 1 := by
    rw [← map_sub, ← sub_mul]; dsimp only [x]; rwa [mul_inv_cancel_left₀ hsub]
  have htr_eq : Algebra.trace (ZMod 2) E (u * x) = Algebra.trace (ZMod 2) E (v * x) := by
    rcases zmod2_eq_zero_or_one (Algebra.trace (ZMod 2) E (u * x)) with hu0 | hu1 <;>
      rcases zmod2_eq_zero_or_one (Algebra.trace (ZMod 2) E (v * x)) with hv0 | hv1
    · rw [hu0, hv0]
    · exfalso; rw [hu0, hv1, ZMod.val_zero, ZMod.val_one] at htr_pow; norm_num at htr_pow
    · exfalso; rw [hu1, hv0, ZMod.val_one, ZMod.val_zero] at htr_pow; norm_num at htr_pow
    · rw [hu1, hv1]
  rw [htr_eq, sub_self] at htr_diff
  exact zero_ne_one htr_diff

@[simp, grind =]
theorem negaZ2kChar_eq_one_iff {u : E} {c : ZMod (2 ^ k)} :
    negaZ2kChar u c = 1 ↔ u = 0 ∧ c = 0 := by
  rw [← negaZ2kChar_zero_zero, negaZ2kChar_inj]

/-- **Proposition 3.7 (`\label{C-group}`, lines 615–671)**: `(u, c) ↦ negaZ2kChar u c` is a
bijection between `E × ZMod (2 ^ k)` and the full complex character group
`AddChar (NegaZ2kGroup E k) ℂ`. -/
noncomputable def negaZ2kChar_equiv :
    (E × ZMod (2 ^ k)) ≃ AddChar (NegaZ2kGroup E k) ℂ :=
  Equiv.ofBijective (fun p : E × ZMod (2 ^ k) ↦ negaZ2kChar p.1 p.2) <| by
    let _ := Fintype.ofFinite E
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨u, c⟩ ⟨v, d⟩ h
      rcases negaZ2kChar_inj.mp h with ⟨rfl, rfl⟩; rfl
    · rw [AddChar.card_eq, Fintype.card_prod, ZMod.card, card_negaZ2kGroup]

theorem negaZ2kChar_equiv_def :
    (negaZ2kChar_equiv : E × ZMod (2 ^ k) → AddChar (NegaZ2kGroup E k) ℂ) =
      fun p ↦ negaZ2kChar p.1 p.2 := by rfl

@[simp, grind =]
theorem negaZ2kChar_equiv_apply (p : E × ZMod (2 ^ k)) :
    negaZ2kChar_equiv p = negaZ2kChar p.1 p.2 := by rfl

/-- Every complex additive character of `NegaZ2kGroup E k` has the form `negaZ2kChar u c`. -/
theorem negaZ2kChar_surjective :
    Surjective (fun p : E × ZMod (2 ^ k) ↦ negaZ2kChar p.1 p.2) :=
  negaZ2kChar_equiv.surjective

end CharacterGroup

/-! ### 4. Nega-`ℤ_{2^k}`-Hadamard Transform, Modified Derivative, and Theorem 3.12 -/

section TransformAndBent

/-- **Definition 3.8 (`\label{negaZbe}`, lines 676–683)**: the nega-`ℤ_{2^k}`-Hadamard transform
`𝒦_f(c, u) = ∑_{x ∈ E} (-1)^{Tr(u x) + σ(c, x)} ζ_{2^k}^{c f(x)} i^{Tr(c₀ x)}`. -/
noncomputable def negaZ2kTransform {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E) : ℂ :=
  let _ := Fintype.ofFinite E
  ∑ x : E,
    (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x) + sigmaZMod c x).val *
      zetaTwoPow k ^ (c.val * (f x).val) *
      Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E x).val else 0)

theorem negaZ2kTransform_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E) :
    negaZ2kTransform f c u =
      let _ := Fintype.ofFinite E
      ∑ x : E,
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x) + sigmaZMod c x).val *
          zetaTwoPow k ^ (c.val * (f x).val) *
          Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E x).val else 0) := by rfl

theorem negaZ2kTransform_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E) :
    negaZ2kTransform f c u =
      ∑ x : E,
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x) + sigmaZMod c x).val *
          zetaTwoPow k ^ (c.val * (f x).val) *
          Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E x).val else 0) := by
  rw [negaZ2kTransform_def]; dsimp only; congr!

theorem negaZ2kTransform_eq_sum_negaZ2kChar {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E) :
    negaZ2kTransform f c u = ∑ x : E, negaZ2kChar u c ⟨x, f x⟩ := by
  rw [negaZ2kTransform_eq_sum]; rfl

/-- Evaluation of `negaZ2kTransform` at `c = 0` (line 805): `𝒦_f(0, 0) = 2^n` and `𝒦_f(0, u) = 0`
for `u ≠ 0`. -/
theorem negaZ2kTransform_zero {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    [DecidableEq E] (f : E → ZMod (2 ^ k)) (u : E) :
    negaZ2kTransform f 0 u =
      if u = 0 then (2 ^ Module.finrank (ZMod 2) E : ℂ) else 0 := by
  let _ := Fintype.ofFinite E
  rw [negaZ2kTransform_eq_sum]
  simp only [sigmaZMod_zero, add_zero, ZMod.val_zero, zero_mul, pow_zero, mul_one,
    Nat.zero_mod, show ¬ (0 = 1) by decide, ↓reduceIte]
  by_cases hu : u = 0
  · subst hu; simp [card_eq_two_pow_finrank]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
    obtain ⟨a, ha⟩ := exists_trace_eq_one E
    let x₀ : E := u⁻¹ * a
    have hx₀ : Algebra.trace (ZMod 2) E (u * x₀) = 1 := by
      dsimp only [x₀]; rwa [mul_inv_cancel_left₀ hu]
    set S : ℂ := ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val
    have hshift : S = -S := by
      calc
        S = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * (x + x₀))).val :=
          (Equiv.sum_comp (Equiv.addRight x₀)
            (fun x ↦ (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val)).symm
        _ = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val * (-1 : ℂ) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [mul_add, map_add, neg_one_pow_zmod2_add, hx₀, ZMod.val_one, pow_one]
        _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
    have h2 : (2 : ℂ) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Definition 3.8 (`\label{negaZbe}`, lines 676–683)**: a function `f : E → ZMod (2 ^ k)` is a
*nega-`ℤ_{2^k}`-bent function* if `‖𝒦_f(c, u)‖ = 2^{[E : 𝔽₂] / 2}` for all `u : E` and all nonzero
`c : ZMod (2 ^ k)`. -/
def IsNegaZ2kBent {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) : Prop :=
  ∀ (u : E) (c : ZMod (2 ^ k)), c ≠ 0 →
    ‖negaZ2kTransform f c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)

theorem isNegaZ2kBent_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) :
    IsNegaZ2kBent f =
      ∀ (u : E) (c : ZMod (2 ^ k)), c ≠ 0 →
        ‖negaZ2kTransform f c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by rfl

@[simp, grind =]
theorem isNegaZ2kBent_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    {f : E → ZMod (2 ^ k)} :
    IsNegaZ2kBent f ↔
      ∀ (u : E) (c : ZMod (2 ^ k)), c ≠ 0 →
        ‖negaZ2kTransform f c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by
  exact Iff.rfl

private lemma norm_eq_two_rpow_half_iff_sq (z : ℂ) (n : ℕ) :
    ‖z‖ = (2 : ℝ) ^ ((n : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ n := by
  have hsq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hpos : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  refine ⟨fun h ↦ by rw [h, hsq], fun h ↦ ?_⟩
  have h1 : ‖z‖ ^ 2 = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := h.trans hsq.symm
  nlinarith [norm_nonneg z]

/-- Squared-norm characterization of `IsNegaZ2kBent`. -/
theorem isNegaZ2kBent_iff_norm_sq {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    {f : E → ZMod (2 ^ k)} :
    IsNegaZ2kBent f ↔
      ∀ (u : E) (c : ZMod (2 ^ k)), c ≠ 0 →
        ‖negaZ2kTransform f c u‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E := by
  rw [isNegaZ2kBent_iff]
  exact forall_congr' fun u ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦
    norm_eq_two_rpow_half_iff_sq _ _

/-- **Definition 3.9 (`\label{modide}`, lines 687–693)**: modified directional derivative
`D_z f(x) = f(x + z) - f(x) + 2^{k - 1} Tr(z x)` of `f : E → ZMod (2 ^ k)` in direction `z : E`. -/
noncomputable def negaModifiedDeriv {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (z x : E) : ZMod (2 ^ k) :=
  f (x + z) - f x + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E (z * x)).val

theorem negaModifiedDeriv_def {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (z : E) :
    negaModifiedDeriv f z = fun x ↦
      f (x + z) - f x + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E (z * x)).val := by
  rfl

@[simp, grind =]
theorem negaModifiedDeriv_apply {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (z x : E) :
    negaModifiedDeriv f z x =
      f (x + z) - f x + (2 ^ (k - 1) : ZMod (2 ^ k)) * (Algebra.trace (ZMod 2) E (z * x)).val := by
  rfl

theorem negaModifiedDeriv_zero {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (x : E) :
    negaModifiedDeriv f 0 x = 0 := by simp

/-- **Remark (lines 702–706)**: for `k = 1` and `c = 1`, `𝒦_f(1, u)` coincides with the Boolean
univariate negabent transform `𝒱_f^1(u)`. -/
theorem negaZ2kTransform_one_eq_univariateNegaTransform
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (u : E) :
    negaZ2kTransform (k := 1) f 1 u = univariateNegaTransform 1 f u := by
  let _ := Fintype.ofFinite E
  rw [negaZ2kTransform_eq_sum, univariateNegaTransform_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hc1 : (1 : ZMod (2 ^ 1)).val = 1 := ZMod.val_one 2
  rw [sigmaZMod_of_odd (by rw [hc1]), hc1, one_mul, zetaTwoPow_one]
  simp only [Nat.mod_succ, ↓reduceIte, one_mul]
  rw [← neg_one_pow_zmod2_add, show Algebra.trace (ZMod 2) E (u * x) + sigmaBool 1 x + f x =
    f x + sigmaBool 1 x + Algebra.trace (ZMod 2) E (u * x) by ring]

/-- **Remark (lines 702–706)**: for `k = 1`, `IsNegaZ2kBent` coincides with Boolean univariate
negabentness `IsUnivariateBent4 1`. -/
theorem isNegaZ2kBent_one_iff_isUnivariateBent4
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) :
    IsNegaZ2kBent (k := 1) f ↔ IsUnivariateBent4 1 f := by
  rw [isNegaZ2kBent_iff, isUnivariateBent4_iff]
  refine ⟨fun hf u ↦ ?_, fun hf u c hc ↦ ?_⟩
  · rw [← negaZ2kTransform_one_eq_univariateNegaTransform]
    exact hf u 1 (by decide)
  · rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact (hc rfl).elim
    · rw [negaZ2kTransform_one_eq_univariateNegaTransform]; exact hf u

/-- **Remark (lines 702–706)**: for `k = 1`, `negaModifiedDeriv` reduces to the Boolean negabent
modified derivative `f(x + z) + f(x) + Tr(z x)`. -/
theorem negaModifiedDeriv_one_apply {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (z x : E) :
    negaModifiedDeriv (k := 1) f z x =
      f (x + z) + f x + Algebra.trace (ZMod 2) E (z * x) := by
  rw [negaModifiedDeriv_apply]
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [hsub, Nat.sub_self, pow_zero, one_mul, ZMod.natCast_zmod_val]

/-! ### 5. Graph, Forbidden Subgroup, Theorem 3.12, and Non-Splitting Remark -/

/-- Forbidden subgroup `N = {0} × ℤ_{2^k}` of `NegaZ2kGroup E k` (Theorem 3.12, line 799). -/
def negaZ2kForbiddenSubgroup (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    AddSubgroup (NegaZ2kGroup E k) where
  carrier := {p | p.fst = 0}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    change (p + q).fst = 0
    rw [NegaZ2kGroup.add_fst, show p.fst = 0 from hp, show q.fst = 0 from hq, add_zero]
  neg_mem' {p} hp := by
    change (-p).fst = 0
    exact hp

theorem negaZ2kForbiddenSubgroup_def (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    (negaZ2kForbiddenSubgroup E k : Set (NegaZ2kGroup E k)) = {p | p.fst = 0} := by rfl

@[simp, grind =]
theorem mem_negaZ2kForbiddenSubgroup_iff {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}
    {p : NegaZ2kGroup E k} :
    p ∈ negaZ2kForbiddenSubgroup E k ↔ p.fst = 0 := by exact Iff.rfl

theorem natCard_negaZ2kForbiddenSubgroup (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    Nat.card (negaZ2kForbiddenSubgroup E k) = 2 ^ k := by
  let e : ZMod (2 ^ k) ≃ negaZ2kForbiddenSubgroup E k :=
    { toFun := fun y ↦ ⟨⟨0, y⟩, rfl⟩
      invFun := fun p ↦ p.1.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y⟩, (hx : x = 0)⟩ ↦ by subst hx; rfl }
  rw [Nat.card_congr e.symm, Nat.card_zmod]

/-- `negaZ2kChar u c` is trivial on `negaZ2kForbiddenSubgroup E k` if and only if `c = 0`
(line 804). -/
theorem forall_mem_negaZ2kForbiddenSubgroup_negaZ2kChar_eq_one_iff
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (u : E) (c : ZMod (2 ^ k)) :
    (∀ p ∈ negaZ2kForbiddenSubgroup E k, negaZ2kChar u c p = 1) ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc p hp ↦ ?_⟩
  · by_contra hc0
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (ZMod.isPrimitive_stdAddChar (2 ^ k) hc0)
    apply hy
    rw [AddChar.mulShift_apply, ← zetaTwoPow_pow_val_mul_val_eq_stdAddChar,
      ← negaZ2kChar_zero_fst u c y]
    exact h ⟨0, y⟩ rfl
  · subst hc
    rcases p with ⟨x, y⟩
    have hx : x = 0 := mem_negaZ2kForbiddenSubgroup_iff.mp hp
    subst hx; simp

/-- Graph `G_f = {⟨x, f x⟩ | x ∈ E}` of `f : E → ZMod (2 ^ k)` in `NegaZ2kGroup E k` (line 715). -/
def negaZ2kGraphFinset {E : Type*} [Fintype E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) : Finset (NegaZ2kGroup E k) :=
  Finset.univ.map ⟨fun x ↦ ⟨x, f x⟩, fun _ _ h ↦ congrArg NegaZ2kGroup.fst h⟩

theorem negaZ2kGraphFinset_def {E : Type*} [Fintype E] {k : ℕ} (f : E → ZMod (2 ^ k)) :
    negaZ2kGraphFinset f =
      Finset.univ.map ⟨fun x ↦ ⟨x, f x⟩, fun _ _ h ↦ congrArg NegaZ2kGroup.fst h⟩ := by rfl

@[simp, grind =]
theorem mem_negaZ2kGraphFinset_iff {E : Type*} [Fintype E] {k : ℕ} {f : E → ZMod (2 ^ k)}
    {p : NegaZ2kGroup E k} :
    p ∈ negaZ2kGraphFinset f ↔ p.snd = f p.fst := by
  rw [negaZ2kGraphFinset_def, Finset.mem_map]
  refine ⟨?_, fun h ↦ ⟨p.fst, Finset.mem_univ _, NegaZ2kGroup.ext rfl h.symm⟩⟩
  rintro ⟨x, -, rfl⟩; rfl

@[simp, grind =]
theorem card_negaZ2kGraphFinset {E : Type*} [Fintype E] {k : ℕ} (f : E → ZMod (2 ^ k)) :
    #(negaZ2kGraphFinset f) = Fintype.card E := by
  rw [negaZ2kGraphFinset_def, Finset.card_map, Finset.card_univ]

theorem sum_negaZ2kGraphFinset {E : Type*} [Fintype E] {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : E → ZMod (2 ^ k)) (g : NegaZ2kGroup E k → M) :
    ∑ p ∈ negaZ2kGraphFinset f, g p = ∑ x : E, g ⟨x, f x⟩ := by
  rw [negaZ2kGraphFinset_def, Finset.sum_map]; rfl

/-- Evaluating `negaZ2kChar u c` on `negaZ2kGraphFinset f` recovers `negaZ2kTransform f c u`
(line 803). -/
theorem sum_negaZ2kGraphFinset_negaZ2kChar
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (u : E) (c : ZMod (2 ^ k)) :
    ∑ p ∈ negaZ2kGraphFinset f, negaZ2kChar u c p = negaZ2kTransform f c u := by
  rw [sum_negaZ2kGraphFinset, negaZ2kTransform_eq_sum_negaZ2kChar]

/-- Graph difference identity in `NegaZ2kGroup E k` (lines 716–727):
`⟨y + z, f (y + z)⟩ - ⟨y, f y⟩ = ⟨z, D_z f(y)⟩`. -/
theorem graph_sub_mk_eq_negaModifiedDeriv {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (y z : E) :
    (⟨y + z, f (y + z)⟩ : NegaZ2kGroup E k) - ⟨y, f y⟩ = ⟨z, negaModifiedDeriv f z y⟩ := by
  have : CharP E 2 := charP_two_of_algebra E
  ext
  · change (y + z) + y = z
    rw [show (y + z) + y = (y + y) + z by ring, CharTwo.add_self_eq_zero, zero_add]
  · rw [NegaZ2kGroup.sub_snd, negaModifiedDeriv_apply]
    have htr : Algebra.trace (ZMod 2) E ((y + z) * y + y) = Algebra.trace (ZMod 2) E (z * y) := by
      rw [add_mul, ← sq, add_right_comm, map_add, map_add, trace_sq_eq_self,
        CharTwo.add_self_eq_zero, zero_add]
    rw [htr]

/-- Autocorrelation expansion of `‖𝒦_f(c, u)‖ ^ 2` (lines 810–841). -/
theorem norm_sq_negaZ2kTransform_eq_sum
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E) :
    ((‖negaZ2kTransform f c u‖ ^ 2 : ℝ) : ℂ) =
      ∑ z : E,
        (∑ y : E, zetaTwoPow k ^ (c.val * (negaModifiedDeriv f z y).val)) *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z) + sigmaZMod c z).val *
          Complex.I ^ (if c.val % 2 = 1 then (Algebra.trace (ZMod 2) E z).val else 0) := by
  have : CharP E 2 := charP_two_of_algebra E
  have hnorm : ((‖negaZ2kTransform f c u‖ ^ 2 : ℝ) : ℂ) =
      negaZ2kTransform f c u * star (negaZ2kTransform f c u) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, negaZ2kTransform_eq_sum_negaZ2kChar, star_sum, Finset.sum_mul_sum]
  have hinner : ∀ x : E,
      ∑ y : E, negaZ2kChar u c ⟨x, f x⟩ * star (negaZ2kChar u c ⟨y, f y⟩) =
        ∑ z : E, negaZ2kChar u c (⟨x, f x⟩ - ⟨x + z, f (x + z)⟩) := fun x ↦ by
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
    have hadd : x + (x + y) = y := by
      rw [show x + (x + y) = (x + x) + y by ring, CharTwo.add_self_eq_zero, zero_add]
    change negaZ2kChar u c ⟨x, f x⟩ * star (negaZ2kChar u c ⟨y, f y⟩) =
      negaZ2kChar u c (⟨x, f x⟩ - ⟨x + (x + y), f (x + (x + y))⟩)
    rw [hadd, RCLike.star_def, ← (negaZ2kChar u c).map_neg_eq_conj, sub_eq_add_neg,
      (negaZ2kChar u c).map_add_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hshift :
      ∑ x : E, negaZ2kChar u c (⟨x, f x⟩ - ⟨x + z, f (x + z)⟩) =
        ∑ y : E, negaZ2kChar u c (⟨y + z, f (y + z)⟩ - ⟨y, f y⟩) :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ fun x ↦ by
      have hxz : x + z + z = x := by
        rw [show x + z + z = x + (z + z) by ring, CharTwo.add_self_eq_zero, add_zero]
      change negaZ2kChar u c (⟨x, f x⟩ - ⟨x + z, f (x + z)⟩) =
        negaZ2kChar u c (⟨x + z + z, f (x + z + z)⟩ - ⟨x + z, f (x + z)⟩)
      rw [hxz]
  rw [hshift]
  simp_rw [graph_sub_mk_eq_negaModifiedDeriv]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [negaZ2kChar_apply]; dsimp only; ring

/-- **Theorem 3.12 (`(i) ↔ (ii)`, lines 806–854)**: `f : E → ZMod (2 ^ k)` is nega-`ℤ_{2^k}`-bent
if and only if `negaModifiedDeriv f z` is balanced for every nonzero `z : E`. -/
theorem isNegaZ2kBent_iff_isBalanced_negaModifiedDeriv
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) :
    IsNegaZ2kBent f ↔ ∀ z : E, z ≠ 0 → IsBalanced (negaModifiedDeriv f z) := by
  let _ := Fintype.ofFinite E
  rw [isNegaZ2kBent_iff_norm_sq]
  have hcard : (((2 : ℝ) ^ Module.finrank (ZMod 2) E : ℝ) : ℂ) = (Fintype.card E : ℂ) := by
    rw [card_eq_two_pow_finrank]; push_cast; rfl
  have hc_iff : ∀ c : ZMod (2 ^ k),
      (∀ u : E, ‖negaZ2kTransform f c u‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E) ↔
        ∀ z : E, z ≠ 0 → ∑ y : E, zetaTwoPow k ^ (c.val * (negaModifiedDeriv f z y).val) = 0 :=
    fun c ↦ by
      let h : E → ℂ := fun z ↦ ∑ y : E, zetaTwoPow k ^ (c.val * (negaModifiedDeriv f z y).val)
      have hh0 : h 0 = (Fintype.card E : ℂ) := by dsimp only [h]; simp
      have hu_iff : ∀ u : E,
          ‖negaZ2kTransform f c u‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E ↔
            ∑ z : E,
              h z * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z) + sigmaZMod c z).val *
                Complex.I ^ (Algebra.trace (ZMod 2) E (((c.val % 2 : ℕ) : E) * z)).val = h 0 :=
        fun u ↦ by
          rw [← Complex.ofReal_inj, norm_sq_negaZ2kTransform_eq_sum, hcard, ← hh0]
          exact eq_iff_eq_cancel_right.mpr
            (Finset.sum_congr rfl fun z _ ↦ by rw [ite_odd_trace_val_eq])
      simp_rw [hu_iff]
      exact forall_sum_sigmaZMod_eq_apply_zero_iff h c
  rw [show (∀ (u : E) (c : ZMod (2 ^ k)), c ≠ 0 →
      ‖negaZ2kTransform f c u‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E) ↔
    ∀ c : ZMod (2 ^ k), c ≠ 0 →
      ∀ u : E, ‖negaZ2kTransform f c u‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E from
    ⟨fun h c hc u ↦ h u c hc, fun h u c hc ↦ h c hc u⟩]
  simp_rw [hc_iff, isBalanced_iff_sum_zetaTwoPow_pow_eq_zero]
  exact ⟨fun h z hz c hc ↦ h c hc z hz, fun h c hc z hz ↦ h z hz c hc⟩

/-- Every nega-`ℤ_{2^k}`-bent function `f : E → ZMod (2 ^ k)` satisfies
`k ≤ Module.finrank (ZMod 2) E`. -/
theorem IsNegaZ2kBent.le_finrank {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    {f : E → ZMod (2 ^ k)} (hf : IsNegaZ2kBent f) :
    k ≤ Module.finrank (ZMod 2) E := by
  have hbal := (isNegaZ2kBent_iff_isBalanced_negaModifiedDeriv f).mp hf 1 one_ne_zero
  have hdvd : Nat.card (ZMod (2 ^ k)) ∣ Nat.card E := hbal.card_dvd
  rw [Nat.card_zmod, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp hdvd

/-- **Theorem 3.12 (`(i) ↔ (iii)`, lines 803–805)**: `f : E → ZMod (2 ^ k)` is nega-`ℤ_{2^k}`-bent
if and only if its graph `negaZ2kGraphFinset f` is a `(2^n, 2^k, 2^n, 2^n / 2^k)`-relative
difference set in `NegaZ2kGroup E k` relative to `negaZ2kForbiddenSubgroup E k`. -/
theorem isNegaZ2kBent_iff_isRelativeDifferenceSet
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) :
    IsNegaZ2kBent f ↔
      (negaZ2kGraphFinset f).IsRelativeDifferenceSet
        (2 ^ Module.finrank (ZMod 2) E) (2 ^ k) (2 ^ Module.finrank (ZMod 2) E)
        (2 ^ Module.finrank (ZMod 2) E / 2 ^ k) (negaZ2kForbiddenSubgroup E k) := by
  classical
  set n := Module.finrank (ZMod 2) E
  have hG : Fintype.card (NegaZ2kGroup E k) = 2 ^ n * 2 ^ k := by
    rw [card_negaZ2kGroup, card_eq_two_pow_finrank]
  have hN : Nat.card (negaZ2kForbiddenSubgroup E k) = 2 ^ k :=
    natCard_negaZ2kForbiddenSubgroup E k
  have hR : #(negaZ2kGraphFinset f) = 2 ^ n := by
    rw [card_negaZ2kGraphFinset, card_eq_two_pow_finrank]
  rw [isRelativeDifferenceSet_iff_norm_sq_addChar hG hN hR,
    (negaZ2kChar_equiv (E := E) (k := k)).surjective.forall, isNegaZ2kBent_iff_norm_sq]
  refine ⟨fun hf ⟨u, c⟩ ↦ ?_, fun hchar u c hc ↦ ?_⟩
  · have hkn : k ≤ n := (isNegaZ2kBent_iff_norm_sq.mpr hf).le_finrank
    have hdiv_mul : ((2 ^ n / 2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hkn)
    simp only [negaZ2kChar_equiv_apply, sum_negaZ2kGraphFinset_negaZ2kChar,
      negaZ2kChar_eq_one_iff, forall_mem_negaZ2kForbiddenSubgroup_negaZ2kChar_eq_one_iff]
    by_cases hc0 : c = 0
    · subst hc0
      by_cases hu0 : u = 0
      · subst hu0; simp [negaZ2kTransform_zero, n]
      · simp only [hu0, and_true, ↓reduceIte, negaZ2kTransform_zero, norm_zero]
        rw [hdiv_mul]; norm_num
    · simp only [hc0, and_false, ↓reduceIte]
      simpa using hf u c hc0
  · have huc := hchar (u, c)
    simp only [negaZ2kChar_equiv_apply, sum_negaZ2kGraphFinset_negaZ2kChar,
      negaZ2kChar_eq_one_iff, forall_mem_negaZ2kForbiddenSubgroup_negaZ2kChar_eq_one_iff, hc,
      and_false, ↓reduceIte] at huc
    simpa using huc

/-- **Theorem 3.12 (`\label{thm:negabent}`, lines 793–854)**: for `f : E → ZMod (2 ^ k)` with
`n = Module.finrank (ZMod 2) E`, the following are equivalent:
1. `f` is nega-`ℤ_{2^k}`-bent (`IsNegaZ2kBent f`);
2. for every nonzero `z : E`, the modified derivative `negaModifiedDeriv f z` is balanced;
3. the graph `negaZ2kGraphFinset f` is a `(2^n, 2^k, 2^n, 2^n / 2^k)`-relative difference set in
   `NegaZ2kGroup E k` relative to `negaZ2kForbiddenSubgroup E k`. -/
theorem isNegaZ2kBent_tfae
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) :
    List.TFAE
      [IsNegaZ2kBent f,
        ∀ z : E, z ≠ 0 → IsBalanced (negaModifiedDeriv f z),
        (negaZ2kGraphFinset f).IsRelativeDifferenceSet
          (2 ^ Module.finrank (ZMod 2) E) (2 ^ k) (2 ^ Module.finrank (ZMod 2) E)
          (2 ^ Module.finrank (ZMod 2) E / 2 ^ k) (negaZ2kForbiddenSubgroup E k)] := by
  tfae_have 1 ↔ 2 := isNegaZ2kBent_iff_isBalanced_negaModifiedDeriv f
  tfae_have 1 ↔ 3 := isNegaZ2kBent_iff_isRelativeDifferenceSet f
  tfae_finish

/-- Equivalent `2 ^ (n - k)` relative-difference-set formulation of Theorem 3.12
(`\label{thm:negabent}`, line 798). -/
theorem isNegaZ2kBent_iff_isRelativeDifferenceSet_two_pow_sub
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 2) E] {k : ℕ}
    (f : E → ZMod (2 ^ k)) :
    IsNegaZ2kBent f ↔
      (negaZ2kGraphFinset f).IsRelativeDifferenceSet
        (2 ^ Module.finrank (ZMod 2) E) (2 ^ k) (2 ^ Module.finrank (ZMod 2) E)
        (2 ^ (Module.finrank (ZMod 2) E - k)) (negaZ2kForbiddenSubgroup E k) := by
  classical
  set n := Module.finrank (ZMod 2) E
  refine ⟨fun hf ↦ ?_, fun hRDS ↦ ?_⟩
  · rw [← Nat.pow_div hf.le_finrank (by omega)]
    exact (isNegaZ2kBent_iff_isRelativeDifferenceSet f).mp hf
  · have hG : Fintype.card (NegaZ2kGroup E k) = 2 ^ n * 2 ^ k := by
      rw [card_negaZ2kGroup, card_eq_two_pow_finrank]
    have hN : Nat.card (negaZ2kForbiddenSubgroup E k) = 2 ^ k :=
      natCard_negaZ2kForbiddenSubgroup E k
    have hR : #(negaZ2kGraphFinset f) = 2 ^ n := by
      rw [card_negaZ2kGraphFinset, card_eq_two_pow_finrank]
    have h10 := (isRelativeDifferenceSet_iff_norm_sq_addChar hG hN hR).mp hRDS
      (negaZ2kChar (1 : E) 0)
    simp only [sum_negaZ2kGraphFinset_negaZ2kChar, negaZ2kChar_eq_one_iff,
      forall_mem_negaZ2kForbiddenSubgroup_negaZ2kChar_eq_one_iff, one_ne_zero, and_true,
      ↓reduceIte, negaZ2kTransform_zero, norm_zero] at h10
    have hpow_real : ((2 ^ (n - k) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      linarith
    have hpow_nat : 2 ^ ((n - k) + k) = 2 ^ n := by
      rw [pow_add]; exact_mod_cast hpow_real
    have hkn : k ≤ n := by
      have hexp := Nat.pow_right_injective (by omega : 1 < 2) hpow_nat
      omega
    rw [isNegaZ2kBent_iff_isRelativeDifferenceSet, Nat.pow_div hkn (by omega)]
    exact hRDS

/-- For `1 ≤ k`, `(2 ^ (k - 1) : ZMod (2 ^ k))` is nonzero. -/
theorem two_pow_sub_one_zmod_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ (k - 1) : ZMod (2 ^ k)) ≠ 0 := by
  rw [show (2 ^ (k - 1) : ZMod (2 ^ k)) = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) by push_cast; rfl]
  intro h0
  have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos : 0 < 2 ^ (k - 1) := by positivity
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

/-- **Remark (lines 865–868)**: for any `x : E` with `Tr(x) = 1`,
`⟨x, 0⟩ + ⟨x, 0⟩ = ⟨0, 2 ^ (k - 1)⟩ ∈ negaZ2kForbiddenSubgroup E k`. -/
theorem mk_zero_add_self_mem_negaZ2kForbiddenSubgroup
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {k : ℕ} {x : E}
    (hx : Algebra.trace (ZMod 2) E x = 1) :
    (⟨x, 0⟩ : NegaZ2kGroup E k) + ⟨x, 0⟩ = ⟨0, 2 ^ (k - 1)⟩ ∧
      (⟨0, 2 ^ (k - 1)⟩ : NegaZ2kGroup E k) ∈ negaZ2kForbiddenSubgroup E k := by
  refine ⟨?_, by simp⟩
  rw [← two_nsmul, two_nsmul_negaZ2kGroup, hx]; simp [ZMod.val_one]

/-- **Remark (lines 865–872)**: for `1 ≤ k`, the zero-section `{p : NegaZ2kGroup E k | p.snd = 0}`
is not closed under addition in `NegaZ2kGroup E k`. -/
theorem not_addClosed_snd_eq_zero_negaZ2kGroup
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ p q : NegaZ2kGroup E k, p.snd = 0 → q.snd = 0 → (p + q).snd = 0 := by
  intro hclosed
  obtain ⟨x, hx⟩ := exists_trace_eq_one E
  have hsum := (mk_zero_add_self_mem_negaZ2kForbiddenSubgroup (k := k) hx).1
  have hsnd := hclosed ⟨x, 0⟩ ⟨x, 0⟩ rfl rfl
  rw [hsum] at hsnd
  exact two_pow_sub_one_zmod_ne_zero hk hsnd

/-- **Remark (lines 865–872)**: for `1 ≤ k`, `{p : NegaZ2kGroup E k | p.snd = 0}` is not the
carrier of any additive subgroup of `NegaZ2kGroup E k`. -/
theorem not_exists_addSubgroup_snd_eq_zero_negaZ2kGroup
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ H : AddSubgroup (NegaZ2kGroup E k),
      (H : Set (NegaZ2kGroup E k)) = {p | p.snd = 0} := by
  rintro ⟨H, hH⟩
  refine not_addClosed_snd_eq_zero_negaZ2kGroup (E := E) hk fun p q hp hq ↦ ?_
  change p + q ∈ ({r : NegaZ2kGroup E k | r.snd = 0} : Set (NegaZ2kGroup E k))
  rw [← hH]
  exact H.add_mem (SetLike.mem_coe.mp (by rw [hH]; exact hp))
    (SetLike.mem_coe.mp (by rw [hH]; exact hq))

/-- **Erratum 4 / Remark after Theorem 3.12 (lines 868–872)**: for `2 ≤ k`, the splitting
isomorphism `negaZ2kGroupSplitEquiv hk : NegaZ2kGroup E k ≃+ E × ZMod (2 ^ k)` maps
`negaZ2kForbiddenSubgroup E k` directly onto `{0} × ZMod (2 ^ k)` (`AddSubgroup.prod ⊥ ⊤`),
refuting the Remark's claim that `N` maps to a different subgroup under componentwise addition. -/
theorem map_negaZ2kForbiddenSubgroup_splitEquiv
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (hk : 2 ≤ k) :
    (negaZ2kForbiddenSubgroup E k).map (negaZ2kGroupSplitEquiv hk).toAddMonoidHom =
      AddSubgroup.prod ⊥ ⊤ := by
  ext q
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, mem_negaZ2kForbiddenSubgroup_iff,
    AddSubgroup.mem_prod, AddSubgroup.mem_bot, AddSubgroup.mem_top, and_true]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [negaZ2kGroupSplitEquiv_apply] using hp
  · intro hq
    refine ⟨⟨0, q.2⟩, rfl, ?_⟩
    simp only [negaZ2kGroupSplitEquiv_apply, sigmaBool_zero_right, map_zero, ZMod.val_zero,
      Nat.cast_zero, mul_zero, add_zero, sub_zero]
    exact Prod.ext hq.symm rfl

/-- For `2 ≤ k`, `negaZ2kGroupFinEquiv hk` maps `negaZ2kForbiddenSubgroup E k` directly onto
`{0} × ZMod (2 ^ k)` inside `(Fin (Module.finrank (ZMod 2) E) → ZMod 2) × ZMod (2 ^ k)`. -/
theorem map_negaZ2kForbiddenSubgroup_finEquiv
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (hk : 2 ≤ k) :
    (negaZ2kForbiddenSubgroup E k).map (negaZ2kGroupFinEquiv hk).toAddMonoidHom =
      AddSubgroup.prod ⊥ ⊤ := by
  ext q
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, mem_negaZ2kForbiddenSubgroup_iff,
    AddSubgroup.mem_prod, AddSubgroup.mem_bot, AddSubgroup.mem_top, and_true]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp [negaZ2kGroupFinEquiv_apply, hp]
  · intro hq
    refine ⟨⟨0, q.2⟩, rfl, ?_⟩
    simp only [negaZ2kGroupFinEquiv_apply, map_zero, sigmaBool_zero_right, ZMod.val_zero,
      Nat.cast_zero, mul_zero, add_zero, sub_zero]
    exact Prod.ext hq.symm rfl

/-- **Erratum 4 / Disproof of Remark after Theorem 3.12 (`k > 1`, lines 868–872)**: for every
`2 ≤ k` and every finite extension `E / 𝔽₂`, `negaZ2kForbiddenSubgroup E k` splits in
`NegaZ2kGroup E k`, i.e., admits a complementary subgroup `H` with
`IsCompl H (negaZ2kForbiddenSubgroup E k)`. -/
theorem exists_isCompl_negaZ2kForbiddenSubgroup
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (hk : 2 ≤ k) :
    ∃ H : AddSubgroup (NegaZ2kGroup E k), IsCompl H (negaZ2kForbiddenSubgroup E k) := by
  let e := negaZ2kGroupSplitEquiv (E := E) hk
  let H : AddSubgroup (NegaZ2kGroup E k) :=
    (AddSubgroup.prod (⊤ : AddSubgroup E) (⊥ : AddSubgroup (ZMod (2 ^ k)))).comap
      e.toAddMonoidHom
  refine ⟨H, isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩⟩
  · intro p hp
    rcases hp with ⟨hpH, hpN⟩
    have hp2 : (e p).2 = 0 := by
      simpa [H, AddSubgroup.mem_comap, AddSubgroup.mem_prod, AddSubgroup.mem_bot] using hpH
    have hp1 : (e p).1 = 0 := by
      simpa [e, negaZ2kGroupSplitEquiv_apply] using mem_negaZ2kForbiddenSubgroup_iff.mp hpN
    exact e.injective ((Prod.ext hp1 hp2).trans (map_zero e).symm)
  · intro p _
    let h : NegaZ2kGroup E k := e.symm (p.fst, 0)
    let n : NegaZ2kGroup E k := e.symm (0, (e p).2)
    have hh : h ∈ H := by
      simp [H, h, AddSubgroup.mem_comap, AddSubgroup.mem_prod]
    have hn : n ∈ negaZ2kForbiddenSubgroup E k := by
      simp [n, e, mem_negaZ2kForbiddenSubgroup_iff]
    have hadd : h + n = p := by
      apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
      ext <;> simp [e]
    exact AddSubgroup.mem_sup.mpr ⟨h, hh, n, hn, hadd⟩

/-- **Contrast for `k = 1` (Remark after Theorem 3.12, line 868)**: for `k = 1`,
`negaZ2kForbiddenSubgroup E 1` genuinely fails to split in `NegaZ2kGroup E 1`. -/
theorem not_exists_isCompl_negaZ2kForbiddenSubgroup_one
    (E : Type*) [Field E] [Finite E] [Algebra (ZMod 2) E] :
    ¬ ∃ H : AddSubgroup (NegaZ2kGroup E 1), IsCompl H (negaZ2kForbiddenSubgroup E 1) := by
  rintro ⟨H, hcompl⟩
  obtain ⟨x, hx⟩ := exists_trace_eq_one E
  have hmem_sup : (⟨x, 0⟩ : NegaZ2kGroup E 1) ∈ H ⊔ negaZ2kForbiddenSubgroup E 1 := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨h, hh, n, hn, hsum⟩ := AddSubgroup.mem_sup.mp hmem_sup
  have hnfst : n.fst = 0 := mem_negaZ2kForbiddenSubgroup_iff.mp hn
  have hhfst : h.fst = x := by
    have hfst := congrArg NegaZ2kGroup.fst hsum
    simpa [NegaZ2kGroup.add_fst, hnfst] using hfst
  have htwo_eq : 2 • h = ⟨0, 1⟩ := by
    have hmk : h = ⟨x, h.snd⟩ := NegaZ2kGroup.ext hhfst rfl
    rw [hmk, two_nsmul_negaZ2kGroup, hx]
    ext
    · rfl
    · simp only [Nat.sub_self, pow_zero, ZMod.val_one, Nat.cast_one, mul_one]
      have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
      rw [h2, zero_mul, zero_add]
  have h01_inf : (⟨0, 1⟩ : NegaZ2kGroup E 1) ∈ H ⊓ negaZ2kForbiddenSubgroup E 1 := by
    refine ⟨?_, ?_⟩
    · rw [← htwo_eq]; exact H.nsmul_mem hh 2
    · exact mem_negaZ2kForbiddenSubgroup_iff.mpr rfl
  rw [hcompl.inf_eq_bot] at h01_inf
  have hsnd := congrArg NegaZ2kGroup.snd (AddSubgroup.mem_bot.mp h01_inf)
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hsnd

end TransformAndBent

end Papers.arxiv_2402_05677
