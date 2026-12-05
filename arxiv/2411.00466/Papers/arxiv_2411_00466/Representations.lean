module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Dolinka, D. G. FitzGerald, James D.
   Mitchell, "Semirigidity and the enumeration of nilpotent semigroups of index three",
   arXiv:2411.00466v1, https://arxiv.org/abs/2411.00466, DOI:
   https://doi.org/10.1007/s00233-025-10608-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartialPartition
public import PaperLib.GroupTheory.Semigroup.NilpotentThree

import Mathlib.GroupTheory.Perm.Fin

/-!
# Structural Representations and Partial-Partition Presentations of 3-Nilpotent Semigroups

Section 1 and the presentation setup of Section 2 from I. Dolinka, D. G. FitzGerald, and
J. D. Mitchell, *Semirigidity and the enumeration of nilpotent semigroups of index three*
(`arXiv:2411.00466v1`, lines 146–216).

## Main declarations

- **Section 1**: `nonempty_compl_setMulPow_two`, `exists_mul_eq_of_mem_setMulPow_two_ne_zero`,
  `IsCommutative`, `threeNilpExt_isThreeNilpotent_of_surjective`,
  `threeNilpExt_zero_eq_zero_of_isThreeNilpotent`,
  `threeNilpExt_mem_setMulPow_two_iff_of_surjective`, `threeNilpExt_notMem_setMulPow_two_iff`,
  `threeNilpExt_isCommutative_iff`, `repMap_surjective_some`, `exists_threeNilpExt_equiv`,
  `IsCommClass`, `commCount`.
- **Presentations & `Fin n` decomposition**: `presentationMap`, `presentationSemigroup`,
  `isThreeNilpotent_presentationSemigroup_iff`, `card_presentationSemigroup`,
  `ThreeNilpPartRep`, `threeNilpSemigroupEquiv`, `threeNilpSemigroupEquiv_mulEquiv_presentation`,
  `card_threeNilpSemigroup_filter`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat
open Semigroup

/-! ### 1. Preliminaries, Commutativity, and Universal Representation -/

section Preliminaries

/-- In every $3$-nilpotent semigroup $S$, the minimal generating set $S \setminus S^2$ is
nonempty. -/
theorem nonempty_compl_setMulPow_two {S : Type*} [Semigroup S]
    (hS : IsThreeNilpotent S) : ((setMulPow (Set.univ : Set S) 2)ᶜ).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  obtain ⟨a, b, hab⟩ := hS.exists_mul_ne_zero
  exact hab (hS.mul_eq_zero_of_mem_left (by rw [h]; trivial))

/-- In every $3$-nilpotent semigroup $S$, every nonzero element of $S^2$ is a product of two
indecomposable generators in $S \setminus S^2$. -/
theorem exists_mul_eq_of_mem_setMulPow_two_ne_zero {S : Type*} [Semigroup S]
    (hS : IsThreeNilpotent S) {k : S} (hk : k ∈ setMulPow (Set.univ : Set S) 2)
    (hk0 : k ≠ hS.zero) :
    ∃ a ∈ (setMulPow (Set.univ : Set S) 2)ᶜ, ∃ b ∈ (setMulPow (Set.univ : Set S) 2)ᶜ,
      a * b = k := by
  obtain ⟨a, b, rfl⟩ := mem_setMulPow_two_iff.mp hk
  exact ⟨a, fun ha ↦ hk0 (hS.mul_eq_zero_of_mem_left ha),
    b, fun hb ↦ hk0 (hS.mul_eq_zero_of_mem_right hb), rfl⟩

/-- A semigroup `S` is *commutative* if `x * y = y * x` for all `x, y : S`. -/
@[expose] def IsCommutative (S : Type*) [Semigroup S] : Prop := ∀ x y : S, x * y = y * x

/-- Unfolding identity for `IsCommutative`. -/
lemma isCommutative_def (S : Type*) [Semigroup S] :
    IsCommutative S = ∀ x y : S, x * y = y * x := rfl

@[simp, grind =]
theorem isCommutative_iff {S : Type*} [Semigroup S] :
    IsCommutative S ↔ ∀ x y : S, x * y = y * x := Iff.rfl

/-- Commutativity is preserved under multiplicative isomorphism. -/
theorem IsCommutative.of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsCommutative S) : IsCommutative T := fun x y ↦ by
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, hS a b]

/-- Commutativity is preserved and reflected under multiplicative isomorphism. -/
theorem isCommutative_mulEquiv_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) : IsCommutative S ↔ IsCommutative T :=
  ⟨IsCommutative.of_mulEquiv e, IsCommutative.of_mulEquiv e.symm⟩

/-- Commutativity is invariant under passing to the opposite semigroup `Sᵐᵒᵖ`. -/
theorem isCommutative_mulOpposite_iff {S : Type*} [Semigroup S] :
    IsCommutative Sᵐᵒᵖ ↔ IsCommutative S := by
  simp only [isCommutative_iff, MulOpposite.op_surjective.forall, ← MulOpposite.op_mul,
    MulOpposite.op_inj]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

end Preliminaries

section ThreeNilpExtAPI

/-- If `K` is nonempty and every `k : K` lies in the image of `m : X × X → Option K`, then
`ThreeNilpExt X K m` is $3$-nilpotent. -/
theorem threeNilpExt_isThreeNilpotent_of_surjective {X K : Type*} [Nonempty K]
    (m : X × X → Option K) (hm : ∀ k : K, ∃ p : X × X, m p = some k) :
    IsThreeNilpotent (ThreeNilpExt X K m) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  obtain ⟨⟨x, y⟩, hxy⟩ := hm k₀
  exact ThreeNilpExt.isThreeNilpotent_iff.mpr ⟨x, y, by simp [hxy]⟩

/-- The unique two-sided absorbing zero of `ThreeNilpExt X K m` is `0`. -/
@[simp]
theorem threeNilpExt_zero_eq_zero_of_isThreeNilpotent {X K : Type*} {m : X × X → Option K}
    (h : IsThreeNilpotent (ThreeNilpExt X K m)) : h.zero = (0 : ThreeNilpExt X K m) :=
  (h.eq_zero_of_isZeroElem (fun a ↦ ⟨zero_mul a, mul_zero a⟩)).symm

/-- When every `k : K` is attained by `m`, `(ThreeNilpExt X K m)^2` consists precisely of `0`
and all product elements `ThreeNilpExt.prod k`. -/
theorem threeNilpExt_mem_setMulPow_two_iff_of_surjective {X K : Type*} {m : X × X → Option K}
    (hm : ∀ k : K, ∃ p : X × X, m p = some k) {a : ThreeNilpExt X K m} :
    a ∈ setMulPow (Set.univ : Set (ThreeNilpExt X K m)) 2 ↔
      a = 0 ∨ ∃ k : K, a = ThreeNilpExt.prod k := by
  rw [mem_setMulPow_two_iff]; constructor
  · rintro ⟨u, v, rfl⟩; induction u using ThreeNilpExt.cases with
    | h0 => simp | hprod _ => simp
    | hgen x => induction v using ThreeNilpExt.cases with
      | h0 => simp
      | hgen y => rw [ThreeNilpExt.gen_mul_gen]; cases m (x, y) <;> simp
      | hprod _ => simp
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, 0, zero_mul 0⟩
    · obtain ⟨⟨x, y⟩, hxy⟩ := hm k
      exact ⟨ThreeNilpExt.gen x, ThreeNilpExt.gen y, ThreeNilpExt.gen_mul_gen_of_eq_some hxy⟩

/-- When every `k : K` is attained by `m`, elements outside `(ThreeNilpExt X K m)^2` are
precisely `ThreeNilpExt.gen x` for `x : X`. -/
theorem threeNilpExt_notMem_setMulPow_two_iff {X K : Type*} {m : X × X → Option K}
    (hm : ∀ k : K, ∃ p : X × X, m p = some k) {a : ThreeNilpExt X K m} :
    a ∉ setMulPow (Set.univ : Set (ThreeNilpExt X K m)) 2 ↔ ∃ x : X, a = ThreeNilpExt.gen x := by
  rw [threeNilpExt_mem_setMulPow_two_iff_of_surjective hm]
  induction a using ThreeNilpExt.cases <;> simp

/-- `ThreeNilpExt X K m` is commutative iff `m (x, y) = m (y, x)` for all `x, y : X`. -/
theorem threeNilpExt_isCommutative_iff {X K : Type*} {m : X × X → Option K} :
    IsCommutative (ThreeNilpExt X K m) ↔ ∀ x y : X, m (x, y) = m (y, x) := by
  rw [isCommutative_iff]; constructor
  · intro h x y
    have hxy := h (ThreeNilpExt.gen x) (ThreeNilpExt.gen y)
    rw [ThreeNilpExt.gen_mul_gen, ThreeNilpExt.gen_mul_gen] at hxy
    cases h1 : m (x, y) <;> cases h2 : m (y, x) <;> simp_all
  · intro h a b; induction a using ThreeNilpExt.cases with
    | h0 => simp | hprod _ => simp
    | hgen x => induction b using ThreeNilpExt.cases with
      | h0 => simp | hgen y => simp [h x y] | hprod _ => simp

/-- The canonical representation table `ThreeNilpExt.repMap hS` hits every nonzero element of
$S^2$. -/
theorem repMap_surjective_some {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S)
    (k : {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero}) :
    ∃ p : {x : S // x ∉ setMulPow (Set.univ : Set S) 2} ×
      {x : S // x ∉ setMulPow (Set.univ : Set S) 2}, ThreeNilpExt.repMap hS p = some k := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_eq_of_mem_setMulPow_two_ne_zero hS k.2.1 k.2.2
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), (ThreeNilpExt.repMap_of_ne_zero hS (hab ▸ k.2.2)).trans
    (congrArg some (Subtype.ext hab))⟩

/-- Every $3$-nilpotent semigroup `S` is isomorphic to `ThreeNilpExt X K m` for nonempty sets `X`
and `K` and a surjective multiplication map `m : X × X → Option K`. -/
theorem exists_threeNilpExt_equiv.{u} {S : Type u} [Semigroup S]
    (hS : IsThreeNilpotent S) :
    ∃ (X K : Type u) (_ : Nonempty X) (_ : Nonempty K) (m : X × X → Option K),
      (∀ k : K, ∃ p : X × X, m p = some k) ∧ Nonempty (S ≃* ThreeNilpExt X K m) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_compl_setMulPow_two hS
  obtain ⟨k₀, hk₀⟩ := hS.setMulPow_two_sdiff_singleton_nonempty
  exact ⟨{x : S // x ∉ setMulPow (Set.univ : Set S) 2},
    {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero},
    ⟨⟨x₀, hx₀⟩⟩, ⟨⟨k₀, hk₀⟩⟩, ThreeNilpExt.repMap hS,
    repMap_surjective_some hS, ⟨ThreeNilpExt.ofThreeNilpotentEquiv hS⟩⟩

end ThreeNilpExtAPI

section ClassCommutativity

/-- Class-level commutativity predicate on `ThreeNilpSemigroup.IsoClass n`. -/
@[expose] def IsCommClass {n : ℕ} (c : ThreeNilpSemigroup.IsoClass n) : Prop :=
  Quotient.liftOn' c (fun S ↦ @IsCommutative (Fin n) S.1) fun S₁ S₂ h ↦ by
    obtain ⟨φ⟩ := ThreeNilpSemigroup.mulEquiv_iff_orbitRel.mpr h
    exact propext (@isCommutative_mulEquiv_iff (Fin n) (Fin n) S₁.1 S₂.1 φ)

/-- Definitional unfolding for `IsCommClass`. -/
lemma isCommClass_def {n : ℕ} (c : ThreeNilpSemigroup.IsoClass n) :
    IsCommClass c = Quotient.liftOn' c (fun S ↦ @IsCommutative (Fin n) S.1) fun S₁ S₂ h ↦ by
      obtain ⟨φ⟩ := ThreeNilpSemigroup.mulEquiv_iff_orbitRel.mpr h
      exact propext (@isCommutative_mulEquiv_iff (Fin n) (Fin n) S₁.1 S₂.1 φ) := rfl

@[simp, grind =]
theorem isCommClass_mk {n : ℕ} (S : ThreeNilpSemigroup n) :
    IsCommClass (ThreeNilpSemigroup.isoMk S) ↔ @IsCommutative (Fin n) S.1 := Iff.rfl

/-- Commutativity of an isomorphism class is invariant under passing to the dual class. -/
theorem isCommClass_dual {n : ℕ} (c : ThreeNilpSemigroup.IsoClass n) :
    IsCommClass (ThreeNilpSemigroup.IsoClass.dual n c) ↔ IsCommClass c :=
  ThreeNilpSemigroup.isoClass_inductionOn c fun _ ↦ by
    simp only [ThreeNilpSemigroup.IsoClass.dual_mk, isCommClass_mk, isCommutative_iff]
    exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

/-- Every commutative isomorphism class in `ThreeNilpSemigroup.IsoClass n` is self-dual. -/
theorem IsCommClass.isSelfDualClass {n : ℕ} {c : ThreeNilpSemigroup.IsoClass n}
    (hc : IsCommClass c) : ThreeNilpSemigroup.IsSelfDualClass c :=
  ThreeNilpSemigroup.isoClass_inductionOn c (fun S hS ↦
    ThreeNilpSemigroup.isSelfDualClass_mk_iff.mpr ⟨@MulEquiv.mk (Fin n) (Fin n)
      (ThreeNilpSemigroup.dual S).1.toMul S.1.toMul (Equiv.refl (Fin n))
      fun a b ↦ hS b a⟩) hc

/-- Number of commutative $3$-nilpotent semigroup operations on `Fin n`. -/
@[expose] noncomputable def commCount (n : ℕ) : ℕ :=
  Nat.card {S : ThreeNilpSemigroup n // @IsCommutative (Fin n) S.1}

/-- Unfolding identity for `commCount`. -/
lemma commCount_def (n : ℕ) :
    commCount n = Nat.card {S : ThreeNilpSemigroup n // @IsCommutative (Fin n) S.1} := rfl

end ClassCommutativity

/-! ### 2. Partial-Partition Presentations and Canonical `Fin n` Decomposition -/

section Presentations

/-- Multiplication table `X × X → Option P.parts` induced by a partial finite partition `P` of
`Finset.univ : Finset (X × X)`. -/
@[expose] def presentationMap {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) (p : X × X) : Option P.parts :=
  if hp : p ∈ P.parts.sup id then some ⟨P.toFinpartition.part p, P.toFinpartition.part_mem.2 hp⟩
  else none

/-- Unfolding identity for `presentationMap`. -/
theorem presentationMap_def {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) (p : X × X) :
    presentationMap P p = if hp : p ∈ P.parts.sup id then
      some ⟨P.toFinpartition.part p, P.toFinpartition.part_mem.2 hp⟩ else none := rfl

@[simp, grind =]
theorem presentationMap_eq_some_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {p : X × X} {B : P.parts} :
    presentationMap P p = some B ↔ p ∈ B.1 := by
  rw [presentationMap_def]; split_ifs with hp
  · rw [Option.some.injEq]
    exact ⟨fun h ↦ h ▸ P.toFinpartition.mem_part hp, fun hpB ↦ Subtype.ext
      (P.toFinpartition.part_eq_of_mem (by rw [P.toFinpartition_parts]; exact B.2) hpB)⟩
  · exact ⟨(fun h ↦ by cases h), fun hpB ↦ False.elim (hp (Finset.mem_sup.2 ⟨B.1, B.2, hpB⟩))⟩

@[simp, grind =]
theorem presentationMap_eq_none_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {p : X × X} :
    presentationMap P p = none ↔ ∀ B ∈ P.parts, p ∉ B := by
  rw [presentationMap_def]; split_ifs with hp
  · refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
    obtain ⟨B, hB, hpB⟩ := P.exists_mem_of_mem_sup hp
    exact False.elim (h B hB hpB)
  · exact ⟨fun _ B hB hpB ↦ hp (Finset.mem_sup.2 ⟨B, hB, hpB⟩), fun _ ↦ rfl⟩

/-- If `(x, y)` lies in block `B ∈ P.parts`, then `presentationMap P (x, y) = some ⟨B, hB⟩`. -/
theorem presentationMap_of_mem {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {B : Finset (X × X)}
    (hB : B ∈ P.parts) {x y : X} (hxy : (x, y) ∈ B) :
    presentationMap P (x, y) = some ⟨B, hB⟩ := presentationMap_eq_some_iff.2 hxy

/-- Every block of `P.parts` is in the image of `presentationMap P`. -/
theorem presentationMap_surjective_some {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) (B : P.parts) :
    ∃ p : X × X, presentationMap P p = some B :=
  let ⟨p, hp⟩ := P.nonempty_of_mem_parts B.2
  ⟨p, presentationMap_eq_some_iff.2 hp⟩

/-- The semigroup $N(\mathbf{P})$ presented by a partial finite partition `P` of `X × X`. -/
abbrev presentationSemigroup {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) : Type _ :=
  ThreeNilpExt X P.parts (presentationMap P)

/-- Unfolding identity for `presentationSemigroup`. -/
theorem presentationSemigroup_def {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    presentationSemigroup P = ThreeNilpExt X P.parts (presentationMap P) := rfl

/-- Generator product formula in `presentationSemigroup P` when `(x, y)` lies in `B ∈ P.parts`. -/
theorem gen_mul_gen_presentationSemigroup_of_mem {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {B : Finset (X × X)}
    (hB : B ∈ P.parts) {x y : X} (hxy : (x, y) ∈ B) :
    (ThreeNilpExt.gen x : presentationSemigroup P) * ThreeNilpExt.gen y =
      ThreeNilpExt.prod ⟨B, hB⟩ :=
  ThreeNilpExt.gen_mul_gen_of_eq_some (presentationMap_of_mem hB hxy)

/-- Generator product formula in `presentationSemigroup P` when `(x, y)` lies in no block of
`P`. -/
theorem gen_mul_gen_presentationSemigroup_of_notMem {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {x y : X}
    (hxy : ∀ B ∈ P.parts, (x, y) ∉ B) :
    (ThreeNilpExt.gen x : presentationSemigroup P) * ThreeNilpExt.gen y = 0 :=
  ThreeNilpExt.gen_mul_gen_of_eq_none (presentationMap_eq_none_iff.2 hxy)

/-- `presentationSemigroup P` is $3$-nilpotent if and only if `P.parts` is nonempty. -/
theorem isThreeNilpotent_presentationSemigroup_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsThreeNilpotent (presentationSemigroup P) ↔ P.parts.Nonempty := by
  rw [ThreeNilpExt.isThreeNilpotent_iff]; constructor
  · rintro ⟨x, y, hxy⟩
    obtain ⟨B, _⟩ := Option.ne_none_iff_exists'.1 hxy
    exact ⟨B.1, B.2⟩
  · rintro ⟨B, hB⟩
    obtain ⟨⟨x, y⟩, hxy⟩ := P.nonempty_of_mem_parts hB
    exact ⟨x, y, by simp [presentationMap_of_mem hB hxy]⟩

/-- Decidability of `IsThreeNilpotent (presentationSemigroup P)`. -/
instance instDecidableIsThreeNilpotentPresentationSemigroup {X : Type*} [Fintype X]
    [DecidableEq X] (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Decidable (IsThreeNilpotent (presentationSemigroup P)) :=
  decidable_of_iff' _ (isThreeNilpotent_presentationSemigroup_iff P)

/-- Equivalently, `presentationSemigroup P` is $3$-nilpotent iff `1 ≤ #P.parts`. -/
theorem isThreeNilpotent_presentationSemigroup_iff_one_le_card {X : Type*} [Fintype X]
    [DecidableEq X] (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsThreeNilpotent (presentationSemigroup P) ↔ 1 ≤ #P.parts := by
  rw [isThreeNilpotent_presentationSemigroup_iff, ← Finset.card_pos, Nat.succ_le_iff]

/-- The cardinality of `presentationSemigroup P` is `Fintype.card X + #P.parts + 1`. -/
@[simp]
theorem card_presentationSemigroup {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Fintype.card (presentationSemigroup P) = Fintype.card X + #P.parts + 1 := by
  rw [Fintype.card_congr (ThreeNilpExt.equivOption X P.parts (presentationMap P)),
    Fintype.card_option, Fintype.card_sum, Fintype.card_coe]

end Presentations

section FinDecomposition

private lemma choose_mul_sub_mul_sub_sub_one_factorial {n r : ℕ}
    (hr : r ∈ Finset.Icc 1 (n - 2)) :
    n.choose r * (n - r) * (n - r - 1)! = n ! / r ! := by
  have hr_le := (Finset.mem_Icc.1 hr).2
  have hr1 := (Finset.mem_Icc.1 hr).1
  rw [mul_assoc, Nat.mul_factorial_pred (by omega)]
  refine (Nat.div_eq_of_eq_mul_left (Nat.factorial_pos r) ?_).symm
  rw [← Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n)]; ring

private lemma partialPartMap_eq_some_iff {α : Type*} [Fintype α] [DecidableEq α]
    {P : PartialFinpartition (Finset.univ : Finset α)} {a : α} {B : P.parts} :
    (if hp : a ∈ P.parts.sup id then
      some (⟨P.toFinpartition.part a, P.toFinpartition.part_mem.2 hp⟩ : P.parts) else none) =
        some B ↔ a ∈ B.1 := by
  split_ifs with ha
  · rw [Option.some.injEq]
    exact ⟨fun h ↦ h ▸ P.toFinpartition.mem_part ha, fun haB ↦ Subtype.ext
      (P.toFinpartition.part_eq_of_mem (by rw [P.toFinpartition_parts]; exact B.2) haB)⟩
  · exact ⟨(fun h ↦ by cases h), fun haB ↦ False.elim (ha (Finset.mem_sup.2 ⟨B.1, B.2, haB⟩))⟩

private lemma sigma_part_equiv_eq {α K : Type*} [Fintype α] [DecidableEq α] {k0 : ℕ}
    {P₁ P₂ : {P : PartialFinpartition (Finset.univ : Finset α) // #P.parts = k0}}
    {e₁ : P₁.1.parts ≃ K} {e₂ : P₂.1.parts ≃ K} (hP : P₁.1.parts = P₂.1.parts)
    (he : ∀ k : K, (e₁.symm k).1 = (e₂.symm k).1) :
    (⟨P₁, e₁⟩ : Σ P : {P : PartialFinpartition (Finset.univ : Finset α) //
      #P.parts = k0}, P.1.parts ≃ K) = ⟨P₂, e₂⟩ := by
  cases Subtype.ext (PartialFinpartition.parts_injective hP)
  cases Equiv.symm_bijective.injective (Equiv.ext fun k ↦ Subtype.ext (he k)); rfl

private noncomputable def surjOptionEquivPartialFinpartition (α K : Type*)
    [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K] (k0 : ℕ) (hk : Fintype.card K = k0) :
    {m : α → Option K // ∀ k : K, ∃ a, m a = some k} ≃
      Σ (P : {P : PartialFinpartition (Finset.univ : Finset α) // #P.parts = k0}),
        P.1.parts ≃ K := by
  let fib (m : α → Option K) (k : K) : Finset α := Finset.univ.filter fun a ↦ m a = some k
  let mkP (m : α → Option K) (hm : ∀ k : K, ∃ a, m a = some k) :
      PartialFinpartition (Finset.univ : Finset α) :=
    { parts := Finset.univ.image (fib m)
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
        exact Finset.disjoint_left.2 fun a h₁ h₂ ↦ hne (by
          rw [Option.some.inj ((Finset.mem_filter.1 h₁).2.symm.trans
            (Finset.mem_filter.1 h₂).2)])
      sup_le := Finset.subset_univ _
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨k, _, he⟩
        obtain ⟨a, ha⟩ := hm k
        exact Finset.notMem_empty a (he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩) }
  let g (m : α → Option K) (hm : ∀ k : K, ∃ a, m a = some k) : K → (mkP m hm).parts :=
    fun k ↦ ⟨fib m k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have hfib_inj : ∀ (m : α → Option K) (hm : ∀ k : K, ∃ a, m a = some k),
      Function.Injective (fib m) := fun m hm k₁ k₂ h ↦ by
    obtain ⟨a, ha⟩ := hm k₁
    have ha2 : a ∈ fib m k₂ := h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
    exact Option.some.inj (ha.symm.trans (Finset.mem_filter.1 ha2).2)
  have hg_bij : ∀ (m : α → Option K) (hm : ∀ k : K, ∃ a, m a = some k),
      Function.Bijective (g m hm) := fun m hm ↦
    ⟨fun _ _ h ↦ hfib_inj m hm (congrArg Subtype.val h),
      fun ⟨B, hB⟩ ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hB; exact ⟨k, rfl⟩⟩
  let pmap (P : PartialFinpartition (Finset.univ : Finset α)) (a : α) : Option P.parts :=
    if hp : a ∈ P.parts.sup id then some ⟨P.toFinpartition.part a, P.toFinpartition.part_mem.2 hp⟩
    else none
  have hpmap : ∀ (P : PartialFinpartition (Finset.univ : Finset α)) (a : α) (B : P.parts),
      pmap P a = some B ↔ a ∈ B.1 := fun _ _ _ ↦ partialPartMap_eq_some_iff
  refine
    { toFun := fun ⟨m, hm⟩ ↦ ⟨⟨mkP m hm,
        ((Finset.card_image_of_injective _ (hfib_inj m hm)).trans Finset.card_univ).trans hk⟩,
        (Equiv.ofBijective (g m hm) (hg_bij m hm)).symm⟩
      invFun := fun ⟨⟨P, _⟩, e⟩ ↦ ⟨fun a ↦ (pmap P a).map e, fun k ↦ by
        obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts (e.symm k).2
        exact ⟨a, by simp [(hpmap P a (e.symm k)).2 ha]⟩⟩
      left_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (funext fun a ↦ by
        dsimp only; cases ha : m a with
        | none =>
          by_contra hne; obtain ⟨k, hke⟩ := Option.ne_none_iff_exists'.1 hne
          obtain ⟨B, hB, _⟩ := Option.map_eq_some_iff.1 hke
          obtain ⟨k', _, hBk⟩ := Finset.mem_image.1 B.2
          have hmem : a ∈ fib m k' := by rw [hBk]; exact (hpmap _ _ _).1 hB
          rw [(Finset.mem_filter.1 hmem).2] at ha; cases ha
        | some k =>
          have hmem : a ∈ (g m hm k).1 := Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
          rw [(hpmap _ _ _).2 hmem, Option.map_some]
          exact congrArg some ((Equiv.ofBijective (g m hm) (hg_bij m hm)).symm_apply_apply k))
      right_inv := fun ⟨⟨P, hP⟩, e⟩ ↦ by
        let m := fun a ↦ (pmap P a).map e
        have hm : ∀ k : K, ∃ a, m a = some k := fun k ↦ by
          obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts (e.symm k).2
          exact ⟨a, by simp [m, (hpmap P a (e.symm k)).2 ha]⟩
        have hfib_eq : ∀ k : K, fib m k = (e.symm k).1 := fun k ↦ Finset.ext fun a ↦ by
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, m,
            Option.map_eq_some_iff, hpmap]
          exact ⟨fun ⟨B, haB, hB⟩ ↦ hB ▸ (e.symm_apply_apply B).symm ▸ haB,
            fun ha ↦ ⟨e.symm k, ha, e.apply_symm_apply k⟩⟩
        have hparts : (mkP m hm).parts = P.parts := Finset.ext fun B ↦ by
          simp only [mkP, Finset.mem_image, Finset.mem_univ, true_and, hfib_eq]
          exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e.symm k).2, fun hB ↦ ⟨e ⟨B, hB⟩, by simp⟩⟩
        exact sigma_part_equiv_eq hparts fun k ↦ hfib_eq k }

private abbrev ThreeNilpTableRep (n : ℕ) : Type :=
  Σ (X : {X : Finset (Fin n) // 1 ≤ #X ∧ #X ≤ n - 2}) (z : {z : Fin n // z ∉ X.1}),
    {m : X.1 × X.1 → Option {k : Fin n // k ∉ insert z.1 X.1} // ∀ k, ∃ p, m p = some k}

private noncomputable def tableToFun {n : ℕ} (d : ThreeNilpTableRep n) (a : Fin n) :
    ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1 := by
  classical
  exact if ha : a ∈ d.1.1 then ThreeNilpExt.gen ⟨a, ha⟩
    else if haz : a = d.2.1.1 then 0 else ThreeNilpExt.prod ⟨a, by simp [haz, ha]⟩

private noncomputable def tableInvFun {n : ℕ} (d : ThreeNilpTableRep n)
    (w : ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1) : Fin n :=
  match w.val with | none => d.2.1.1 | some (Sum.inl x) => x.1 | some (Sum.inr k) => k.1

private noncomputable def tableToEquiv {n : ℕ} (d : ThreeNilpTableRep n) :
    Fin n ≃ ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1 where
  toFun := tableToFun d
  invFun := tableInvFun d
  left_inv a := by
    classical dsimp only [tableToFun, tableInvFun]
    split_ifs with _ haz <;> [rfl; exact haz.symm; rfl]
  right_inv w := by
    classical induction w using ThreeNilpExt.cases with
    | h0 => simp [tableToFun, tableInvFun, d.2.1.2]
    | hgen x => simp [tableToFun, tableInvFun, x.2]
    | hprod k =>
      have hk := k.2; simp only [Finset.mem_insert, not_or] at hk
      simp [tableToFun, tableInvFun, hk.1, hk.2]

private lemma tableToEquiv_apply_mem {n : ℕ} (d : ThreeNilpTableRep n) {a : Fin n}
    (ha : a ∈ d.1.1) : tableToEquiv d a = ThreeNilpExt.gen ⟨a, ha⟩ := by
  classical simp [tableToEquiv, tableToFun, ha]

private lemma tableToEquiv_apply_zero {n : ℕ} (d : ThreeNilpTableRep n) :
    tableToEquiv d d.2.1.1 = 0 := by classical simp [tableToEquiv, tableToFun, d.2.1.2]

private lemma tableToEquiv_apply_prod {n : ℕ} (d : ThreeNilpTableRep n) {a : Fin n}
    (ha : a ∉ insert d.2.1.1 d.1.1) : tableToEquiv d a = ThreeNilpExt.prod ⟨a, ha⟩ := by
  classical simp only [Finset.mem_insert, not_or] at ha; simp [tableToEquiv, tableToFun, ha.1, ha.2]

private lemma card_subtype_notMem_insert {n : ℕ} {X : Finset (Fin n)} {z : Fin n}
    (hz : z ∉ X) : Fintype.card {k : Fin n // k ∉ insert z X} = n - #X - 1 := by
  have hsub : (Finset.univ.filter fun k : Fin n ↦ k ∉ insert z X) = Finset.univ \ insert z X := by
    ext k; simp
  rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hz]; omega

private lemma repCodomain_nonempty {n : ℕ} (d : ThreeNilpTableRep n) :
    Nonempty {k : Fin n // k ∉ insert d.2.1.1 d.1.1} := by
  have := card_subtype_notMem_insert d.2.1.2
  have := d.1.2.1; have := d.1.2.2
  exact Fintype.card_pos_iff.1 (by omega)

@[instance_reducible]
private noncomputable def tableToBaseSemigroup {n : ℕ} (d : ThreeNilpTableRep n) :
    Semigroup (Fin n) :=
  @Semigroup.mk (Fin n) ⟨fun a b ↦ (tableToEquiv d).symm (tableToEquiv d a * tableToEquiv d b)⟩
    fun a b c ↦ congrArg (tableToEquiv d).symm (by
      change tableToEquiv d ((tableToEquiv d).symm (tableToEquiv d a * tableToEquiv d b)) *
        tableToEquiv d c = tableToEquiv d a *
          tableToEquiv d ((tableToEquiv d).symm (tableToEquiv d b * tableToEquiv d c))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_assoc])

private noncomputable def tableToSemigroup {n : ℕ} (d : ThreeNilpTableRep n) :
    ThreeNilpSemigroup n := by
  have hK := repCodomain_nonempty d
  let eInv := @MulEquiv.mk (ThreeNilpExt d.1.1 _ d.2.2.1) (Fin n)
    ThreeNilpExt.instSemigroupWithZero.toMul (tableToBaseSemigroup d).toMul (tableToEquiv d).symm
    fun u v ↦ by
      change (tableToEquiv d).symm (u * v) = (tableToEquiv d).symm (tableToEquiv d
        ((tableToEquiv d).symm u) * tableToEquiv d ((tableToEquiv d).symm v))
      rw [(tableToEquiv d).apply_symm_apply, (tableToEquiv d).apply_symm_apply]
  exact ⟨tableToBaseSemigroup d, @IsThreeNilpotent.of_mulEquiv (ThreeNilpExt d.1.1 _ d.2.2.1)
    (Fin n) ThreeNilpExt.instSemigroupWithZero.toSemigroup (tableToBaseSemigroup d) eInv
    (threeNilpExt_isThreeNilpotent_of_surjective d.2.2.1 d.2.2.2)⟩

private noncomputable def tableToMulEquiv {n : ℕ} (d : ThreeNilpTableRep n) :
    @MulEquiv (Fin n) (ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1)
      (tableToSemigroup d).1.toMul ThreeNilpExt.instSemigroupWithZero.toMul :=
  @MulEquiv.mk (Fin n) _ (tableToSemigroup d).1.toMul ThreeNilpExt.instSemigroupWithZero.toMul
    (tableToEquiv d) fun _ _ ↦ (tableToEquiv d).apply_symm_apply _

private noncomputable def repZero {n : ℕ} (S : ThreeNilpSemigroup n) : Fin n :=
  @IsThreeNilpotent.zero (Fin n) S.1 S.2

private noncomputable def repGens {n : ℕ} (S : ThreeNilpSemigroup n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun x : Fin n ↦
    x ∉ @setMulPow (Fin n) S.1 (Set.univ : Set (Fin n)) 2

private lemma mem_repGens_iff {n : ℕ} (S : ThreeNilpSemigroup n) {x : Fin n} :
    x ∈ repGens S ↔ x ∉ @setMulPow (Fin n) S.1 (Set.univ : Set (Fin n)) 2 := by
  classical simp [repGens]

private lemma notMem_repGens_iff {n : ℕ} (S : ThreeNilpSemigroup n) {x : Fin n} :
    x ∉ repGens S ↔ x ∈ @setMulPow (Fin n) S.1 (Set.univ : Set (Fin n)) 2 := by
  rw [mem_repGens_iff, not_not]

private lemma repZero_notMem_repGens {n : ℕ} (S : ThreeNilpSemigroup n) :
    repZero S ∉ repGens S :=
  (notMem_repGens_iff S).2 (@IsThreeNilpotent.zero_mem_setMulPow_two (Fin n) S.1 S.2)

private lemma repGens_bounds {n : ℕ} (S : ThreeNilpSemigroup n) :
    1 ≤ #(repGens S) ∧ #(repGens S) ≤ n - 2 := by
  classical
  obtain ⟨x, hx⟩ := @nonempty_compl_setMulPow_two (Fin n) S.1 S.2
  have h1 : 1 ≤ #(repGens S) := Finset.card_pos.2 ⟨x, (mem_repGens_iff S).2 hx⟩
  obtain ⟨k, hk1, hk0⟩ := @IsThreeNilpotent.setMulPow_two_sdiff_singleton_nonempty (Fin n) S.1 S.2
  have hk0' : k ≠ repZero S := hk0
  let K : Finset (Fin n) :=
    Finset.univ.filter fun a : Fin n ↦ a ∉ insert (repZero S) (repGens S)
  have hkK : k ∈ K := Finset.mem_filter.2 ⟨Finset.mem_univ k, by
    simp [Finset.mem_insert, mem_repGens_iff, hk0', hk1]⟩
  have hdisj : Disjoint (insert (repZero S) (repGens S)) K :=
    Finset.disjoint_left.2 fun _ h1 h2 ↦ (Finset.mem_filter.1 h2).2 h1
  have hsub : #(insert (repZero S) (repGens S)) + #K ≤ n := by
    calc #(insert (repZero S) (repGens S)) + #K
        = #(insert (repZero S) (repGens S) ∪ K) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_insert_of_notMem (repZero_notMem_repGens S)] at hsub
  have := Finset.card_pos.2 ⟨k, hkK⟩
  exact ⟨h1, by omega⟩

private lemma threeNilpTableRep_eq {n : ℕ}
    {X₁ X₂ : {X : Finset (Fin n) // 1 ≤ #X ∧ #X ≤ n - 2}}
    {z₁ : {z : Fin n // z ∉ X₁.1}} {z₂ : {z : Fin n // z ∉ X₂.1}}
    {m₁ : {m : X₁.1 × X₁.1 → Option {k : Fin n // k ∉ insert z₁.1 X₁.1} //
      ∀ k, ∃ p, m p = some k}}
    {m₂ : {m : X₂.1 × X₂.1 → Option {k : Fin n // k ∉ insert z₂.1 X₂.1} //
      ∀ k, ∃ p, m p = some k}}
    (hX : X₁.1 = X₂.1) (hz : z₁.1 = z₂.1)
    (hm : ∀ (x₁ y₁ : X₁.1) (x₂ y₂ : X₂.1), x₁.1 = x₂.1 → y₁.1 = y₂.1 →
      Option.map Subtype.val (m₁.1 (x₁, y₁)) = Option.map Subtype.val (m₂.1 (x₂, y₂))) :
    (⟨X₁, z₁, m₁⟩ : ThreeNilpTableRep n) = ⟨X₂, z₂, m₂⟩ := by
  have hX' : X₁ = X₂ := Subtype.ext hX; subst hX'
  have hz' : z₁ = z₂ := Subtype.ext hz; subst hz'
  have hm' : m₁ = m₂ := Subtype.ext (funext fun ⟨x, y⟩ ↦
    Option.map_injective Subtype.val_injective (hm x y x y rfl rfl))
  subst hm'; rfl

private lemma tableToEquiv_notMem_mul {n : ℕ} (d : ThreeNilpTableRep n) {a : Fin n}
    (ha : a ∉ d.1.1) (u : ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1) :
    tableToEquiv d a * u = 0 := by
  by_cases haz : a = d.2.1.1
  · subst haz; rw [tableToEquiv_apply_zero, zero_mul]
  · rw [tableToEquiv_apply_prod d (by simp [haz, ha]), ThreeNilpExt.prod_mul]

private lemma mul_tableToEquiv_notMem {n : ℕ} (d : ThreeNilpTableRep n)
    (u : ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1) {b : Fin n}
    (hb : b ∉ d.1.1) : u * tableToEquiv d b = 0 := by
  by_cases hbz : b = d.2.1.1
  · subst hbz; rw [tableToEquiv_apply_zero, mul_zero]
  · rw [tableToEquiv_apply_prod d (by simp [hbz, hb]), ThreeNilpExt.mul_prod]

private noncomputable def semigroupToTable {n : ℕ} (S : ThreeNilpSemigroup n) :
    ThreeNilpTableRep n := by
  classical
  exact ⟨⟨repGens S, repGens_bounds S⟩, ⟨repZero S, repZero_notMem_repGens S⟩,
    ⟨fun p ↦ if h : @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) p.1.1 p.2.1 = repZero S then none
      else some ⟨@Mul.mul (Fin n) (@Semigroup.toMul _ S.1) p.1.1 p.2.1, by
        simp only [Finset.mem_insert, mem_repGens_iff, not_or, not_not]
        exact ⟨h, (@mem_setMulPow_two_iff (Fin n) S.1 _).2 ⟨p.1.1, p.2.1, rfl⟩⟩⟩,
     fun ⟨k, hk⟩ ↦ by
      simp only [Finset.mem_insert, mem_repGens_iff, not_or, not_not] at hk
      obtain ⟨a, ha, b, hb, hab⟩ :=
        @exists_mul_eq_of_mem_setMulPow_two_ne_zero (Fin n) S.1 S.2 (k := k) hk.2 hk.1
      let pa : repGens S := ⟨a, (mem_repGens_iff S).2 ha⟩
      let pb : repGens S := ⟨b, (mem_repGens_iff S).2 hb⟩
      refine ⟨(pa, pb), ?_⟩; dsimp only; split_ifs with h
      · exact False.elim (hk.1 (hab ▸ h))
      · exact congrArg some (Subtype.ext hab)⟩⟩

private lemma semigroupToTable_map_apply {n : ℕ} (S : ThreeNilpSemigroup n)
    (x y : (semigroupToTable S).1.1) :
    Option.map Subtype.val ((semigroupToTable S).2.2.1 (x, y)) =
      if @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) x.1 y.1 = repZero S then none
      else some (@Mul.mul (Fin n) (@Semigroup.toMul _ S.1) x.1 y.1) := by
  classical
  change Option.map Subtype.val
    (if h : @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) x.1 y.1 = repZero S then none
      else some ⟨@Mul.mul (Fin n) (@Semigroup.toMul _ S.1) x.1 y.1, _⟩) = _
  split_ifs <;> rfl

private lemma tableToSemigroup_mul {n : ℕ} (d : ThreeNilpTableRep n) (a b : Fin n) :
    @Mul.mul (Fin n) (tableToSemigroup d).1.toMul a b =
      (tableToEquiv d).symm (tableToEquiv d a * tableToEquiv d b) := rfl

private lemma mem_setMulPow_two_iff_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : S) :
    a ∈ setMulPow (Set.univ : Set S) 2 ↔ e a ∈ setMulPow (Set.univ : Set T) 2 := by
  rw [mem_setMulPow_two_iff, mem_setMulPow_two_iff]
  exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨e u, e v, by rw [← map_mul, huv]⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨e.symm u, e.symm v, e.injective (by simp [huv])⟩⟩

private noncomputable def threeNilpSemigroupEquivTable (n : ℕ) :
    ThreeNilpSemigroup n ≃ ThreeNilpTableRep n where
  toFun := semigroupToTable
  invFun := tableToSemigroup
  left_inv S := by
    refine ThreeNilpSemigroup.ext fun a b ↦ ?_
    rw [tableToSemigroup_mul, (tableToEquiv _).symm_apply_eq]
    by_cases ha : a ∈ repGens S
    · by_cases hb : b ∈ repGens S
      · rw [tableToEquiv_apply_mem _ ha, tableToEquiv_apply_mem _ hb, ThreeNilpExt.gen_mul_gen]
        have hmap := semigroupToTable_map_apply S ⟨a, ha⟩ ⟨b, hb⟩
        cases hm : (semigroupToTable S).2.2.1 (⟨a, ha⟩, ⟨b, hb⟩) with
        | none =>
          rw [hm, Option.map_none] at hmap
          have hz : @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) a b = repZero S := by
            by_contra hne; rw [ite_eq_right hne] at hmap; cases hmap
          rw [Option.elim_none, hz]; exact (tableToEquiv_apply_zero _).symm
        | some k =>
          rw [hm, Option.map_some] at hmap
          have hne : @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) a b ≠ repZero S := by
            intro hz; rw [ite_eq_left hz] at hmap; cases hmap
          rw [ite_eq_right hne, Option.some.injEq] at hmap
          have hk_ins : @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) a b ∉
              insert (semigroupToTable S).2.1.1 (semigroupToTable S).1.1 := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hne, fun hmem ↦ (notMem_repGens_iff S).2 ((@mem_setMulPow_two_iff (Fin n) S.1
              _).2 ⟨a, b, rfl⟩) hmem⟩
          rw [Option.elim_some, tableToEquiv_apply_prod _ hk_ins]
          exact congrArg ThreeNilpExt.prod (Subtype.ext hmap)
      · have hmulz : @Mul.mul (Fin n) S.1.toMul a b = repZero S :=
          @IsThreeNilpotent.mul_eq_zero_of_mem_right (Fin n) S.1 S.2 a b
            ((notMem_repGens_iff S).1 hb)
        rw [mul_tableToEquiv_notMem _ _ hb, hmulz]; exact (tableToEquiv_apply_zero _).symm
    · have hmulz : @Mul.mul (Fin n) S.1.toMul a b = repZero S :=
        @IsThreeNilpotent.mul_eq_zero_of_mem_left (Fin n) S.1 S.2 a b
          ((notMem_repGens_iff S).1 ha)
      rw [tableToEquiv_notMem_mul _ ha _, hmulz]; exact (tableToEquiv_apply_zero _).symm
  right_inv d := by
    classical
    let S := tableToSemigroup d; let φ := tableToMulEquiv d
    have hz0 : tableToEquiv d d.2.1.1 = (0 : ThreeNilpExt d.1.1 _ d.2.2.1) :=
      tableToEquiv_apply_zero d
    have hz' : repZero S = d.2.1.1 := by
      refine @IsZeroElem.unique (Fin n) S.1 (repZero S) d.2.1.1
        (@IsThreeNilpotent.isZeroElem_zero (Fin n) S.1 S.2) fun x ↦ ⟨?_, ?_⟩
      · change @Mul.mul (Fin n) (tableToSemigroup d).1.toMul d.2.1.1 x = d.2.1.1
        rw [tableToSemigroup_mul, hz0, zero_mul, (tableToEquiv d).symm_apply_eq]; exact hz0.symm
      · change @Mul.mul (Fin n) (tableToSemigroup d).1.toMul x d.2.1.1 = d.2.1.1
        rw [tableToSemigroup_mul, hz0, mul_zero, (tableToEquiv d).symm_apply_eq]; exact hz0.symm
    have hX' : repGens S = d.1.1 := by
      ext a; rw [mem_repGens_iff]
      have hpow := @mem_setMulPow_two_iff_of_mulEquiv (Fin n)
        (ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1)
        S.1 ThreeNilpExt.instSemigroupWithZero.toSemigroup φ a
      rw [hpow, threeNilpExt_notMem_setMulPow_two_iff d.2.2.2]; constructor
      · rintro ⟨x, hax⟩; by_contra haX
        by_cases haz : a = d.2.1.1
        · subst haz; exact ThreeNilpExt.gen_ne_zero x (hax.symm.trans hz0)
        · have ha_not : a ∉ insert d.2.1.1 d.1.1 := Finset.mem_insert.not.2 (not_or.2 ⟨haz, haX⟩)
          have hp := tableToEquiv_apply_prod d ha_not; change φ a = ThreeNilpExt.prod _ at hp
          exact ThreeNilpExt.gen_ne_prod x _ (hax.symm.trans hp)
      · intro haX; exact ⟨⟨a, haX⟩, tableToEquiv_apply_mem d haX⟩
    refine threeNilpTableRep_eq hX' hz' fun x₁ y₁ x₂ y₂ hx hy ↦ ?_
    have hx₁' : x₁.1 ∈ d.1.1 := hX' ▸ (show x₁.1 ∈ repGens S from x₁.2)
    have hy₁' : y₁.1 ∈ d.1.1 := hX' ▸ (show y₁.1 ∈ repGens S from y₁.2)
    have hfx := (tableToEquiv_apply_mem d hx₁').trans (congrArg ThreeNilpExt.gen (Subtype.ext hx))
    have hfy := (tableToEquiv_apply_mem d hy₁').trans (congrArg ThreeNilpExt.gen (Subtype.ext hy))
    let prodVal : Fin n := @Mul.mul (Fin n) (tableToSemigroup d).1.toMul x₁.1 y₁.1
    have hmul : tableToEquiv d prodVal = Option.elim (d.2.2.1 (x₂, y₂)) 0 ThreeNilpExt.prod :=
      ((tableToEquiv d).apply_symm_apply _).trans
        ((congrArg₂ (· * ·) hfx hfy).trans (ThreeNilpExt.gen_mul_gen x₂ y₂))
    refine (semigroupToTable_map_apply S x₁ y₁).trans ?_
    cases hmxy : d.2.2.1 (x₂, y₂) with
    | none =>
      have h0_prod : tableToEquiv d prodVal = 0 :=
        hmul.trans (congrArg (fun o ↦ Option.elim o 0 ThreeNilpExt.prod) hmxy)
      exact ite_eq_left (((tableToEquiv d).injective (h0_prod.trans hz0.symm)).trans hz'.symm)
    | some k =>
      have hprod_k : tableToEquiv d prodVal = ThreeNilpExt.prod k :=
        hmul.trans (congrArg (fun o ↦ Option.elim o 0 ThreeNilpExt.prod) hmxy)
      have hval : prodVal = k.1 :=
        (tableToEquiv d).injective (hprod_k.trans (tableToEquiv_apply_prod d k.2).symm)
      have hk_ne_z : k.1 ≠ d.2.1.1 := (not_or.1 (Finset.mem_insert.not.1 k.2)).1
      exact (ite_eq_right fun h ↦ hk_ne_z (hval.symm.trans (h.trans hz'))).trans
        (congrArg some hval)

/-- Concrete combinatorial representation type for $3$-nilpotent semigroups on `Fin n`:
generating subset `X`, zero element `z ∉ X`, partial partition `P` of `X × X` of rank
`n - #X - 1`, and labeling bijection `P.parts ≃ Fin n \ (insert z X)`. -/
abbrev ThreeNilpPartRep (n : ℕ) : Type :=
  Σ (X : {X : Finset (Fin n) // 1 ≤ #X ∧ #X ≤ n - 2}) (z : {z : Fin n // z ∉ X.1})
    (P : {P : PartialFinpartition (Finset.univ : Finset (X.1 × X.1)) // #P.parts = n - #X.1 - 1}),
    P.1.parts ≃ {k : Fin n // k ∉ insert z.1 X.1}

/-- Canonical equivalence between `ThreeNilpSemigroup n` and `ThreeNilpPartRep n`. -/
noncomputable def threeNilpSemigroupEquiv (n : ℕ) :
    ThreeNilpSemigroup n ≃ ThreeNilpPartRep n :=
  (threeNilpSemigroupEquivTable n).trans
    (Equiv.sigmaCongrRight fun X ↦ Equiv.sigmaCongrRight fun z ↦
      surjOptionEquivPartialFinpartition _ _ (n - #X.1 - 1) (card_subtype_notMem_insert z.2))

private lemma surjOptionEquiv_isSymm_iff {X K : Type*} [Fintype X] [DecidableEq X]
    [Fintype K] [DecidableEq K] (k0 : ℕ) (hk : Fintype.card K = k0)
    (m : {m : X × X → Option K // ∀ k, ∃ p, m p = some k}) :
    (∀ x y : X, m.1 (x, y) = m.1 (y, x)) ↔
      (surjOptionEquivPartialFinpartition (X × X) K k0 hk m).1.1.IsSymm := by
  simp only [surjOptionEquivPartialFinpartition, Equiv.coe_fn_mk, PartialFinpartition.isSymm_iff,
    Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]; constructor
  · intro hm B k hBk; subst hBk; ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, h, rfl, rfl⟩ ↦ (hm y x).symm.trans h,
      fun h ↦ ⟨y, x, (hm x y).symm.trans h, rfl, rfl⟩⟩
  · intro hP x y; cases h : m.1 (x, y) with
    | none =>
      symm; by_contra hne; obtain ⟨k, hky⟩ := Option.ne_none_iff_exists'.1 hne
      have hxy : (x, y) ∈ (Finset.univ.filter fun a : X × X ↦ m.1 a = some k) := by
        rw [← hP _ k rfl]; exact Finset.mem_image.2 ⟨(y, x),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hky⟩, rfl⟩
      rw [(Finset.mem_filter.1 hxy).2] at h; cases h
    | some k =>
      symm; have hyx : (y, x) ∈ (Finset.univ.filter fun a : X × X ↦ m.1 a = some k) := by
        rw [← hP _ k rfl]; exact Finset.mem_image.2 ⟨(x, y),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
      exact (Finset.mem_filter.1 hyx).2

/-- A `ThreeNilpSemigroup n` is commutative iff the partial partition in its
`threeNilpSemigroupEquiv` image is swap-symmetric (`PartialFinpartition.IsSymm`). -/
theorem threeNilpSemigroupEquiv_isCommutative_iff {n : ℕ} (S : ThreeNilpSemigroup n) :
    @IsCommutative (Fin n) S.1 ↔ (threeNilpSemigroupEquiv n S).2.2.1.1.IsSymm := by
  have hcomm : ∀ d : ThreeNilpTableRep n, @IsCommutative (Fin n) (tableToSemigroup d).1 ↔
      ∀ x y : d.1.1, d.2.2.1 (x, y) = d.2.2.1 (y, x) := fun d ↦
    (@isCommutative_mulEquiv_iff (Fin n) (ThreeNilpExt d.1.1 _ d.2.2.1)
      (tableToSemigroup d).1 ThreeNilpExt.instSemigroupWithZero.toSemigroup
      (tableToMulEquiv d)).trans threeNilpExt_isCommutative_iff
  have hleft : tableToSemigroup (threeNilpSemigroupEquivTable n S) = S :=
    (threeNilpSemigroupEquivTable n).left_inv S
  have h1 : @IsCommutative (Fin n) S.1 ↔
      @IsCommutative (Fin n) (tableToSemigroup (threeNilpSemigroupEquivTable n S)).1 := by
    rw [hleft]
  change @IsCommutative (Fin n) S.1 ↔
    (surjOptionEquivPartialFinpartition _ _ _ _ (threeNilpSemigroupEquivTable n S).2.2).1.1.IsSymm
  exact h1.trans ((hcomm _).trans (surjOptionEquiv_isSymm_iff _ _ _))

private def threeNilpExtMapCongr {X K L : Type*} (m : X × X → Option K)
    (n : X × X → Option L) (e : L ≃ K) (h : ∀ p, m p = (n p).map e) :
    ThreeNilpExt X K m ≃* ThreeNilpExt X L n where
  toFun u := match u.val with
    | none => 0
    | some (Sum.inl x) => ThreeNilpExt.gen x
    | some (Sum.inr k) => ThreeNilpExt.prod (e.symm k)
  invFun v := match v.val with
    | none => 0
    | some (Sum.inl x) => ThreeNilpExt.gen x
    | some (Sum.inr l) => ThreeNilpExt.prod (e l)
  left_inv u := by
    induction u using ThreeNilpExt.cases with
    | h0 => rfl
    | hgen _ => rfl
    | hprod k => dsimp only [ThreeNilpExt.val_prod]; rw [e.apply_symm_apply]
  right_inv v := by
    induction v using ThreeNilpExt.cases with
    | h0 => rfl
    | hgen _ => rfl
    | hprod l => dsimp only [ThreeNilpExt.val_prod]; rw [e.symm_apply_apply]
  map_mul' u v := by
    induction u using ThreeNilpExt.cases with
    | h0 => rw [zero_mul]; dsimp only [ThreeNilpExt.val_zero_eq]; rw [zero_mul]
    | hgen x =>
      induction v using ThreeNilpExt.cases with
      | h0 =>
        rw [mul_zero]; dsimp only [ThreeNilpExt.val_zero_eq, ThreeNilpExt.val_gen]; rw [mul_zero]
      | hgen y =>
        dsimp only [ThreeNilpExt.val_gen]
        rw [ThreeNilpExt.gen_mul_gen, ThreeNilpExt.gen_mul_gen, h (x, y)]
        cases n (x, y) with
        | none => rfl
        | some l =>
          dsimp only [Option.map_some, Option.elim_some, ThreeNilpExt.val_prod]
          rw [e.symm_apply_apply]
      | hprod _ =>
        rw [ThreeNilpExt.mul_prod]
        dsimp only [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
        rw [ThreeNilpExt.mul_prod]
    | hprod _ =>
      rw [ThreeNilpExt.prod_mul]
      dsimp only [ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
      rw [ThreeNilpExt.prod_mul]

private noncomputable def tableToMulEquivOfEq {n : ℕ} (d : ThreeNilpTableRep n)
    (S : ThreeNilpSemigroup n) (hS : tableToSemigroup d = S) :
    @MulEquiv (Fin n) (ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1)
      S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul := by
  subst hS; exact tableToMulEquiv d

/-- Canonical isomorphism between `S : ThreeNilpSemigroup n` and `presentationSemigroup P` where
`P = (threeNilpSemigroupEquiv n S).2.2.1.1`. -/
noncomputable def threeNilpSemigroupEquiv_mulEquiv_presentation {n : ℕ}
    (S : ThreeNilpSemigroup n) :
    @MulEquiv (Fin n) (presentationSemigroup (threeNilpSemigroupEquiv n S).2.2.1.1)
      S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul :=
  let d := threeNilpSemigroupEquivTable n S
  let e1 := tableToMulEquivOfEq d S ((threeNilpSemigroupEquivTable n).left_inv S)
  let equiv := surjOptionEquivPartialFinpartition (d.1.1 × d.1.1)
    {k : Fin n // k ∉ insert d.2.1.1 d.1.1} (n - #d.1.1 - 1)
    (card_subtype_notMem_insert d.2.1.2)
  let e2 : ThreeNilpExt d.1.1 {k : Fin n // k ∉ insert d.2.1.1 d.1.1} d.2.2.1 ≃*
      presentationSemigroup (equiv d.2.2).1.1 :=
    threeNilpExtMapCongr d.2.2.1 (presentationMap (equiv d.2.2).1.1) (equiv d.2.2).2 fun p ↦
      congrFun (congrArg Subtype.val (equiv.left_inv d.2.2).symm) p
  @MulEquiv.trans (Fin n) _ (presentationSemigroup (equiv d.2.2).1.1) S.1.toMul
    ThreeNilpExt.instSemigroupWithZero.toMul ThreeNilpExt.instSemigroupWithZero.toMul e1 e2

private def sigmaThirdSubtypeEquiv {α : Type*} {β : α → Type*}
    {γ : ∀ a, β a → Type*} (δ : ∀ a b, γ a b → Type*) (Q : ∀ a b, γ a b → Prop) :
    {d : Σ (a : α) (b : β a) (c : γ a b), δ a b c // Q d.1 d.2.1 d.2.2.1} ≃
      Σ (a : α) (b : β a) (c : {c : γ a b // Q a b c}), δ a b c.1 where
  toFun d := ⟨d.1.1, d.1.2.1, ⟨d.1.2.2.1, d.2⟩, d.1.2.2.2⟩
  invFun d := ⟨⟨d.1, d.2.1, d.2.2.1.1, d.2.2.2⟩, d.2.2.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Generic fiberwise counting identity over `ThreeNilpPartRep n` for any generator-set
invariant predicate `Q`. -/
theorem card_threeNilpSemigroup_filter (n : ℕ)
    (Q : ∀ (X : Finset (Fin n)), PartialFinpartition (Finset.univ : Finset (X × X)) → Prop)
    [∀ X, DecidablePred (Q X)] (g : ℕ → ℕ)
    (hg : ∀ (r : ℕ) (X : Finset (Fin n)), r ∈ Finset.Icc 1 (n - 2) → #X = r →
      #{P : PartialFinpartition (Finset.univ : Finset (X × X)) | Q X P ∧ #P.parts = n - r - 1} =
        g r) :
    Nat.card {d : ThreeNilpPartRep n // Q d.1.1 d.2.2.1.1} =
      ∑ r ∈ Finset.Icc 1 (n - 2), g r * (n ! / r !) := by
  classical
  let e1 := sigmaThirdSubtypeEquiv (fun (X : {X : Finset (Fin n) // 1 ≤ #X ∧ #X ≤ n - 2})
    (z : {z : Fin n // z ∉ X.1}) (P : {P : PartialFinpartition (Finset.univ : Finset (X.1 × X.1)) //
      #P.parts = n - #X.1 - 1}) ↦ P.1.parts ≃ {k : Fin n // k ∉ insert z.1 X.1})
    (fun X _ P ↦ Q X.1 P.1)
  rw [Nat.card_congr e1, Nat.card_sigma]
  have hfib_X : ∀ X : {X : Finset (Fin n) // 1 ≤ #X ∧ #X ≤ n - 2},
      Nat.card (Σ (z : {z : Fin n // z ∉ X.1}) (P : {P : {P : PartialFinpartition
        (Finset.univ : Finset (X.1 × X.1)) // #P.parts = n - #X.1 - 1} // Q X.1 P.1}),
        P.1.1.parts ≃ {k : Fin n // k ∉ insert z.1 X.1}) =
      g #X.1 * ((n - #X.1) * (n - #X.1 - 1)!) := by
    intro ⟨X, hX1, hX2⟩; rw [Nat.card_sigma]
    have hz_card : ∀ z : {z : Fin n // z ∉ X}, Nat.card (Σ (P : {P : {P : PartialFinpartition
        (Finset.univ : Finset (X × X)) // #P.parts = n - #X - 1} // Q X P.1}),
        P.1.1.parts ≃ {k : Fin n // k ∉ insert z.1 X}) = g #X * (n - #X - 1)! := by
      intro ⟨z, hz⟩; rw [Nat.card_sigma]
      have hK := (card_subtype_notMem_insert hz).trans (Fintype.card_fin _).symm
      have he_card : ∀ P : {P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
          #P.parts = n - #X - 1} // Q X P.1},
          Nat.card (P.1.1.parts ≃ {k : Fin n // k ∉ insert z X}) = (n - #X - 1)! := fun P ↦ by
        have hP := ((Fintype.card_coe _).trans P.1.2).trans (Fintype.card_fin _).symm
        rw [Nat.card_congr (Equiv.equivCongr
          (Fintype.equivOfCardEq hP) (Fintype.equivOfCardEq hK)), Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_fin]
      have hQ_cnt : Fintype.card {P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
          #P.parts = n - #X - 1} // Q X P.1} = g #X := by
        rw [← hg #X X (Finset.mem_Icc.2 ⟨hX1, hX2⟩) rfl, ← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun ⟨⟨P, hP⟩, hQ⟩ ↦ ⟨P, hQ, hP⟩
            invFun := fun ⟨P, hQ, hP⟩ ↦ ⟨⟨P, hP⟩, hQ⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      simp_rw [he_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, hQ_cnt]
    have hz_cnt : Fintype.card {z : Fin n // z ∉ X} = n - #X := by
      have hsub : (Finset.univ.filter fun z : Fin n ↦ z ∉ X) = Finset.univ \ X := by ext z; simp
      rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    simp_rw [hz_card, Finset.sum_const, Finset.card_univ, hz_cnt, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun X _ ↦ hfib_X X,
    (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      fun X ↦ g #X * ((n - #X) * (n - #X - 1)!)).symm,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (n - 2)) (g := Finset.card)
      (fun X hX ↦ Finset.mem_Icc.2 (Finset.mem_filter.1 hX).2)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hconst : ∑ X ∈ (Finset.univ.filter fun X : Finset (Fin n) ↦ 1 ≤ #X ∧ #X ≤ n - 2) with
      #X = r, g #X * ((n - #X) * (n - #X - 1)!) =
      ∑ X ∈ ((Finset.univ.filter fun X : Finset (Fin n) ↦ 1 ≤ #X ∧ #X ≤ n - 2).filter
        fun X ↦ #X = r), g r * ((n - r) * (n - r - 1)!) :=
    Finset.sum_congr rfl fun X hX ↦ by rw [(Finset.mem_filter.1 hX).2]
  have hfilt : (Finset.univ.filter fun X : Finset (Fin n) ↦ 1 ≤ #X ∧ #X ≤ n - 2).filter
      (fun X ↦ #X = r) = (Finset.univ : Finset (Fin n)).powersetCard r := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.mem_Icc.1 hr, h⟩⟩
  rw [hconst, hfilt, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← choose_mul_sub_mul_sub_sub_one_factorial hr]; ring

end FinDecomposition

end Papers.arxiv_2411_00466

end
