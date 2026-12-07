module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Dolinka, D. G. FitzGerald, James D.
   Mitchell, "Semirigidity and the enumeration of nilpotent semigroups of index three",
   arXiv:2411.00466v2, https://arxiv.org/abs/2411.00466, DOI:
   https://doi.org/10.1007/s00233-025-10608-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00466.Representations

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Commutativity, Self-Duality, and the Twist Involution for 3-Nilpotent Semigroups

Formalization of Section 3 (`Semirigid_rev1.tex`, lines 290–377) from Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v2`).

## Main declarations

- **Commutativity & Lemma 3.1 (`\label{2}`)**:
  `isCommutative_presentationSemigroup_iff`, `presentationSemigroup_mul_comm_iff`,
  `card_comm_presentation_order_eq`, `threeNilpSemigroup_commCount_eq`,
  `card_comm_threeNilpSemigroup_eq`.
- **Table 2 (`n = 3..10`)**: `table2_concrete_values`.
- **Twist involution**: `twistPartition`, `twistPartition_parts`, `mem_twistPartition_parts`,
  `card_parts_twistPartition`, `twistPartition_involutive`, `twistPartition_twistPartition`,
  `twistPartition_eq_self_iff`, `IsSymm.twistPartition_eq_self`,
  `presentationSemigroupMulOppositeEquiv`,
  `nonempty_mulEquiv_mulOpposite_of_twistPartition_eq_self`.
- **Examples 1 & 2 (`\label{ex1}`, `\label{ex2}`)**:
  `ex1OrderThreePartition`, `ex1_orderThree_unique`, `ex1Block`, `ex1Partition`,
  `ex1Partition_parts`, `ex1Partition_injective`, `mem_range_ex1Partition_iff`,
  `card_rankOne_finTwo_eq_fifteen`, `mulEquiv_ex1Partition_iff`,
  `mulOpposite_mulEquiv_ex1Partition_iff`, `ex1_orderFour_classification`,
  `ex1_orderFour_counts`, `ex1_lemma1_lemma2_evaluations`, `ex2Partition`, `ex2Semigroup`,
  `ex2ThreeNilpSemigroup`, `ex2_noncomm_selfDual_witness`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat
open Semigroup

/-! ### 1. Commutativity and Enumeration of Commutative 3-Nilpotent Semigroups -/

section CommutativityAndLemma2

/-- A presented semigroup `presentationSemigroup P` is commutative iff `P.IsSymm`. -/
theorem isCommutative_presentationSemigroup_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsCommutative (presentationSemigroup P) ↔ P.IsSymm := by
  rw [threeNilpExt_isCommutative_iff, PartialFinpartition.isSymm_iff]; constructor
  · intro h B hB; ext ⟨x, y⟩
    simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]; constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      rw [← presentationMap_eq_some_iff (P := P) (B := ⟨B, hB⟩), h b a,
        presentationMap_of_mem hB hab]
    · exact fun hxy ↦ ⟨y, x, by
        rw [← presentationMap_eq_some_iff (P := P) (B := ⟨B, hB⟩), h y x,
          presentationMap_of_mem hB hxy], rfl, rfl⟩
  · intro h x y; cases hm : presentationMap P (x, y) with
    | none =>
      symm; rw [presentationMap_eq_none_iff] at hm ⊢; intro B hB hyx
      exact hm B hB (h B hB ▸ Finset.mem_image.2 ⟨(y, x), hyx, rfl⟩)
    | some B =>
      symm; rw [presentationMap_eq_some_iff] at hm ⊢
      exact h B.1 B.2 ▸ Finset.mem_image.2 ⟨(x, y), hm, rfl⟩

/-- Explicit multiplication form of `isCommutative_presentationSemigroup_iff`. -/
theorem presentationSemigroup_mul_comm_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (∀ a b : presentationSemigroup P, a * b = b * a) ↔ P.IsSymm :=
  (isCommutative_iff (S := presentationSemigroup P)).symm.trans
    (isCommutative_presentationSemigroup_iff P)

/-- **Lemma 3.1 (presentations, `\label{2}`)**: The number of commutative $3$-nilpotent
semigroups of order `n` up to presentation equals
`∑ r ∈ Finset.Icc 1 (n - 2), (r * (r + 1) / 2 + 1).stirlingSecond (n - r)`. -/
theorem card_comm_presentation_order_eq (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 (n - 2), #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
      P.IsSymm ∧ #P.parts = n - r - 1}) =
      ∑ r ∈ Finset.Icc 1 (n - 2), (r * (r + 1) / 2 + 1).stirlingSecond (n - r) := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le := (Finset.mem_Icc.1 hr).2; have hr1 := (Finset.mem_Icc.1 hr).1
  rw [PartialFinpartition.card_filter_isSymm_card_parts_eq, Fintype.card_fin,
    show n - r - 1 + 1 = n - r by omega]

/-- **Lemma 3.1 (identity count, `\label{2}`)**: The number `commCount n` of commutative
$3$-nilpotent semigroup operations on `Fin n` equals
`∑ r ∈ Finset.Icc 1 (n - 2), (r * (r + 1) / 2 + 1).stirlingSecond (n - r) * (n ! / r !)`. -/
theorem threeNilpSemigroup_commCount_eq (n : ℕ) :
    commCount n =
      ∑ r ∈ Finset.Icc 1 (n - 2), (r * (r + 1) / 2 + 1).stirlingSecond (n - r) * (n ! / r !) := by
  classical
  let e : {S : ThreeNilpSemigroup n // @IsCommutative (Fin n) S.1} ≃
      {d : ThreeNilpPartRep n // d.2.2.1.1.IsSymm} :=
    (Equiv.subtypeEquivRight threeNilpSemigroupEquiv_isCommutative_iff).trans
      (Equiv.subtypeEquiv (threeNilpSemigroupEquiv n) fun _ ↦ Iff.rfl)
  rw [commCount_def, Nat.card_congr e]
  refine card_threeNilpSemigroup_filter n (fun _ P ↦ P.IsSymm)
    (fun r ↦ (r * (r + 1) / 2 + 1).stirlingSecond (n - r)) fun r X hr hXr ↦ ?_
  have h1 := (Finset.mem_Icc.1 hr).1; have h2 := (Finset.mem_Icc.1 hr).2
  rw [PartialFinpartition.card_filter_isSymm_card_parts_eq, Fintype.card_coe, hXr,
    show n - r - 1 + 1 = n - r by omega]

/-- Explicit `Nat.card` form of Lemma 3.1 (`\label{2}`) for commutative $3$-nilpotent
operations on `Fin n`. -/
theorem card_comm_threeNilpSemigroup_eq (n : ℕ) :
    Nat.card {S : ThreeNilpSemigroup n // ∀ a b : Fin n,
      @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) a b =
        @Mul.mul (Fin n) (@Semigroup.toMul _ S.1) b a} =
      ∑ r ∈ Finset.Icc 1 (n - 2), (r * (r + 1) / 2 + 1).stirlingSecond (n - r) * (n ! / r !) :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun (S : ThreeNilpSemigroup n) ↦
    (@isCommutative_iff (Fin n) S.1).symm)).trans (threeNilpSemigroup_commCount_eq n)

end CommutativityAndLemma2

/-! ### 2. Table 2: Commutative 3-Nilpotent Semigroups for `n = 3..10` -/

section Table2

private def stirlingAlt (m k : ℕ) : ℕ :=
  ((∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ m) / (k ! : ℤ)).toNat

private lemma stirlingAlt_eq (m k : ℕ) : stirlingAlt m k = m.stirlingSecond k := by
  have h1 := Nat.factorial_mul_stirlingSecond_eq_alternating_sum m k
  rw [stirlingAlt, ← h1, Nat.cast_mul,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (Nat.factorial_ne_zero k))]
  exact Int.toNat_natCast _

private def commPresSum (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 (n - 2), stirlingAlt (r * (r + 1) / 2 + 1) (n - r)

private def commIdSum (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 (n - 2), stirlingAlt (r * (r + 1) / 2 + 1) (n - r) * (n ! / r !)

private lemma commPresSum_eq (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 (n - 2), #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
      P.IsSymm ∧ #P.parts = n - r - 1}) = commPresSum n := by
  rw [card_comm_presentation_order_eq, commPresSum]
  exact Finset.sum_congr rfl fun r _ ↦ (stirlingAlt_eq _ _).symm

private lemma commIdSum_eq (n : ℕ) : commCount n = commIdSum n := by
  rw [threeNilpSemigroup_commCount_eq, commIdSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [stirlingAlt_eq]

/-- **Table 2** (`Semirigid_rev1.tex`, lines 306–324): all eight rows (`n = 3..10`) for the
number of commutative $3$-nilpotent semigroups up to identity and up to presentation. -/
theorem table2_concrete_values :
    commCount 3 = 6 ∧ commCount 4 = 84 ∧ commCount 5 = 1620 ∧ commCount 6 = 67170 ∧
      commCount 7 = 7655424 ∧ commCount 8 = 2762847752 ∧
      commCount 9 = 3177531099864 ∧ commCount 10 = 11942816968513350 ∧
      (∑ r ∈ Finset.Icc 1 (3 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 3 - r - 1}) = 1 ∧
      (∑ r ∈ Finset.Icc 1 (4 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 4 - r - 1}) = 7 ∧
      (∑ r ∈ Finset.Icc 1 (5 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 5 - r - 1}) = 69 ∧
      (∑ r ∈ Finset.Icc 1 (6 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 6 - r - 1}) = 1325 ∧
      (∑ r ∈ Finset.Icc 1 (7 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 7 - r - 1}) = 61618 ∧
      (∑ r ∈ Finset.Icc 1 (8 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 8 - r - 1}) = 9384727 ∧
      (∑ r ∈ Finset.Icc 1 (9 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 9 - r - 1}) = 5668560557 ∧
      (∑ r ∈ Finset.Icc 1 (10 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          P.IsSymm ∧ #P.parts = 10 - r - 1}) = 12235722262623 := by
  simp only [commIdSum_eq, commPresSum_eq]
  decide

end Table2

/-! ### 3. The Twist Involution and Dual Presentations -/

section TwistInvolution

/-- The twist involution $\mathbf{P} \mapsto \mathbf{P}\tau$ on partial finite partitions of
`X × X`, mapping each block `B` to `B.image Prod.swap`. -/
@[expose] def twistPartition {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    PartialFinpartition (Finset.univ : Finset (X × X)) where
  parts := P.parts.image (Finset.image Prod.swap)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨q₂, hq₂, hqeq⟩ := Finset.mem_image.1 hp₂
    rw [P.eq_of_mem_parts hA₁ hA₂ hq₁ ((Prod.swap_injective hqeq.symm) ▸ hq₂)]
  sup_le := Finset.subset_univ _
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B, hB, hBe⟩
    obtain ⟨p, hp⟩ := P.nonempty_of_mem_parts hB
    exact Finset.notMem_empty (Prod.swap p) (hBe ▸ Finset.mem_image_of_mem Prod.swap hp)

/-- Block characterization of `twistPartition`. -/
@[simp, grind =] theorem twistPartition_parts {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (twistPartition P).parts = P.parts.image (Finset.image Prod.swap) := rfl

/-- Membership in `(twistPartition P).parts`. -/
theorem mem_twistPartition_parts {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {B : Finset (X × X)} :
    B ∈ (twistPartition P).parts ↔ B.image Prod.swap ∈ P.parts := by
  have hswap : ∀ A : Finset (X × X), (A.image Prod.swap).image Prod.swap = A := fun A ↦ by
    ext ⟨x, y⟩; simp
  rw [twistPartition_parts, Finset.mem_image]
  exact ⟨fun ⟨A, hA, h⟩ ↦ h ▸ (hswap A).symm ▸ hA, fun hB ↦ ⟨B.image Prod.swap, hB, hswap B⟩⟩

/-- `twistPartition` preserves the number of blocks. -/
theorem card_parts_twistPartition {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    #(twistPartition P).parts = #P.parts :=
  Finset.card_image_of_injective P.parts (Finset.image_injective Prod.swap_injective)

/-- `twistPartition` is an involution on partial finite partitions of `X × X`. -/
theorem twistPartition_involutive {X : Type*} [Fintype X] [DecidableEq X] :
    Function.Involutive (twistPartition (X := X)) := fun _ ↦
  PartialFinpartition.ext_parts fun B ↦ by
    have hswap : (B.image Prod.swap).image Prod.swap = B := by ext ⟨x, y⟩; simp
    rw [mem_twistPartition_parts, mem_twistPartition_parts, hswap]

@[simp, grind =] theorem twistPartition_twistPartition {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    twistPartition (twistPartition P) = P := twistPartition_involutive P

/-- A partial partition `P` satisfies `twistPartition P = P` iff `P.parts` is closed setwise
under `Finset.image Prod.swap`. -/
theorem twistPartition_eq_self_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    twistPartition P = P ↔ ∀ B ∈ P.parts, B.image Prod.swap ∈ P.parts := by
  refine ⟨fun h B hB ↦ h ▸ Finset.mem_image_of_mem _ hB, fun h ↦
    PartialFinpartition.parts_injective (Finset.eq_of_subset_of_card_le (fun B hB ↦ ?_)
      (card_parts_twistPartition P).symm.le)⟩
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (twistPartition_parts P ▸ hB); exact h A hA

/-- Every swap-symmetric partial partition is fixed by `twistPartition`. -/
theorem IsSymm.twistPartition_eq_self {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} (hP : P.IsSymm) :
    twistPartition P = P :=
  (twistPartition_eq_self_iff P).2 fun B hB ↦ by
    rwa [PartialFinpartition.isSymm_iff.1 hP B hB]

/-- Opposite isomorphism `(presentationSemigroup P)ᵐᵒᵖ ≃* presentationSemigroup (twistPartition P)`
identifying the dual of $N(\mathbf{P})$ with $N(\mathbf{P}\tau)$. -/
def presentationSemigroupMulOppositeEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (presentationSemigroup P)ᵐᵒᵖ ≃* presentationSemigroup (twistPartition P) :=
  let eK : P.parts ≃ (twistPartition P).parts :=
    { toFun := fun B ↦ ⟨B.1.image Prod.swap, Finset.mem_image_of_mem _ B.2⟩
      invFun := fun B ↦ ⟨B.1.image Prod.swap, mem_twistPartition_parts.1 B.2⟩
      left_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp)
      right_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp) }
  (ThreeNilpExt.mulOppositeEquiv X P.parts (presentationMap P)).trans
    { toFun := fun u ↦ match u.val with
        | none => 0 | some (Sum.inl x) => ThreeNilpExt.gen x
        | some (Sum.inr B) => ThreeNilpExt.prod (eK B)
      invFun := fun v ↦ match v.val with
        | none => 0 | some (Sum.inl x) => ThreeNilpExt.gen x
        | some (Sum.inr B) => ThreeNilpExt.prod (eK.symm B)
      left_inv := fun u ↦ by
        induction u using ThreeNilpExt.cases with
        | h0 => rfl | hgen _ => rfl
        | hprod B => dsimp only [ThreeNilpExt.val_prod]; rw [eK.symm_apply_apply]
      right_inv := fun v ↦ by
        induction v using ThreeNilpExt.cases with
        | h0 => rfl | hgen _ => rfl
        | hprod B => dsimp only [ThreeNilpExt.val_prod]; rw [eK.apply_symm_apply]
      map_mul' := fun u v ↦ by
        induction u using ThreeNilpExt.cases with
        | h0 => rw [zero_mul]; dsimp only [ThreeNilpExt.val_zero_eq]; rw [zero_mul]
        | hgen x =>
          induction v using ThreeNilpExt.cases with
          | h0 =>
            rw [mul_zero]
            dsimp only [ThreeNilpExt.val_zero_eq, ThreeNilpExt.val_gen]; rw [mul_zero]
          | hgen y =>
            dsimp only [ThreeNilpExt.val_gen]
            rw [ThreeNilpExt.gen_mul_gen, ThreeNilpExt.gen_mul_gen]
            cases hm : presentationMap P (y, x) with
            | none =>
              have hm' : presentationMap (twistPartition P) (x, y) = none := by
                rw [presentationMap_eq_none_iff] at hm ⊢; intro B hB hxy
                exact hm _ (mem_twistPartition_parts.1 hB) (Finset.mem_image.2 ⟨(x, y), hxy, rfl⟩)
              rw [hm']; rfl
            | some B =>
              have hm' : presentationMap (twistPartition P) (x, y) = some (eK B) := by
                rw [presentationMap_eq_some_iff] at hm ⊢
                exact Finset.mem_image.2 ⟨(y, x), hm, rfl⟩
              rw [hm']; rfl
          | hprod _ =>
            rw [ThreeNilpExt.mul_prod]
            dsimp only [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
            rw [ThreeNilpExt.mul_prod]
        | hprod _ =>
          rw [ThreeNilpExt.prod_mul]
          dsimp only [ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]; rw [ThreeNilpExt.prod_mul] }

/-- If `twistPartition P = P`, then `presentationSemigroup P` is isomorphic to its own opposite. -/
theorem nonempty_mulEquiv_mulOpposite_of_twistPartition_eq_self {X : Type*} [Fintype X]
    [DecidableEq X] {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    (hP : twistPartition P = P) :
    Nonempty ((presentationSemigroup P)ᵐᵒᵖ ≃* presentationSemigroup P) :=
  ⟨(presentationSemigroupMulOppositeEquiv P).trans (by rw [hP])⟩

end TwistInvolution

/-! ### 4. Examples 1 and 2 (`\label{ex1}`, `\label{ex2}`) -/

section Examples

private def mapPartition {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    PartialFinpartition (Finset.univ : Finset (Y × Y)) where
  parts := P.parts.image (Finset.image (Equiv.prodCongr e e))
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨q₂, hq₂, hqeq⟩ := Finset.mem_image.1 hp₂
    rw [P.eq_of_mem_parts hA₁ hA₂ hq₁ (((Equiv.prodCongr e e).injective hqeq.symm) ▸ hq₂)]
  sup_le := Finset.subset_univ _
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B, hB, hBe⟩
    obtain ⟨p, hp⟩ := P.nonempty_of_mem_parts hB
    exact Finset.notMem_empty (Equiv.prodCongr e e p)
      (hBe ▸ Finset.mem_image_of_mem (Equiv.prodCongr e e) hp)

private lemma mem_mapPartition_parts {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {B : Finset (Y × Y)} :
    B ∈ (mapPartition e P).parts ↔ B.image (Equiv.prodCongr e.symm e.symm) ∈ P.parts := by
  have hinv : ∀ A : Finset (X × X),
      (A.image (Equiv.prodCongr e e)).image (Equiv.prodCongr e.symm e.symm) = A := fun A ↦ by
    ext ⟨x, y⟩; simp
  have hfwd : ∀ A : Finset (Y × Y),
      (A.image (Equiv.prodCongr e.symm e.symm)).image (Equiv.prodCongr e e) = A := fun A ↦ by
    ext ⟨x, y⟩; simp
  change B ∈ P.parts.image (Finset.image (Equiv.prodCongr e e)) ↔ _
  rw [Finset.mem_image]
  exact ⟨fun ⟨A, hA, h⟩ ↦ h ▸ (hinv A).symm ▸ hA,
    fun hB ↦ ⟨B.image (Equiv.prodCongr e.symm e.symm), hB, hfwd B⟩⟩

private lemma card_parts_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    #(mapPartition e P).parts = #P.parts :=
  Finset.card_image_of_injective P.parts (Finset.image_injective (Equiv.prodCongr e e).injective)

private def presentationSemigroupCongr {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    presentationSemigroup P ≃* presentationSemigroup (mapPartition e P) :=
  let eK : P.parts ≃ (mapPartition e P).parts :=
    { toFun := fun B ↦ ⟨B.1.image (Equiv.prodCongr e e), Finset.mem_image_of_mem _ B.2⟩
      invFun := fun B ↦ ⟨B.1.image (Equiv.prodCongr e.symm e.symm),
        (mem_mapPartition_parts e).1 B.2⟩
      left_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp)
      right_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp) }
  { toFun := fun u ↦ match u.val with
      | none => 0 | some (Sum.inl x) => ThreeNilpExt.gen (e x)
      | some (Sum.inr B) => ThreeNilpExt.prod (eK B)
    invFun := fun v ↦ match v.val with
      | none => 0 | some (Sum.inl y) => ThreeNilpExt.gen (e.symm y)
      | some (Sum.inr B) => ThreeNilpExt.prod (eK.symm B)
    left_inv := fun u ↦ by
      induction u using ThreeNilpExt.cases with
      | h0 => rfl
      | hgen x => dsimp only [ThreeNilpExt.val_gen]; rw [e.symm_apply_apply]
      | hprod B => dsimp only [ThreeNilpExt.val_prod]; rw [eK.symm_apply_apply]
    right_inv := fun v ↦ by
      induction v using ThreeNilpExt.cases with
      | h0 => rfl
      | hgen y => dsimp only [ThreeNilpExt.val_gen]; rw [e.apply_symm_apply]
      | hprod B => dsimp only [ThreeNilpExt.val_prod]; rw [eK.apply_symm_apply]
    map_mul' := fun u v ↦ by
      induction u using ThreeNilpExt.cases with
      | h0 => rw [zero_mul]; dsimp only [ThreeNilpExt.val_zero_eq]; rw [zero_mul]
      | hgen x =>
        induction v using ThreeNilpExt.cases with
        | h0 =>
          rw [mul_zero]
          dsimp only [ThreeNilpExt.val_zero_eq, ThreeNilpExt.val_gen]; rw [mul_zero]
        | hgen y =>
          dsimp only [ThreeNilpExt.val_gen]
          rw [ThreeNilpExt.gen_mul_gen, ThreeNilpExt.gen_mul_gen]
          cases hm : presentationMap P (x, y) with
          | none =>
            have hm' : presentationMap (mapPartition e P) (e x, e y) = none := by
              rw [presentationMap_eq_none_iff] at hm ⊢; intro B hB hxy
              exact hm _ ((mem_mapPartition_parts e).1 hB)
                (Finset.mem_image.2 ⟨(e x, e y), hxy, by simp⟩)
            rw [hm']; rfl
          | some B =>
            have hm' : presentationMap (mapPartition e P) (e x, e y) = some (eK B) := by
              rw [presentationMap_eq_some_iff] at hm ⊢
              exact Finset.mem_image.2 ⟨(x, y), hm, rfl⟩
            rw [hm']; rfl
        | hprod _ =>
          rw [ThreeNilpExt.mul_prod]
          dsimp only [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
          rw [ThreeNilpExt.mul_prod]
      | hprod _ =>
        rw [ThreeNilpExt.prod_mul]
        dsimp only [ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]; rw [ThreeNilpExt.prod_mul] }

private lemma rank_one_mulEquiv_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P Q : PartialFinpartition (Finset.univ : Finset (X × X))}
    {B₁ B₂ : Finset (X × X)} (hP : P.parts = {B₁}) (hQ : Q.parts = {B₂}) :
    Nonempty (presentationSemigroup P ≃* presentationSemigroup Q) ↔
      ∃ π : Equiv.Perm X, ∀ x y : X, (x, y) ∈ B₁ ↔ (π x, π y) ∈ B₂ := by
  have hB₁ : B₁ ∈ P.parts := hP ▸ Finset.mem_singleton_self B₁
  have hB₂ : B₂ ∈ Q.parts := hQ ▸ Finset.mem_singleton_self B₂
  constructor
  · rintro ⟨φ⟩
    have h3P : IsThreeNilpotent (presentationSemigroup P) :=
      (isThreeNilpotent_presentationSemigroup_iff P).2 ⟨B₁, hB₁⟩
    have h3Q : IsThreeNilpotent (presentationSemigroup Q) :=
      (isThreeNilpotent_presentationSemigroup_iff Q).2 ⟨B₂, hB₂⟩
    have h0 : φ 0 = 0 := by
      have hz := mulEquiv_map_zero_of_isThreeNilpotent h3P h3Q φ
      rwa [threeNilpExt_zero_eq_zero_of_isThreeNilpotent h3P,
        threeNilpExt_zero_eq_zero_of_isThreeNilpotent h3Q] at hz
    have hsP := presentationMap_surjective_some P
    have hsQ := presentationMap_surjective_some Q
    have hmap : ∀ x : X, ∃ y : X, φ (ThreeNilpExt.gen x) = ThreeNilpExt.gen y := fun x ↦ by
      have hx : ThreeNilpExt.gen x ∉ setMulPow (Set.univ : Set (presentationSemigroup P)) 2 :=
        (threeNilpExt_notMem_setMulPow_two_iff hsP).2 ⟨x, rfl⟩
      have hfx : φ (ThreeNilpExt.gen x) ∉
          setMulPow (Set.univ : Set (presentationSemigroup Q)) 2 := by
        intro hmem; rw [mem_setMulPow_two_iff] at hmem
        obtain ⟨u, v, huv⟩ := hmem
        exact hx (mem_setMulPow_two_iff.2 ⟨φ.symm u, φ.symm v,
          φ.injective (by simp [map_mul, huv])⟩)
      exact (threeNilpExt_notMem_setMulPow_two_iff hsQ).1 hfx
    have hmap_symm : ∀ y : X, ∃ x : X, φ.symm (ThreeNilpExt.gen y) = ThreeNilpExt.gen x :=
      fun y ↦ by
        have hy : ThreeNilpExt.gen y ∉ setMulPow (Set.univ : Set (presentationSemigroup Q)) 2 :=
          (threeNilpExt_notMem_setMulPow_two_iff hsQ).2 ⟨y, rfl⟩
        have hfy : φ.symm (ThreeNilpExt.gen y) ∉
            setMulPow (Set.univ : Set (presentationSemigroup P)) 2 := by
          intro hmem; rw [mem_setMulPow_two_iff] at hmem
          obtain ⟨u, v, huv⟩ := hmem
          exact hy (mem_setMulPow_two_iff.2 ⟨φ u, φ v,
            φ.symm.injective (by simp [map_mul, huv])⟩)
        exact (threeNilpExt_notMem_setMulPow_two_iff hsP).1 hfy
    choose f hf using hmap
    choose g hg using hmap_symm
    let π : Equiv.Perm X :=
      { toFun := f, invFun := g
        left_inv := fun x ↦ ThreeNilpExt.gen_inj.1 (by rw [← hg (f x), ← hf x, φ.symm_apply_apply])
        right_inv := fun y ↦ ThreeNilpExt.gen_inj.1
          (by rw [← hf (g y), ← hg y, φ.apply_symm_apply]) }
    refine ⟨π, fun x y ↦ ?_⟩
    have hmulP : (x, y) ∈ B₁ ↔
        (ThreeNilpExt.gen x : presentationSemigroup P) * ThreeNilpExt.gen y ≠ 0 := by
      constructor
      · intro hxy; rw [gen_mul_gen_presentationSemigroup_of_mem hB₁ hxy]
        exact ThreeNilpExt.prod_ne_zero _
      · intro hne; by_contra hnot
        have hall : ∀ B ∈ P.parts, (x, y) ∉ B := fun B hB ↦ by
          rw [hP, Finset.mem_singleton] at hB; exact hB ▸ hnot
        exact hne (gen_mul_gen_presentationSemigroup_of_notMem hall)
    have hmulQ : (π x, π y) ∈ B₂ ↔
        (ThreeNilpExt.gen (π x) : presentationSemigroup Q) * ThreeNilpExt.gen (π y) ≠ 0 := by
      constructor
      · intro hxy; rw [gen_mul_gen_presentationSemigroup_of_mem hB₂ hxy]
        exact ThreeNilpExt.prod_ne_zero _
      · intro hne; by_contra hnot
        have hall : ∀ B ∈ Q.parts, (π x, π y) ∉ B := fun B hB ↦ by
          rw [hQ, Finset.mem_singleton] at hB; exact hB ▸ hnot
        exact hne (gen_mul_gen_presentationSemigroup_of_notMem hall)
    have hfx : ∀ x : X, π x = f x := fun _ ↦ rfl
    rw [hmulP, hmulQ, hfx x, hfx y, ← hf x, ← hf y, ← map_mul]
    exact ⟨fun h h0' ↦ h (φ.injective (h0'.trans h0.symm)),
      fun h h0' ↦ h (by rw [h0', h0])⟩
  · rintro ⟨π, hπ⟩
    have hmap : mapPartition π P = Q := PartialFinpartition.parts_injective (by
      change P.parts.image (Finset.image (Equiv.prodCongr π π)) = Q.parts
      rw [hP, hQ, Finset.image_singleton, Finset.singleton_inj]
      ext ⟨u, v⟩; simp only [Finset.mem_image, Prod.exists, Equiv.prodCongr_apply]
      refine ⟨fun ⟨a, b, hab, h⟩ ↦ ?_,
        fun huv ↦ ⟨π.symm u, π.symm v, (hπ _ _).2 (by simpa using huv), by simp⟩⟩
      cases h; exact (hπ a b).1 hab)
    exact ⟨(presentationSemigroupCongr π P).trans (by rw [hmap])⟩

private def mulEquivSymm {A B : Type*} (mA : Mul A) (mB : Mul B)
    (e : @MulEquiv A B mA mB) : @MulEquiv B A mB mA :=
  @MulEquiv.symm A B mA mB e

private def mulEquivTrans {A B C : Type*} (mA : Mul A) (mB : Mul B) (mC : Mul C)
    (e₁ : @MulEquiv A B mA mB) (e₂ : @MulEquiv B C mB mC) : @MulEquiv A C mA mC :=
  @MulEquiv.trans A B C mA mB mC e₁ e₂

private lemma dual_mulEquiv_mulOpposite {n : ℕ} (S : ThreeNilpSemigroup n) :
    Nonempty (@MulEquiv (Fin n) (Fin n)ᵐᵒᵖ (ThreeNilpSemigroup.dual S).1.toMul
      (@MulOpposite.instSemigroup (Fin n) S.1).toMul) :=
  ⟨@MulEquiv.mk (Fin n) (Fin n)ᵐᵒᵖ (ThreeNilpSemigroup.dual S).1.toMul
    (@MulOpposite.instSemigroup (Fin n) S.1).toMul MulOpposite.opEquiv fun a b ↦ by
      change MulOpposite.op (@Mul.mul (Fin n) (ThreeNilpSemigroup.dual S).1.toMul a b) =
        @Mul.mul (Fin n)ᵐᵒᵖ (@MulOpposite.instSemigroup (Fin n) S.1).toMul
          (MulOpposite.op a) (MulOpposite.op b)
      rw [ThreeNilpSemigroup.dual_mul]; rfl⟩

/-- The unique rank-1 partial partition of `Fin 1 × Fin 1`, presenting the free $3$-nilpotent
semigroup $F_1$ of order $3$. -/
@[expose] def ex1OrderThreePartition :
    PartialFinpartition (Finset.univ : Finset (Fin 1 × Fin 1)) where
  parts := {{((0 : Fin 1), (0 : Fin 1))}}
  supIndep := Finset.supIndep_singleton _ id
  sup_le := Finset.subset_univ _
  bot_notMem := by decide

/-- **Example 1 ($n = 3$, `\label{ex1}`, line 327)**: Up to presentation and up to isomorphism,
there is a unique $3$-nilpotent semigroup of order $3$, namely $F_1$
(`presentationSemigroup ex1OrderThreePartition`). -/
theorem ex1_orderThree_unique :
    (∀ P : PartialFinpartition (Finset.univ : Finset (Fin 1 × Fin 1)),
      #P.parts = 1 → P = ex1OrderThreePartition) ∧
      (∑ r ∈ Finset.Icc 1 (3 - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          #P.parts = 3 - r - 1}) = 1 ∧
      (∀ S : ThreeNilpSemigroup 3,
        Nonempty (@MulEquiv (Fin 3) (presentationSemigroup ex1OrderThreePartition) S.1.toMul
          ThreeNilpExt.instSemigroupWithZero.toMul)) ∧
      ThreeNilpSemigroup.tBar 3 = 1 := by
  have huniqP : ∀ P : PartialFinpartition (Finset.univ : Finset (Fin 1 × Fin 1)),
      #P.parts = 1 → P = ex1OrderThreePartition := by
    intro P hP; obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hP
    have hBne : B.Nonempty := P.nonempty_of_mem_parts (hB ▸ Finset.mem_singleton_self B)
    have hBeq : B = {((0 : Fin 1), (0 : Fin 1))} := by
      ext ⟨x, y⟩; fin_cases x; fin_cases y; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by
        obtain ⟨⟨u, v⟩, huv⟩ := hBne; fin_cases u; fin_cases v; exact huv⟩
    exact PartialFinpartition.parts_injective (by rw [hB, hBeq]; rfl)
  have hsum : (∑ r ∈ Finset.Icc 1 (3 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 3 - r - 1}) = 1 := by
    rw [show Finset.Icc 1 (3 - 2) = {1} by decide, Finset.sum_singleton]
    have hfilt : (Finset.univ.filter fun P :
        PartialFinpartition (Finset.univ : Finset (Fin 1 × Fin 1)) ↦ #P.parts = 3 - 1 - 1) =
        {ex1OrderThreePartition} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniqP P, fun h ↦ h ▸ by decide⟩
    rw [hfilt, Finset.card_singleton]
  have hiso : ∀ S : ThreeNilpSemigroup 3,
      Nonempty (@MulEquiv (Fin 3) (presentationSemigroup ex1OrderThreePartition) S.1.toMul
        ThreeNilpExt.instSemigroupWithZero.toMul) := by
    intro S
    let d := threeNilpSemigroupEquiv 3 S
    have hX : #d.1.1 = 1 := by have := d.1.2.1; have := d.1.2.2; omega
    have hP : #d.2.2.1.1.parts = 1 := by rw [d.2.2.1.2, hX]
    let eX : d.1.1 ≃ Fin 1 := Fintype.equivFinOfCardEq (by simp [hX])
    have heq : mapPartition eX d.2.2.1.1 = ex1OrderThreePartition :=
      huniqP (mapPartition eX d.2.2.1.1) (by rw [card_parts_mapPartition, hP])
    let φ₁ := threeNilpSemigroupEquiv_mulEquiv_presentation S
    let φ₂ := presentationSemigroupCongr eX d.2.2.1.1
    let φ₃ : presentationSemigroup (mapPartition eX d.2.2.1.1) ≃*
        presentationSemigroup ex1OrderThreePartition := by rw [heq]
    exact ⟨mulEquivTrans S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul
      ThreeNilpExt.instSemigroupWithZero.toMul φ₁ (φ₂.trans φ₃)⟩
  have htBar : ThreeNilpSemigroup.tBar 3 = 1 := by
    have hsub : Subsingleton (ThreeNilpSemigroup.IsoClass 3) := ⟨fun c₁ c₂ ↦
      ThreeNilpSemigroup.isoClass_inductionOn c₁ fun S₁ ↦
        ThreeNilpSemigroup.isoClass_inductionOn c₂ fun S₂ ↦ by
          rw [ThreeNilpSemigroup.isoMk_eq_iff_mulEquiv]
          obtain ⟨φ₁⟩ := hiso S₁; obtain ⟨φ₂⟩ := hiso S₂
          exact ⟨mulEquivTrans S₁.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul S₂.1.toMul
            φ₁ (mulEquivSymm S₂.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul φ₂)⟩⟩
    have hne : Nonempty (ThreeNilpSemigroup.IsoClass 3) :=
      ⟨ThreeNilpSemigroup.isoMk ThreeNilpSemigroup.finThreeRigidWitness⟩
    rw [ThreeNilpSemigroup.tBar_def]
    exact Nat.card_unique
  exact ⟨huniqP, hsum, hiso, htBar⟩

/-- The single nonzero product block in `Fin 2 × Fin 2` for each of the fifteen presentations
`(i)–(xv)` in Example 1 (`Semirigid_rev1.tex`, lines 331–350), `0`-indexed via `Fin 15`. -/
@[expose] def ex1Block : Fin 15 → Finset (Fin 2 × Fin 2)
  | ⟨0, _⟩  => {(0, 0)}
  | ⟨1, _⟩  => {(1, 1)}
  | ⟨2, _⟩  => {(0, 1)}
  | ⟨3, _⟩  => {(1, 0)}
  | ⟨4, _⟩  => {(0, 0), (1, 1)}
  | ⟨5, _⟩  => {(0, 0), (0, 1)}
  | ⟨6, _⟩  => {(1, 0), (1, 1)}
  | ⟨7, _⟩  => {(0, 0), (1, 0)}
  | ⟨8, _⟩  => {(0, 1), (1, 1)}
  | ⟨9, _⟩  => {(0, 1), (1, 0)}
  | ⟨10, _⟩ => {(0, 1), (1, 0), (1, 1)}
  | ⟨11, _⟩ => {(0, 0), (0, 1), (1, 0)}
  | ⟨12, _⟩ => {(0, 0), (1, 0), (1, 1)}
  | ⟨13, _⟩ => {(0, 0), (0, 1), (1, 1)}
  | ⟨14, _⟩ => {(0, 0), (0, 1), (1, 0), (1, 1)}

private lemma ex1Block_ne_empty : ∀ i : Fin 15, ex1Block i ≠ ∅ := by decide

/-- The fifteen rank-1 partial partitions of `Fin 2 × Fin 2` corresponding to presentations
`(i)–(xv)` in Example 1 (`\label{ex1}`, `Semirigid_rev1.tex`, lines 331–350). -/
@[expose] def ex1Partition (i : Fin 15) :
    PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) where
  parts := {ex1Block i}
  supIndep := Finset.supIndep_singleton (ex1Block i) id
  sup_le := Finset.subset_univ _
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_singleton]; exact (ex1Block_ne_empty i).symm

@[simp, grind =] theorem ex1Partition_parts (i : Fin 15) :
    (ex1Partition i).parts = {ex1Block i} := rfl

/-- All fifteen presentations `ex1Partition 0 .. ex1Partition 14` are pairwise distinct. -/
theorem ex1Partition_injective : Function.Injective ex1Partition := by
  have hinj : ∀ i j : Fin 15, ex1Block i = ex1Block j → i = j := by decide
  intro i j h
  exact hinj i j (Finset.singleton_injective (congrArg PartialFinpartition.parts h))

/-- A partial partition `P` of `Fin 2 × Fin 2` has rank `1` iff it belongs to the range of
`ex1Partition`. -/
theorem mem_range_ex1Partition_iff
    (P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2))) :
    #P.parts = 1 ↔ P ∈ Set.range ex1Partition := by
  constructor
  · intro hP
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hP
    have hBne : B ≠ ∅ := P.ne_empty (hB ▸ Finset.mem_singleton_self B)
    have hex : ∀ S ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).powerset,
        S ≠ ∅ → ∃ i : Fin 15, S = ex1Block i := by decide
    obtain ⟨i, hi⟩ := hex B (Finset.mem_powerset.2 (Finset.subset_univ B)) hBne
    exact ⟨i, PartialFinpartition.parts_injective (by rw [ex1Partition_parts, hB, hi])⟩
  · rintro ⟨i, rfl⟩; rw [ex1Partition_parts, Finset.card_singleton]

/-- There are exactly `15` rank-1 partial partitions of `Fin 2 × Fin 2`. -/
theorem card_rankOne_finTwo_eq_fifteen :
    #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) | #P.parts = 1} = 15 := by
  have h : (Finset.univ.filter fun P :
      PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦ #P.parts = 1) =
      Finset.univ.image ex1Partition := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_range_ex1Partition_iff, Set.mem_range]
  rw [h, Finset.card_image_of_injective _ ex1Partition_injective, Finset.card_univ,
    Fintype.card_fin]

private lemma perm_finTwo_cases (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hfin (π 0) with h0 | h0 <;> rcases hfin (π 1) with h1 | h1
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; ext x; fin_cases x <;> simp [h0, h1]
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

private lemma swap_finTwo_apply (x : Fin 2) : Equiv.swap (0 : Fin 2) 1 x = 1 - x := by
  fin_cases x <;> decide

private def ex1Mask : Fin 15 → ℕ
  | ⟨0, _⟩  => 1  | ⟨1, _⟩  => 8  | ⟨2, _⟩  => 2  | ⟨3, _⟩  => 4
  | ⟨4, _⟩  => 9  | ⟨5, _⟩  => 3  | ⟨6, _⟩  => 12 | ⟨7, _⟩  => 5
  | ⟨8, _⟩  => 10 | ⟨9, _⟩  => 6  | ⟨10, _⟩ => 14 | ⟨11, _⟩ => 7
  | ⟨12, _⟩ => 13 | ⟨13, _⟩ => 11 | ⟨14, _⟩ => 15

private def ex1Mem (i : Fin 15) (x y : Fin 2) : Bool :=
  (ex1Mask i / 2 ^ (2 * x.1 + y.1)) % 2 == 1

private lemma mem_ex1Block_iff_ex1Mem (i : Fin 15) (x y : Fin 2) :
    (x, y) ∈ ex1Block i ↔ ex1Mem i x y = true := by
  fin_cases i <;> fin_cases x <;> fin_cases y <;> decide

/-- Multiplicative isomorphism criterion for the fifteen presentations of order `4` in Example 1. -/
theorem mulEquiv_ex1Partition_iff (i j : Fin 15) :
    Nonempty (presentationSemigroup (ex1Partition i) ≃*
      presentationSemigroup (ex1Partition j)) ↔
      ∃ π : Equiv.Perm (Fin 2), ∀ x y : Fin 2, (x, y) ∈ ex1Block i ↔ (π x, π y) ∈ ex1Block j :=
  rank_one_mulEquiv_iff (ex1Partition_parts i) (ex1Partition_parts j)

/-- Anti-isomorphism (duality) criterion for the fifteen presentations of order `4` in
Example 1. -/
theorem mulOpposite_mulEquiv_ex1Partition_iff (i j : Fin 15) :
    Nonempty ((presentationSemigroup (ex1Partition i))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition j)) ↔
      ∃ π : Equiv.Perm (Fin 2), ∀ x y : Fin 2, (y, x) ∈ ex1Block i ↔ (π x, π y) ∈ ex1Block j := by
  have htw : (twistPartition (ex1Partition i)).parts = {(ex1Block i).image Prod.swap} := by
    rw [twistPartition_parts, ex1Partition_parts, Finset.image_singleton]
  have heq : Nonempty ((presentationSemigroup (ex1Partition i))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition j)) ↔
      Nonempty (presentationSemigroup (twistPartition (ex1Partition i)) ≃*
        presentationSemigroup (ex1Partition j)) :=
    ⟨fun ⟨φ⟩ ↦ ⟨(presentationSemigroupMulOppositeEquiv (ex1Partition i)).symm.trans φ⟩,
     fun ⟨φ⟩ ↦ ⟨(presentationSemigroupMulOppositeEquiv (ex1Partition i)).trans φ⟩⟩
  rw [heq, rank_one_mulEquiv_iff htw (ex1Partition_parts j)]
  refine exists_congr fun π ↦ forall₂_congr fun x y ↦ iff_congr ?_ Iff.rfl
  simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
  refine ⟨fun ⟨a, b, hab, h⟩ ↦ ?_, fun h ↦ ⟨y, x, h, rfl⟩⟩
  cases h; exact hab

private lemma mulEquiv_ex1_iff_bool (i j : Fin 15) :
    Nonempty (presentationSemigroup (ex1Partition i) ≃*
      presentationSemigroup (ex1Partition j)) ↔
      (∀ x y : Fin 2, ex1Mem i x y = ex1Mem j x y) ∨
        (∀ x y : Fin 2, ex1Mem i x y = ex1Mem j (1 - x) (1 - y)) := by
  rw [mulEquiv_ex1Partition_iff]
  simp_rw [mem_ex1Block_iff_ex1Mem, Bool.coe_iff_coe]
  constructor
  · rintro ⟨π, hπ⟩
    rcases perm_finTwo_cases π with rfl | rfl
    · exact Or.inl hπ
    · right; intro x y; simpa [swap_finTwo_apply] using hπ x y
  · rintro (h | h)
    · exact ⟨1, h⟩
    · refine ⟨Equiv.swap 0 1, fun x y ↦ ?_⟩
      simpa [swap_finTwo_apply] using h x y

private lemma mulOpp_ex1_iff_bool (i j : Fin 15) :
    Nonempty ((presentationSemigroup (ex1Partition i))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition j)) ↔
      (∀ x y : Fin 2, ex1Mem i y x = ex1Mem j x y) ∨
        (∀ x y : Fin 2, ex1Mem i y x = ex1Mem j (1 - x) (1 - y)) := by
  rw [mulOpposite_mulEquiv_ex1Partition_iff]
  simp_rw [mem_ex1Block_iff_ex1Mem, Bool.coe_iff_coe]
  constructor
  · rintro ⟨π, hπ⟩
    rcases perm_finTwo_cases π with rfl | rfl
    · exact Or.inl hπ
    · right; intro x y; simpa [swap_finTwo_apply] using hπ x y
  · rintro (h | h)
    · exact ⟨1, h⟩
    · refine ⟨Equiv.swap 0 1, fun x y ↦ ?_⟩
      simpa [swap_finTwo_apply] using h x y

/-- Canonical `9` isomorphism-class representatives `(i), (iii), (v), (vi), (viii), (x), (xi),
(xiii), (xv)` among `ex1Partition` (indices `0, 2, 4, 5, 7, 9, 10, 12, 14`). -/
@[expose] def ex1Rep : Fin 9 → Fin 15
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 9 | ⟨6, _⟩ => 10 | ⟨7, _⟩ => 12 | ⟨8, _⟩ => 14

private def ex1RepOf : Fin 15 → Fin 9
  | ⟨0, _⟩  => 0 | ⟨1, _⟩  => 0
  | ⟨2, _⟩  => 1 | ⟨3, _⟩  => 1
  | ⟨4, _⟩  => 2
  | ⟨5, _⟩  => 3 | ⟨6, _⟩  => 3
  | ⟨7, _⟩  => 4 | ⟨8, _⟩  => 4
  | ⟨9, _⟩  => 5
  | ⟨10, _⟩ => 6 | ⟨11, _⟩ => 6
  | ⟨12, _⟩ => 7 | ⟨13, _⟩ => 7
  | ⟨14, _⟩ => 8

private noncomputable def ex1Semigroup (i : Fin 15) : ThreeNilpSemigroup 4 :=
  let hcard : Fintype.card (presentationSemigroup (ex1Partition i)) = 4 := by
    rw [card_presentationSemigroup, Fintype.card_fin, ex1Partition_parts, Finset.card_singleton]
  let φ : Fin 4 ≃ presentationSemigroup (ex1Partition i) := (Fintype.equivFinOfCardEq hcard).symm
  let S : Semigroup (Fin 4) := @Semigroup.mk (Fin 4) ⟨fun a b ↦ φ.symm (φ a * φ b)⟩
    fun a b c ↦ congrArg φ.symm (by
      change φ (φ.symm (φ a * φ b)) * φ c = φ a * φ (φ.symm (φ b * φ c))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_assoc])
  let eInv := @MulEquiv.mk (presentationSemigroup (ex1Partition i)) (Fin 4)
    ThreeNilpExt.instSemigroupWithZero.toMul S.toMul φ.symm fun u v ↦ by
      change φ.symm (u * v) = φ.symm (φ (φ.symm u) * φ (φ.symm v))
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
  have h3 : IsThreeNilpotent (presentationSemigroup (ex1Partition i)) := by
    rw [isThreeNilpotent_presentationSemigroup_iff_one_le_card, ex1Partition_parts,
      Finset.card_singleton]
  ⟨S, @IsThreeNilpotent.of_mulEquiv (presentationSemigroup (ex1Partition i)) (Fin 4)
    ThreeNilpExt.instSemigroupWithZero.toSemigroup S eInv h3⟩

private lemma ex1Semigroup_mulEquiv (i : Fin 15) :
    Nonempty (@MulEquiv (Fin 4) (presentationSemigroup (ex1Partition i))
      (ex1Semigroup i).1.toMul ThreeNilpExt.instSemigroupWithZero.toMul) := by
  have hcard : Fintype.card (presentationSemigroup (ex1Partition i)) = 4 := by
    rw [card_presentationSemigroup, Fintype.card_fin, ex1Partition_parts, Finset.card_singleton]
  let φ : Fin 4 ≃ presentationSemigroup (ex1Partition i) := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨@MulEquiv.mk (Fin 4) (presentationSemigroup (ex1Partition i))
    (ex1Semigroup i).1.toMul ThreeNilpExt.instSemigroupWithZero.toMul φ fun a b ↦
      φ.apply_symm_apply _⟩

private lemma ex1_isoMk_eq_iff (i j : Fin 15) :
    ThreeNilpSemigroup.isoMk (ex1Semigroup i) = ThreeNilpSemigroup.isoMk (ex1Semigroup j) ↔
      Nonempty (presentationSemigroup (ex1Partition i) ≃*
        presentationSemigroup (ex1Partition j)) := by
  rw [ThreeNilpSemigroup.isoMk_eq_iff_mulEquiv]
  obtain ⟨φi⟩ := ex1Semigroup_mulEquiv i; obtain ⟨φj⟩ := ex1Semigroup_mulEquiv j
  let m0 : Mul (presentationSemigroup (ex1Partition i)) := inferInstance
  let m1 : Mul (presentationSemigroup (ex1Partition j)) := inferInstance
  exact ⟨fun ⟨e⟩ ↦ ⟨mulEquivTrans m0 (ex1Semigroup j).1.toMul m1
      (mulEquivTrans m0 (ex1Semigroup i).1.toMul (ex1Semigroup j).1.toMul
        (mulEquivSymm (ex1Semigroup i).1.toMul m0 φi) e) φj⟩,
    fun ⟨e⟩ ↦ ⟨mulEquivTrans (ex1Semigroup i).1.toMul m1 (ex1Semigroup j).1.toMul
      (mulEquivTrans (ex1Semigroup i).1.toMul m0 m1 φi e)
      (mulEquivSymm (ex1Semigroup j).1.toMul m1 φj)⟩⟩

private lemma ex1_isSelfDualClass_iff (i : Fin 15) :
    ThreeNilpSemigroup.IsSelfDualClass (ThreeNilpSemigroup.isoMk (ex1Semigroup i)) ↔
      Nonempty ((presentationSemigroup (ex1Partition i))ᵐᵒᵖ ≃*
        presentationSemigroup (ex1Partition i)) := by
  rw [ThreeNilpSemigroup.isSelfDualClass_mk_iff]
  obtain ⟨φ⟩ := ex1Semigroup_mulEquiv i
  let m0 : Mul (presentationSemigroup (ex1Partition i)) := inferInstance
  let dS := ThreeNilpSemigroup.dual (ex1Semigroup i)
  let φEq : Fin 4 ≃ presentationSemigroup (ex1Partition i) :=
    @MulEquiv.toEquiv (Fin 4) (presentationSemigroup (ex1Partition i))
      (ex1Semigroup i).1.toMul m0 φ
  let φs := mulEquivSymm (ex1Semigroup i).1.toMul m0 φ
  have hφ : ∀ x y : Fin 4,
      φEq (@Mul.mul (Fin 4) (ex1Semigroup i).1.toMul x y) = φEq x * φEq y :=
    @MulEquiv.map_mul' (Fin 4) (presentationSemigroup (ex1Partition i))
      (ex1Semigroup i).1.toMul m0 φ
  have hφs : ∀ x y : presentationSemigroup (ex1Partition i),
      φEq.symm (x * y) = @Mul.mul (Fin 4) (ex1Semigroup i).1.toMul (φEq.symm x) (φEq.symm y) :=
    @MulEquiv.map_mul' (presentationSemigroup (ex1Partition i)) (Fin 4)
      m0 (ex1Semigroup i).1.toMul φs
  constructor
  · rintro ⟨e⟩
    let eEq : Fin 4 ≃ Fin 4 :=
      @MulEquiv.toEquiv (Fin 4) (Fin 4) dS.1.toMul (ex1Semigroup i).1.toMul e
    have he : ∀ x y : Fin 4, eEq (@Mul.mul (Fin 4) dS.1.toMul x y) =
        @Mul.mul (Fin 4) (ex1Semigroup i).1.toMul (eEq x) (eEq y) :=
      @MulEquiv.map_mul' (Fin 4) (Fin 4) dS.1.toMul (ex1Semigroup i).1.toMul e
    let f : (presentationSemigroup (ex1Partition i))ᵐᵒᵖ ≃*
        presentationSemigroup (ex1Partition i) :=
      { toEquiv := ((MulOpposite.opEquiv.symm.trans φEq.symm).trans eEq).trans φEq
        map_mul' := fun u v ↦ by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective u
          obtain ⟨b, rfl⟩ := MulOpposite.op_surjective v
          change φEq (eEq (φEq.symm (b * a))) = φEq (eEq (φEq.symm a)) * φEq (eEq (φEq.symm b))
          rw [hφs b a, ← ThreeNilpSemigroup.dual_mul (ex1Semigroup i) (φEq.symm a) (φEq.symm b),
            he, hφ] }
    exact ⟨f⟩
  · rintro ⟨e⟩
    let f : @MulEquiv (Fin 4) (Fin 4) dS.1.toMul (ex1Semigroup i).1.toMul :=
      @MulEquiv.mk (Fin 4) (Fin 4) dS.1.toMul (ex1Semigroup i).1.toMul
        (((φEq.trans MulOpposite.opEquiv).trans e.toEquiv).trans φEq.symm)
        fun a b ↦ by
          change φEq.symm (e (MulOpposite.op (φEq (@Mul.mul (Fin 4) dS.1.toMul a b)))) =
            @Mul.mul (Fin 4) (ex1Semigroup i).1.toMul
              (φEq.symm (e (MulOpposite.op (φEq a)))) (φEq.symm (e (MulOpposite.op (φEq b))))
          rw [ThreeNilpSemigroup.dual_mul (ex1Semigroup i) a b, hφ b a, MulOpposite.op_mul,
            map_mul e]
          exact hφs _ _
    exact ⟨f⟩

private lemma ex1Partition_isSymm_iff (j : Fin 15) :
    (ex1Partition j).IsSymm ↔ ∀ x y : Fin 2, ex1Mem j y x = ex1Mem j x y := by
  rw [PartialFinpartition.isSymm_iff, ex1Partition_parts]
  simp only [Finset.mem_singleton, forall_eq]
  simp only [Finset.ext_iff, Prod.forall, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
    mem_ex1Block_iff_ex1Mem]
  refine forall₂_congr fun x y ↦ ?_
  have hs : (∃ a b : Fin 2, ex1Mem j a b = true ∧ (b, a) = (x, y)) ↔ ex1Mem j y x = true :=
    ⟨fun ⟨_, _, hab, heq⟩ ↦ by cases heq; exact hab, fun h ↦ ⟨y, x, h, rfl⟩⟩
  rw [hs, Bool.coe_iff_coe]

private lemma ex1Block_image_cSwap_eq (i j : Fin 15) :
    (ex1Block i).image (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)) =
      ex1Block j ↔ ∀ x y : Fin 2, ex1Mem i (1 - x) (1 - y) = ex1Mem j x y := by
  have hc : ∀ x y : Fin 2, Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1) (x, y) = (1 - x, 1 - y) := fun x y ↦ by
    simp [swap_finTwo_apply]
  rw [Finset.ext_iff, Prod.forall]
  refine forall₂_congr fun x y ↦ ?_
  have hl : (x, y) ∈ (ex1Block i).image (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1)) ↔ ex1Mem i (1 - x) (1 - y) = true := by
    simp only [Finset.mem_image, Prod.exists, hc, mem_ex1Block_iff_ex1Mem]
    exact ⟨fun ⟨a, b, hab, h⟩ ↦ by cases h; simpa [sub_sub_cancel] using hab,
      fun h ↦ ⟨1 - x, 1 - y, h, by ext <;> simp [sub_sub_cancel]⟩⟩
  rw [hl, mem_ex1Block_iff_ex1Mem, Bool.coe_iff_coe]

/-- **Example 1 ($n = 4$, `\label{ex1}`, lines 328–356)**: Classification of the `15`
presentations of order `4` under generator swap `0 ↔ 1`, commutativity, and duality:
- `6` swapped pairs `(0,1), (2,3), (5,6), (7,8), (10,11), (12,13)` are isomorphic;
- `3` presentations `4, 9, 14` are fixed by generator swap;
- the `9` canonical representatives `0, 2, 4, 5, 7, 9, 10, 12, 14` are pairwise non-isomorphic;
- exactly `7` presentations (`0, 1, 4, 9, 10, 11, 14`, `5` isomorphism classes) are commutative;
- `(vi)` (`5`) and `(viii)` (`7`) (as well as `(vii)`/`(ix)`) are mutually dual yet
  non-isomorphic, whereas `(iii)/(iv)` and `(xiii)/(xiv)` are both isomorphic and
  anti-isomorphic, and `7` classes are self-dual. -/
theorem ex1_orderFour_classification :
    let cSwap := Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
    ((∀ p ∈ [(0, 1), (2, 3), (5, 6), (7, 8), (10, 11), (12, 13)],
        (ex1Block p.1).image cSwap = ex1Block p.2 ∧
        Nonempty (presentationSemigroup (ex1Partition p.1) ≃*
          presentationSemigroup (ex1Partition p.2))) ∧
      (∀ i ∈ [4, 9, 14], (ex1Partition i).IsBlockFixed cSwap)) ∧
      (∀ a b : Fin 9, a ≠ b → ¬ Nonempty (presentationSemigroup (ex1Partition (ex1Rep a)) ≃*
        presentationSemigroup (ex1Partition (ex1Rep b)))) ∧
      (∀ i : Fin 15, IsCommutative (presentationSemigroup (ex1Partition i)) ↔
        i ∈ ({0, 1, 4, 9, 10, 11, 14} : Finset (Fin 15))) ∧
      (Nonempty ((presentationSemigroup (ex1Partition 5))ᵐᵒᵖ ≃*
          presentationSemigroup (ex1Partition 7)) ∧
        ¬ Nonempty (presentationSemigroup (ex1Partition 5) ≃*
          presentationSemigroup (ex1Partition 7)) ∧
        Nonempty ((presentationSemigroup (ex1Partition 6))ᵐᵒᵖ ≃*
          presentationSemigroup (ex1Partition 8)) ∧
        ¬ Nonempty (presentationSemigroup (ex1Partition 6) ≃*
          presentationSemigroup (ex1Partition 8))) ∧
      (∀ i : Fin 15, Nonempty ((presentationSemigroup (ex1Partition i))ᵐᵒᵖ ≃*
        presentationSemigroup (ex1Partition i)) ↔ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8) ∧
      (Nonempty (presentationSemigroup (ex1Partition 2) ≃*
          presentationSemigroup (ex1Partition 3)) ∧
        Nonempty ((presentationSemigroup (ex1Partition 2))ᵐᵒᵖ ≃*
          presentationSemigroup (ex1Partition 3)) ∧
        Nonempty (presentationSemigroup (ex1Partition 12) ≃*
          presentationSemigroup (ex1Partition 13)) ∧
        Nonempty ((presentationSemigroup (ex1Partition 12))ᵐᵒᵖ ≃*
          presentationSemigroup (ex1Partition 13))) := by
  intro cSwap
  have hpairs_blk : ∀ p ∈ ([(0, 1), (2, 3), (5, 6), (7, 8), (10, 11), (12, 13)] :
      List (Fin 15 × Fin 15)), (ex1Block p.1).image cSwap = ex1Block p.2 := by
    intro p hp
    rw [show cSwap = Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap 0 1) from rfl,
      ex1Block_image_cSwap_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpairs_iso : ∀ p ∈ ([(0, 1), (2, 3), (5, 6), (7, 8), (10, 11), (12, 13)] :
      List (Fin 15 × Fin 15)), Nonempty (presentationSemigroup (ex1Partition p.1) ≃*
        presentationSemigroup (ex1Partition p.2)) := by
    intro p hp; rw [mulEquiv_ex1_iff_bool]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfixed : ∀ i ∈ ([4, 9, 14] : List (Fin 15)),
      (ex1Partition i).IsBlockFixed cSwap := by
    intro i hi; rw [PartialFinpartition.isBlockFixed_iff, ex1Partition_parts]
    intro B hB; rw [Finset.mem_singleton.1 hB]
    rw [show cSwap = Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap 0 1) from rfl,
      ex1Block_image_cSwap_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  have hnoniso : ∀ a b : Fin 9, a ≠ b →
      ¬ Nonempty (presentationSemigroup (ex1Partition (ex1Rep a)) ≃*
        presentationSemigroup (ex1Partition (ex1Rep b))) := by
    intro a b hab; rw [mulEquiv_ex1_iff_bool]; revert a b hab; decide
  have hcomm : ∀ i : Fin 15, IsCommutative (presentationSemigroup (ex1Partition i)) ↔
      i ∈ ({0, 1, 4, 9, 10, 11, 14} : Finset (Fin 15)) := by
    intro i; rw [isCommutative_presentationSemigroup_iff, ex1Partition_isSymm_iff]
    revert i; decide
  have h57opp : Nonempty ((presentationSemigroup (ex1Partition 5))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition 7)) := by rw [mulOpp_ex1_iff_bool]; decide
  have h57non : ¬ Nonempty (presentationSemigroup (ex1Partition 5) ≃*
      presentationSemigroup (ex1Partition 7)) := by rw [mulEquiv_ex1_iff_bool]; decide
  have h68opp : Nonempty ((presentationSemigroup (ex1Partition 6))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition 8)) := by rw [mulOpp_ex1_iff_bool]; decide
  have h68non : ¬ Nonempty (presentationSemigroup (ex1Partition 6) ≃*
      presentationSemigroup (ex1Partition 8)) := by rw [mulEquiv_ex1_iff_bool]; decide
  have hsd : ∀ i : Fin 15, Nonempty ((presentationSemigroup (ex1Partition i))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition i)) ↔ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 := by
    intro i; rw [mulOpp_ex1_iff_bool]; revert i; decide
  have h23 : Nonempty (presentationSemigroup (ex1Partition 2) ≃*
      presentationSemigroup (ex1Partition 3)) := by rw [mulEquiv_ex1_iff_bool]; decide
  have h23opp : Nonempty ((presentationSemigroup (ex1Partition 2))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition 3)) := by rw [mulOpp_ex1_iff_bool]; decide
  have h1213 : Nonempty (presentationSemigroup (ex1Partition 12) ≃*
      presentationSemigroup (ex1Partition 13)) := by rw [mulEquiv_ex1_iff_bool]; decide
  have h1213opp : Nonempty ((presentationSemigroup (ex1Partition 12))ᵐᵒᵖ ≃*
      presentationSemigroup (ex1Partition 13)) := by rw [mulOpp_ex1_iff_bool]; decide
  exact ⟨⟨fun p hp ↦ ⟨hpairs_blk p hp, hpairs_iso p hp⟩, hfixed⟩, hnoniso, hcomm,
    ⟨h57opp, h57non, h68opp, h68non⟩, hsd, ⟨h23, h23opp, h1213, h1213opp⟩⟩

private lemma threeNilpPartRep_four_card (d : ThreeNilpPartRep 4) :
    #d.1.1 = 2 ∧ #d.2.2.1.1.parts = 1 := by
  have hX1 := d.1.2.1
  have hX2 := d.1.2.2
  have hP : #d.2.2.1.1.parts = 4 - #d.1.1 - 1 := d.2.2.1.2
  have hP_le : #d.2.2.1.1.parts ≤ #d.1.1 * #d.1.1 := by
    calc #d.2.2.1.1.parts ≤ #(Finset.univ : Finset (d.1.1 × d.1.1)) :=
        d.2.2.1.1.card_parts_le_card
      _ = Fintype.card (d.1.1 × d.1.1) := Finset.card_univ
      _ = Fintype.card d.1.1 * Fintype.card d.1.1 := Fintype.card_prod _ _
      _ = #d.1.1 * #d.1.1 := by rw [Fintype.card_coe]
  by_cases hX : #d.1.1 = 2
  · exact ⟨hX, by rw [hP, hX]⟩
  · have hX1' : #d.1.1 = 1 := by omega
    have hP' : #d.2.2.1.1.parts = 2 := by rw [hP, hX1']
    have hP_le' : #d.2.2.1.1.parts ≤ 1 := by
      calc #d.2.2.1.1.parts ≤ #d.1.1 * #d.1.1 := hP_le
        _ = 1 := by rw [hX1']
    omega

private lemma ex1_iso_ex1RepOf (i : Fin 15) :
    Nonempty (presentationSemigroup (ex1Partition i) ≃*
      presentationSemigroup (ex1Partition (ex1Rep (ex1RepOf i)))) := by
  rw [mulEquiv_ex1_iff_bool]; revert i; decide

private def presentationSemigroupOfEq {X : Type*} [Fintype X] [DecidableEq X]
    {P Q : PartialFinpartition (Finset.univ : Finset (X × X))} (h : P = Q) :
    presentationSemigroup P ≃* presentationSemigroup Q :=
  h ▸ MulEquiv.refl (presentationSemigroup P)

private lemma ex1_exists_rep_mulEquiv (S : ThreeNilpSemigroup 4) :
    ∃ k : Fin 9, Nonempty (@MulEquiv (Fin 4) (Fin 4)
      (ex1Semigroup (ex1Rep k)).1.toMul S.1.toMul) := by
  have h4 := threeNilpPartRep_four_card (threeNilpSemigroupEquiv 4 S)
  have hX : #(threeNilpSemigroupEquiv 4 S).1.1 = 2 := h4.1
  have hP1 : #(threeNilpSemigroupEquiv 4 S).2.2.1.1.parts = 1 := h4.2
  let eX : (threeNilpSemigroupEquiv 4 S).1.1 ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])
  obtain ⟨i, hi⟩ :=
    (mem_range_ex1Partition_iff (mapPartition eX (threeNilpSemigroupEquiv 4 S).2.2.1.1)).1
      (by rw [card_parts_mapPartition, hP1])
  obtain ⟨hk⟩ := ex1_iso_ex1RepOf i
  obtain ⟨φk⟩ := ex1Semigroup_mulEquiv (ex1Rep (ex1RepOf i))
  let m0 : Mul (presentationSemigroup (ex1Partition (ex1Rep (ex1RepOf i)))) := inferInstance
  let m1 : Mul (presentationSemigroup (ex1Partition i)) := inferInstance
  let m2 : Mul (presentationSemigroup (threeNilpSemigroupEquiv 4 S).2.2.1.1) := inferInstance
  let m3 : Mul (presentationSemigroup (mapPartition eX (threeNilpSemigroupEquiv 4 S).2.2.1.1)) :=
    inferInstance
  let φ1 := threeNilpSemigroupEquiv_mulEquiv_presentation S
  let φ2 := presentationSemigroupCongr eX (threeNilpSemigroupEquiv 4 S).2.2.1.1
  let φ3 := presentationSemigroupOfEq hi.symm
  let φS := mulEquivTrans (ex1Semigroup (ex1Rep (ex1RepOf i))).1.toMul m1 S.1.toMul
    (mulEquivTrans (ex1Semigroup (ex1Rep (ex1RepOf i))).1.toMul m0 m1 φk hk.symm)
    (mulEquivSymm S.1.toMul m1
      (mulEquivTrans S.1.toMul m2 m1 φ1 (mulEquivTrans m2 m3 m1 φ2 φ3)))
  exact ⟨ex1RepOf i, ⟨φS⟩⟩

/-- **Example 1 ($n = 4$ class counts, `\label{ex1}`, line 356)**: There are `9` isomorphism
classes, `7` self-dual isomorphism classes, and `8` equivalence classes of $3$-nilpotent
semigroups of order `4`. -/
theorem ex1_orderFour_counts :
    ThreeNilpSemigroup.tBar 4 = 9 ∧ ThreeNilpSemigroup.tBarSD 4 = 7 ∧
      ThreeNilpSemigroup.tBarBar 4 = 8 := by
  let f : Fin 9 → ThreeNilpSemigroup.IsoClass 4 :=
    fun k ↦ ThreeNilpSemigroup.isoMk (ex1Semigroup (ex1Rep k))
  have hinj : Function.Injective f := by
    intro a b hab
    have hmul := (ex1_isoMk_eq_iff (ex1Rep a) (ex1Rep b)).1 hab
    by_contra hne
    exact ex1_orderFour_classification.2.1 a b hne hmul
  have hsurj : Function.Surjective f := by
    intro c
    refine ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ ?_
    obtain ⟨k, hk⟩ := ex1_exists_rep_mulEquiv S
    exact ⟨k, (ThreeNilpSemigroup.isoMk_eq_iff_mulEquiv).2 hk⟩
  let e : Fin 9 ≃ ThreeNilpSemigroup.IsoClass 4 := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have htBar : ThreeNilpSemigroup.tBar 4 = 9 := by
    rw [ThreeNilpSemigroup.tBar_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsd_iff : ∀ k : Fin 9, ThreeNilpSemigroup.IsSelfDualClass (f k) ↔
      k ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset (Fin 9)) := by
    intro k
    rw [show f k = ThreeNilpSemigroup.isoMk (ex1Semigroup (ex1Rep k)) from rfl,
      ex1_isSelfDualClass_iff, ex1_orderFour_classification.2.2.2.2.1]
    revert k; decide
  have htBarSD : ThreeNilpSemigroup.tBarSD 4 = 7 := by
    let eSD : {k : Fin 9 // k ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset (Fin 9))} ≃
        {c : ThreeNilpSemigroup.IsoClass 4 // ThreeNilpSemigroup.IsSelfDualClass c} :=
      { toFun := fun k ↦ ⟨e k.1, (hsd_iff k.1).2 k.2⟩
        invFun := fun c ↦ ⟨e.symm c.1, (hsd_iff (e.symm c.1)).1 (by
          rw [show f (e.symm c.1) = c.1 from e.apply_symm_apply c.1]; exact c.2)⟩
        left_inv := fun k ↦ Subtype.ext (e.symm_apply_apply k.1)
        right_inv := fun c ↦ Subtype.ext (e.apply_symm_apply c.1) }
    rw [ThreeNilpSemigroup.tBarSD_def, ← Nat.card_congr eSD, Nat.card_eq_fintype_card,
      Fintype.card_coe]
    decide
  have hrel := ThreeNilpSemigroup.two_mul_tBarBar_eq_tBar_add_tBarSD 4
  rw [htBar, htBarSD] at hrel
  exact ⟨htBar, htBarSD, by omega⟩

/-- **Example 1 (`\label{ex1}`, lines 357–360)**: Lemma 2.1/2.2 and Lemma 3.1 concrete
evaluations at `n = 4` (`15`, `180`, `7`, `84`). -/
theorem ex1_lemma1_lemma2_evaluations :
    (∑ r ∈ Finset.Icc 1 (4 - 2), (r ^ 2 + 1).stirlingSecond (4 - r)) = 15 ∧
      (∑ r ∈ Finset.Icc 1 (4 - 2), (r ^ 2 + 1).stirlingSecond (4 - r) * (4 ! / r !)) = 180 ∧
      ThreeNilpSemigroup.t 4 = 180 ∧
      (∑ r ∈ Finset.Icc 1 (4 - 2), (r * (r + 1) / 2 + 1).stirlingSecond (4 - r)) = 7 ∧
      (∑ r ∈ Finset.Icc 1 (4 - 2),
        (r * (r + 1) / 2 + 1).stirlingSecond (4 - r) * (4 ! / r !)) = 84 ∧
      commCount 4 = 84 := by
  have ht4 : ThreeNilpSemigroup.t 4 = 180 := by
    classical
    have e := (threeNilpSemigroupEquiv 4).trans (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm
    rw [ThreeNilpSemigroup.t_def, Nat.card_congr e]
    rw [card_threeNilpSemigroup_filter 4 (fun _ _ ↦ True)
      (fun r ↦ (r ^ 2 + 1).stirlingSecond (4 - r)) fun r X hr hXr ↦ by
        have h1 := (Finset.mem_Icc.1 hr).1; have h2 := (Finset.mem_Icc.1 hr).2
        have hfilt : #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
            True ∧ #P.parts = 4 - r - 1} =
            #{P : PartialFinpartition (Finset.univ : Finset (X × X)) | #P.parts = 4 - r - 1} := by
          simp
        rw [hfilt, PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ,
          Fintype.card_prod, Fintype.card_coe, hXr, ← sq, show 4 - r - 1 + 1 = 4 - r by omega]]
    rw [show Finset.Icc 1 (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [Nat.stirlingSecond, Nat.factorial]
  have hc4 : commCount 4 = 84 := table2_concrete_values.2.1
  refine ⟨?_, ?_, ht4, ?_, ?_, hc4⟩ <;>
    · rw [show Finset.Icc 1 (4 - 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
      norm_num [Nat.stirlingSecond, Nat.factorial]

/-- Partial partition of `Fin 2 × Fin 2` for Example 2 (`\label{ex2}`): `r = 2, k = 2` with
singleton blocks `{(0, 1)}` and `{(1, 0)}`. -/
@[expose] def ex2Partition : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) where
  parts := {{((0 : Fin 2), (1 : Fin 2))}, {((1 : Fin 2), (0 : Fin 2))}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun A hA B hB hne ↦ by
    change A ∈ ({({(0, 1)} : Finset (Fin 2 × Fin 2)), {(1, 0)}} : Finset _) at hA
    change B ∈ ({({(0, 1)} : Finset (Fin 2 × Fin 2)), {(1, 0)}} : Finset _) at hB
    rcases Finset.mem_insert.1 hA with rfl | hA2 <;> rcases Finset.mem_insert.1 hB with rfl | hB2
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hB2]; decide
    · rw [Finset.mem_singleton.1 hA2]; decide
    · exact absurd ((Finset.mem_singleton.1 hA2).trans (Finset.mem_singleton.1 hB2).symm) hne
  sup_le := Finset.subset_univ _
  bot_notMem := by decide

/-- Semigroup `N(ex2Partition)` of order `5` realizing Example 2 (`\label{ex2}`). -/
abbrev ex2Semigroup : Type := presentationSemigroup ex2Partition

/-- `Fin 5` model of Example 2 obtained by transporting `ex2Semigroup` to `Fin 5`. -/
noncomputable def ex2ThreeNilpSemigroup : ThreeNilpSemigroup 5 :=
  let φ : Fin 5 ≃ ex2Semigroup := (Fintype.equivFinOfCardEq (by
    rw [card_presentationSemigroup, Fintype.card_fin]
    have hp : #ex2Partition.parts = 2 := by decide
    rw [hp] : Fintype.card ex2Semigroup = 5)).symm
  let S : Semigroup (Fin 5) := @Semigroup.mk (Fin 5) ⟨fun a b ↦ φ.symm (φ a * φ b)⟩
    fun a b c ↦ congrArg φ.symm (by
      change φ (φ.symm (φ a * φ b)) * φ c = φ a * φ (φ.symm (φ b * φ c))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_assoc])
  let eInv := @MulEquiv.mk ex2Semigroup (Fin 5) ThreeNilpExt.instSemigroupWithZero.toMul S.toMul
    φ.symm fun u v ↦ by
      change φ.symm (u * v) = φ.symm (φ (φ.symm u) * φ (φ.symm v))
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
  have h3 : IsThreeNilpotent ex2Semigroup := by
    rw [isThreeNilpotent_presentationSemigroup_iff_one_le_card]
    have hp : #ex2Partition.parts = 2 := by decide
    omega
  ⟨S, @IsThreeNilpotent.of_mulEquiv ex2Semigroup (Fin 5)
    ThreeNilpExt.instSemigroupWithZero.toSemigroup S eInv h3⟩

/-- **Example 2** (`\label{ex2}`, lines 372–376): `ex2Semigroup` is a $3$-nilpotent semigroup of
order `5` (`r = 2, k = 2`) with `x^2 = y^2 = 0` and `xy ≠ yx` (hence non-commutative) that is
self-dual (`ex2Semigroupᵐᵒᵖ ≃* ex2Semigroup`), witnessing both non-commutative self-duality and
that `twistPartition P = P` does not imply `P.IsSymm`. -/
theorem ex2_noncomm_selfDual_witness :
    #ex2Partition.parts = 2 ∧ IsThreeNilpotent ex2Semigroup ∧ Fintype.card ex2Semigroup = 5 ∧
      (ThreeNilpExt.gen (0 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 0 = 0 ∧
      (ThreeNilpExt.gen (1 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 1 = 0 ∧
      (ThreeNilpExt.gen (0 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 1 ≠
        (ThreeNilpExt.gen (1 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 0 ∧
      ¬ IsCommutative ex2Semigroup ∧ twistPartition ex2Partition = ex2Partition ∧
      ¬ ex2Partition.IsSymm ∧ Nonempty (ex2Semigroupᵐᵒᵖ ≃* ex2Semigroup) ∧
      ThreeNilpSemigroup.IsSelfDualClass (ThreeNilpSemigroup.isoMk ex2ThreeNilpSemigroup) ∧
      ¬ IsCommClass (ThreeNilpSemigroup.isoMk ex2ThreeNilpSemigroup) := by
  have hcard_p : #ex2Partition.parts = 2 := by decide
  have h3 : IsThreeNilpotent ex2Semigroup :=
    (isThreeNilpotent_presentationSemigroup_iff_one_le_card _).2 (by omega)
  have hcard_s : Fintype.card ex2Semigroup = 5 := by
    rw [card_presentationSemigroup, Fintype.card_fin, hcard_p]
  have h00 : (ThreeNilpExt.gen (0 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 0 = 0 :=
    gen_mul_gen_presentationSemigroup_of_notMem fun B hB ↦ by
      rcases Finset.mem_insert.1 hB with rfl | hB2
      · decide
      · rw [Finset.mem_singleton.1 hB2]; decide
  have h11 : (ThreeNilpExt.gen (1 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 1 = 0 :=
    gen_mul_gen_presentationSemigroup_of_notMem fun B hB ↦ by
      rcases Finset.mem_insert.1 hB with rfl | hB2
      · decide
      · rw [Finset.mem_singleton.1 hB2]; decide
  have h01_mem : ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ ex2Partition.parts :=
    Finset.mem_insert_self _ _
  have h10_mem : ({((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈ ex2Partition.parts :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne : (ThreeNilpExt.gen (0 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 1 ≠
      (ThreeNilpExt.gen (1 : Fin 2) : ex2Semigroup) * ThreeNilpExt.gen 0 := by
    rw [gen_mul_gen_presentationSemigroup_of_mem h01_mem (Finset.mem_singleton_self _),
      gen_mul_gen_presentationSemigroup_of_mem h10_mem (Finset.mem_singleton_self _)]
    intro h
    have hval : ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) = {(1, 0)} :=
      congrArg Subtype.val (ThreeNilpExt.prod_inj.1 h)
    exact absurd hval (by decide)
  have hnot_comm : ¬ IsCommutative ex2Semigroup := fun h ↦ hne (h _ _)
  have htwist : twistPartition ex2Partition = ex2Partition :=
    (twistPartition_eq_self_iff _).2 fun B hB ↦ by
      rcases Finset.mem_insert.1 hB with rfl | hB2
      · rw [Finset.image_singleton]; exact h10_mem
      · rw [Finset.mem_singleton.1 hB2, Finset.image_singleton]; exact h01_mem
  have hnot_symm : ¬ ex2Partition.IsSymm := fun h ↦
    hnot_comm ((isCommutative_presentationSemigroup_iff ex2Partition).2 h)
  have hself_dual := nonempty_mulEquiv_mulOpposite_of_twistPartition_eq_self htwist
  let φ : Fin 5 ≃ ex2Semigroup := (Fintype.equivFinOfCardEq hcard_s).symm
  let eFin := @MulEquiv.mk (Fin 5) ex2Semigroup ex2ThreeNilpSemigroup.1.toMul
    ThreeNilpExt.instSemigroupWithZero.toMul φ fun a b ↦ by
      change φ (φ.symm (φ a * φ b)) = φ a * φ b; exact φ.apply_symm_apply _
  have eOp := Classical.choice hself_dual
  have hsd_class :
      ThreeNilpSemigroup.IsSelfDualClass (ThreeNilpSemigroup.isoMk ex2ThreeNilpSemigroup) := by
    rw [ThreeNilpSemigroup.isSelfDualClass_mk_iff]
    refine ⟨@MulEquiv.mk (Fin 5) (Fin 5)
      (ThreeNilpSemigroup.dual ex2ThreeNilpSemigroup).1.toMul ex2ThreeNilpSemigroup.1.toMul
      (((φ.trans MulOpposite.opEquiv).trans eOp.toEquiv).trans φ.symm) fun a b ↦ ?_⟩
    have hba : φ (@Mul.mul (Fin 5) ex2ThreeNilpSemigroup.1.toMul b a) = φ b * φ a :=
      φ.apply_symm_apply _
    change φ.symm (eOp (MulOpposite.op (φ (@Mul.mul (Fin 5) ex2ThreeNilpSemigroup.1.toMul b a)))) =
      φ.symm (φ (φ.symm (eOp (MulOpposite.op (φ a)))) * φ (φ.symm (eOp (MulOpposite.op (φ b)))))
    rw [hba, MulOpposite.op_mul, map_mul eOp, φ.apply_symm_apply, φ.apply_symm_apply]
  have hnc_class :
      ¬ IsCommClass (ThreeNilpSemigroup.isoMk ex2ThreeNilpSemigroup) := by
    rw [isCommClass_mk, @isCommutative_mulEquiv_iff (Fin 5) ex2Semigroup
      ex2ThreeNilpSemigroup.1 ThreeNilpExt.instSemigroupWithZero.toSemigroup eFin]
    exact hnot_comm
  exact ⟨hcard_p, h3, hcard_s, h00, h11, hne, hnot_comm, htwist, hnot_symm, hself_dual,
    hsd_class, hnc_class⟩

end Examples

end Papers.arxiv_2411_00466

end
