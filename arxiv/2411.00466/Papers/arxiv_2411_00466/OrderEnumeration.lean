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

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Papers.arxiv_2411_00466.Representations

import Mathlib.Algebra.BigOperators.Field

/-!
# Order Enumeration, Free 3-Nilpotent Semigroups, and Inclusion-Exclusion Formulas

Section 2 of Igor Dolinka, D. G. FitzGerald, and James D. Mitchell,
*Semirigidity and the enumeration of nilpotent semigroups of index three* (`arXiv:2411.00466v1`,
lines 193–285), built on `Representations.lean` under standard Lean axioms.

## Main declarations

- **Example 0 (`\label{ex0}`)**: `freeThreeNilpotent`, `freeThreeNilpotent_def`,
  `isNilpotentOfClass_three_freeThreeNilpotent`, `isThreeNilpotent_freeThreeNilpotent_iff`,
  `card_freeThreeNilpotent`, `freeThreeNilpotent.lift`, `freeThreeNilpotent.lift_zero`,
  `freeThreeNilpotent.lift_gen`, `freeThreeNilpotent.map_zero_of_mulHom`,
  `freeThreeNilpotent.lift_unique`.
- **Lemma `\label{nppart}` and Lemma `\label{1}`**: `partialFinpartition_card_eq_stirlingSecond`,
  `presentation_order_threeNilpotent_and_card`, `card_presentation_order_eq`,
  `threeNilpSemigroup_card_eq`.
- **Rank-stratified Bell formulas**: `card_presentation_rank_eq_bell_sub_one`,
  `card_presentation_rank_eq_sum_stirlingSecond`.
- **Reduced rank bound, `\label{eq:tn}`, and Distler–Mitchell equivalence**: `rMin`, `rMin_def`,
  `one_le_rMin`, `sub_rMin_sub_one_le_sq`, `rMin_le_sub_two`, `stirlingSecond_eq_zero_of_lt_rMin`,
  `threeNilpSemigroup_t_eq_sum_from_rMin`, `t_eq_alternating_sum`, `t_eq_alternating_sum_rat`,
  `t_eq_distlerMitchell`.
- **Concrete Table 1 values (`n = 3..10`)**: `rMin_concrete_values`, `table1_concrete_values`.

## Source correspondence

- `\label{ex0}` (`Semirigid_rev1.tex`, lines 213–216): `freeThreeNilpotent` and its cardinality
  and universal property in the variety $\mathscr{V}_3$.
- `\label{nppart}` (`lines 220–233`): `partialFinpartition_card_eq_stirlingSecond`.
- `\label{1}` (`lines 237–244`): `presentation_order_threeNilpotent_and_card`,
  `card_presentation_order_eq`, `threeNilpSemigroup_card_eq`.
- Table 1 (`lines 246–264`): `table1_concrete_values` (all rows $n = 3, \dots, 10$).
- Rank-stratified Bell count (`lines 266–268`): `card_presentation_rank_eq_bell_sub_one`,
  `card_presentation_rank_eq_sum_stirlingSecond`.
- Minimum rank $r_0(n)$, `\label{eq:tn}`, and `[DM]` equivalence (`lines 270–283`): `rMin`,
  `t_eq_alternating_sum`, `t_eq_alternating_sum_rat`, `t_eq_distlerMitchell`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat
open Semigroup

/-! ### 1. Example 0: The Free 3-Nilpotent Semigroup of Rank `r` -/

section ExampleZero

/-- The free $3$-nilpotent semigroup $F_r$ of rank `r`, presented by the discrete identity
partition on `Fin r × Fin r`. -/
abbrev freeThreeNilpotent (r : ℕ) : Type :=
  presentationSemigroup
    (⊥ : Finpartition (Finset.univ : Finset (Fin r × Fin r))).toPartialFinpartition

/-- Unfolding identity for `freeThreeNilpotent`. -/
theorem freeThreeNilpotent_def (r : ℕ) :
    freeThreeNilpotent r = presentationSemigroup
      (⊥ : Finpartition (Finset.univ : Finset (Fin r × Fin r))).toPartialFinpartition := rfl

/-- For every `r : ℕ`, `freeThreeNilpotent r` belongs to the variety $\mathscr{V}_3$ of semigroups
satisfying $S^3 = 0$. -/
theorem isNilpotentOfClass_three_freeThreeNilpotent (r : ℕ) :
    IsNilpotentOfClass (freeThreeNilpotent r) 3 :=
  ⟨0, fun _ hw ↦ by
    rcases mem_setMulPow_three_iff.mp hw with ⟨a, b, c, rfl⟩
    exact ThreeNilpExt.mul_mul_eq_zero a b c⟩

/-- `freeThreeNilpotent r` is strictly $3$-nilpotent if and only if `1 ≤ r`. -/
theorem isThreeNilpotent_freeThreeNilpotent_iff (r : ℕ) :
    IsThreeNilpotent (freeThreeNilpotent r) ↔ 1 ≤ r := by
  rw [isThreeNilpotent_presentationSemigroup_iff, ← Finset.card_pos,
    Finpartition.toPartialFinpartition_parts, Finpartition.card_bot, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  exact ⟨fun h ↦ by
      by_contra hr
      obtain rfl : r = 0 := by omega
      exact Nat.lt_irrefl 0 h,
    fun hr ↦ Nat.mul_pos hr hr⟩

/-- The free $3$-nilpotent semigroup $F_r$ has cardinality `1 + r + r ^ 2`. -/
theorem card_freeThreeNilpotent (r : ℕ) :
    Fintype.card (freeThreeNilpotent r) = 1 + r + r ^ 2 := by
  rw [card_presentationSemigroup, Fintype.card_fin, Finpartition.toPartialFinpartition_parts,
    Finpartition.card_bot, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
  omega

private lemma mul_mul_eq_chooseZero_of_isNilpotentOfClass_three {S : Type*} [Semigroup S]
    (hS : IsNilpotentOfClass S 3) {z : S} (hz : IsZeroElem z) (a b c : S) : a * b * c = z := by
  rcases hS with ⟨w, hw⟩
  have hwz : w = z := IsZeroElem.unique (fun x ↦ by
    have hw3 : w ∈ setMulPow (Set.univ : Set S) 3 := by
      have hp := ppow_mem_setMulPow (Set.mem_univ w) 3
      rwa [hw (ppow w 3) hp] at hp
    exact ⟨hw _ ((isTwoSidedIdeal_setMulPow_univ 3).2 _ x hw3),
      hw _ ((isTwoSidedIdeal_setMulPow_univ 3).1 x _ hw3)⟩) hz
  exact (hw (a * b * c) (mem_setMulPow_three_iff.mpr ⟨a, b, c, rfl⟩)).trans hwz

/-- Universal property of `freeThreeNilpotent r` in the variety $\mathscr{V}_3$ of semigroups
satisfying $S^3 = 0$. -/
noncomputable def freeThreeNilpotent.lift {r : ℕ} {S : Type*} [Semigroup S]
    (hS : IsNilpotentOfClass S 3) (f : Fin r → S) : freeThreeNilpotent r →ₙ* S :=
  let z := hS.existsUnique_isZeroElem.exists.choose
  have hz : IsZeroElem z := hS.existsUnique_isZeroElem.exists.choose_spec
  { toFun := fun u ↦ match u.val with
      | none => z
      | some (Sum.inl x) => f x
      | some (Sum.inr B) =>
        let hB : ∃ p ∈ (Finset.univ : Finset (Fin r × Fin r)), {p} = B.1 :=
          Finpartition.mem_bot_iff.1 (by simpa only [Finpartition.toPartialFinpartition_parts]
            using B.2)
        f hB.choose.1 * f hB.choose.2
    map_mul' := fun u v ↦ by
      have h3 := mul_mul_eq_chooseZero_of_isNilpotentOfClass_three hS hz
      induction u using ThreeNilpExt.cases with
      | h0 => rw [zero_mul]; exact (hz _).1.symm
      | hgen x => induction v using ThreeNilpExt.cases with
        | h0 => rw [mul_zero]; exact (hz _).2.symm
        | hgen y =>
          have hmem : ({(x, y)} : Finset (Fin r × Fin r)) ∈ (⊥ : Finpartition
              (Finset.univ : Finset (Fin r × Fin r))).toPartialFinpartition.parts := by
            rw [Finpartition.toPartialFinpartition_parts, Finpartition.mem_bot_iff]
            exact ⟨(x, y), Finset.mem_univ _, rfl⟩
          rw [gen_mul_gen_presentationSemigroup_of_mem hmem (Finset.mem_singleton_self _)]
          dsimp only [ThreeNilpExt.val_prod, ThreeNilpExt.val_gen]
          have hsing : ∀ (h : ∃ p ∈ (Finset.univ : Finset (Fin r × Fin r)),
              {p} = ({(x, y)} : Finset (Fin r × Fin r))), h.choose = (x, y) := fun h ↦
            Finset.singleton_injective h.choose_spec.2
          rw [hsing]
        | hprod _ =>
          rw [ThreeNilpExt.mul_prod]
          dsimp only [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
          rw [← mul_assoc]
          exact (h3 _ _ _).symm
      | hprod _ =>
        rw [ThreeNilpExt.prod_mul]
        induction v using ThreeNilpExt.cases with
        | h0 => exact (hz _).2.symm
        | hgen _ =>
          dsimp only [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
          exact (h3 _ _ _).symm
        | hprod _ =>
          dsimp only [ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
          exact ((hz _).1.symm.trans (congrArg (· * _) (h3 _ _ _).symm)).trans (mul_assoc _ _ _) }

@[simp]
theorem freeThreeNilpotent.lift_zero {r : ℕ} {S : Type*} [Semigroup S]
    (hS : IsNilpotentOfClass S 3) (f : Fin r → S) :
    freeThreeNilpotent.lift hS f 0 = hS.existsUnique_isZeroElem.exists.choose := by
  delta freeThreeNilpotent.lift; rfl

@[simp]
theorem freeThreeNilpotent.lift_gen {r : ℕ} {S : Type*} [Semigroup S]
    (hS : IsNilpotentOfClass S 3) (f : Fin r → S) (x : Fin r) :
    freeThreeNilpotent.lift hS f (ThreeNilpExt.gen x) = f x := by
  delta freeThreeNilpotent.lift; rfl

/-- Every semigroup homomorphism out of `freeThreeNilpotent r` into a semigroup satisfying
$S^3 = 0$ automatically sends `0` to the unique absorbing zero of `S`. -/
theorem freeThreeNilpotent.map_zero_of_mulHom {r : ℕ} {S : Type*} [Semigroup S]
    (hS : IsNilpotentOfClass S 3) (g : freeThreeNilpotent r →ₙ* S) :
    g 0 = hS.existsUnique_isZeroElem.exists.choose := by
  have hz : IsZeroElem hS.existsUnique_isZeroElem.exists.choose :=
    hS.existsUnique_isZeroElem.exists.choose_spec
  have h0 : (0 : freeThreeNilpotent r) = 0 * 0 * 0 := by rw [zero_mul, zero_mul]
  rw [h0, map_mul, map_mul]
  exact mul_mul_eq_chooseZero_of_isNilpotentOfClass_three hS hz (g 0) (g 0) (g 0)

/-- Uniqueness of the universal homomorphism `freeThreeNilpotent.lift` in $\mathscr{V}_3$. -/
theorem freeThreeNilpotent.lift_unique {r : ℕ} {S : Type*} [Semigroup S]
    (hS : IsNilpotentOfClass S 3) (f : Fin r → S) (g : freeThreeNilpotent r →ₙ* S)
    (hggen : ∀ x : Fin r, g (ThreeNilpExt.gen x) = f x) : g = freeThreeNilpotent.lift hS f := by
  ext u
  induction u using ThreeNilpExt.cases with
  | h0 =>
    exact (freeThreeNilpotent.map_zero_of_mulHom hS g).trans
      (freeThreeNilpotent.lift_zero hS f).symm
  | hgen x => exact (hggen x).trans (freeThreeNilpotent.lift_gen hS f x).symm
  | hprod B =>
    have hB : ∃ p ∈ (Finset.univ : Finset (Fin r × Fin r)), {p} = B.1 :=
      Finpartition.mem_bot_iff.1
        (by simpa only [Finpartition.toPartialFinpartition_parts] using B.2)
    let p := hB.choose
    have hpB : p ∈ B.1 := hB.choose_spec.2 ▸ Finset.mem_singleton_self p
    rw [← gen_mul_gen_presentationSemigroup_of_mem B.2 hpB, map_mul, map_mul, hggen, hggen,
      freeThreeNilpotent.lift_gen, freeThreeNilpotent.lift_gen]

end ExampleZero

/-! ### 2. Partial Partitions, Order Enumeration, and Rank Bell Formulas -/

section OrderAndRankEnumeration

/-- The number of partial partitions of `Fin n` into `k` nonempty blocks equals
`(n + 1).stirlingSecond (k + 1)`. -/
theorem partialFinpartition_card_eq_stirlingSecond (n k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (Fin n)) | #P.parts = k} =
      (n + 1).stirlingSecond (k + 1) := by
  rw [PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]

/-- For `r ∈ Finset.Icc 1 (n - 2)` and `#P.parts = n - r - 1`, `presentationSemigroup P` is
$3$-nilpotent of order `n`. -/
theorem presentation_order_threeNilpotent_and_card {n r : ℕ} (hr : r ∈ Finset.Icc 1 (n - 2))
    (P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)))
    (hP : #P.parts = n - r - 1) :
    IsThreeNilpotent (presentationSemigroup P) ∧ Fintype.card (presentationSemigroup P) = n := by
  have hr_le := (Finset.mem_Icc.1 hr).2
  have hr1 := (Finset.mem_Icc.1 hr).1
  refine ⟨(isThreeNilpotent_presentationSemigroup_iff_one_le_card P).2 (by omega), ?_⟩
  rw [card_presentationSemigroup, Fintype.card_fin, hP]
  omega

/-- The number of $3$-nilpotent semigroups of order `n` up to presentation equals
`∑ r ∈ Finset.Icc 1 (n - 2), (r ^ 2 + 1).stirlingSecond (n - r)`. -/
theorem card_presentation_order_eq (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 (n - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          #P.parts = n - r - 1}) =
      ∑ r ∈ Finset.Icc 1 (n - 2), (r ^ 2 + 1).stirlingSecond (n - r) := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le := (Finset.mem_Icc.1 hr).2
  have hr1 := (Finset.mem_Icc.1 hr).1
  rw [PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, ← sq, show n - r - 1 + 1 = n - r by omega]

/-- The number `ThreeNilpSemigroup.t n` of $3$-nilpotent semigroup operations on `Fin n` equals
`∑ r ∈ Finset.Icc 1 (n - 2), (r ^ 2 + 1).stirlingSecond (n - r) * (n ! / r !)`. -/
theorem threeNilpSemigroup_card_eq (n : ℕ) :
    ThreeNilpSemigroup.t n =
      ∑ r ∈ Finset.Icc 1 (n - 2), (r ^ 2 + 1).stirlingSecond (n - r) * (n ! / r !) := by
  classical
  have e := (threeNilpSemigroupEquiv n).trans (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm
  rw [ThreeNilpSemigroup.t_def, Nat.card_congr e]
  refine card_threeNilpSemigroup_filter n (fun _ _ ↦ True)
    (fun r ↦ (r ^ 2 + 1).stirlingSecond (n - r)) fun r X hr hXr ↦ ?_
  have h1 := (Finset.mem_Icc.1 hr).1
  have h2 := (Finset.mem_Icc.1 hr).2
  have hfilt : #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
      True ∧ #P.parts = n - r - 1} =
      #{P : PartialFinpartition (Finset.univ : Finset (X × X)) | #P.parts = n - r - 1} := by simp
  rw [hfilt, PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_prod,
    Fintype.card_coe, hXr, ← sq, show n - r - 1 + 1 = n - r by omega]

/-- The number of $3$-nilpotent semigroups of rank `r` up to presentation equals
`(r ^ 2 + 1).bell - 1`. -/
theorem card_presentation_rank_eq_bell_sub_one (r : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        IsThreeNilpotent (presentationSemigroup P)} = (r ^ 2 + 1).bell - 1 := by
  have hcard : #(Finset.univ : Finset (Fin r × Fin r)) = r ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
  rw [← hcard, ← PartialFinpartition.card_filter_one_le_card_parts]
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isThreeNilpotent_presentationSemigroup_iff_one_le_card]

/-- The number of $3$-nilpotent semigroups of rank `r` up to presentation equals
`∑ k ∈ Finset.Icc 1 (r ^ 2), (r ^ 2 + 1).stirlingSecond (k + 1)`. -/
theorem card_presentation_rank_eq_sum_stirlingSecond (r : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        IsThreeNilpotent (presentationSemigroup P)} =
      ∑ k ∈ Finset.Icc 1 (r ^ 2), (r ^ 2 + 1).stirlingSecond (k + 1) := by
  have hcard : #(Finset.univ : Finset (Fin r × Fin r)) = r ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
  rw [← hcard, ← PartialFinpartition.card_filter_one_le_card_parts_eq_sum]
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isThreeNilpotent_presentationSemigroup_iff_one_le_card]

end OrderAndRankEnumeration

/-! ### 3. Minimum Rank Bound, Inclusion-Exclusion Formula, and Distler–Mitchell Equivalence -/

section LowerRankAndInclusionExclusion

/-- Minimum rank $r_0(n)$: the least $r \ge 1$ satisfying $n - r - 1 \le r^2$. -/
@[expose] def rMin (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n + 1)).filter fun r ↦ n - r - 1 ≤ r ^ 2).min'
    ⟨n + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.le_add_left 1 n, le_rfl⟩,
      by rw [Nat.sub_eq_zero_of_le (Nat.le_succ n)]; exact Nat.zero_le _⟩⟩

/-- Unfolding identity for `rMin`. -/
theorem rMin_def (n : ℕ) :
    rMin n = ((Finset.Icc 1 (n + 1)).filter fun r ↦ n - r - 1 ≤ r ^ 2).min'
      ⟨n + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.le_add_left 1 n, le_rfl⟩,
        by rw [Nat.sub_eq_zero_of_le (Nat.le_succ n)]; exact Nat.zero_le _⟩⟩ := rfl

/-- `1 ≤ rMin n` for every `n : ℕ`. -/
theorem one_le_rMin (n : ℕ) : 1 ≤ rMin n :=
  (Finset.mem_Icc.1 (Finset.mem_filter.1
    (Finset.min'_mem ((Finset.Icc 1 (n + 1)).filter fun r ↦ n - r - 1 ≤ r ^ 2) _)).1).1

/-- `rMin n` satisfies `n - rMin n - 1 ≤ rMin n ^ 2`. -/
theorem sub_rMin_sub_one_le_sq (n : ℕ) : n - rMin n - 1 ≤ rMin n ^ 2 :=
  (Finset.mem_filter.1
    (Finset.min'_mem ((Finset.Icc 1 (n + 1)).filter fun r ↦ n - r - 1 ≤ r ^ 2) _)).2

/-- For `3 ≤ n`, `rMin n ≤ n - 2`. -/
theorem rMin_le_sub_two {n : ℕ} (hn : 3 ≤ n) : rMin n ≤ n - 2 := by
  refine Finset.min'_le _ (n - 2)
    (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩)
  have h1 : n - (n - 2) - 1 = 1 := by omega
  have h2 : 1 ≤ (n - 2) ^ 2 := Nat.one_le_pow 2 (n - 2) (by omega)
  omega

/-- Every `r < rMin n` with `1 ≤ r` has `(r ^ 2 + 1).stirlingSecond (n - r) = 0`. -/
theorem stirlingSecond_eq_zero_of_lt_rMin {n r : ℕ} (hr1 : 1 ≤ r) (hrr : r < rMin n) :
    (r ^ 2 + 1).stirlingSecond (n - r) = 0 := by
  have hnot : r ∉ (Finset.Icc 1 (n + 1)).filter fun r ↦ n - r - 1 ≤ r ^ 2 := fun hmem ↦
    Nat.not_le_of_gt hrr (Finset.min'_le _ r hmem)
  have hr_le : rMin n ≤ n + 1 := (Finset.mem_Icc.1 (Finset.mem_filter.1
    (Finset.min'_mem ((Finset.Icc 1 (n + 1)).filter fun r ↦ n - r - 1 ≤ r ^ 2) _)).1).2
  have hle_n : r ≤ n + 1 := by omega
  simp only [Finset.mem_filter, Finset.mem_Icc, hr1, hle_n, and_self, true_and, not_le] at hnot
  exact Nat.stirlingSecond_eq_zero_of_lt (by omega)

/-- The identity count `ThreeNilpSemigroup.t n` restricts to `r ∈ Finset.Icc (rMin n) (n - 2)`. -/
theorem threeNilpSemigroup_t_eq_sum_from_rMin (n : ℕ) :
    ThreeNilpSemigroup.t n =
      ∑ r ∈ Finset.Icc (rMin n) (n - 2), (r ^ 2 + 1).stirlingSecond (n - r) * (n ! / r !) := by
  rw [threeNilpSemigroup_card_eq]
  symm
  refine Finset.sum_subset (fun r hr ↦ Finset.mem_Icc.2
    ⟨(one_le_rMin n).trans (Finset.mem_Icc.1 hr).1, (Finset.mem_Icc.1 hr).2⟩) fun r hr hnot ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hr hnot
  have hlt : r < rMin n := by
    by_contra hge
    exact Nat.lt_le_asymm (hnot (not_lt.1 hge)) hr.2
  rw [stirlingSecond_eq_zero_of_lt_rMin hr.1 hlt, zero_mul]

/-- Inclusion–exclusion formula in $\mathbb{Z}$ for `ThreeNilpSemigroup.t n`. -/
theorem t_eq_alternating_sum (n : ℕ) :
    (ThreeNilpSemigroup.t n : ℤ) = ∑ r ∈ Finset.Icc (rMin n) (n - 2), ((n ! / r ! : ℕ) : ℤ) *
      ((∑ j ∈ Finset.range (n - r + 1), (-1 : ℤ) ^ (n - r - j) * ((n - r).choose j : ℤ) *
        (j : ℤ) ^ (r ^ 2 + 1)) / ((n - r)! : ℤ)) := by
  rw [threeNilpSemigroup_t_eq_sum_from_rMin, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.cast_mul, mul_comm, ← Nat.factorial_mul_stirlingSecond_eq_alternating_sum (r ^ 2 + 1)
    (n - r), Nat.cast_mul,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (Nat.factorial_ne_zero _))]

/-- Inclusion–exclusion formula in $\mathbb{Q}$ for `ThreeNilpSemigroup.t n`. -/
theorem t_eq_alternating_sum_rat (n : ℕ) :
    (ThreeNilpSemigroup.t n : ℚ) = ∑ r ∈ Finset.Icc (rMin n) (n - 2),
      ((n ! / r ! : ℕ) : ℚ) * (1 / ((n - r)! : ℚ)) * ∑ j ∈ Finset.range (n - r + 1),
        (-1 : ℚ) ^ (n - r - j) * ((n - r).choose j : ℚ) * (j : ℚ) ^ (r ^ 2 + 1) := by
  rw [threeNilpSemigroup_t_eq_sum_from_rMin, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have halt : ((n - r)! : ℚ) * ((r ^ 2 + 1).stirlingSecond (n - r) : ℚ) =
      ∑ j ∈ Finset.range (n - r + 1), (-1 : ℚ) ^ (n - r - j) * ((n - r).choose j : ℚ) *
        (j : ℚ) ^ (r ^ 2 + 1) := by
    exact_mod_cast Nat.factorial_mul_stirlingSecond_eq_alternating_sum (r ^ 2 + 1) (n - r)
  have hfac : ((n - r)! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← halt, Nat.cast_mul, mul_assoc, one_div, inv_mul_cancel_left₀ hfac, mul_comm]

private lemma distlerMitchell_inner_eq (k m : ℕ) :
    ((k + 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ m =
      ∑ j ∈ Finset.range (k + 2), (-1 : ℤ) ^ (k + 1 - j) * ((k + 1).choose j : ℤ) *
        (j : ℤ) ^ (m + 1) := by
  rw [Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), mul_zero,
    add_zero, Finset.mul_sum, ← Finset.sum_range_reflect (fun i ↦ ((k + 1 : ℕ) : ℤ) *
      ((-1 : ℤ) ^ i * (k.choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ m)) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hch2z : ((k + 1 : ℕ) : ℤ) * (k.choose j : ℤ) =
      ((k + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k j
  rw [Nat.add_sub_cancel, show k + 1 - (k - j) = j + 1 by omega,
    show k + 1 - (j + 1) = k - j by omega, Nat.choose_symm hjk, pow_succ']
  calc ((k + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((j + 1 : ℕ) : ℤ) ^ m)
      = (-1 : ℤ) ^ (k - j) * (((k + 1 : ℕ) : ℤ) * (k.choose j : ℤ)) *
          ((j + 1 : ℕ) : ℤ) ^ m := by ring
    _ = (-1 : ℤ) ^ (k - j) * ((k + 1).choose (j + 1) : ℤ) *
          (((j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) ^ m) := by rw [hch2z]; ring

/-- Equivalence of the inclusion–exclusion formula for `ThreeNilpSemigroup.t n` with the
Distler–Mitchell formula. -/
theorem t_eq_distlerMitchell (n : ℕ) :
    (ThreeNilpSemigroup.t n : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n - 1 - rMin n), (n.choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((k + 1 - i : ℕ) : ℤ) ^ ((n - 1 - k) ^ 2) := by
  rw [threeNilpSemigroup_t_eq_sum_from_rMin, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun k _ ↦ n - 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun r hr ↦ ?_) (fun k hk ↦ ?_)
  · obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk
    have := one_le_rMin n
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk₁
    obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk₂
    have := one_le_rMin n
    omega
  · obtain ⟨_, _⟩ := Finset.mem_Icc.1 hr
    have := one_le_rMin n
    exact ⟨n - 1 - r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · obtain ⟨_, _⟩ := Finset.mem_Icc.1 hk
    have := one_le_rMin n
    have hnr_eq : n - (n - 1 - k) = k + 1 := by omega
    have hdiv : n ! / (n - 1 - k)! = n.choose (k + 1) * (k + 1)! := by
      refine Nat.div_eq_of_eq_mul_left (Nat.factorial_pos _) ?_
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n)
      rw [show n - (k + 1) = n - 1 - k by omega] at hch
      linarith
    rw [mul_assoc, distlerMitchell_inner_eq k ((n - 1 - k) ^ 2),
      ← Nat.factorial_mul_stirlingSecond_eq_alternating_sum ((n - 1 - k) ^ 2 + 1) (k + 1),
      Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, ← hdiv, hnr_eq, Nat.cast_mul, mul_comm]

end LowerRankAndInclusionExclusion

/-! ### 4. Concrete Enumeration Values for Orders `3` through `10` -/

section ConcreteTables

private def altTerm (m k j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ m

private def altSumList (m k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => altSumList m k n + altTerm m k n

private lemma sum_range_eq_altSumList (m k n : ℕ) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ m =
      altSumList m k n := by
  induction n with
  | zero => simp [altSumList]
  | succ n ih => rw [Finset.sum_range_succ, ih, altSumList, altTerm]

private def stirlingAlt (m k : ℕ) : ℕ :=
  if m < k then 0 else (altSumList m k (k + 1)).toNat / k !

private lemma stirlingSecond_eq_stirlingAlt (m k : ℕ) :
    m.stirlingSecond k = stirlingAlt m k := by
  rw [stirlingAlt]
  split_ifs with hmk
  · exact Nat.stirlingSecond_eq_zero_of_lt hmk
  · have h := Nat.factorial_mul_stirlingSecond_eq_alternating_sum m k
    rw [sum_range_eq_altSumList] at h
    have hnat : k ! * m.stirlingSecond k = (altSumList m k (k + 1)).toNat := by
      rw [← h, Int.toNat_natCast]
    rw [← hnat, Nat.mul_div_right _ (Nat.factorial_pos k)]

private def sumIccLoop (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => sumIccLoop f lo len + f (lo + len)

private lemma sum_Icc_eq_sumIccLoop (f : ℕ → ℕ) (lo hi : ℕ) :
    ∑ r ∈ Finset.Icc lo hi, f r = sumIccLoop f lo (hi + 1 - lo) := by
  have hmem : Finset.Icc lo hi = (Finset.range (hi + 1 - lo)).image (fun i ↦ lo + i) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - lo, by omega, by omega⟩, fun ⟨i, hi1, hi2⟩ ↦ by omega⟩
  rw [hmem, Finset.sum_image (fun i _ j _ h ↦ Nat.add_left_cancel h)]
  induction (hi + 1 - lo) with
  | zero => simp [sumIccLoop]
  | succ len ih => rw [Finset.sum_range_succ, ih, sumIccLoop]

private lemma rMin_eq_of_witness {n r₀ : ℕ} (hr1 : 1 ≤ r₀) (hrle : r₀ ≤ n + 1)
    (hsq : n - r₀ - 1 ≤ r₀ ^ 2) (hmin : ∀ r ∈ Finset.Icc 1 r₀, r < r₀ → ¬ n - r - 1 ≤ r ^ 2) :
    rMin n = r₀ := by
  rw [rMin_def]
  refine (Finset.min'_eq_iff _ _ _).2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, hrle⟩, hsq⟩, fun r hr ↦ ?_⟩
  have hmem := Finset.mem_filter.1 hr
  have h1 := (Finset.mem_Icc.1 hmem.1).1
  by_contra hlt
  exact hmin r (Finset.mem_Icc.2 ⟨h1, by omega⟩) (Nat.lt_of_not_le hlt) hmem.2

/-- Exact values of the minimum rank `rMin n` for `n = 3, ..., 10`. -/
theorem rMin_concrete_values :
    rMin 3 = 1 ∧ rMin 4 = 2 ∧ rMin 5 = 2 ∧ rMin 6 = 2 ∧
    rMin 7 = 2 ∧ rMin 8 = 3 ∧ rMin 9 = 3 ∧ rMin 10 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact rMin_eq_of_witness (by decide) (by decide) (by decide) (by decide)

/-- Exact enumeration counts up to identity and up to presentation for orders `3` through `10`. -/
theorem table1_concrete_values :
    ThreeNilpSemigroup.t 3 = 6 ∧
    ThreeNilpSemigroup.t 4 = 180 ∧
    ThreeNilpSemigroup.t 5 = 11720 ∧
    ThreeNilpSemigroup.t 6 = 3089250 ∧
    ThreeNilpSemigroup.t 7 = 5944080072 ∧
    ThreeNilpSemigroup.t 8 = 147348275209800 ∧
    ThreeNilpSemigroup.t 9 = 38430603831264883632 ∧
    ThreeNilpSemigroup.t 10 = 90116197775746464859791750 ∧
    (∑ r ∈ Finset.Icc 1 (3 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 3 - r - 1}) = 1 ∧
    (∑ r ∈ Finset.Icc 1 (4 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 4 - r - 1}) = 15 ∧
    (∑ r ∈ Finset.Icc 1 (5 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 5 - r - 1}) = 536 ∧
    (∑ r ∈ Finset.Icc 1 (6 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 6 - r - 1}) = 74875 ∧
    (∑ r ∈ Finset.Icc 1 (7 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 7 - r - 1}) = 55046362 ∧
    (∑ r ∈ Finset.Icc 1 (8 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 8 - r - 1}) = 493024606840 ∧
    (∑ r ∈ Finset.Icc 1 (9 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 9 - r - 1}) = 75797430892164879 ∧
    (∑ r ∈ Finset.Icc 1 (10 - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        #P.parts = 10 - r - 1}) = 120455109059841172414778 := by
  simp only [threeNilpSemigroup_card_eq, card_presentation_order_eq]
  simp only [stirlingSecond_eq_stirlingAlt, sum_Icc_eq_sumIccLoop]
  decide

end ConcreteTables

end Papers.arxiv_2411_00466

end
