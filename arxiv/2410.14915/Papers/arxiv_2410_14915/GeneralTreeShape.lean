module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe E. Shiff, Noah A. Rosenberg,
   "Enumeration of rooted binary perfect phylogenies", arXiv:2410.14915 (v1),
   https://arxiv.org/abs/2410.14915v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14915.LeafCountEnumeration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# General Tree Shape and Caterpillar Recurrences (§5.1–§5.2)

This module formalizes the general unlabeled tree shape recurrence (`Proposition 15`,
, eq. , §5.2) and the caterpillar
recurrence and iterated floor sum (`Proposition 11`, , eqs.
 and , §5.1) from Chloe E. Shiff and Noah A.
Rosenberg, *"Enumeration of rooted binary perfect phylogenies"* (`arXiv:2410.14915v1`).

## Main declarations

- `N_of_lt`, `N_zero_left`, `N_unlabeledLeaf` (`Proposition 15(i)`): base cases for $N_{s,T}$.
- `two_mul_N_unlabeledBranch_self`, `N_unlabeledBranch_ne`, `N_branch_rec` (`Proposition 15(ii)`,
  eq. ): exact subtree sample-size split recurrences for
  arbitrary unlabeled binary tree shapes $T = (T_\ell, T_r)$.
- `eq_caterpillarShape_two`, `gLeaf_two_eq_bLeaf_two`, `gLeaf_two_right_nat`, `gLeaf_two_right`
  (`Proposition 11(i)`): $g_{s,2} = \lfloor s / 2 \rfloor$.
- `gLeaf_succ_rec` (eq. ): $g_{s,n+1} = \sum_{i=n}^{s-1} g_{i,n}$.
- `caterpillarIterSum` and `gLeaf_eq_iterSum` (`Proposition 11(ii)`, eq.
  ): iterated floor-sum representation of $g_{s,n}$.

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 5.1 (, eqs. , ):
    `gLeaf_two_right`, `gLeaf_succ_rec`, `caterpillarIterSum`, `gLeaf_eq_iterSum`.
  - Section 5.2 (, eq. ):
    `N_unlabeledLeaf`, `two_mul_N_unlabeledBranch_self`, `N_unlabeledBranch_ne`, `N_branch_rec`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2410_14915

/-! ### 1. General Tree Shape Recurrence (`Proposition 15`, ) -/

/-- When `s < T.numLeaves`, no perfect phylogeny of sample size `s` has shape `T`. -/
theorem N_of_lt {s : ℕ} {T : UnlabeledTree} (h : s < T.numLeaves) : N s T = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun P ↦ ?_⟩
  have h1 := P.1.numLeaves_le_sampleSize
  have h2 := P.1.numLeaves_shape
  have h3 : P.1.shape = T := P.2.2
  rw [h3] at h2
  omega

@[simp]
theorem N_zero_left (T : UnlabeledTree) : N 0 T = 0 :=
  N_of_lt (by have := T.numLeaves_pos; omega)

/-- `Proposition 15(i)`: for the single-leaf unlabeled tree and
`s ≥ 1`, there is a unique perfect phylogeny (`N s unlabeledLeaf = 1`). -/
theorem N_unlabeledLeaf {s : ℕ} (hs : 1 ≤ s) : N s unlabeledLeaf = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨trivialPhylogeny ⟨s, hs⟩, ⟨rfl, rfl⟩⟩, fun ⟨P, hsP, hsh⟩ ↦ Subtype.ext ?_⟩
  have h1 : P.numLeaves = 1 := by
    rw [← P.numLeaves_shape, hsh, UnlabeledTree.numLeaves_unlabeledLeaf]
  obtain ⟨a, rfl⟩ := PerfectPhylogeny.numLeaves_eq_one_iff.mp h1
  simp only [PerfectPhylogeny.sampleSize_trivialPhylogeny] at hsP
  exact congrArg trivialPhylogeny (PNat.coe_injective hsP)

private def shapePhylogenyLeEquiv (s : ℕ) :
    {P : PerfectPhylogeny // P.sampleSize ≤ s} ≃
      Σ k : Finset.Icc 1 s, {P : PerfectPhylogeny // P.sampleSize = k.1} where
  toFun P := ⟨⟨P.1.sampleSize, Finset.mem_Icc.mpr ⟨P.1.sampleSize_pos, P.2⟩⟩, ⟨P.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact (Finset.mem_Icc.mp p.1.2).2⟩
  left_inv _ := rfl
  right_inv | ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl

private instance instFintypeShapePhylogenyLe (s : ℕ) :
    Fintype {P : PerfectPhylogeny // P.sampleSize ≤ s} :=
  Fintype.ofEquiv _ (shapePhylogenyLeEquiv s).symm

private def restrictShapeLe (s : ℕ) (hs : 1 ≤ s) (Q : PerfectPhylogeny) :
    {R : PerfectPhylogeny // R.sampleSize ≤ s} :=
  if hQ : Q.sampleSize ≤ s then ⟨Q, hQ⟩ else ⟨trivialPhylogeny 1, by simp; omega⟩

private lemma restrictShapeLe_val {s : ℕ} (hs : 1 ≤ s) {Q : PerfectPhylogeny}
    (hQ : Q.sampleSize ≤ s) :
    (restrictShapeLe s hs Q).1 = Q := by
  simp [restrictShapeLe, hQ]

private def branchShapePred (s : ℕ) (T₁ T₂ : UnlabeledTree)
    (p : Sym2 {Q : PerfectPhylogeny // Q.sampleSize ≤ s}) : Prop :=
  sym2SampleSize (p.map Subtype.val) = s ∧ sym2Shape (p.map Subtype.val) = s(T₁, T₂)

private instance instDecidableBranchShapePred (s : ℕ) (T₁ T₂ : UnlabeledTree) :
    DecidablePred (branchShapePred s T₁ T₂) := fun p ↦
  inferInstanceAs (Decidable
    (sym2SampleSize (p.map Subtype.val) = s ∧ sym2Shape (p.map Subtype.val) = s(T₁, T₂)))

private lemma branchShapePred_map_restrict {s : ℕ} (hs : 1 ≤ s) (T₁ T₂ : UnlabeledTree)
    (p : Sym2 PerfectPhylogeny) (hS : sym2SampleSize p = s) (hT : sym2Shape p = s(T₁, T₂)) :
    branchShapePred s T₁ T₂ (p.map (restrictShapeLe s hs)) := by
  induction p using Sym2.ind with
  | _ Q₁ Q₂ =>
    change Q₁.sampleSize + Q₂.sampleSize = s at hS
    change s(Q₁.shape, Q₂.shape) = s(T₁, T₂) at hT
    change (restrictShapeLe s hs Q₁).1.sampleSize +
        (restrictShapeLe s hs Q₂).1.sampleSize = s ∧
      s((restrictShapeLe s hs Q₁).1.shape, (restrictShapeLe s hs Q₂).1.shape) = s(T₁, T₂)
    rw [restrictShapeLe_val hs (by omega), restrictShapeLe_val hs (by omega)]
    exact ⟨hS, hT⟩

private lemma map_val_map_restrictShape {s : ℕ} (hs : 1 ≤ s)
    (p : Sym2 PerfectPhylogeny) (hS : sym2SampleSize p = s) :
    (p.map (restrictShapeLe s hs)).map Subtype.val = p := by
  induction p using Sym2.ind with
  | _ Q₁ Q₂ =>
    change Q₁.sampleSize + Q₂.sampleSize = s at hS
    change s((restrictShapeLe s hs Q₁).1, (restrictShapeLe s hs Q₂).1) = s(Q₁, Q₂)
    rw [restrictShapeLe_val hs (by omega), restrictShapeLe_val hs (by omega)]

private lemma sym2Shape_nonTrivial_eq {P : PerfectPhylogeny} (hP : 2 ≤ P.numLeaves)
    {T₁ T₂ : UnlabeledTree} (hsh : P.shape = unlabeledBranch T₁ T₂) :
    sym2Shape (nonTrivialPhylogenyEquivSym2 ⟨P, hP⟩) = s(T₁, T₂) := by
  rw [sym2Shape_nonTrivialPhylogenyEquivSym2]
  have hsub : (⟨P.shape, by simpa using hP⟩ : {T : UnlabeledTree // 2 ≤ T.numLeaves}) =
      nonLeafUnlabeledEquivSym2.symm s(T₁, T₂) :=
    Subtype.ext hsh
  rw [hsub, Equiv.apply_symm_apply]

private lemma shape_eq_of_sym2Shape {q : {P : PerfectPhylogeny // 2 ≤ P.numLeaves}}
    {T₁ T₂ : UnlabeledTree} (hsh : sym2Shape (nonTrivialPhylogenyEquivSym2 q) = s(T₁, T₂)) :
    q.1.shape = unlabeledBranch T₁ T₂ := by
  rw [sym2Shape_nonTrivialPhylogenyEquivSym2] at hsh
  have hsub := congrArg nonLeafUnlabeledEquivSym2.symm hsh
  rw [Equiv.symm_apply_apply] at hsub
  exact congrArg Subtype.val hsub

private def branchEquivSym2 {s : ℕ} {T₁ T₂ : UnlabeledTree}
    (hs : T₁.numLeaves + T₂.numLeaves ≤ s) :
    {P : PerfectPhylogeny // P.sampleSize = s ∧ P.shape = unlabeledBranch T₁ T₂} ≃
      {p : Sym2 {Q : PerfectPhylogeny // Q.sampleSize ≤ s} // branchShapePred s T₁ T₂ p} where
  toFun := fun ⟨P, hsP, hsh⟩ ↦
    have h1 := T₁.numLeaves_pos
    have h2 := T₂.numLeaves_pos
    have hP2 : 2 ≤ P.numLeaves := by
      rw [← P.numLeaves_shape, hsh, UnlabeledTree.numLeaves_unlabeledBranch]
      omega
    let p := nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩
    have hS : sym2SampleSize p = s :=
      (sym2SampleSize_nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩).trans hsP
    have hT : sym2Shape p = s(T₁, T₂) := sym2Shape_nonTrivial_eq hP2 hsh
    ⟨p.map (restrictShapeLe s (by omega)),
      branchShapePred_map_restrict (by omega) T₁ T₂ p hS hT⟩
  invFun := fun ⟨p, hsP, hsh⟩ ↦
    let q := nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val)
    ⟨q.1,
      (sym2SampleSize_nonTrivialPhylogenyEquivSym2 q).symm.trans (by simpa [q] using hsP), by
      have hq : nonTrivialPhylogenyEquivSym2 q = p.map Subtype.val :=
        Equiv.apply_symm_apply nonTrivialPhylogenyEquivSym2 (p.map Subtype.val)
      have hsh' : sym2Shape (nonTrivialPhylogenyEquivSym2 q) = s(T₁, T₂) :=
        (congrArg sym2Shape hq).trans hsh
      exact shape_eq_of_sym2Shape hsh'⟩
  left_inv := fun ⟨P, hsP, hsh⟩ ↦ Subtype.ext <| by
    have h1 := T₁.numLeaves_pos
    have h2 := T₂.numLeaves_pos
    have hP2 : 2 ≤ P.numLeaves := by
      rw [← P.numLeaves_shape, hsh, UnlabeledTree.numLeaves_unlabeledBranch]
      omega
    let p := nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩
    have hS : sym2SampleSize p = s :=
      (sym2SampleSize_nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩).trans hsP
    dsimp only
    rw [map_val_map_restrictShape (by omega) p hS, Equiv.symm_apply_apply]
  right_inv := fun ⟨p, hsP, hsh⟩ ↦ Subtype.ext <|
    sym2_map_injective Subtype.val_injective <| by
      have h1 := T₁.numLeaves_pos
      have h2 := T₂.numLeaves_pos
      let q := nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val)
      have hq : nonTrivialPhylogenyEquivSym2 q = p.map Subtype.val :=
        Equiv.apply_symm_apply nonTrivialPhylogenyEquivSym2 (p.map Subtype.val)
      change ((nonTrivialPhylogenyEquivSym2 q).map (restrictShapeLe s (by omega))).map
        Subtype.val = p.map Subtype.val
      rw [hq]
      induction p using Sym2.ind with
      | _ Q₁ Q₂ =>
        change s((restrictShapeLe s (by omega) Q₁.1).1,
          (restrictShapeLe s (by omega) Q₂.1).1) = s(Q₁.1, Q₂.1)
        rw [restrictShapeLe_val (by omega) Q₁.2, restrictShapeLe_val (by omega) Q₂.2]

private lemma card_ordered_branch_pairs (s : ℕ) (T₁ T₂ : UnlabeledTree) :
    Fintype.card {q : {Q : PerfectPhylogeny // Q.sampleSize ≤ s} ×
        {Q : PerfectPhylogeny // Q.sampleSize ≤ s} //
        q.1.1.sampleSize + q.2.1.sampleSize = s ∧ q.1.1.shape = T₁ ∧ q.2.1.shape = T₂} =
      ∑ i ∈ Finset.Icc T₁.numLeaves (s - T₂.numLeaves), N i T₁ * N (s - i) T₂ := by
  let instF : Fintype {i : ℕ // i ∈ Finset.Icc T₁.numLeaves (s - T₂.numLeaves)} :=
    Fintype.subtype (Finset.Icc T₁.numLeaves (s - T₂.numLeaves)) fun _ ↦ Iff.rfl
  have heq :
      {q : {Q : PerfectPhylogeny // Q.sampleSize ≤ s} ×
          {Q : PerfectPhylogeny // Q.sampleSize ≤ s} //
          q.1.1.sampleSize + q.2.1.sampleSize = s ∧ q.1.1.shape = T₁ ∧ q.2.1.shape = T₂} ≃
        Σ i : {i : ℕ // i ∈ Finset.Icc T₁.numLeaves (s - T₂.numLeaves)},
          {P : PerfectPhylogeny // P.sampleSize = i.1 ∧ P.shape = T₁} ×
          {P : PerfectPhylogeny // P.sampleSize = s - i.1 ∧ P.shape = T₂} :=
    { toFun := fun ⟨⟨⟨Q₁, _⟩, ⟨Q₂, _⟩⟩, hsSum, h1, h2⟩ ↦
        have hsSum' : Q₁.sampleSize + Q₂.sampleSize = s := hsSum
        have hL1 : T₁.numLeaves ≤ Q₁.sampleSize := by
          rw [← h1, Q₁.numLeaves_shape]; exact Q₁.numLeaves_le_sampleSize
        have hL2 : T₂.numLeaves ≤ Q₂.sampleSize := by
          rw [← h2, Q₂.numLeaves_shape]; exact Q₂.numLeaves_le_sampleSize
        have hi : Q₁.sampleSize ∈ Finset.Icc T₁.numLeaves (s - T₂.numLeaves) :=
          Finset.mem_Icc.mpr ⟨hL1, by omega⟩
        ⟨⟨Q₁.sampleSize, hi⟩, ⟨⟨Q₁, rfl, h1⟩, ⟨Q₂, by dsimp only; omega, h2⟩⟩⟩
      invFun := fun ⟨⟨i, hi⟩, ⟨⟨Q₁, hs₁, h1⟩, ⟨Q₂, hs₂, h2⟩⟩⟩ ↦
        have hi' := Finset.mem_Icc.mp hi
        have h1i : T₁.numLeaves ≤ i := hi'.1
        have h2i : i ≤ s - T₂.numLeaves := hi'.2
        have hL2 := T₂.numLeaves_pos
        have h1s : Q₁.sampleSize = i := hs₁
        have h2s : Q₂.sampleSize = s - i := hs₂
        ⟨⟨⟨Q₁, by omega⟩, ⟨Q₂, by omega⟩⟩, ⟨by dsimp only; omega, h1, h2⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨i, hi⟩, ⟨⟨Q₁, hs₁, h1⟩, ⟨Q₂, hs₂, h2⟩⟩⟩ ↦ by
        obtain rfl : Q₁.sampleSize = i := hs₁
        rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma,
    ← Finset.sum_attach (Finset.Icc T₁.numLeaves (s - T₂.numLeaves))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_prod]
  rfl

/-- `Proposition 15(ii)`, symmetric child-shape case
($T_\ell = T_r$): for any unlabeled tree `T₁` and sample size `s ≥ 2 * T₁.numLeaves`,
`2 * N s (unlabeledBranch T₁ T₁) = (∑ i ∈ Icc T₁.numLeaves (s - T₁.numLeaves),
N i T₁ * N (s - i) T₁) + if Even s then N (s / 2) T₁ else 0`. -/
theorem two_mul_N_unlabeledBranch_self {s : ℕ} {T₁ : UnlabeledTree}
    (hs : T₁.numLeaves + T₁.numLeaves ≤ s) :
    2 * N s (unlabeledBranch T₁ T₁) =
      (∑ i ∈ Finset.Icc T₁.numLeaves (s - T₁.numLeaves), N i T₁ * N (s - i) T₁) +
        if Even s then N (s / 2) T₁ else 0 := by
  let S := {Q : PerfectPhylogeny // Q.sampleSize ≤ s}
  rw [N_def, Fintype.card_congr (branchEquivSym2 hs),
    two_mul_card_sym2_subtype (branchShapePred s T₁ T₁)]
  have hpairEquiv :
      {q : S × S // branchShapePred s T₁ T₁ s(q.1, q.2)} ≃
        {q : S × S //
          q.1.1.sampleSize + q.2.1.sampleSize = s ∧ q.1.1.shape = T₁ ∧ q.2.1.shape = T₁} :=
    { toFun := fun ⟨⟨Q₁, Q₂⟩, hsSum, hsh⟩ ↦
        have h12 : (Q₁.1.shape = T₁ ∧ Q₂.1.shape = T₁) ∨ (Q₁.1.shape = T₁ ∧ Q₂.1.shape = T₁) :=
          Sym2.eq_iff.mp hsh
        ⟨⟨Q₁, Q₂⟩, hsSum, by tauto, by tauto⟩
      invFun := fun ⟨⟨Q₁, Q₂⟩, hsSum, h1, h2⟩ ↦
        ⟨⟨Q₁, Q₂⟩, hsSum, Sym2.eq_iff.mpr (.inl ⟨h1, h2⟩)⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ ↦ rfl }
  have hpairCard :
      Fintype.card {q : S × S // branchShapePred s T₁ T₁ s(q.1, q.2)} =
        ∑ i ∈ Finset.Icc T₁.numLeaves (s - T₁.numLeaves), N i T₁ * N (s - i) T₁ :=
    (Fintype.card_congr hpairEquiv).trans (card_ordered_branch_pairs s T₁ T₁)
  have hdiagCard :
      Fintype.card {a : S // branchShapePred s T₁ T₁ s(a, a)} =
        if Even s then N (s / 2) T₁ else 0 := by
    by_cases hev : Even s
    · obtain ⟨k, rfl⟩ := hev
      have hev2 : Even (k + k) := ⟨k, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h), show (k + k) / 2 = k by omega]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨Q, _⟩, hsSum, hsh⟩ ↦
            have h12 : (Q.shape = T₁ ∧ Q.shape = T₁) ∨ (Q.shape = T₁ ∧ Q.shape = T₁) :=
              Sym2.eq_iff.mp hsh
            ⟨Q, by change Q.sampleSize + Q.sampleSize = k + k at hsSum; omega, by tauto⟩
          invFun := fun ⟨Q, hsQ, hsh⟩ ↦ ⟨⟨Q, by omega⟩,
            by change Q.sampleSize + Q.sampleSize = k + k; omega,
            Sym2.eq_iff.mpr (.inl ⟨hsh, hsh⟩)⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨Q, _⟩, hsSum, _⟩ ↦ hev ?_⟩
      change Q.sampleSize + Q.sampleSize = s at hsSum
      exact ⟨Q.sampleSize, hsSum.symm⟩
  rw [hpairCard, hdiagCard]

/-- `Proposition 15(ii)`, distinct child-shape case
($T_\ell \neq T_r$): for `T₁ ≠ T₂` and `s ≥ T₁.numLeaves + T₂.numLeaves`,
`N s (unlabeledBranch T₁ T₂) = ∑ i ∈ Icc T₁.numLeaves (s - T₂.numLeaves), N i T₁ * N (s - i) T₂`.
-/
theorem N_unlabeledBranch_ne {s : ℕ} {T₁ T₂ : UnlabeledTree} (hne : T₁ ≠ T₂)
    (hs : T₁.numLeaves + T₂.numLeaves ≤ s) :
    N s (unlabeledBranch T₁ T₂) =
      ∑ i ∈ Finset.Icc T₁.numLeaves (s - T₂.numLeaves), N i T₁ * N (s - i) T₂ := by
  let S := {Q : PerfectPhylogeny // Q.sampleSize ≤ s}
  have h2 : 2 * N s (unlabeledBranch T₁ T₂) =
      Fintype.card {q : S × S // branchShapePred s T₁ T₂ s(q.1, q.2)} +
      Fintype.card {a : S // branchShapePred s T₁ T₂ s(a, a)} := by
    rw [N_def, Fintype.card_congr (branchEquivSym2 hs),
      two_mul_card_sym2_subtype (branchShapePred s T₁ T₂)]
  have hdiag : Fintype.card {a : S // branchShapePred s T₁ T₂ s(a, a)} = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨Q, _⟩, _, hsh⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp hsh with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact hne (h1.symm.trans h2')
    · exact hne (h2'.symm.trans h1)
  have hsplit :
      {q : S × S // branchShapePred s T₁ T₂ s(q.1, q.2)} ≃
        {q : S × S //
          q.1.1.sampleSize + q.2.1.sampleSize = s ∧ q.1.1.shape = T₁ ∧ q.2.1.shape = T₂} ⊕
        {q : S × S //
          q.1.1.sampleSize + q.2.1.sampleSize = s ∧ q.1.1.shape = T₂ ∧ q.2.1.shape = T₁} :=
    { toFun := fun ⟨⟨Q₁, Q₂⟩, hsSum, hsh⟩ ↦
        if h1 : Q₁.1.shape = T₁ then
          Sum.inl ⟨⟨Q₁, Q₂⟩, hsSum, h1, by
            rcases Sym2.eq_iff.mp hsh with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact h2'
            · exact absurd (h1.symm.trans h1') hne⟩
        else
          Sum.inr ⟨⟨Q₁, Q₂⟩, hsSum,
            by rcases Sym2.eq_iff.mp hsh with ⟨h1', _⟩ | ⟨h1', _⟩
               · exact absurd h1' h1
               · exact h1',
            by rcases Sym2.eq_iff.mp hsh with ⟨h1', _⟩ | ⟨_, h2'⟩
               · exact absurd h1' h1
               · exact h2'⟩
      invFun := fun x ↦ match x with
        | Sum.inl ⟨⟨Q₁, Q₂⟩, hsSum, h1, h2'⟩ =>
          ⟨⟨Q₁, Q₂⟩, hsSum, Sym2.eq_iff.mpr (.inl ⟨h1, h2'⟩)⟩
        | Sum.inr ⟨⟨Q₁, Q₂⟩, hsSum, h1, h2'⟩ =>
          ⟨⟨Q₁, Q₂⟩, hsSum, Sym2.eq_iff.mpr (.inr ⟨h1, h2'⟩)⟩
      left_inv := fun ⟨⟨Q₁, Q₂⟩, hsSum, hsh⟩ ↦ by
        by_cases h1 : Q₁.1.shape = T₁ <;> simp [h1]
      right_inv := fun x ↦ match x with
        | Sum.inl ⟨⟨Q₁, Q₂⟩, hsSum, h1, h2'⟩ => by simp [h1]
        | Sum.inr ⟨⟨Q₁, Q₂⟩, hsSum, h1, h2'⟩ => by simp [hne.symm, h1] }
  have hrev :
      (∑ i ∈ Finset.Icc T₂.numLeaves (s - T₁.numLeaves), N i T₂ * N (s - i) T₁) =
        ∑ i ∈ Finset.Icc T₁.numLeaves (s - T₂.numLeaves), N i T₁ * N (s - i) T₂ := by
    refine Finset.sum_bij (fun i _ ↦ s - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [show s - (s - i) = i by omega, mul_comm]
  rw [Fintype.card_congr hsplit, Fintype.card_sum, card_ordered_branch_pairs,
    card_ordered_branch_pairs, hrev, hdiag, add_zero] at h2
  omega

/-- Unified recurrence for `N s (unlabeledBranch T₁ T₂)` (`Proposition 15(ii)`, eq.
) valid for all unlabeled trees `T₁, T₂` and
`s ≥ T₁.numLeaves + T₂.numLeaves`. -/
theorem N_branch_rec {s : ℕ} {T₁ T₂ : UnlabeledTree}
    (hs : T₁.numLeaves + T₂.numLeaves ≤ s) :
    (N s (unlabeledBranch T₁ T₂) : ℚ) =
      if T₁ = T₂ then
        (1 / 2 : ℚ) * (∑ i ∈ Finset.Icc T₁.numLeaves (s - T₁.numLeaves),
          (N i T₁ : ℚ) * (N (s - i) T₁ : ℚ)) +
          if Even s then (1 / 2 : ℚ) * (N (s / 2) T₁ : ℚ) else 0
      else
        ∑ i ∈ Finset.Icc T₁.numLeaves (s - T₂.numLeaves),
          (N i T₁ : ℚ) * (N (s - i) T₂ : ℚ) := by
  by_cases heq : T₁ = T₂
  · subst heq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have h2 := two_mul_N_unlabeledBranch_self hs
    by_cases hev : Even s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)] at h2 ⊢
      have hq : (2 : ℚ) * (N s (unlabeledBranch T₁ T₁) : ℚ) =
          (∑ i ∈ Finset.Icc T₁.numLeaves (s - T₁.numLeaves),
            (N i T₁ : ℚ) * (N (s - i) T₁ : ℚ)) + (N (s / 2) T₁ : ℚ) := by
        exact_mod_cast h2
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), add_zero] at h2 ⊢
      have hq : (2 : ℚ) * (N s (unlabeledBranch T₁ T₁) : ℚ) =
          ∑ i ∈ Finset.Icc T₁.numLeaves (s - T₁.numLeaves),
            (N i T₁ : ℚ) * (N (s - i) T₁ : ℚ) := by
        exact_mod_cast h2
      linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), N_unlabeledBranch_ne heq hs]
    push_cast
    rfl

/-! ### 2. Caterpillar Recurrence (`Proposition 11`, ) -/

/-- Every 2-leaf unlabeled binary tree is the 2-leaf caterpillar. -/
theorem eq_caterpillarShape_two {T : UnlabeledTree} (hT : T.numLeaves = 2) :
    T = caterpillarShape 2 := by
  obtain ⟨T₁, T₂, rfl⟩ := exists_unlabeledBranch_of_two_le (T := T) (by omega)
  simp only [UnlabeledTree.numLeaves_unlabeledBranch] at hT
  have h1 := T₁.numLeaves_pos
  have h2 := T₂.numLeaves_pos
  rw [UnlabeledTree.numLeaves_eq_one_iff (T := T₁).mp (by omega),
    UnlabeledTree.numLeaves_eq_one_iff (T := T₂).mp (by omega), caterpillarShape_two]

/-- For `n = 2`, every 2-leaf perfect phylogeny is a caterpillar: `gLeaf s 2 = bLeaf s 2`. -/
theorem gLeaf_two_eq_bLeaf_two (s : ℕ) : gLeaf s 2 = bLeaf s 2 := by
  refine Fintype.card_congr
    { toFun := fun ⟨P, hs, hn, _⟩ ↦ ⟨P, hs, hn⟩
      invFun := fun ⟨P, hs, hn⟩ ↦ ⟨P, hs, hn, by
        rw [isCaterpillar_iff_eq_caterpillarShape]
        refine ⟨by rw [P.numLeaves_shape]; omega, ?_⟩
        rw [P.numLeaves_shape, hn]
        exact eq_caterpillarShape_two (by rw [P.numLeaves_shape, hn])⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `Proposition 11(i)`, natural-number form: `gLeaf s 2 = s / 2` for
`s ≥ 2`. -/
theorem gLeaf_two_right_nat {s : ℕ} (hs : 2 ≤ s) : gLeaf s 2 = s / 2 := by
  rw [gLeaf_two_eq_bLeaf_two, bLeaf_two_right_nat hs]

/-- `Proposition 11(i)`: for all `s ≥ 2`,
$g_{s,2} = \lfloor s / 2 \rfloor$. -/
theorem gLeaf_two_right {s : ℕ} (hs : 2 ≤ s) :
    (gLeaf s 2 : ℝ) = (Int.floor ((s : ℝ) / 2) : ℝ) := by
  rw [gLeaf_two_eq_bLeaf_two, bLeaf_two_right hs]

/-- Equation  in `Proposition 11`:
for `2 ≤ n` and `n + 1 ≤ s`, $g_{s, n+1} = \sum_{i = n}^{s - 1} g_{i, n}$. -/
theorem gLeaf_succ_rec {s n : ℕ} (hn : 2 ≤ n) (hns : n + 1 ≤ s) :
    gLeaf s (n + 1) = ∑ i ∈ Finset.Icc n (s - 1), gLeaf i n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [gLeaf_eq_N_caterpillarShape (by omega), show m + 2 + 1 = m + 3 by rfl,
    caterpillarShape_add_three]
  have hne : caterpillarShape (m + 2) ≠ unlabeledLeaf := fun h ↦ by
    have hL := congrArg UnlabeledTree.numLeaves h
    rw [numLeaves_caterpillarShape (by omega), UnlabeledTree.numLeaves_unlabeledLeaf] at hL
    omega
  have hs' : (caterpillarShape (m + 2)).numLeaves + unlabeledLeaf.numLeaves ≤ s := by
    rw [numLeaves_caterpillarShape (by omega), UnlabeledTree.numLeaves_unlabeledLeaf]
    omega
  rw [N_unlabeledBranch_ne hne hs', numLeaves_caterpillarShape (by omega),
    UnlabeledTree.numLeaves_unlabeledLeaf]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [gLeaf_eq_N_caterpillarShape (by omega), N_unlabeledLeaf (by omega), mul_one]

/-- Iterated floor sum defining $g_{s, n+2}$ in `Proposition 11(ii)` (eq.
). -/
def caterpillarIterSum : ℕ → ℕ → ℕ
  | 0, s => s / 2
  | k + 1, s => ∑ i ∈ Finset.Icc (k + 2) (s - 1), caterpillarIterSum k i

/-- `Proposition 11(ii)` (, eq. ):
for `2 ≤ n ≤ s`, $g_{s,n}$ equals the iterated floor sum `caterpillarIterSum (n - 2) s`. -/
theorem gLeaf_eq_iterSum {s n : ℕ} (hn : 2 ≤ n) (hns : n ≤ s) :
    gLeaf s n = caterpillarIterSum (n - 2) s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  clear hn
  rw [show k + 2 - 2 = k by omega]
  induction k generalizing s with
  | zero =>
    simpa [caterpillarIterSum] using gLeaf_two_right_nat hns
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, gLeaf_succ_rec (by omega) hns,
      caterpillarIterSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact ih hi.1

end Papers.arxiv_2410_14915
