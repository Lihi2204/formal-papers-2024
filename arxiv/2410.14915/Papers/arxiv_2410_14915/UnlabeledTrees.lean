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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2410_14915.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Unordered Pair Branching and Wedderburn–Etherington Enumeration (§1)

This module develops unordered-pair (`Sym2`) subtree decomposition bijections for non-plane
binary trees and proves the Wedderburn–Etherington recursion, initial values, and formal power
series identity from Section 1 of Chloe E. Shiff and Noah A. Rosenberg,
*"Enumeration of rooted binary perfect phylogenies"* (`arXiv:2410.14915v1`):

1. **Unordered pair double-counting and subtree split bijections**:
   - `sym2_map_injective` and `two_mul_card_sym2_subtype`: fundamental
     `2 * card {p : Sym2 α // P p}` double-counting identity splitting ordered pairs and diagonal
     terms.
   - `nonLeafUnlabeledEquivSym2` and `nonTrivialPhylogenyEquivSym2`: bijections between non-leaf
     trees and `Sym2` pairs of child subtrees preserving leaf counts, sample sizes, and shapes.
2. **Wedderburn–Etherington recursion, table values, and generating series (§1)**:
   - `two_mul_u_eq`, `u_rec_odd`, `u_rec_even`, and `u_rec` (eq. ).
   - `u_table_values`: exact verification of $u_1, \dots, u_{14}$ (Table 1, OEIS A001190).
   - `USeries` and `USeries_eq`: formal power series equation
     $U(z) = \frac{1}{2} U(z)^2 + \frac{1}{2} U(z^2) + z$ (eq. ).

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 1: eq. , eq. ,
    Table 1 row $b_{s,s} = u_s$ for $1 \le s \le 14$.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2410_14915

/-! ### 1. Unordered Pair (`Sym2`) Counting Lemma and Branch Split Bijections -/

/-- Mapping an injective function across `Sym2` preserves injectivity. -/
theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro p q hpq
  induction p using Sym2.ind with
  | _ a b =>
    induction q using Sym2.ind with
    | _ c d =>
      change s(f a, f b) = s(f c, f d) at hpq
      rw [Sym2.eq_iff] at hpq
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2, Sym2.eq_swap]

private theorem sym2_fiber_card_add {α : Type*} [Fintype α] [DecidableEq α] (p : Sym2 α) :
    Fintype.card {q : α × α // s(q.1, q.2) = p} + Fintype.card {a : α // s(a, a) = p} = 2 := by
  induction p using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      have h1 : {q : α × α // s(q.1, q.2) = s(x, x)} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨(x, x), rfl⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
            rw [Sym2.eq_iff] at hab
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact Subtype.ext (Prod.ext h1.symm h2.symm)
          right_inv := fun _ ↦ rfl }
      have h2 : {a : α // s(a, a) = s(x, x)} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨x, rfl⟩
          left_inv := fun ⟨a, ha⟩ ↦ by
            rw [Sym2.eq_iff] at ha
            rcases ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Subtype.ext h1.symm
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr h1, Fintype.card_congr h2, Fintype.card_unit]
    · have h1 : {q : α × α // s(q.1, q.2) = s(x, y)} ≃ Bool :=
        { toFun := fun ⟨(a, _), _⟩ ↦ decide (a = x)
          invFun := fun b ↦ match b with
            | true => ⟨(x, y), rfl⟩
            | false => ⟨(y, x), Sym2.eq_swap⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
            rw [Sym2.eq_iff] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · simp [Ne.symm hxy]
          right_inv := fun b ↦ by
            cases b
            · simp [Ne.symm hxy]
            · simp }
      have h2 : IsEmpty {a : α // s(a, a) = s(x, y)} :=
        ⟨fun ⟨a, ha⟩ ↦ by
          rw [Sym2.eq_iff] at ha
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy rfl⟩
      have hcard2 : Fintype.card {a : α // s(a, a) = s(x, y)} = 0 := @Fintype.card_eq_zero _ _ h2
      rw [Fintype.card_congr h1, hcard2, Fintype.card_bool, add_zero]

/-- Fundamental `Sym2` double-counting identity: for any predicate `P : Sym2 α → Prop` over a
finite type, `2 * card {p : Sym2 α // P p}` equals `card {q : α × α // P s(q.1, q.2)} +
card {a : α // P s(a, a)}`. -/
theorem two_mul_card_sym2_subtype {α : Type*} [Fintype α]
    (P : Sym2 α → Prop) [DecidablePred P] :
    2 * Fintype.card {p : Sym2 α // P p} =
      Fintype.card {q : α × α // P s(q.1, q.2)} +
      Fintype.card {a : α // P s(a, a)} := by
  classical
  have h1 : {q : α × α // P s(q.1, q.2)} ≃
      Σ p : {p : Sym2 α // P p}, {q : α × α // s(q.1, q.2) = p.1} :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨⟨s(q.1, q.2), hq⟩, ⟨q, rfl⟩⟩
      invFun := fun ⟨⟨_, hp⟩, ⟨q, hq⟩⟩ ↦ ⟨q, hq ▸ hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
  have h2 : {a : α // P s(a, a)} ≃
      Σ p : {p : Sym2 α // P p}, {a : α // s(a, a) = p.1} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨⟨s(a, a), ha⟩, ⟨a, rfl⟩⟩
      invFun := fun ⟨⟨_, hp⟩, ⟨a, ha⟩⟩ ↦ ⟨a, ha ▸ hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
  rw [Fintype.card_congr h1, Fintype.card_congr h2, Fintype.card_sigma, Fintype.card_sigma,
    ← Finset.sum_add_distrib]
  have hsum : (∑ p : {p : Sym2 α // P p},
      (Fintype.card {q : α × α // s(q.1, q.2) = p.1} +
        Fintype.card {a : α // s(a, a) = p.1})) =
      ∑ _p : {p : Sym2 α // P p}, 2 :=
    Finset.sum_congr rfl fun p _ ↦ sym2_fiber_card_add p.1
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]

/-- Sum of leaf counts of an unordered pair of unlabeled trees. -/
def sym2UnlabeledLeafCount : Sym2 UnlabeledTree → ℕ :=
  Sym2.lift ⟨fun T₁ T₂ ↦ T₁.numLeaves + T₂.numLeaves, fun _ _ ↦ add_comm _ _⟩

@[simp]
theorem sym2UnlabeledLeafCount_mk (T₁ T₂ : UnlabeledTree) :
    sym2UnlabeledLeafCount s(T₁, T₂) = T₁.numLeaves + T₂.numLeaves :=
  rfl

/-- Bijection between non-trivial (`numLeaves ≥ 2`) unlabeled trees and unordered pairs
`Sym2 UnlabeledTree` of child subtrees. -/
def nonLeafUnlabeledEquivSym2 :
    {T : UnlabeledTree // 2 ≤ T.numLeaves} ≃ Sym2 UnlabeledTree where
  toFun T := Quotient.lift
    (fun t : BinaryTreeShape Unit ↦ match t with
      | .leaf _ => s(unlabeledLeaf, unlabeledLeaf)
      | .branch l r => s(Quotient.mk _ l, Quotient.mk _ r))
    (fun t₁ t₂ h ↦ by
      cases h with
      | leaf _ => rfl
      | branch hl hr =>
        dsimp only
        have h1 : (Quotient.mk _ _ : UnlabeledTree) = Quotient.mk _ _ := Quotient.sound hl
        have h2 : (Quotient.mk _ _ : UnlabeledTree) = Quotient.mk _ _ := Quotient.sound hr
        rw [h1, h2]
      | branch_swap h1 h2 =>
        dsimp only
        have h1' : (Quotient.mk _ _ : UnlabeledTree) = Quotient.mk _ _ := Quotient.sound h1
        have h2' : (Quotient.mk _ _ : UnlabeledTree) = Quotient.mk _ _ := Quotient.sound h2
        rw [h1', h2', Sym2.eq_swap])
    T.1
  invFun := Sym2.lift
    ⟨fun T₁ T₂ ↦ ⟨unlabeledBranch T₁ T₂, by
      have := T₁.numLeaves_pos
      have := T₂.numLeaves_pos
      simp; omega⟩,
     fun T₁ T₂ ↦ Subtype.ext (unlabeledBranch_comm T₁ T₂)⟩
  left_inv := fun ⟨T, hT⟩ ↦ by
    induction T using Quotient.ind with
    | _ t =>
      cases t with
      | leaf _ => simp [UnlabeledTree.numLeaves_mk] at hT
      | branch _ _ => rfl
  right_inv := fun p ↦ by
    induction p using Sym2.ind with
    | _ T₁ T₂ =>
      induction T₁ using Quotient.ind with
      | _ l =>
        induction T₂ using Quotient.ind with
        | _ r => rfl

@[simp]
theorem sym2UnlabeledLeafCount_nonLeafUnlabeledEquivSym2
    (T : {T : UnlabeledTree // 2 ≤ T.numLeaves}) :
    sym2UnlabeledLeafCount (nonLeafUnlabeledEquivSym2 T) = T.1.numLeaves := by
  obtain ⟨T, hT⟩ := T
  induction T using Quotient.ind with
  | _ t =>
    cases t with
    | leaf _ => simp [UnlabeledTree.numLeaves_mk] at hT
    | branch _ _ => simp [nonLeafUnlabeledEquivSym2, UnlabeledTree.numLeaves_mk]; omega

/-- Sum of sample sizes of an unordered pair of perfect phylogenies. -/
def sym2SampleSize : Sym2 PerfectPhylogeny → ℕ :=
  Sym2.lift ⟨fun P₁ P₂ ↦ P₁.sampleSize + P₂.sampleSize, fun _ _ ↦ add_comm _ _⟩

@[simp]
theorem sym2SampleSize_mk (P₁ P₂ : PerfectPhylogeny) :
    sym2SampleSize s(P₁, P₂) = P₁.sampleSize + P₂.sampleSize :=
  rfl

/-- Sum of leaf counts of an unordered pair of perfect phylogenies. -/
def sym2NumLeaves : Sym2 PerfectPhylogeny → ℕ :=
  Sym2.lift ⟨fun P₁ P₂ ↦ P₁.numLeaves + P₂.numLeaves, fun _ _ ↦ add_comm _ _⟩

@[simp]
theorem sym2NumLeaves_mk (P₁ P₂ : PerfectPhylogeny) :
    sym2NumLeaves s(P₁, P₂) = P₁.numLeaves + P₂.numLeaves :=
  rfl

/-- Unordered pair of unlabeled shapes of an unordered pair of perfect phylogenies. -/
def sym2Shape : Sym2 PerfectPhylogeny → Sym2 UnlabeledTree :=
  Sym2.map PerfectPhylogeny.shape

@[simp]
theorem sym2Shape_mk (P₁ P₂ : PerfectPhylogeny) :
    sym2Shape s(P₁, P₂) = s(P₁.shape, P₂.shape) :=
  rfl

/-- Bijection between non-trivial (`numLeaves ≥ 2`) perfect phylogenies and unordered pairs
`Sym2 PerfectPhylogeny` of child subtrees. -/
def nonTrivialPhylogenyEquivSym2 :
    {P : PerfectPhylogeny // 2 ≤ P.numLeaves} ≃ Sym2 PerfectPhylogeny where
  toFun P := Quotient.lift
    (fun t : BinaryTreeShape ℕ+ ↦ match t with
      | .leaf _ => s(trivialPhylogeny 1, trivialPhylogeny 1)
      | .branch l r => s(Quotient.mk _ l, Quotient.mk _ r))
    (fun t₁ t₂ h ↦ by
      cases h with
      | leaf _ => rfl
      | branch hl hr =>
        dsimp only
        have h1 : (Quotient.mk _ _ : PerfectPhylogeny) = Quotient.mk _ _ := Quotient.sound hl
        have h2 : (Quotient.mk _ _ : PerfectPhylogeny) = Quotient.mk _ _ := Quotient.sound hr
        rw [h1, h2]
      | branch_swap h1 h2 =>
        dsimp only
        have h1' : (Quotient.mk _ _ : PerfectPhylogeny) = Quotient.mk _ _ := Quotient.sound h1
        have h2' : (Quotient.mk _ _ : PerfectPhylogeny) = Quotient.mk _ _ := Quotient.sound h2
        rw [h1', h2', Sym2.eq_swap])
    P.1
  invFun := Sym2.lift
    ⟨fun P₁ P₂ ↦ ⟨phylogenyBranch P₁ P₂, by
      have := P₁.numLeaves_pos
      have := P₂.numLeaves_pos
      simp; omega⟩,
     fun P₁ P₂ ↦ Subtype.ext (phylogenyBranch_comm P₁ P₂)⟩
  left_inv := fun ⟨P, hP⟩ ↦ by
    induction P using Quotient.ind with
    | _ t =>
      cases t with
      | leaf _ => simp [PerfectPhylogeny.numLeaves_mk] at hP
      | branch _ _ => rfl
  right_inv := fun p ↦ by
    induction p using Sym2.ind with
    | _ P₁ P₂ =>
      induction P₁ using Quotient.ind with
      | _ l =>
        induction P₂ using Quotient.ind with
        | _ r => rfl

@[simp]
theorem sym2SampleSize_nonTrivialPhylogenyEquivSym2
    (P : {P : PerfectPhylogeny // 2 ≤ P.numLeaves}) :
    sym2SampleSize (nonTrivialPhylogenyEquivSym2 P) = P.1.sampleSize := by
  obtain ⟨P, hP⟩ := P
  induction P using Quotient.ind with
  | _ t =>
    cases t with
    | leaf _ => simp [PerfectPhylogeny.numLeaves_mk] at hP
    | branch _ _ => simp [nonTrivialPhylogenyEquivSym2, PerfectPhylogeny.sampleSize_mk]

@[simp]
theorem sym2NumLeaves_nonTrivialPhylogenyEquivSym2
    (P : {P : PerfectPhylogeny // 2 ≤ P.numLeaves}) :
    sym2NumLeaves (nonTrivialPhylogenyEquivSym2 P) = P.1.numLeaves := by
  obtain ⟨P, hP⟩ := P
  induction P using Quotient.ind with
  | _ t =>
    cases t with
    | leaf _ => simp [PerfectPhylogeny.numLeaves_mk] at hP
    | branch _ _ => simp [nonTrivialPhylogenyEquivSym2, PerfectPhylogeny.numLeaves_mk]; omega

@[simp]
theorem sym2Shape_nonTrivialPhylogenyEquivSym2
    (P : {P : PerfectPhylogeny // 2 ≤ P.numLeaves}) :
    sym2Shape (nonTrivialPhylogenyEquivSym2 P) =
      nonLeafUnlabeledEquivSym2 ⟨P.1.shape, by simpa using P.2⟩ := by
  obtain ⟨P, hP⟩ := P
  induction P using Quotient.ind with
  | _ t =>
    cases t with
    | leaf _ => simp [PerfectPhylogeny.numLeaves_mk] at hP
    | branch _ _ => rfl

/-! ### 2. Wedderburn–Etherington Recursion and Generating Function (§1) -/

private def unlabeledTreeLeEquiv (n : ℕ) :
    {T : UnlabeledTree // T.numLeaves ≤ n} ≃
      Σ k : Finset.Icc 1 n, {T : UnlabeledTree // T.numLeaves = k.1} where
  toFun T := ⟨⟨T.1.numLeaves, Finset.mem_Icc.mpr ⟨T.1.numLeaves_pos, T.2⟩⟩, ⟨T.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact (Finset.mem_Icc.mp p.1.2).2⟩
  left_inv _ := rfl
  right_inv | ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl

private instance instFintypeUnlabeledTreeLe (n : ℕ) :
    Fintype {T : UnlabeledTree // T.numLeaves ≤ n} :=
  Fintype.ofEquiv _ (unlabeledTreeLeEquiv n).symm

/-- Natural-number form of the Wedderburn–Etherington recurrence (eq. ):
for `n ≥ 2`, `2 * u n = (∑ i ∈ Finset.Ico 1 n, u (n - i) * u i) + if Even n then u (n / 2) else 0`.
-/
theorem two_mul_u_eq {n : ℕ} (hn : 2 ≤ n) :
    2 * u n = (∑ i ∈ Finset.Ico 1 n, u (n - i) * u i) +
      if Even n then u (n / 2) else 0 := by
  let U := {T : UnlabeledTree // T.numLeaves ≤ n}
  have heqU : {T : UnlabeledTree // T.numLeaves = n} ≃
      {p : Sym2 U // sym2UnlabeledLeafCount (Sym2.map Subtype.val p) = n} :=
    { toFun := fun ⟨T, hT⟩ ↦
        ⟨(nonLeafUnlabeledEquivSym2 ⟨T, hT ▸ hn⟩).map fun S ↦
          if hS : S.numLeaves ≤ n then ⟨S, hS⟩ else ⟨unlabeledLeaf, by simp; omega⟩, by
          set p := nonLeafUnlabeledEquivSym2 ⟨T, hT ▸ hn⟩
          have hsum : sym2UnlabeledLeafCount p = n :=
            (sym2UnlabeledLeafCount_nonLeafUnlabeledEquivSym2 ⟨T, hT ▸ hn⟩).trans hT
          revert hsum
          induction p using Sym2.ind with
          | _ S₁ S₂ =>
            intro hsum
            change S₁.numLeaves + S₂.numLeaves = n at hsum
            change sym2UnlabeledLeafCount
              s((if h₁ : S₁.numLeaves ≤ n then (⟨S₁, h₁⟩ : U) else
                  ⟨unlabeledLeaf, by simp; omega⟩).1,
                (if h₂ : S₂.numLeaves ≤ n then (⟨S₂, h₂⟩ : U) else
                  ⟨unlabeledLeaf, by simp; omega⟩).1) = n
            split_ifs <;> simp_all <;> omega⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨(nonLeafUnlabeledEquivSym2.symm (p.map Subtype.val)).1, by
          have hsum := sym2UnlabeledLeafCount_nonLeafUnlabeledEquivSym2
            (nonLeafUnlabeledEquivSym2.symm (p.map Subtype.val))
          simpa [hp] using hsum.symm⟩
      left_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| by
        have hId : ((nonLeafUnlabeledEquivSym2 ⟨T, hT ▸ hn⟩).map fun S ↦
            if hS : S.numLeaves ≤ n then (⟨S, hS⟩ : U) else ⟨unlabeledLeaf, by simp; omega⟩).map
            Subtype.val = nonLeafUnlabeledEquivSym2 ⟨T, hT ▸ hn⟩ := by
          set p := nonLeafUnlabeledEquivSym2 ⟨T, hT ▸ hn⟩
          have hsum : sym2UnlabeledLeafCount p = n :=
            (sym2UnlabeledLeafCount_nonLeafUnlabeledEquivSym2 ⟨T, hT ▸ hn⟩).trans hT
          revert hsum
          induction p using Sym2.ind with
          | _ S₁ S₂ =>
            intro hsum
            change S₁.numLeaves + S₂.numLeaves = n at hsum
            change s((if h₁ : S₁.numLeaves ≤ n then (⟨S₁, h₁⟩ : U) else
                ⟨unlabeledLeaf, by simp; omega⟩).1,
              (if h₂ : S₂.numLeaves ≤ n then (⟨S₂, h₂⟩ : U) else
                ⟨unlabeledLeaf, by simp; omega⟩).1) = s(S₁, S₂)
            split_ifs <;> first | rfl | omega
        dsimp only
        rw [hId, Equiv.symm_apply_apply]
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
        apply sym2_map_injective Subtype.val_injective
        let g : UnlabeledTree → U := fun S ↦
          if hS : S.numLeaves ≤ n then ⟨S, hS⟩ else ⟨unlabeledLeaf, by simp; omega⟩
        have hq : nonLeafUnlabeledEquivSym2 (nonLeafUnlabeledEquivSym2.symm (p.map Subtype.val)) =
            p.map Subtype.val :=
          Equiv.apply_symm_apply nonLeafUnlabeledEquivSym2 (p.map Subtype.val)
        change ((nonLeafUnlabeledEquivSym2 _).map g).map Subtype.val = p.map Subtype.val
        rw [congrArg (fun q ↦ (q.map g).map Subtype.val) hq]
        induction p using Sym2.ind with
        | _ S₁ S₂ =>
          change s((if h₁ : S₁.1.numLeaves ≤ n then (⟨S₁.1, h₁⟩ : U) else
              ⟨unlabeledLeaf, by simp; omega⟩).1,
            (if h₂ : S₂.1.numLeaves ≤ n then (⟨S₂.1, h₂⟩ : U) else
              ⟨unlabeledLeaf, by simp; omega⟩).1) = s(S₁.1, S₂.1)
          split_ifs
          · rfl
          · exact absurd S₂.2 ‹_›
          · exact absurd S₁.2 ‹_›
          · exact absurd S₁.2 ‹_› }
  have hcardU : u n =
      Fintype.card {p : Sym2 U // sym2UnlabeledLeafCount (Sym2.map Subtype.val p) = n} := by
    rw [u_def]
    exact Fintype.card_congr heqU
  rw [hcardU, two_mul_card_sym2_subtype (fun p : Sym2 U ↦
    sym2UnlabeledLeafCount (Sym2.map Subtype.val p) = n)]
  congr 1
  · have hpair : {q : U × U // sym2UnlabeledLeafCount (Sym2.map Subtype.val s(q.1, q.2)) = n} ≃
        Σ i : Finset.Ico 1 n,
          {T : UnlabeledTree // T.numLeaves = n - i.1} ×
          {T : UnlabeledTree // T.numLeaves = i.1} :=
      { toFun := fun ⟨⟨⟨T₁, h₁⟩, ⟨T₂, h₂⟩⟩, hsum⟩ ↦
          have h12 : T₁.numLeaves + T₂.numLeaves = n := by simpa using hsum
          have hpos₁ : 1 ≤ T₁.numLeaves := T₁.numLeaves_pos
          have hpos₂ : 1 ≤ T₂.numLeaves := T₂.numLeaves_pos
          have hi : T₂.numLeaves ∈ Finset.Ico 1 n :=
            Finset.mem_Ico.mpr ⟨hpos₂, by omega⟩
          ⟨⟨T₂.numLeaves, hi⟩, ⟨⟨T₁, by dsimp; omega⟩, ⟨T₂, rfl⟩⟩⟩
        invFun := fun ⟨⟨i, hi⟩, ⟨⟨T₁, h₁⟩, ⟨T₂, h₂⟩⟩⟩ ↦
          have hi' : 1 ≤ i ∧ i < n := Finset.mem_Ico.mp hi
          have h1' : T₁.numLeaves = n - i := h₁
          have h2' : T₂.numLeaves = i := h₂
          ⟨⟨⟨T₁, by omega⟩, ⟨T₂, by omega⟩⟩, by simp [h1', h2']; omega⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, rfl⟩⟩⟩ ↦ rfl }
    rw [Fintype.card_congr hpair, Fintype.card_sigma, ← Finset.sum_attach (Finset.Ico 1 n)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_prod]
    rfl
  · by_cases hev : Even n
    · obtain ⟨k, rfl⟩ := hev
      have hdiv : (k + k) / 2 = k := by omega
      have hev2 : Even (k + k) := ⟨k, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h), hdiv]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨T, _⟩, hsum⟩ ↦ ⟨T, by
            have : T.numLeaves + T.numLeaves = k + k := by simpa using hsum
            omega⟩
          invFun := fun ⟨T, hT⟩ ↦ ⟨⟨T, by omega⟩, by simp [hT]⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨T, _⟩, hsum⟩ ↦ hev ?_⟩
      have h2 : T.numLeaves + T.numLeaves = n := by simpa using hsum
      exact ⟨T.numLeaves, h2.symm⟩

/-- Wedderburn–Etherington recurrence over `ℚ` for odd `n ≥ 3` (eq.
). -/
theorem u_rec_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    (u n : ℚ) = ∑ i ∈ Finset.Ico 1 n, (1 / 2 : ℚ) * (u (n - i) : ℚ) * (u i : ℚ) := by
  have h2 := two_mul_u_eq (by omega : 2 ≤ n)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)), add_zero] at h2
  have hq : (2 : ℚ) * (u n : ℚ) = ∑ i ∈ Finset.Ico 1 n, (u (n - i) : ℚ) * (u i : ℚ) := by
    exact_mod_cast h2
  simp_rw [mul_assoc (1 / 2 : ℚ)]
  rw [← Finset.mul_sum]
  linarith

/-- Wedderburn–Etherington recurrence over `ℚ` for even `n ≥ 2` (eq.
). -/
theorem u_rec_even {n : ℕ} (hev : Even n) (hn : 2 ≤ n) :
    (u n : ℚ) = (∑ i ∈ Finset.Ico 1 n, (1 / 2 : ℚ) * (u (n - i) : ℚ) * (u i : ℚ)) +
      (1 / 2 : ℚ) * (u (n / 2) : ℚ) := by
  have h2 := two_mul_u_eq hn
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)] at h2
  have hq : (2 : ℚ) * (u n : ℚ) =
      (∑ i ∈ Finset.Ico 1 n, (u (n - i) : ℚ) * (u i : ℚ)) + (u (n / 2) : ℚ) := by
    exact_mod_cast h2
  simp_rw [mul_assoc (1 / 2 : ℚ)]
  rw [← Finset.mul_sum]
  linarith

/-- Unified Wedderburn–Etherington recurrence over `ℚ` for all `n ≥ 2` (eq.
). -/
theorem u_rec {n : ℕ} (hn : 2 ≤ n) :
    (u n : ℚ) = (∑ i ∈ Finset.Ico 1 n, (1 / 2 : ℚ) * (u (n - i) : ℚ) * (u i : ℚ)) +
      (if Even n then (1 / 2 : ℚ) * (u (n / 2) : ℚ) else 0) := by
  by_cases hev : Even n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    exact u_rec_even hev hn
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), add_zero]
    exact u_rec_odd (Nat.not_even_iff_odd.mp hev) (by
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
      omega)

private def uListStep (prev : List ℕ) (k : ℕ) : List ℕ :=
  let next :=
    ((∑ i ∈ Finset.Ico 1 k, prev.getD (k - i) 0 * prev.getD i 0) +
      if Even k then prev.getD (k / 2) 0 else 0) / 2
  prev ++ [next]

private def uList : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 => uListStep (uList (n + 1)) (n + 2)

private theorem uList_spec (n : ℕ) :
    (uList n).length = n + 1 ∧ ∀ k ≤ n, (uList n).getD k 0 = u k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨rfl, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      simp [uList]
    | 1 =>
      refine ⟨rfl, fun k hk ↦ ?_⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [uList]
    | m + 2 =>
      obtain ⟨hlen, hget⟩ := ih (m + 1) (by omega)
      dsimp only [uList, uListStep]
      set prev := uList (m + 1)
      set next :=
        ((∑ i ∈ Finset.Ico 1 (m + 2), prev.getD (m + 2 - i) 0 * prev.getD i 0) +
          if Even (m + 2) then prev.getD ((m + 2) / 2) 0 else 0) / 2
      refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : k < prev.length)]
        exact hget k (by omega)
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : prev.length ≤ m + 2), hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have h2 := two_mul_u_eq (n := m + 2) (by omega)
        have hsum : (∑ i ∈ Finset.Ico 1 (m + 2), prev.getD (m + 2 - i) 0 * prev.getD i 0) =
            ∑ i ∈ Finset.Ico 1 (m + 2), u (m + 2 - i) * u i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_Ico.mp hi
          rw [hget (m + 2 - i) (by omega), hget i (by omega)]
        have hdiv : (if Even (m + 2) then prev.getD ((m + 2) / 2) 0 else 0) =
            if Even (m + 2) then u ((m + 2) / 2) else 0 := by
          split_ifs
          · rw [hget ((m + 2) / 2) (by omega)]
          · rfl
        rw [← hsum, ← hdiv] at h2
        dsimp only [next]
        rw [← h2, Nat.mul_div_cancel_left _ (by omega)]

private theorem u_eq_uList_getD {n k : ℕ} (hk : k ≤ n) : u k = (uList n).getD k 0 :=
  ((uList_spec n).2 k hk).symm

/-- Exact initial terms of the Wedderburn–Etherington sequence $u_1, \dots, u_{14}$ from Section 1
and Table 1 (OEIS A001190). -/
theorem u_table_values :
    [u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9, u 10, u 11, u 12, u 13, u 14] =
      [1, 1, 1, 2, 3, 6, 11, 23, 46, 98, 207, 451, 983, 2179] := by
  simp (discharger := decide) only [u_eq_uList_getD (n := 14)]
  decide

/-- Ordinary generating function $U(z) = \sum_{n=0}^\infty u_n z^n$ of rooted binary unlabeled
trees (eq. ). -/
noncomputable def USeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (u n : ℝ)

@[simp]
theorem coeff_USeries (n : ℕ) : PowerSeries.coeff n USeries = (u n : ℝ) := by
  simp [USeries]

/-- Functional equation satisfied by the Wedderburn–Etherington generating series $U(z)$:
$U(z) = \frac{1}{2} U(z)^2 + \frac{1}{2} U(z^2) + z$ (eq. ). -/
theorem USeries_eq :
    USeries =
      (1 / 2 : ℝ) • (USeries ^ 2) +
        (1 / 2 : ℝ) • PowerSeries.expand 2 (by decide) USeries +
        PowerSeries.X := by
  ext n
  match n with
  | 0 =>
    simp [sq, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mul,
      PowerSeries.coeff_expand]
  | 1 =>
    simp [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, PowerSeries.coeff_expand]
  | m + 2 =>
    have hrec : (u (m + 2) : ℝ) =
        (1 / 2 : ℝ) * (∑ i ∈ Finset.Ico 1 (m + 2), (u (m + 2 - i) : ℝ) * (u i : ℝ)) +
          (if Even (m + 2) then (1 / 2 : ℝ) * (u ((m + 2) / 2) : ℝ) else 0) := by
      have hq := u_rec (n := m + 2) (by omega)
      have hr : ((u (m + 2) : ℚ) : ℝ) =
          (((∑ i ∈ Finset.Ico 1 (m + 2), (1 / 2 : ℚ) * (u (m + 2 - i) : ℚ) * (u i : ℚ)) +
            if Even (m + 2) then (1 / 2 : ℚ) * (u ((m + 2) / 2) : ℚ) else 0 : ℚ) : ℝ) :=
        congrArg Rat.cast hq
      push_cast at hr
      rw [apply_ite Rat.cast, Rat.cast_zero] at hr
      push_cast at hr
      simp_rw [mul_assoc (1 / 2 : ℝ), ← Finset.mul_sum] at hr
      exact hr
    have hsq : PowerSeries.coeff (m + 2) (USeries ^ 2) =
        ∑ i ∈ Finset.Ico 1 (m + 2), (u (m + 2 - i) : ℝ) * (u i : ℝ) := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [coeff_USeries, Nat.sub_self, u_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [Finset.sum_Ico_eq_sum_range, show m + 2 - 1 = m + 1 by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show 1 + k = k + 1 by omega, mul_comm]
    have hexp : PowerSeries.coeff (m + 2) (PowerSeries.expand 2 (by decide) USeries) =
        if Even (m + 2) then (u ((m + 2) / 2) : ℝ) else 0 := by
      rw [PowerSeries.coeff_expand]
      split_ifs with hdvd hev hev
      · rw [coeff_USeries]
      · exact absurd (even_iff_two_dvd.mpr hdvd) hev
      · exact absurd (even_iff_two_dvd.mp hev) hdvd
      · rfl
    have hX : PowerSeries.coeff (m + 2) (PowerSeries.X : PowerSeries ℝ) = 0 := by
      rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [coeff_USeries, map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      smul_eq_mul, smul_eq_mul, hsq, hexp, hX, add_zero, hrec]
    split_ifs <;> ring

end Papers.arxiv_2410_14915
