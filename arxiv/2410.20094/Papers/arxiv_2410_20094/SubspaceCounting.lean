module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2410_20094.LinearAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Subspace Counting

Formalization of Section 5.2 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main results

* `card_subspace_contains_disjoint` (`lem:external-subspaces`): counting `d`-dimensional subspaces
  `X` with `C ≤ X` and `A ⊓ X = A ⊓ C`.
* `card_subspace_between` (`cor:internal-subspaces`): counting `d`-dimensional subspaces `T`
  with `S' ≤ T ≤ S`.
* `card_subspace_contains_inter_dim` (`lem:external-subspaces-gen`): counting `d`-dimensional
  subspaces `X` with `B ≤ X` and `dim(A ⊓ X) = t`.
* `card_subspace_le_inter_dim` (`cor:internal-subspaces-gen`): counting `d`-dimensional
  subspaces `T ≤ S` with `dim(S' ⊓ T) = t`.
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module

/-! ### Section 5.2: Counting subspaces satisfying combinatorial constraints -/

section LinearAlgebraHelpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The inductive prefix predicate for good ordered extensions relative to `W = A ⊔ C`. -/
private def IsGoodExt (W : Submodule F V) : ∀ {k : ℕ}, (Fin k → V) → Prop
  | 0, _ => True
  | _ + 1, u =>
      IsGoodExt W (Fin.init u) ∧
      u (Fin.last _) ∉ W ⊔ Submodule.span F (Set.range (Fin.init u))

private theorem span_range_succ {k : ℕ} (u : Fin (k + 1) → V) :
    Submodule.span F (Set.range u) =
      Submodule.span F (Set.range (Fin.init u)) ⊔ Submodule.span F {u (Fin.last k)} := by
  rw [← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases (Or.inr rfl) (fun j ↦ Or.inl ⟨j, rfl⟩) i
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨j.castSucc, rfl⟩
    · exact ⟨Fin.last k, rfl⟩

private theorem inter_sup_span_of_isGoodExt {A C : Submodule F V} {k : ℕ} {u : Fin k → V}
    (hu : IsGoodExt (A ⊔ C) u) :
    A ⊓ (C ⊔ Submodule.span F (Set.range u)) = A ⊓ C := by
  induction k with
  | zero =>
    have hr : Set.range u = ∅ := Set.range_eq_empty u
    simp [hr]
  | succ k ih =>
    have hih := ih hu.1
    apply le_antisymm
    · intro x ⟨hxA, hxCS⟩
      rw [span_range_succ, ← sup_assoc] at hxCS
      rcases Submodule.mem_sup.mp hxCS with ⟨w, hw, y, hy, rfl⟩
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      by_cases hc : c = 0
      · simp only [hc, zero_smul, add_zero] at hxA ⊢
        have hm : w ∈ A ⊓ (C ⊔ Submodule.span F (Set.range (Fin.init u))) := ⟨hxA, hw⟩
        rw [hih] at hm
        exact hm
      · exfalso
        have hv : u (Fin.last k) = c⁻¹ • ((w + c • u (Fin.last k)) - w) := by
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have hmem : u (Fin.last k) ∈ A ⊔ C ⊔ Submodule.span F (Set.range (Fin.init u)) := by
          rw [hv]
          refine Submodule.smul_mem _ c⁻¹ (Submodule.sub_mem _ ?_ ?_)
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left hxA)
          · have hle : C ⊔ Submodule.span F (Set.range (Fin.init u)) ≤
                A ⊔ C ⊔ Submodule.span F (Set.range (Fin.init u)) :=
              sup_le_sup_right le_sup_right _
            exact hle hw
        exact hu.2 hmem
    · exact inf_le_inf_left A le_sup_left

section FiniteDimHelpers

variable [FiniteDimensional F V]

/-- Adding a vector `v ∉ W` increases `finrank` of a subspace `W` by `1`. -/
private theorem finrank_sup_span_singleton_of_notMem (W : Submodule F V) {v : V} (hv : v ∉ W) :
    finrank F (W ⊔ Submodule.span F {v} : Submodule F V) = finrank F W + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {v})
  have hinf : W ⊓ Submodule.span F {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxW, hxS⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxS
    obtain ⟨c, rfl⟩ := hxS
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this] at hv
      exact hv (W.smul_mem c⁻¹ hxW)
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ W.zero_mem)
  have hspan : finrank F (Submodule.span F {v} : Submodule F V) = 1 :=
    finrank_span_singleton hv0
  rw [hinf, finrank_bot, add_zero, hspan] at hmod
  exact hmod

private theorem finrank_sup_span_of_isGoodExt {W : Submodule F V} {k : ℕ} {u : Fin k → V}
    (hu : IsGoodExt W u) :
    finrank F (W ⊔ Submodule.span F (Set.range u) : Submodule F V) = finrank F W + k := by
  induction k with
  | zero =>
    have hsub : W ⊔ Submodule.span F (Set.range u) = W := by simp [Set.range_eq_empty]
    rw [hsub, add_zero]
  | succ k ih =>
    rw [span_range_succ, ← sup_assoc, finrank_sup_span_singleton_of_notMem _ hu.2, ih hu.1]
    omega

private theorem finrank_sub_sup_span_of_isGoodExt {A C : Submodule F V} {k : ℕ} {u : Fin k → V}
    (hu : IsGoodExt (A ⊔ C) u) :
    finrank F (C ⊔ Submodule.span F (Set.range u) : Submodule F V) = finrank F C + k := by
  induction k with
  | zero =>
    have hsub : C ⊔ Submodule.span F (Set.range u) = C := by simp [Set.range_eq_empty]
    rw [hsub, add_zero]
  | succ k ih =>
    have hnot : u (Fin.last k) ∉ C ⊔ Submodule.span F (Set.range (Fin.init u)) := by
      intro hmem
      have hle : C ⊔ Submodule.span F (Set.range (Fin.init u)) ≤
          A ⊔ C ⊔ Submodule.span F (Set.range (Fin.init u)) :=
        sup_le_sup_right le_sup_right _
      exact hu.2 (hle hmem)
    rw [span_range_succ, ← sup_assoc, finrank_sup_span_singleton_of_notMem _ hnot, ih hu.1]
    omega

end FiniteDimHelpers

end LinearAlgebraHelpers

section SubspaceCounting

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A finite-dimensional vector space over a finite field is finite, and its cardinality is
`q^(finrank F V)`. -/
private theorem natCard_eq_card_pow_finrank (W : Submodule F V) :
    Nat.card W = Fintype.card F ^ finrank F W := by
  classical
  let e : W ≃ₗ[F] (Fin (finrank F W) → F) := (finBasis F W).equivFun
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Counting good `k`-tuples in `U` avoiding `W ⊔ span(prefix)` when `U ⊓ (W ⊔ span)` always has
dimension `c + i`. -/
private theorem card_goodExt_in_subspace {U W : Submodule F V} {k c : ℕ}
    (hinter : ∀ {j : ℕ} (u : Fin j → V), j < k → (∀ i, u i ∈ U) → IsGoodExt W u →
      finrank F (U ⊓ (W ⊔ Submodule.span F (Set.range u)) : Submodule F V) = c + j) :
    Nat.card {u : Fin k → V // (∀ i, u i ∈ U) ∧ IsGoodExt W u} =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ finrank F U - Fintype.card F ^ (c + i)) := by
  classical
  have hfinV : Finite V := by
    let e : V ≃ₗ[F] (Fin (finrank F V) → F) := (finBasis F V).equivFun
    exact Finite.of_equiv _ e.toEquiv.symm
  let := Fintype.ofFinite V
  induction k with
  | zero =>
    have huniq : Unique {u : Fin 0 → V // (∀ i, u i ∈ U) ∧ IsGoodExt W u} :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0, trivial⟩
        uniq := fun ⟨u, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    rw [Nat.card_unique, Finset.prod_range_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    let Prev := {u : Fin k → V // (∀ i, u i ∈ U) ∧ IsGoodExt W u}
    let Curr := {u : Fin (k + 1) → V // (∀ i, u i ∈ U) ∧ IsGoodExt W u}
    let proj : Curr → Prev := fun u ↦
      ⟨Fin.init u.1, fun i ↦ u.2.1 i.castSucc, u.2.2.1⟩
    have hprev : Nat.card Prev =
        ∏ i ∈ Finset.range k, (Fintype.card F ^ finrank F U - Fintype.card F ^ (c + i)) :=
      ih fun u hj hu hgood ↦ hinter u (Nat.lt_succ_of_lt hj) hu hgood
    have hfib (u : Prev) :
        Nat.card {v : Curr // proj v = u} =
          Fintype.card F ^ finrank F U - Fintype.card F ^ (c + k) := by
      let S := W ⊔ Submodule.span F (Set.range u.1)
      let e : {v : Curr // proj v = u} ≃ {x : U // (x : V) ∉ S} :=
        { toFun := fun v ↦
            ⟨⟨v.1.1 (Fin.last k), v.1.2.1 (Fin.last k)⟩, by
              have hinit : Fin.init v.1.1 = u.1 := congrArg Subtype.val v.2
              have hv := v.1.2.2.2
              rwa [hinit] at hv⟩
          invFun := fun x ↦
            ⟨⟨Fin.snoc u.1 x.1.1,
              fun i ↦ Fin.lastCases (by simp [x.1.2])
                (fun j ↦ by simp [u.2.1 j]) i,
              ⟨by simpa [Fin.init_snoc] using u.2.2,
               by simpa [Fin.init_snoc, Fin.snoc_last] using x.2⟩⟩,
             Subtype.ext (by simp [proj, Fin.init_snoc])⟩
          left_inv := fun v ↦ by
            apply Subtype.ext; apply Subtype.ext
            dsimp only
            have hinit : Fin.init v.1.1 = u.1 := congrArg Subtype.val v.2
            rw [← hinit, Fin.snoc_init_self]
          right_inv := fun x ↦ by
            apply Subtype.ext; apply Subtype.ext
            simp [Fin.snoc_last] }
      rw [Nat.card_congr e]
      have hcard_all : Fintype.card U = Fintype.card F ^ finrank F U := by
        simpa [Nat.card_eq_fintype_card] using natCard_eq_card_pow_finrank U
      have hcard_in : Fintype.card {x : U // (x : V) ∈ S} = Fintype.card F ^ (c + k) := by
        let eIn : {x : U // (x : V) ∈ S} ≃ (U ⊓ S : Submodule F V) :=
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr eIn, ← Nat.card_eq_fintype_card, natCard_eq_card_pow_finrank,
          hinter u.1 (Nat.lt_succ_self k) u.2.1 u.2.2]
      rw [Nat.card_eq_fintype_card]
      have htot := Fintype.card_subtype_compl (fun x : U ↦ (x : V) ∈ S)
      omega
    have hmul : Nat.card Curr = Nat.card Prev *
        (Fintype.card F ^ finrank F U - Fintype.card F ^ (c + k)) := by
      simp only [Nat.card_eq_fintype_card] at hfib ⊢
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv proj), Fintype.card_sigma]
      simp [hfib, Finset.sum_const, smul_eq_mul]
    rw [hmul, hprev]

/-- **Counting subspaces externally** (`lem:external-subspaces`, `ff-rank.tex:4071`):
for subspaces `A, C ≤ V` of an `n`-dimensional vector space `V` over `F` and any `d : ℕ`, the
number of `d`-dimensional subspaces `X ≤ V` with `C ≤ X` and `A ⊓ X = A ⊓ C` is
`q^((dim A - dim(A ⊓ C)) * (d - dim C)) * qBinom q (dim V - dim(A ⊔ C)) (d - dim C)`. -/
theorem card_subspace_contains_disjoint (A C : Submodule F V) (d : ℕ) :
    (Nat.card {X : Submodule F V // finrank F X = d ∧ C ≤ X ∧ A ⊓ X = A ⊓ C} : ℝ) =
      (Fintype.card F : ℝ) ^ ((finrank F A - finrank F (A ⊓ C : Submodule F V)) *
          (d - finrank F C)) *
        qBinom (Fintype.card F)
          ((finrank F V : ℤ) - (finrank F (A ⊔ C : Submodule F V) : ℤ))
          ((d : ℤ) - (finrank F C : ℤ)) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hfinV : Finite V := by
    let e : V ≃ₗ[F] (Fin (finrank F V) → F) := (finBasis F V).equivFun
    exact Finite.of_equiv _ e.toEquiv.symm
  let := Fintype.ofFinite V
  have hmodAC := Submodule.finrank_sup_add_finrank_inf_eq A C
  have hleAC : finrank F (A ⊔ C : Submodule F V) ≤ finrank F V := Submodule.finrank_le _
  have hleA : finrank F (A ⊓ C : Submodule F V) ≤ finrank F A := Submodule.finrank_mono inf_le_left
  by_cases hd_lo : d < finrank F C
  · have hemp : IsEmpty {X : Submodule F V // finrank F X = d ∧ C ≤ X ∧ A ⊓ X = A ⊓ C} :=
      ⟨fun ⟨X, hX, hCX, _⟩ ↦ by have := Submodule.finrank_mono hCX; omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero,
      qBinom_of_neg_right q _ (by omega), mul_zero]
  push Not at hd_lo
  set k : ℕ := d - finrank F C
  by_cases hd_hi : finrank F V - finrank F (A ⊔ C : Submodule F V) < k
  · have hemp : IsEmpty {X : Submodule F V // finrank F X = d ∧ C ≤ X ∧ A ⊓ X = A ⊓ C} :=
      ⟨fun ⟨X, hX, _, hAX⟩ ↦ by
        have hmodAX := Submodule.finrank_sup_add_finrank_inf_eq A X
        have hleV : finrank F (A ⊔ X : Submodule F V) ≤ finrank F V := Submodule.finrank_le _
        rw [hX, hAX] at hmodAX
        omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero,
      qBinom_of_lt q (by omega), mul_zero]
  push Not at hd_hi
  let XSet := {X : Submodule F V // finrank F X = d ∧ C ≤ X ∧ A ⊓ X = A ⊓ C}
  let BSet := {u : Fin k → V // (∀ i, u i ∈ (⊤ : Submodule F V)) ∧ IsGoodExt (A ⊔ C) u}
  let spanMap : BSet → XSet := fun u ↦
    ⟨C ⊔ Submodule.span F (Set.range u.1),
      by rw [finrank_sub_sup_span_of_isGoodExt u.2.2]; omega,
      le_sup_left,
      inter_sup_span_of_isGoodExt u.2.2⟩
  have hcard_B :
      Nat.card BSet =
      ∏ i ∈ Finset.range k,
        (Fintype.card F ^ finrank F V -
          Fintype.card F ^ (finrank F (A ⊔ C : Submodule F V) + i)) := by
    have h := card_goodExt_in_subspace (U := (⊤ : Submodule F V)) (W := A ⊔ C) (k := k)
      (c := finrank F (A ⊔ C : Submodule F V)) fun u _ _ hu ↦ by
        rw [top_inf_eq]
        exact finrank_sup_span_of_isGoodExt hu
    simpa [BSet, finrank_top] using h
  have hcard_fib (X : XSet) :
      Nat.card {u : BSet // spanMap u = X} =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ d - Fintype.card F ^ (finrank F C + i)) := by
    let e : {u : BSet // spanMap u = X} ≃
        {u : Fin k → V // (∀ i, u i ∈ X.1) ∧ IsGoodExt (A ⊔ C) u} :=
      { toFun := fun u ↦
          ⟨u.1.1, fun i ↦ by
            have hmem : u.1.1 i ∈ C ⊔ Submodule.span F (Set.range u.1.1) :=
              Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
            have heq : (spanMap u.1).1 = X.1 := congrArg Subtype.val u.2
            exact heq ▸ hmem,
           u.1.2.2⟩
        invFun := fun u ↦
          ⟨⟨u.1, fun _ ↦ trivial, u.2.2⟩, by
            apply Subtype.ext
            have hle : C ⊔ Submodule.span F (Set.range u.1) ≤ X.1 :=
              sup_le X.2.2.1 (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact u.2.1 i))
            have hdim : finrank F (C ⊔ Submodule.span F (Set.range u.1) : Submodule F V) =
                finrank F X.1 := by
              rw [finrank_sub_sup_span_of_isGoodExt u.2.2, X.2.1]; omega
            exact Submodule.eq_of_le_of_finrank_eq hle hdim⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    have h := card_goodExt_in_subspace (U := X.1) (W := A ⊔ C) (k := k)
      (c := finrank F C) fun {j} u _ hu hgood ↦ by
        have hleX : C ⊔ Submodule.span F (Set.range u) ≤ X.1 :=
          sup_le X.2.2.1 (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hu i))
        have hmod : X.1 ⊓ (A ⊔ C ⊔ Submodule.span F (Set.range u)) =
            C ⊔ Submodule.span F (Set.range u) := by
          have hassoc : A ⊔ C ⊔ Submodule.span F (Set.range u) =
              (C ⊔ Submodule.span F (Set.range u)) ⊔ A := by ac_rfl
          rw [hassoc, inf_comm, sup_inf_assoc_of_le A hleX, X.2.2.2]
          exact sup_eq_left.mpr (inf_le_right.trans le_sup_left)
        rw [hmod]
        exact finrank_sub_sup_span_of_isGoodExt hgood
    simpa [X.2.1] using h
  have hfinX : Finite XSet := by
    have : Finite (Submodule F V) :=
      Finite.of_injective (fun W : Submodule F V ↦ (W : Set V))
        (fun _ _ h ↦ SetLike.coe_injective h)
    exact Subtype.finite
  let := Fintype.ofFinite XSet
  have hmul :
      Nat.card BSet =
      Nat.card XSet *
        ∏ i ∈ Finset.range k, (Fintype.card F ^ d - Fintype.card F ^ (finrank F C + i)) := by
    simp only [Nat.card_eq_fintype_card] at hcard_fib ⊢
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv spanMap), Fintype.card_sigma]
    simp [hcard_fib, Finset.sum_const, smul_eq_mul]
  rw [hcard_B] at hmul
  have hmulR :
      ((∏ i ∈ Finset.range k,
        (Fintype.card F ^ finrank F V -
          Fintype.card F ^ (finrank F (A ⊔ C : Submodule F V) + i)) : ℕ) : ℝ) =
      (Nat.card XSet : ℝ) *
        ((∏ i ∈ Finset.range k,
          (Fintype.card F ^ d - Fintype.card F ^ (finrank F C + i)) : ℕ) : ℝ) := by
    exact_mod_cast hmul
  have hq_nat : 1 < Fintype.card F := Fintype.one_lt_card
  have hcast_num :
      ((∏ i ∈ Finset.range k,
        (Fintype.card F ^ finrank F V -
          Fintype.card F ^ (finrank F (A ⊔ C : Submodule F V) + i)) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range k, (q ^ finrank F V - q ^ (finrank F (A ⊔ C : Submodule F V) + i)) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : finrank F (A ⊔ C : Submodule F V) + i ≤ finrank F V := by
      have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi'), Nat.cast_pow, Nat.cast_pow]
  have hcast_den :
      ((∏ i ∈ Finset.range k,
        (Fintype.card F ^ d - Fintype.card F ^ (finrank F C + i)) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range k, (q ^ d - q ^ (finrank F C + i)) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : finrank F C + i ≤ d := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi'), Nat.cast_pow, Nat.cast_pow]
  rw [hcast_num, hcast_den] at hmulR
  have hden_ne : (∏ i ∈ Finset.range k, (q ^ d - q ^ (finrank F C + i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (pow_lt_pow_right₀ hq (by have := Finset.mem_range.mp hi; omega)).ne'
  have hratio :
      (Nat.card XSet : ℝ) =
      ∏ i ∈ Finset.range k,
        (q ^ finrank F V - q ^ (finrank F (A ⊔ C : Submodule F V) + i)) /
        (q ^ d - q ^ (finrank F C + i)) := by
    rw [Finset.prod_div_distrib, eq_div_iff hden_ne]
    exact hmulR.symm
  rw [hratio]
  have hsub1 : (finrank F V : ℤ) - (finrank F (A ⊔ C : Submodule F V) : ℤ) =
      ((finrank F V - finrank F (A ⊔ C : Submodule F V) : ℕ) : ℤ) := by omega
  have hsub2 : (d : ℤ) - (finrank F C : ℤ) = (k : ℤ) := by omega
  rw [hsub1, hsub2, qBinom_nat_eq_pow_sub hq hd_hi]
  have hpow : q ^ ((finrank F A - finrank F (A ⊓ C : Submodule F V)) * k) =
      ∏ _i ∈ Finset.range k, (q ^ finrank F (A ⊔ C : Submodule F V) / q ^ finrank F C) := by
    rw [Finset.prod_const, Finset.card_range, div_pow, ← pow_mul, ← pow_mul,
      eq_div_iff (pow_pos hq0 _).ne', ← pow_add]
    congr 1
    have hdiff : finrank F A - finrank F (A ⊓ C : Submodule F V) + finrank F C =
        finrank F (A ⊔ C : Submodule F V) := by omega
    rw [← add_mul, hdiff, mul_comm]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < k := Finset.mem_range.mp hi
  have hd1 : q ^ d - q ^ (finrank F C + i) ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_right₀ hq (by omega)).ne'
  have hd2 : q ^ k - q ^ i ≠ 0 := sub_ne_zero.mpr (pow_lt_pow_right₀ hq hi').ne'
  have hc_ne : q ^ finrank F C ≠ 0 := (pow_pos hq0 _).ne'
  have h1 : q ^ finrank F V - q ^ (finrank F (A ⊔ C : Submodule F V) + i) =
      q ^ finrank F (A ⊔ C : Submodule F V) *
        (q ^ (finrank F V - finrank F (A ⊔ C : Submodule F V)) - q ^ i) := by
    rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_cancel' hleAC]
  have h2 : q ^ d - q ^ (finrank F C + i) = q ^ finrank F C * (q ^ k - q ^ i) := by
    rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_cancel' hd_lo]
  rw [h1, h2]
  field_simp [hc_ne, hd2]

/-- **Counting subspaces internally** (`cor:internal-subspaces`, `ff-rank.tex:4171`):
for subspaces `S' ≤ S` in `V` and `d : ℕ`, the number of `d`-dimensional subspaces `T` with
`S' ≤ T ≤ S` is `qBinom q (dim S - dim S') (d - dim S')`. -/
theorem card_subspace_between {S' S : Submodule F V} (hSS : S' ≤ S) (d : ℕ) :
    (Nat.card {T : Submodule F V // finrank F T = d ∧ S' ≤ T ∧ T ≤ S} : ℝ) =
      qBinom (Fintype.card F)
        ((finrank F S : ℤ) - (finrank F S' : ℤ))
        ((d : ℤ) - (finrank F S' : ℤ)) := by
  let C : Submodule F S := S'.comap S.subtype
  have hC_map : C.map S.subtype = S' := Submodule.map_comap_eq_of_le (by simpa using hSS)
  have hC_dim : finrank F C = finrank F S' := by
    rw [← hC_map, (Submodule.equivMapOfInjective S.subtype Subtype.val_injective C).finrank_eq]
  let e : {T : Submodule F V // finrank F T = d ∧ S' ≤ T ∧ T ≤ S} ≃
      {X : Submodule F S // finrank F X = d ∧ C ≤ X ∧ (⊥ : Submodule F S) ⊓ X = ⊥ ⊓ C} :=
    { toFun := fun T ↦
        ⟨T.1.comap S.subtype,
          by
            have hmap : (T.1.comap S.subtype).map S.subtype = T.1 :=
              Submodule.map_comap_eq_of_le (by simpa using T.2.2.2)
            rw [(Submodule.equivMapOfInjective S.subtype Subtype.val_injective _).finrank_eq,
              hmap, T.2.1],
          Submodule.comap_mono T.2.2.1,
          by simp⟩
      invFun := fun X ↦
        ⟨X.1.map S.subtype,
          by
            rw [← (Submodule.equivMapOfInjective S.subtype Subtype.val_injective X.1).finrank_eq,
              X.2.1],
          hC_map ▸ Submodule.map_mono X.2.2.1,
          by rintro v ⟨x, _, rfl⟩; exact x.2⟩
      left_inv := fun T ↦ Subtype.ext (Submodule.map_comap_eq_of_le (by simpa using T.2.2.2))
      right_inv := fun X ↦
        Subtype.ext (Submodule.comap_map_eq_of_injective Subtype.val_injective _) }
  rw [Nat.card_congr e, card_subspace_contains_disjoint (⊥ : Submodule F S) C d]
  have hsup : (⊥ : Submodule F S) ⊔ C = C := bot_sup_eq C
  rw [hsup, hC_dim]
  simp

/-- **Counting subspaces with prescribed intersection dimension** (`lem:external-subspaces-gen`,
`ff-rank.tex:4186`): for subspaces `A, B ≤ V` with `r = dim(A ⊓ B)` and `d, t : ℕ`, the number of
`d`-dimensional subspaces `X ≤ V` with `B ≤ X` and `dim(A ⊓ X) = t` equals
`q^((dim A - t) * (d - t - dim B + r)) * qBinom q (dim V - dim A - dim B + r) (d - t - dim B + r)
 * qBinom q (dim A - r) (t - r)`. -/
theorem card_subspace_contains_inter_dim (A B : Submodule F V) (d t : ℕ) :
    (Nat.card {X : Submodule F V //
        finrank F X = d ∧ B ≤ X ∧ finrank F (A ⊓ X : Submodule F V) = t} : ℝ) =
      (Fintype.card F : ℝ) ^
          ((finrank F A - t) * (d + finrank F (A ⊓ B : Submodule F V) - t - finrank F B)) *
        qBinom (Fintype.card F)
          ((finrank F V : ℤ) - finrank F A - finrank F B + finrank F (A ⊓ B : Submodule F V))
          ((d : ℤ) - t - finrank F B + finrank F (A ⊓ B : Submodule F V)) *
        qBinom (Fintype.card F)
          ((finrank F A : ℤ) - finrank F (A ⊓ B : Submodule F V))
          ((t : ℤ) - finrank F (A ⊓ B : Submodule F V)) := by
  classical
  set r := finrank F (A ⊓ B : Submodule F V)
  have hrA : r ≤ finrank F A := Submodule.finrank_mono inf_le_left
  have hrB : r ≤ finrank F B := Submodule.finrank_mono inf_le_right
  have hfinV : Finite V := by
    let e : V ≃ₗ[F] (Fin (finrank F V) → F) := (finBasis F V).equivFun
    exact Finite.of_equiv _ e.toEquiv.symm
  have hfinSub : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) (fun _ _ h ↦ SetLike.coe_injective h)
  by_cases ht_lo : t < r
  · have hemp : IsEmpty {X : Submodule F V //
        finrank F X = d ∧ B ≤ X ∧ finrank F (A ⊓ X : Submodule F V) = t} :=
      ⟨fun ⟨X, _, hBX, hAX⟩ ↦ by
        have := Submodule.finrank_mono (inf_le_inf_left A hBX)
        omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero,
      qBinom_of_neg_right _ ((finrank F A : ℤ) - r) (m := (t : ℤ) - r) (by omega), mul_zero]
  by_cases ht_hi : finrank F A < t
  · have hemp : IsEmpty {X : Submodule F V //
        finrank F X = d ∧ B ≤ X ∧ finrank F (A ⊓ X : Submodule F V) = t} :=
      ⟨fun ⟨X, _, _, hAX⟩ ↦ by
        have := Submodule.finrank_mono (inf_le_left (a := A) (b := X))
        omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero,
      qBinom_of_lt _ (n := (finrank F A : ℤ) - r) (m := (t : ℤ) - r) (by omega), mul_zero]
  push Not at ht_lo ht_hi
  let XSet :=
    {X : Submodule F V // finrank F X = d ∧ B ≤ X ∧ finrank F (A ⊓ X : Submodule F V) = t}
  let ASet := {A' : Submodule F V // finrank F A' = t ∧ A ⊓ B ≤ A' ∧ A' ≤ A}
  let f : XSet → ASet := fun X ↦
    ⟨A ⊓ X.1, X.2.2.2, inf_le_inf_left A X.2.2.1, inf_le_left⟩
  have hcard_A : (Nat.card ASet : ℝ) =
      qBinom (Fintype.card F) ((finrank F A : ℤ) - r) ((t : ℤ) - r) :=
    card_subspace_between (inf_le_left (a := A) (b := B)) t
  have hfib (A' : ASet) :
      (Nat.card {X : XSet // f X = A'} : ℝ) =
      (Fintype.card F : ℝ) ^ ((finrank F A - t) * (d + r - t - finrank F B)) *
        qBinom (Fintype.card F)
          ((finrank F V : ℤ) - finrank F A - finrank F B + r)
          ((d : ℤ) - t - finrank F B + r) := by
    let C := A'.1 ⊔ B
    have hAC : A ⊓ C = A'.1 := by
      rw [inf_comm, sup_inf_assoc_of_le B A'.2.2.2, inf_comm B A]
      exact sup_eq_left.mpr A'.2.2.1
    have hA'B : A'.1 ⊓ B = A ⊓ B := by
      apply le_antisymm
      · exact inf_le_inf_right B A'.2.2.2
      · exact le_inf A'.2.2.1 inf_le_right
    have hdimC : finrank F C = t + finrank F B - r := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A'.1 B
      change finrank F C + finrank F (A'.1 ⊓ B : Submodule F V) =
        finrank F A'.1 + finrank F B at hmod
      rw [A'.2.1, hA'B] at hmod
      omega
    have hdimAC : finrank F (A ⊓ C : Submodule F V) = t := by rw [hAC, A'.2.1]
    have hdimA_sup_C : finrank F (A ⊔ C : Submodule F V) = finrank F A + finrank F B - r := by
      have hsup : A ⊔ C = A ⊔ B := by
        change A ⊔ (A'.1 ⊔ B) = A ⊔ B
        rw [← sup_assoc, sup_eq_left.mpr A'.2.2.2]
      rw [hsup]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
      omega
    let e : {X : XSet // f X = A'} ≃
        {X : Submodule F V // finrank F X = d ∧ C ≤ X ∧ A ⊓ X = A ⊓ C} :=
      { toFun := fun X ↦
          ⟨X.1.1, X.1.2.1,
            sup_le (by
              have hEq : A ⊓ X.1.1 = A'.1 := congrArg Subtype.val X.2
              rw [← hEq]; exact inf_le_right) X.1.2.2.1,
            by rw [hAC]; exact congrArg Subtype.val X.2⟩
        invFun := fun X ↦
          ⟨⟨X.1, X.2.1, le_sup_right.trans X.2.2.1, by rw [X.2.2.2, hAC, A'.2.1]⟩,
            Subtype.ext (by change A ⊓ X.1 = A'.1; rw [X.2.2.2, hAC])⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, card_subspace_contains_disjoint A C d, hdimC, hdimAC, hdimA_sup_C]
    have hmodAB := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hleAB : finrank F (A ⊔ B : Submodule F V) ≤ finrank F V := Submodule.finrank_le _
    have h1 : d - (t + finrank F B - r) = d + r - t - finrank F B := by omega
    have h2 : (finrank F V : ℤ) - ((finrank F A + finrank F B - r : ℕ) : ℤ) =
        (finrank F V : ℤ) - finrank F A - finrank F B + r := by omega
    have h3 : (d : ℤ) - ((t + finrank F B - r : ℕ) : ℤ) =
        (d : ℤ) - t - finrank F B + r := by omega
    rw [h1, h2, h3]
  let := Fintype.ofFinite XSet
  let := Fintype.ofFinite ASet
  have hsum : (Nat.card XSet : ℝ) = ∑ A' : ASet, (Nat.card {X : XSet // f X = A'} : ℝ) := by
    simp only [Nat.card_eq_fintype_card]
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma, Nat.cast_sum]
  rw [hsum]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hcard_A]
  ring

/-- **Counting subspaces inside `S` with prescribed intersection dimension with `S'`**
(`cor:internal-subspaces-gen`, `ff-rank.tex:4262`): for `S' ≤ S` and `d, t : ℕ`, the number of
`d`-dimensional subspaces `T ≤ S` with `dim(S' ⊓ T) = t` equals
`q^((dim S' - t) * (d - t)) * qBinom q (dim S - dim S') (d - t) * qBinom q (dim S') t`. -/
theorem card_subspace_le_inter_dim {S' S : Submodule F V} (hSS : S' ≤ S) (d t : ℕ) :
    (Nat.card {T : Submodule F V //
        finrank F T = d ∧ T ≤ S ∧ finrank F (S' ⊓ T : Submodule F V) = t} : ℝ) =
      (Fintype.card F : ℝ) ^ ((finrank F S' - t) * (d - t)) *
        qBinom (Fintype.card F) ((finrank F S : ℤ) - finrank F S') ((d : ℤ) - t) *
        qBinom (Fintype.card F) (finrank F S') t := by
  let A : Submodule F S := S'.comap S.subtype
  have hA_map : A.map S.subtype = S' := Submodule.map_comap_eq_of_le (by simpa using hSS)
  have hA_dim : finrank F A = finrank F S' := by
    rw [← hA_map, (Submodule.equivMapOfInjective S.subtype Subtype.val_injective A).finrank_eq]
  let e : {T : Submodule F V // finrank F T = d ∧ T ≤ S ∧ finrank F (S' ⊓ T : Submodule F V) = t} ≃
      {X : Submodule F S // finrank F X = d ∧ (⊥ : Submodule F S) ≤ X ∧
        finrank F (A ⊓ X : Submodule F S) = t} :=
    { toFun := fun T ↦
        ⟨T.1.comap S.subtype,
          by
            have hmap : (T.1.comap S.subtype).map S.subtype = T.1 :=
              Submodule.map_comap_eq_of_le (by simpa using T.2.2.1)
            rw [(Submodule.equivMapOfInjective S.subtype Subtype.val_injective _).finrank_eq,
              hmap, T.2.1],
          bot_le,
          by
            have hinf : (A ⊓ T.1.comap S.subtype).map S.subtype = S' ⊓ T.1 := by
              rw [Submodule.map_inf _ Subtype.val_injective, hA_map,
                Submodule.map_comap_eq_of_le (by simpa using T.2.2.1)]
            rw [(Submodule.equivMapOfInjective S.subtype Subtype.val_injective _).finrank_eq,
              hinf, T.2.2.2]⟩
      invFun := fun X ↦
        ⟨X.1.map S.subtype,
          by
            rw [← (Submodule.equivMapOfInjective S.subtype Subtype.val_injective X.1).finrank_eq,
              X.2.1],
          by rintro v ⟨x, _, rfl⟩; exact x.2,
          by
            have hinf : (A ⊓ X.1).map S.subtype = S' ⊓ X.1.map S.subtype := by
              rw [Submodule.map_inf _ Subtype.val_injective, hA_map]
            rw [← hinf,
              ← (Submodule.equivMapOfInjective S.subtype Subtype.val_injective _).finrank_eq,
              X.2.2.2]⟩
      left_inv := fun T ↦ Subtype.ext (Submodule.map_comap_eq_of_le (by simpa using T.2.2.1))
      right_inv := fun X ↦
        Subtype.ext (Submodule.comap_map_eq_of_injective Subtype.val_injective _) }
  rw [Nat.card_congr e, card_subspace_contains_inter_dim A (⊥ : Submodule F S) d t]
  have hinf : A ⊓ (⊥ : Submodule F S) = ⊥ := inf_bot_eq A
  rw [hinf, finrank_bot, hA_dim]
  simp

/-- `SubspaceOfDim` form of `lem:external-subspaces-gen` in `Fin n → F`. -/
theorem card_subspaceOfDim_contains_inter_dim {n : ℕ} (A B : Submodule F (Fin n → F)) (d t : ℕ) :
    (Nat.card {X : SubspaceOfDim F n d //
        B ≤ X.1 ∧ finrank F (A ⊓ X.1 : Submodule F (Fin n → F)) = t} : ℝ) =
      (Fintype.card F : ℝ) ^
          ((finrank F A - t) *
            (d + finrank F (A ⊓ B : Submodule F (Fin n → F)) - t - finrank F B)) *
        qBinom (Fintype.card F)
          ((n : ℤ) - finrank F A - finrank F B + finrank F (A ⊓ B : Submodule F (Fin n → F)))
          ((d : ℤ) - t - finrank F B + finrank F (A ⊓ B : Submodule F (Fin n → F))) *
        qBinom (Fintype.card F)
          ((finrank F A : ℤ) - finrank F (A ⊓ B : Submodule F (Fin n → F)))
          ((t : ℤ) - finrank F (A ⊓ B : Submodule F (Fin n → F))) := by
  let e : {X : SubspaceOfDim F n d //
        B ≤ X.1 ∧ finrank F (A ⊓ X.1 : Submodule F (Fin n → F)) = t} ≃
      {X : Submodule F (Fin n → F) //
        finrank F X = d ∧ B ≤ X ∧ finrank F (A ⊓ X : Submodule F (Fin n → F)) = t} :=
    { toFun := fun X ↦ ⟨X.1.1, X.1.2, X.2.1, X.2.2⟩
      invFun := fun X ↦ ⟨⟨X.1, X.2.1⟩, X.2.2.1, X.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, card_subspace_contains_inter_dim A B d t]
  simp

/-- `SubspaceOfDim` form of `cor:internal-subspaces-gen` in `Fin n → F`. -/
theorem card_subspaceOfDim_le_inter_dim {n : ℕ} {S' S : Submodule F (Fin n → F)} (hSS : S' ≤ S)
    (d t : ℕ) :
    (Nat.card {T : SubspaceOfDim F n d //
        T.1 ≤ S ∧ finrank F (S' ⊓ T.1 : Submodule F (Fin n → F)) = t} : ℝ) =
      (Fintype.card F : ℝ) ^ ((finrank F S' - t) * (d - t)) *
        qBinom (Fintype.card F) ((finrank F S : ℤ) - finrank F S') ((d : ℤ) - t) *
        qBinom (Fintype.card F) (finrank F S') t := by
  let e : {T : SubspaceOfDim F n d //
        T.1 ≤ S ∧ finrank F (S' ⊓ T.1 : Submodule F (Fin n → F)) = t} ≃
      {T : Submodule F (Fin n → F) //
        finrank F T = d ∧ T ≤ S ∧ finrank F (S' ⊓ T : Submodule F (Fin n → F)) = t} :=
    { toFun := fun T ↦ ⟨T.1.1, T.1.2, T.2.1, T.2.2⟩
      invFun := fun T ↦ ⟨⟨T.1, T.2.1⟩, T.2.2.1, T.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, card_subspace_le_inter_dim hSS d t]

end SubspaceCounting

end Papers.arxiv_2410_20094
