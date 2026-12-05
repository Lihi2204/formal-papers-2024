module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Kravitz, "Relative sizes of iterated
   sumsets", arXiv:2412.18598, https://arxiv.org/abs/2412.18598, DOI:
   https://doi.org/10.1016/j.jnt.2025.01.007. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18598.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Scale Sumset Estimates for the Alternative Construction in the Integers

Formalization of Sections 4.1 and 4.2 (`lem:sumset-of-union`, `lem:sumset-full-expansion`, and
`lem:sumset-at-scales`) of Noah Kravitz, *Relative sizes of iterated sumsets* (`arXiv:2412.18598`).

## Main declarations

* `lem_sumset_of_union`, `lem_sumset_of_union_subset`, `lem_sumset_of_union_card`,
  `lem_sumset_of_union_superset`: bounds on the `h`-fold iterated sumset of a finite union of
  identity-containing finsets.
* `lem_sumset_full_expansion`, `card_add_eq_mul_of_gap`: cardinality multiplication when
  difference sets intersect only at `0` (and the integer interval-vs-separated-set criterion).
* `clumpRel`, `clumpSetoid`, `clumpFiber`, `clumpMin`, `clumpMax`, `clumpExponent`:
  equivalence relation grouping scales separated by at most `γ - 1`, and the resulting
  sumset exponent.
* `lem_sumset_at_scales`, `lem_sumset_at_scales_pow`: quantitative asymptotic bounds on
  `#(M ^ γ • ⋃ i, M ^ (α i) • [0, M])`.

## Source correspondence

* Section 4.1 (`lem:sumset-of-union`, `lem:sumset-full-expansion`): `lem_sumset_of_union`,
  `lem_sumset_full_expansion`, `card_add_eq_mul_of_gap`.
* Section 4.2 (`lem:sumset-at-scales`): `clumpSetoid`, `clumpExponent`, `lem_sumset_at_scales`.

## Formalization Notes

None in this module. In `lem_sumset_at_scales`, the lower bound uses `h' = ⌊h / (d + 1)⌋` (as
opposed to `⌊h / d⌋`, which can violate `(d + 1) * h' ≤ h` when `d = 1`) and the explicit
hypothesis `M ≥ 2 * (d + 1)` together with the pairwise gap condition on `α`.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2412_18598

/-! ### Section 4.1: Preliminary lemmas -/

section PreliminaryLemmas

private lemma mem_finset_sum_iff {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (F : ι → Finset G) (x : G) :
    x ∈ ∑ i ∈ s, F i ↔ ∃ f : ι → G, (∀ i ∈ s, f i ∈ F i) ∧ ∑ i ∈ s, f i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Finset.mem_zero, Finset.notMem_empty, false_implies,
      implies_true, true_and, exists_const, eq_comm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih v).mp hv
      refine ⟨fun i ↦ if i = a then u else f i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hu]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [hne, hf i his]
      · rw [Finset.sum_insert ha]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i his ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simp [hne]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f a, hf a (Finset.mem_insert_self a s), ∑ i ∈ s, f i, ?_, ?_⟩
      · exact (ih _).mpr ⟨f, fun i his ↦ hf i (Finset.mem_insert_of_mem his), rfl⟩
      · rw [Finset.sum_insert ha]

private lemma finset_sum_subset_sum {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    {s : Finset ι} {F H : ι → Finset G} (hsub : ∀ i ∈ s, F i ⊆ H i) :
    ∑ i ∈ s, F i ⊆ ∑ i ∈ s, H i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Finset.add_subset_add (hsub a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))

private lemma nsmul_subset_nsmul_of_subset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S T : Finset G} (hST : S ⊆ T) (k : ℕ) : k • S ⊆ k • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_subset_add ih hST

private lemma nsmul_subset_succ_of_zero_mem {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) (k : ℕ) : k • S ⊆ (k + 1) • S := by
  intro x hx
  rw [succ_nsmul, Finset.mem_add]
  exact ⟨x, hx, 0, h0, add_zero x⟩

private lemma nsmul_subset_nsmul_of_zero_mem {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) {a b : ℕ} (hab : a ≤ b) : a • S ⊆ b • S := by
  induction hab with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (nsmul_subset_succ_of_zero_mem h0 _)

private lemma zero_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) (k : ℕ) : (0 : G) ∈ k • S :=
  nsmul_subset_nsmul_of_zero_mem h0 (Nat.zero_le k) (by rw [zero_nsmul, Finset.mem_zero])

private lemma add_nsmul_finset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a b : ℕ) (S : Finset G) : (a + b) • S = a • S + b • S := by
  induction b with
  | zero => rw [Nat.add_zero, zero_nsmul, add_zero]
  | succ b ih => rw [← Nat.add_assoc, succ_nsmul, succ_nsmul, ih, add_assoc]

private lemma sum_nsmul_finset {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (c : ι → ℕ) (S : Finset G) :
    ∑ i ∈ s, c i • S = (∑ i ∈ s, c i) • S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_nsmul_finset]

private lemma card_add_le_finset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) : #(A + B) ≤ #A * #B := by
  rw [← Finset.card_product]
  have hsub : A + B ⊆ (A ×ˢ B).image (fun p : G × G ↦ p.1 + p.2) := by
    intro z hz
    rw [Finset.mem_add] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma card_sum_le_prod_card {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (F : ι → Finset G) :
    #(∑ i ∈ s, F i) ≤ ∏ i ∈ s, #(F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (card_add_le_finset _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Part (i) inclusion of the sumset-of-union lemma: `h • U ⊆ ∑ i, h • A i`. -/
theorem lem_sumset_of_union_subset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {ℓ h : ℕ} (A : Fin ℓ → Finset G) (h0 : ∀ i, (0 : G) ∈ A i) :
    h • (Finset.univ.biUnion A) ⊆ ∑ i : Fin ℓ, h • A i := by
  classical
  let U := Finset.univ.biUnion A
  change h • U ⊆ ∑ i : Fin ℓ, h • A i
  induction h with
  | zero =>
    rw [zero_nsmul]
    intro x hx
    rw [Finset.mem_zero] at hx
    subst hx
    simp only [zero_nsmul]
    have hsum0 : (∑ i : Fin ℓ, (0 : Finset G)) = (0 : Finset G) := by simp
    rw [hsum0, Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul]
    intro x hx
    rw [Finset.mem_add] at hx
    obtain ⟨y, hy, u, hu, rfl⟩ := hx
    have hy_sum := ih hy
    rw [Finset.mem_biUnion] at hu
    obtain ⟨i₀, _, hu₀⟩ := hu
    rw [mem_finset_sum_iff] at hy_sum ⊢
    obtain ⟨f, hf, rfl⟩ := hy_sum
    refine ⟨fun i ↦ if i = i₀ then f i + u else f i, fun i _ ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · subst hi
        rw [succ_nsmul]
        exact Finset.add_mem_add (hf i (Finset.mem_univ i)) hu₀
      · rw [succ_nsmul]
        simpa using Finset.add_mem_add (hf i (Finset.mem_univ i)) (h0 i)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ f (Finset.mem_univ i₀)]
      have hrest : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then f x + u else f x) =
          ∑ x ∈ Finset.univ.erase i₀, f x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
      simp only [↓reduceIte, hrest]
      abel_nf

/-- Part (i) cardinality bound of the sumset-of-union lemma: `#(h • U) ≤ ∏ i, #(h • A i)`. -/
theorem lem_sumset_of_union_card {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {ℓ h : ℕ} (A : Fin ℓ → Finset G) (h0 : ∀ i, (0 : G) ∈ A i) :
    #(h • (Finset.univ.biUnion A)) ≤ ∏ i : Fin ℓ, #(h • A i) :=
  (Finset.card_le_card (lem_sumset_of_union_subset A h0)).trans
    (card_sum_le_prod_card Finset.univ (fun i ↦ h • A i))

/-- Part (ii) inclusion of the sumset-of-union lemma: for `ℓ > 0` and `∑ i, c i ≤ h`,
`∑ i, c i • A i ⊆ h • U`. -/
theorem lem_sumset_of_union_superset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {ℓ h : ℕ} (hℓ : 0 < ℓ) (A : Fin ℓ → Finset G) (h0 : ∀ i, (0 : G) ∈ A i)
    {c : Fin ℓ → ℕ} (hc : ∑ i : Fin ℓ, c i ≤ h) :
    ∑ i : Fin ℓ, c i • A i ⊆ h • (Finset.univ.biUnion A) := by
  let U := Finset.univ.biUnion A
  have h0U : (0 : G) ∈ U :=
    Finset.mem_biUnion.mpr ⟨⟨0, hℓ⟩, Finset.mem_univ _, h0 ⟨0, hℓ⟩⟩
  have hsum_sub : ∑ i : Fin ℓ, c i • A i ⊆ ∑ i : Fin ℓ, c i • U :=
    finset_sum_subset_sum fun i _ ↦
      nsmul_subset_nsmul_of_subset (Finset.subset_biUnion_of_mem A (Finset.mem_univ i)) (c i)
  rw [sum_nsmul_finset] at hsum_sub
  exact hsum_sub.trans (nsmul_subset_nsmul_of_zero_mem h0U hc)

/-- Combined statement of the sumset-of-union lemma for `A : Fin ℓ → Finset G` with `0 ∈ A i`. -/
theorem lem_sumset_of_union {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {ℓ h : ℕ} (A : Fin ℓ → Finset G) (h0 : ∀ i, (0 : G) ∈ A i) :
    let U := Finset.univ.biUnion A
    (h • U ⊆ ∑ i : Fin ℓ, h • A i) ∧
    #(h • U) ≤ ∏ i : Fin ℓ, #(h • A i) ∧
    (0 < ℓ → ∀ c : Fin ℓ → ℕ, ∑ i, c i ≤ h → ∑ i, c i • A i ⊆ h • U) :=
  ⟨lem_sumset_of_union_subset A h0, lem_sumset_of_union_card A h0,
    fun hℓ _ hc ↦ lem_sumset_of_union_superset hℓ A h0 hc⟩

/-- If `(A - A) ∩ (B - B) = {0}`, then `#(A + B) = #A * #B`. -/
theorem lem_sumset_full_expansion {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (_hA : A.Nonempty) (_hB : B.Nonempty)
    (hinter : ∀ x ∈ A - A, x ∈ B - B → x = 0) :
    #(A + B) = #A * #B := by
  have hinj : (↑(A ×ˢ B) : Set (G × G)).InjOn (fun p ↦ p.1 + p.2) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    have hdiff : a₁ - a₂ = b₂ - b₁ := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm b₂ a₂]
      exact heq
    have hz : a₁ - a₂ = 0 :=
      hinter _ (Finset.sub_mem_sub h1.1 h2.1) (hdiff ▸ Finset.sub_mem_sub h2.2 h1.2)
    exact Prod.ext (sub_eq_zero.mp hz) ((sub_eq_zero.mp (hz ▸ hdiff).symm).symm)
  rw [show A + B = (A ×ˢ B).image (fun p : G × G ↦ p.1 + p.2) by
    ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]; tauto]
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Diameter-vs-separation criterion on `ℤ`: if `max A - min A < X` and distinct elements of
`B` differ by at least `X`, then `#(A + B) = #A * #B`. -/
theorem card_add_eq_mul_of_gap {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty)
    {X : ℤ} (hdiam : A.max' hA - A.min' hA < X)
    (hsep : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → X ≤ |b₁ - b₂|) :
    #(A + B) = #A * #B := by
  refine lem_sumset_full_expansion hA hB fun x hxA hxB ↦ ?_
  rw [Finset.mem_sub] at hxA hxB
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hxA
  obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := hxB
  have ha₁_le := Finset.le_max' A a₁ ha₁
  have ha₁_ge := Finset.min'_le A a₁ ha₁
  have ha₂_le := Finset.le_max' A a₂ ha₂
  have ha₂_ge := Finset.min'_le A a₂ ha₂
  have habs_lt : |a₁ - a₂| < X := abs_lt.mpr ⟨by linarith, by linarith⟩
  by_contra hne
  have hbne : b₁ ≠ b₂ := by rintro rfl; exact hne (by rw [← heq, sub_self])
  have hX_le : X ≤ |b₁ - b₂| := hsep b₁ hb₁ b₂ hb₂ hbne
  rw [heq] at hX_le
  exact absurd (lt_of_le_of_lt hX_le habs_lt) (lt_irrefl X)

end PreliminaryLemmas

/-! ### Section 4.2: Clump equivalence relation and sumset estimate at scales -/

section MainEstimate

/-- Adjacency relation grouping two scale indices `i, j` when `|α i - α j| ≤ γ - 1`. -/
def clumpRel {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (i j : Fin (d + 1)) : Prop :=
  Int.natAbs ((α i : ℤ) - α j) ≤ γ - 1

/-- Definitional unfolding of `clumpRel`. -/
theorem clumpRel_def {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (i j : Fin (d + 1)) :
    clumpRel α γ i j ↔ Int.natAbs ((α i : ℤ) - α j) ≤ γ - 1 :=
  Iff.rfl

private lemma clumpRel_symm {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) {i j : Fin (d + 1)}
    (h : clumpRel α γ i j) : clumpRel α γ j i := by
  rw [clumpRel_def, ← Int.natAbs_neg, neg_sub]
  exact h

/-- Equivalence relation generated by `clumpRel α γ` on `Fin (d + 1)`. -/
def clumpSetoid {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) : Setoid (Fin (d + 1)) where
  r := Relation.EqvGen (clumpRel α γ)
  iseqv := Relation.EqvGen.is_equivalence _

/-- Definitional unfolding of `clumpSetoid`. -/
theorem clumpSetoid_def {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (i j : Fin (d + 1)) :
    (clumpSetoid α γ).r i j ↔
      Relation.EqvGen (fun a b ↦ Int.natAbs ((α a : ℤ) - α b) ≤ γ - 1) i j :=
  Iff.rfl

/-- Characterization of equivalence in `clumpSetoid`. -/
theorem clumpSetoid_iff {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (i j : Fin (d + 1)) :
    (clumpSetoid α γ).r i j ↔ Relation.EqvGen (clumpRel α γ) i j :=
  Iff.rfl

/-- One-step neighborhood expansion along `clumpRel`. -/
def clumpReachStep {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (S : Finset (Fin (d + 1))) :
    Finset (Fin (d + 1)) :=
  S ∪ Finset.univ.filter (fun j ↦ ∃ x ∈ S, Int.natAbs ((α x : ℤ) - α j) ≤ γ - 1)

/-- `(d + 1)`-step reachability finset from `i` under `clumpRel`. -/
def clumpReach {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (i : Fin (d + 1)) :
    Finset (Fin (d + 1)) :=
  (clumpReachStep α γ)^[d + 1] {i}

private lemma clumpReachStep_mem_eqvGen {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ)
    (i : Fin (d + 1)) (k : ℕ) :
    ∀ j ∈ (clumpReachStep α γ)^[k] {i}, Relation.EqvGen (clumpRel α γ) i j := by
  induction k with
  | zero =>
    intro j hj
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hj
    rw [hj]
    exact Relation.EqvGen.refl i
  | succ k ih =>
    intro j hj
    rw [Function.iterate_succ_apply'] at hj
    simp only [clumpReachStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    rcases hj with hj | ⟨x, hx, hrel⟩
    · exact ih j hj
    · exact Relation.EqvGen.trans _ x _ (ih x hx) (Relation.EqvGen.rel _ _ hrel)

private lemma clumpReachStep_stabilizes {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ)
    (i : Fin (d + 1)) :
    clumpReachStep α γ (clumpReach α γ i) = clumpReach α γ i := by
  have hex : ∃ k < d + 1,
      clumpReachStep α γ ((clumpReachStep α γ)^[k] {i}) = (clumpReachStep α γ)^[k] {i} := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ d + 1, k + 1 ≤ #((clumpReachStep α γ)^[k] {i}) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hssub : (clumpReachStep α γ)^[k] {i} ⊂
            clumpReachStep α γ ((clumpReachStep α γ)^[k] {i}) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, (hno k hk).symm⟩
        have hlt_card := Finset.card_lt_card hssub
        change #((clumpReachStep α γ)^[k] {i}) <
          #((clumpReachStep α γ) ((clumpReachStep α γ)^[k] {i})) at hlt_card
        rw [← Function.iterate_succ_apply' (f := clumpReachStep α γ)] at hlt_card
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk)) hlt_card)
    have hbig := hcard (d + 1) le_rfl
    have hle : #((clumpReachStep α γ)^[d + 1] {i}) ≤ d + 1 := by
      simpa using Finset.card_le_univ ((clumpReachStep α γ)^[d + 1] {i})
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hfix_ge : ∀ m, k ≤ m → (clumpReachStep α γ)^[m] {i} = (clumpReachStep α γ)^[k] {i} := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction t with
    | zero => simp
    | succ t iht =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', iht (Nat.le_add_right k t), hfix]
  rw [clumpReach, hfix_ge (d + 1) (Nat.le_of_lt hk), hfix]

/-- Decidability of `clumpSetoid α γ` via `(d + 1)`-step reachability. -/
theorem clumpReach_iff_clumpSetoid {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ)
    (i j : Fin (d + 1)) :
    j ∈ clumpReach α γ i ↔ (clumpSetoid α γ).r i j := by
  constructor
  · exact clumpReachStep_mem_eqvGen α γ i (d + 1) j
  · intro hij
    have hinv : ∀ a b, Relation.EqvGen (clumpRel α γ) a b →
        (a ∈ clumpReach α γ i ↔ b ∈ clumpReach α γ i) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        have hfix := clumpReachStep_stabilizes α γ i
        constructor
        · intro ha
          rw [← hfix]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, h⟩)
        · intro hb
          rw [← hfix]
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, clumpRel_symm α γ h⟩)
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hi_mem : i ∈ clumpReach α γ i := by
      have hmono : ∀ k, {i} ⊆ (clumpReachStep α γ)^[k] {i} := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans Finset.subset_union_left
      exact hmono (d + 1) (Finset.mem_singleton_self i)
    exact (hinv i j hij).mp hi_mem

instance clumpSetoid_decidableRel {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) :
    DecidableRel (clumpSetoid α γ).r :=
  fun i j ↦ decidable_of_iff (j ∈ clumpReach α γ i) (clumpReach_iff_clumpSetoid α γ i j)

/-- The finset of indices belonging to equivalence class `C : Quotient (clumpSetoid α γ)`. -/
def clumpFiber {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (C : Quotient (clumpSetoid α γ)) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter (fun i ↦ Quotient.mk (clumpSetoid α γ) i = C)

/-- Definitional unfolding of `clumpFiber`. -/
theorem clumpFiber_def {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (C : Quotient (clumpSetoid α γ)) :
    clumpFiber α γ C = Finset.univ.filter (fun i ↦ Quotient.mk (clumpSetoid α γ) i = C) :=
  rfl

/-- Membership characterization for `clumpFiber`. -/
@[simp, grind =]
theorem mem_clumpFiber_iff {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ)
    (C : Quotient (clumpSetoid α γ)) (i : Fin (d + 1)) :
    i ∈ clumpFiber α γ C ↔ Quotient.mk (clumpSetoid α γ) i = C := by
  simp [clumpFiber]

/-- Every equivalence class fiber in `Quotient (clumpSetoid α γ)` is nonempty. -/
theorem clumpFiber_nonempty {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ)
    (C : Quotient (clumpSetoid α γ)) :
    (clumpFiber α γ C).Nonempty :=
  Quotient.inductionOn C fun i ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Minimum scale `C_min` in equivalence class `C`. -/
def clumpMin {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (C : Quotient (clumpSetoid α γ)) : ℕ :=
  ((clumpFiber α γ C).image α).min' ((clumpFiber_nonempty α γ C).image α)

/-- Maximum scale `C_max` in equivalence class `C`. -/
def clumpMax {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (C : Quotient (clumpSetoid α γ)) : ℕ :=
  ((clumpFiber α γ C).image α).max' ((clumpFiber_nonempty α γ C).image α)

/-- Sumset exponent `∑ C, (C_max - C_min + γ + 1)` associated with `(α, γ)`. -/
def clumpExponent {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) : ℕ :=
  ∑ C : Quotient (clumpSetoid α γ), (clumpMax α γ C - clumpMin α γ C + γ + 1)

/-- Definitional unfolding of `clumpExponent`. -/
theorem clumpExponent_def {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) :
    clumpExponent α γ =
      ∑ C : Quotient (clumpSetoid α γ), (clumpMax α γ C - clumpMin α γ C + γ + 1) :=
  rfl

/-- Product of `M ^ (C_max - C_min + γ + 1)` over all equivalence classes equals
`M ^ clumpExponent α γ`. -/
theorem prod_clump_eq_pow_clumpExponent {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (M : ℝ) :
    ∏ C : Quotient (clumpSetoid α γ), M ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) =
      M ^ clumpExponent α γ := by
  rw [clumpExponent_def, Finset.prod_pow_eq_pow_sum]

/-! #### Interval structure of equivalence classes under `StrictMono α` -/

private def betweenClump {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (i j : Fin (d + 1)) : Prop :=
  ∀ m : Fin d, min (i : ℕ) (j : ℕ) ≤ m → (m : ℕ) + 1 ≤ max (i : ℕ) (j : ℕ) →
    α m.succ - α m.castSucc ≤ γ - 1

private lemma betweenClump_refl {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) (i : Fin (d + 1)) :
    betweenClump α γ i i := fun m h1 h2 ↦ by simp only [min_self, max_self] at h1 h2; omega

private lemma betweenClump_symm {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) {i j : Fin (d + 1)}
    (h : betweenClump α γ i j) : betweenClump α γ j i := fun m h1 h2 ↦ by
  rw [min_comm] at h1; rw [max_comm] at h2; exact h m h1 h2

private lemma betweenClump_trans {d : ℕ} (α : Fin (d + 1) → ℕ) (γ : ℕ) {a b c : Fin (d + 1)}
    (hab : betweenClump α γ a b) (hbc : betweenClump α γ b c) :
    betweenClump α γ a c := by
  intro m hm1 hm2
  by_cases h1 : min (b : ℕ) (c : ℕ) ≤ m ∧ (m : ℕ) + 1 ≤ max (b : ℕ) (c : ℕ)
  · exact hbc m h1.1 h1.2
  · exact hab m (by omega) (by omega)

private lemma clumpSetoid_iff_betweenClump {d : ℕ} {α : Fin (d + 1) → ℕ}
    (hα : StrictMono α) (γ : ℕ) (i j : Fin (d + 1)) :
    (clumpSetoid α γ).r i j ↔ betweenClump α γ i j := by
  constructor
  · intro hij
    induction hij with
    | rel a b hab =>
      intro m hm1 hm2
      have hα_lo : α (min a b) ≤ α m.castSucc :=
        hα.monotone (Fin.le_def.mpr (by simpa [Fin.val_min] using hm1))
      have hα_hi : α m.succ ≤ α (max a b) :=
        hα.monotone (Fin.le_def.mpr (by simpa [Fin.val_max] using hm2))
      have hα_step : α m.castSucc ≤ α m.succ := hα.monotone m.castSucc_le_succ
      have hab_nat : α (max a b) - α (min a b) ≤ γ - 1 := by
        rw [clumpRel_def] at hab
        rcases le_total a b with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          have hleα : α a ≤ α b := hα.monotone hle
          omega
        · rw [min_eq_right hle, max_eq_left hle]
          have hleα : α b ≤ α a := hα.monotone hle
          omega
      omega
    | refl a => exact betweenClump_refl α γ a
    | symm _ _ _ ih => exact betweenClump_symm α γ ih
    | trans _ _ _ _ _ ih1 ih2 => exact betweenClump_trans α γ ih1 ih2
  · suffices hle : ∀ a b : Fin (d + 1), a ≤ b → betweenClump α γ a b →
        Relation.EqvGen (clumpRel α γ) a b by
      intro hbtw
      rcases le_total i j with hij | hji
      · exact hle i j hij hbtw
      · exact Relation.EqvGen.symm _ _ (hle j i hji (betweenClump_symm α γ hbtw))
    intro a b hab hbtw
    have hdiff : ∀ k : ℕ, ∀ x y : Fin (d + 1), x ≤ y → (y : ℕ) - (x : ℕ) = k →
        betweenClump α γ x y → Relation.EqvGen (clumpRel α γ) x y := by
      intro k
      induction k with
      | zero =>
        intro x y hxy hsub _
        have hxeq : x = y := Fin.ext (by omega)
        subst hxeq
        exact Relation.EqvGen.refl x
      | succ k ih =>
        intro x y hxy hsub hbxy
        let m : Fin d := ⟨(y : ℕ) - 1, by omega⟩
        have hm_succ : m.succ = y := Fin.ext (by change (y : ℕ) - 1 + 1 = (y : ℕ); omega)
        have hstep : α m.succ - α m.castSucc ≤ γ - 1 :=
          hbxy m (by rw [Nat.min_eq_left hxy]; change (x : ℕ) ≤ (y : ℕ) - 1; omega)
            (by rw [Nat.max_eq_right hxy]; change (y : ℕ) - 1 + 1 ≤ (y : ℕ); omega)
        have hrel : clumpRel α γ m.castSucc y := by
          rw [clumpRel_def, ← hm_succ]
          have hleα : α m.castSucc ≤ α m.succ := hα.monotone m.castSucc_le_succ
          omega
        have hx_le : x ≤ m.castSucc := Fin.le_def.mpr (by change (x : ℕ) ≤ (y : ℕ) - 1; omega)
        have hb' : betweenClump α γ x m.castSucc := fun t ht1 ht2 ↦ by
          rw [Nat.min_eq_left hx_le] at ht1
          rw [Nat.max_eq_right hx_le] at ht2
          exact hbxy t (by rw [Nat.min_eq_left hxy]; exact ht1)
            (by
              rw [Nat.max_eq_right hxy]
              change _ ≤ (y : ℕ) - 1 at ht2
              omega)
        exact Relation.EqvGen.trans _ m.castSucc _
          (ih x m.castSucc hx_le (by change (y : ℕ) - 1 - (x : ℕ) = k; omega) hb')
          (Relation.EqvGen.rel _ _ hrel)
    exact hdiff ((b : ℕ) - (a : ℕ)) a b hab rfl hbtw

private lemma clumpFiber_convex {d : ℕ} {α : Fin (d + 1) → ℕ} (hα : StrictMono α) (γ : ℕ)
    {C : Quotient (clumpSetoid α γ)} {i j k : Fin (d + 1)}
    (hi : i ∈ clumpFiber α γ C) (hj : j ∈ clumpFiber α γ C) (hik : i ≤ k) (hkj : k ≤ j) :
    k ∈ clumpFiber α γ C := by
  simp only [clumpFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
  have hbtw := (clumpSetoid_iff_betweenClump hα γ i j).mp (Quotient.exact (hi.trans hj.symm))
  have hbtw_ik : betweenClump α γ i k := fun m hm1 hm2 ↦ by
    rw [Nat.min_eq_left hik] at hm1
    rw [Nat.max_eq_right hik] at hm2
    exact hbtw m (by rw [Nat.min_eq_left (hik.trans hkj)]; exact hm1)
      (by rw [Nat.max_eq_right (hik.trans hkj)]; exact hm2.trans hkj)
  exact (Quotient.sound ((clumpSetoid_iff_betweenClump hα γ i k).mpr hbtw_ik)).symm.trans hi

private lemma clumpFiber_eq_Icc {d : ℕ} {α : Fin (d + 1) → ℕ} (hα : StrictMono α) (γ : ℕ)
    (C : Quotient (clumpSetoid α γ)) :
    let hne := clumpFiber_nonempty α γ C
    clumpFiber α γ C = Finset.Icc ((clumpFiber α γ C).min' hne) ((clumpFiber α γ C).max' hne) := by
  intro hne
  ext k
  rw [Finset.mem_Icc]
  exact ⟨fun hk ↦ ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩,
    fun ⟨hlo, hhi⟩ ↦ clumpFiber_convex hα γ (Finset.min'_mem _ hne) (Finset.max'_mem _ hne) hlo hhi⟩

private lemma clumpMin_eq_alpha_min' {d : ℕ} {α : Fin (d + 1) → ℕ} (hα : StrictMono α) (γ : ℕ)
    (C : Quotient (clumpSetoid α γ)) :
    clumpMin α γ C = α ((clumpFiber α γ C).min' (clumpFiber_nonempty α γ C)) := by
  have hne := clumpFiber_nonempty α γ C
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem α (Finset.min'_mem _ hne)))
    (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact hα.monotone (Finset.min'_le _ i hi)

private lemma clumpMax_eq_alpha_max' {d : ℕ} {α : Fin (d + 1) → ℕ} (hα : StrictMono α) (γ : ℕ)
    (C : Quotient (clumpSetoid α γ)) :
    clumpMax α γ C = α ((clumpFiber α γ C).max' (clumpFiber_nonempty α γ C)) := by
  have hne := clumpFiber_nonempty α γ C
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_image_of_mem α (Finset.max'_mem _ hne)))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact hα.monotone (Finset.le_max' _ i hi)

private lemma clumpMin_le_alpha_of_mem {d : ℕ} {α : Fin (d + 1) → ℕ} (hα : StrictMono α) (γ : ℕ)
    {C : Quotient (clumpSetoid α γ)} {i : Fin (d + 1)} (hi : i ∈ clumpFiber α γ C) :
    clumpMin α γ C ≤ α i := by
  rw [clumpMin_eq_alpha_min' hα]
  exact hα.monotone (Finset.min'_le _ i hi)

private lemma alpha_le_clumpMax_of_mem {d : ℕ} {α : Fin (d + 1) → ℕ} (hα : StrictMono α) (γ : ℕ)
    {C : Quotient (clumpSetoid α γ)} {i : Fin (d + 1)} (hi : i ∈ clumpFiber α γ C) :
    α i ≤ clumpMax α γ C := by
  rw [clumpMax_eq_alpha_max' hα]
  exact hα.monotone (Finset.le_max' _ i hi)

private lemma clumpMax_add_gap_le_clumpMin {d : ℕ} {α : Fin (d + 1) → ℕ} (hα : StrictMono α)
    {γ : ℕ} (_hγ : 1 ≤ γ)
    (hgap : ∀ i j : Fin (d + 1),
      Int.natAbs ((α i : ℤ) - α j) ≤ γ - 1 ∨ γ + 2 ≤ Int.natAbs ((α i : ℤ) - α j))
    {C₁ C₂ : Quotient (clumpSetoid α γ)} (hne : C₁ ≠ C₂)
    (hmin : clumpMin α γ C₁ ≤ clumpMin α γ C₂) :
    clumpMax α γ C₁ + γ + 2 ≤ clumpMin α γ C₂ := by
  let lo₁ := (clumpFiber α γ C₁).min' (clumpFiber_nonempty α γ C₁)
  let hi₁ := (clumpFiber α γ C₁).max' (clumpFiber_nonempty α γ C₁)
  let lo₂ := (clumpFiber α γ C₂).min' (clumpFiber_nonempty α γ C₂)
  have hlo₁_mem : lo₁ ∈ clumpFiber α γ C₁ := Finset.min'_mem _ _
  have hhi₁_mem : hi₁ ∈ clumpFiber α γ C₁ := Finset.max'_mem _ _
  have hlo₂_mem : lo₂ ∈ clumpFiber α γ C₂ := Finset.min'_mem _ _
  rw [clumpMin_eq_alpha_min' hα, clumpMin_eq_alpha_min' hα] at hmin
  have hlo_lt : lo₁ < lo₂ := by
    rcases lt_trichotomy lo₁ lo₂ with h | h | h
    · exact h
    · exact absurd ((Finset.mem_filter.mp hlo₁_mem).2.symm.trans
        (congrArg _ h |>.trans (Finset.mem_filter.mp hlo₂_mem).2)) hne
    · exfalso; have hlt := hα h; change α lo₁ ≤ α lo₂ at hmin; omega
  have hhi₁_lt_lo₂ : hi₁ < lo₂ := by
    by_contra hnot
    push Not at hnot
    have hlo₂_in_C₁ := clumpFiber_convex hα γ hlo₁_mem hhi₁_mem (le_of_lt hlo_lt) hnot
    exact hne ((Finset.mem_filter.mp hlo₂_in_C₁).2.symm.trans (Finset.mem_filter.mp hlo₂_mem).2)
  have hhi₁_lt_d : (hi₁ : ℕ) < d := by
    have h1 : (hi₁ : ℕ) < (lo₂ : ℕ) := Fin.lt_def.mp hhi₁_lt_lo₂
    have h2 : (lo₂ : ℕ) < d + 1 := lo₂.isLt
    omega
  let m : Fin d := ⟨(hi₁ : ℕ), hhi₁_lt_d⟩
  have hm_succ_le : m.succ ≤ lo₂ := Fin.le_def.mpr (Fin.lt_def.mp hhi₁_lt_lo₂)
  have hnot_mem : m.succ ∉ clumpFiber α γ C₁ := by
    intro hmem
    have hle := Finset.le_max' _ m.succ hmem
    have hlt : hi₁ < m.succ := Fin.lt_def.mpr (by change (hi₁ : ℕ) < (hi₁ : ℕ) + 1; omega)
    exact absurd hle (not_le_of_gt hlt)
  have hnot_rel : ¬ clumpRel α γ hi₁ m.succ := by
    intro hrel
    have hq1 : Quotient.mk (clumpSetoid α γ) hi₁ = C₁ := (Finset.mem_filter.mp hhi₁_mem).2
    have hq2 : Quotient.mk (clumpSetoid α γ) hi₁ = Quotient.mk (clumpSetoid α γ) m.succ :=
      Quotient.sound (Relation.EqvGen.rel _ _ hrel)
    exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2.symm.trans hq1⟩)
  rw [clumpRel_def] at hnot_rel
  rcases hgap hi₁ m.succ with hsmall | hlarge
  · exact absurd hsmall hnot_rel
  · have hlt_α : α hi₁ < α m.succ :=
      hα (Fin.lt_def.mpr (by change (hi₁ : ℕ) < (hi₁ : ℕ) + 1; omega))
    have hle_α : α m.succ ≤ α lo₂ := hα.monotone hm_succ_le
    rw [clumpMax_eq_alpha_max' hα, clumpMin_eq_alpha_min' hα]
    change α hi₁ + γ + 2 ≤ α lo₂
    omega

/-! #### Main scale sumset estimate (`lem:sumset-at-scales`) -/

private def scaleSet (M : ℕ) (e : ℕ) : Finset ℤ :=
  (Finset.Icc 0 (M : ℤ)).image ((M : ℤ) ^ e * ·)

private lemma zero_mem_scaleSet (M e : ℕ) : (0 : ℤ) ∈ scaleSet M e :=
  Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg M⟩, by ring⟩

private lemma nsmul_scaleSet (M e h : ℕ) :
    h • scaleSet M e = (Finset.Icc 0 ((h : ℤ) * M)).image ((M : ℤ) ^ e * ·) := by
  let φ : ℤ →+ ℤ := AddMonoidHom.mulLeft ((M : ℤ) ^ e)
  change h • (Finset.Icc 0 (M : ℤ)).image φ = (Finset.Icc 0 ((h : ℤ) * M)).image φ
  rw [nsmul_image_addMonoidHom, nsmul_Icc_int (Nat.cast_nonneg M), mul_zero]

private lemma mem_nsmul_scaleSet_iff {M e h : ℕ} {x : ℤ} :
    x ∈ h • scaleSet M e ↔ ∃ t : ℤ, 0 ≤ t ∧ t ≤ (h : ℤ) * M ∧ (M : ℤ) ^ e * t = x := by
  rw [nsmul_scaleSet]
  simp only [Finset.mem_image, Finset.mem_Icc, and_assoc]

private lemma dvd_of_mem_sum_nsmul_scaleSet {d M h' : ℕ} {S : Finset (Fin (d + 1))}
    {α : Fin (d + 1) → ℕ} {e₀ : ℕ} (he₀ : ∀ i ∈ S, e₀ ≤ α i) {x : ℤ}
    (hx : x ∈ ∑ i ∈ S, h' • scaleSet M (α i)) :
    (M : ℤ) ^ e₀ ∣ x := by
  rw [mem_finset_sum_iff] at hx
  obtain ⟨f, hf, rfl⟩ := hx
  refine Finset.dvd_sum fun i hi ↦ ?_
  obtain ⟨t, _, _, hteq⟩ := mem_nsmul_scaleSet_iff.mp (hf i hi)
  rw [← hteq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (M : ℤ) (he₀ i hi)) t

private lemma bounds_of_mem_sum_nsmul_scaleSet {d M h' : ℕ} (hM_pos : 0 < M)
    {S : Finset (Fin (d + 1))} {α : Fin (d + 1) → ℕ} {e₁ : ℕ}
    (he₁ : ∀ i ∈ S, α i ≤ e₁) {x : ℤ}
    (hx : x ∈ ∑ i ∈ S, h' • scaleSet M (α i)) :
    0 ≤ x ∧ x ≤ (#S : ℤ) * h' * (M : ℤ) ^ (e₁ + 1) := by
  classical
  rw [mem_finset_sum_iff] at hx
  obtain ⟨f, hf, rfl⟩ := hx
  have hterm : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ (h' : ℤ) * (M : ℤ) ^ (e₁ + 1) := by
    intro i hi
    obtain ⟨t, ht0, htM, hteq⟩ := mem_nsmul_scaleSet_iff.mp (hf i hi)
    have hM_nn : (0 : ℤ) ≤ M := Nat.cast_nonneg M
    have hpow_le : (M : ℤ) ^ α i ≤ (M : ℤ) ^ e₁ :=
      pow_le_pow_right₀ (by exact_mod_cast hM_pos) (he₁ i hi)
    refine ⟨hteq ▸ mul_nonneg (pow_nonneg hM_nn _) ht0, ?_⟩
    rw [← hteq]
    calc (M : ℤ) ^ α i * t
        ≤ (M : ℤ) ^ α i * ((h' : ℤ) * M) := mul_le_mul_of_nonneg_left htM (pow_nonneg hM_nn _)
      _ ≤ (M : ℤ) ^ e₁ * ((h' : ℤ) * M) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (Nat.cast_nonneg h') hM_nn)
      _ = (h' : ℤ) * (M : ℤ) ^ (e₁ + 1) := by rw [pow_succ]; ring
  exact ⟨Finset.sum_nonneg fun i hi ↦ (hterm i hi).1,
    (Finset.sum_le_sum fun i hi ↦ (hterm i hi).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)⟩

private lemma Icc_add_mul_Icc_superset {A B step : ℕ} (hstep : 0 < step) (hstep_le : step ≤ A) :
    Finset.Icc 0 ((step : ℤ) * B) ⊆
      Finset.Icc 0 (A : ℤ) + (Finset.Icc 0 (B : ℤ)).image ((step : ℤ) * ·) := by
  intro x hx
  rw [Finset.mem_Icc] at hx
  have hstep_pos : (0 : ℤ) < step := by exact_mod_cast hstep
  let q := x / (step : ℤ)
  let r := x % (step : ℤ)
  have hq0 : 0 ≤ q := Int.ediv_nonneg hx.1 hstep_pos.le
  have hqB : q ≤ B := Int.ediv_le_of_le_mul hstep_pos (by linarith)
  have hr0 : 0 ≤ r := Int.emod_nonneg x hstep_pos.ne'
  have hr_lt : r < step := Int.emod_lt_of_pos x hstep_pos
  have hr_le : r ≤ A := by omega
  rw [Finset.mem_add]
  refine ⟨r, Finset.mem_Icc.mpr ⟨hr0, hr_le⟩, (step : ℤ) * q,
    Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq0, hqB⟩, rfl⟩, ?_⟩
  have hdiv := Int.emod_add_mul_ediv x (step : ℤ)
  linarith

private lemma scale_interval_step_subset {M e₀ e₁ e₂ h' : ℕ} (hM_pos : 0 < M)
    (he01 : e₀ ≤ e₁) (he12 : e₁ ≤ e₂) (hstep_pow : M ^ (e₂ - e₀) ≤ h' * M ^ (e₁ - e₀ + 1)) :
    (Finset.Icc 0 ((h' : ℤ) * (M : ℤ) ^ (e₂ - e₀ + 1))).image ((M : ℤ) ^ e₀ * ·) ⊆
      (Finset.Icc 0 ((h' : ℤ) * (M : ℤ) ^ (e₁ - e₀ + 1))).image ((M : ℤ) ^ e₀ * ·) +
        h' • scaleSet M e₂ := by
  have hIcc := Icc_add_mul_Icc_superset (A := h' * M ^ (e₁ - e₀ + 1)) (B := h' * M)
    (step := M ^ (e₂ - e₀)) (pow_pos hM_pos _) hstep_pow
  intro z hz
  rw [Finset.mem_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hmul_eq : (M : ℤ) ^ (e₂ - e₀) * ((h' : ℤ) * M) = (h' : ℤ) * (M : ℤ) ^ (e₂ - e₀ + 1) := by
    rw [mul_left_comm, ← pow_succ]
  have hx' : x ∈ Finset.Icc 0 ((M ^ (e₂ - e₀) : ℕ) * ((h' * M : ℕ) : ℤ)) := by
    push_cast; rw [hmul_eq]; exact hx
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (hIcc hx')
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_add]
  refine ⟨(M : ℤ) ^ e₀ * a, Finset.mem_image.mpr ⟨a, by simpa using ha, rfl⟩,
    (M : ℤ) ^ e₀ * ((M ^ (e₂ - e₀) : ℕ) * t), ?_, ?_⟩
  · rw [nsmul_scaleSet, Finset.mem_image]
    refine ⟨t, by simpa using ht, ?_⟩
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (he01.trans he12)]
  · rw [← mul_add, hab]

private lemma omega'_interval_subset {d M γ h' : ℕ} {α : Fin (d + 1) → ℕ}
    (hα : StrictMono α) (_hγ : 1 ≤ γ) (hM : 2 * (d + 1) ≤ M) (hh' : M ^ (γ - 1) ≤ h')
    (C : Quotient (clumpSetoid α γ)) :
    let lo := (clumpFiber α γ C).min' (clumpFiber_nonempty α γ C)
    let hi := (clumpFiber α γ C).max' (clumpFiber_nonempty α γ C)
    (Finset.Icc 0 ((h' : ℤ) * (M : ℤ) ^ (α hi - α lo + 1))).image ((M : ℤ) ^ α lo * ·) ⊆
      ∑ i ∈ clumpFiber α γ C, h' • scaleSet M (α i) := by
  intro lo hi
  have hM_pos : 0 < M := by omega
  rw [clumpFiber_eq_Icc hα γ C]
  have hlo_mem : lo ∈ clumpFiber α γ C := Finset.min'_mem _ _
  have hhi_mem : hi ∈ clumpFiber α γ C := Finset.max'_mem _ _
  have hlo_le_hi : lo ≤ hi := Finset.min'_le _ hi hhi_mem
  have hbtw : betweenClump α γ lo hi := (clumpSetoid_iff_betweenClump hα γ lo hi).mp
    (Quotient.exact ((Finset.mem_filter.mp hlo_mem).2.trans (Finset.mem_filter.mp hhi_mem).2.symm))
  have hind : ∀ k : ℕ, (lo : ℕ) + k ≤ (hi : ℕ) →
      ∃ kfin : Fin (d + 1), (kfin : ℕ) = (lo : ℕ) + k ∧
        (Finset.Icc 0 ((h' : ℤ) * (M : ℤ) ^ (α kfin - α lo + 1))).image ((M : ℤ) ^ α lo * ·) ⊆
          ∑ i ∈ Finset.Icc lo kfin, h' • scaleSet M (α i) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨lo, by simp, ?_⟩
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_add, pow_one, nsmul_scaleSet]
    | succ k ih =>
      obtain ⟨kfin, hkfin_val, hsub_k⟩ := ih (by omega)
      let k1 : Fin (d + 1) := ⟨(lo : ℕ) + (k + 1), by omega⟩
      have hlo_le_kfin : lo ≤ kfin := Fin.le_def.mpr (by omega)
      have hk1_gt : kfin < k1 := Fin.lt_def.mpr (by simp [k1, hkfin_val])
      have hIcc_succ : Finset.Icc lo k1 = insert k1 (Finset.Icc lo kfin) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
        change (lo : ℕ) ≤ x ∧ (x : ℕ) ≤ (lo : ℕ) + (k + 1) ↔
          (x : ℕ) = (lo : ℕ) + (k + 1) ∨ (lo : ℕ) ≤ x ∧ (x : ℕ) ≤ (kfin : ℕ)
        omega
      have hk1_not_mem : k1 ∉ Finset.Icc lo kfin := by
        simp only [Finset.mem_Icc, Fin.le_def]; omega
      refine ⟨k1, rfl, ?_⟩
      rw [hIcc_succ, Finset.sum_insert hk1_not_mem, add_comm (h' • scaleSet M (α k1))]
      let m : Fin d := ⟨(kfin : ℕ), by omega⟩
      have hm_cast : m.castSucc = kfin := Fin.ext rfl
      have hm_succ : m.succ = k1 := Fin.ext (by change (kfin : ℕ) + 1 = (lo : ℕ) + (k + 1); omega)
      have hstep_gap : α k1 - α kfin ≤ γ - 1 := by
        rw [← hm_cast, ← hm_succ]
        exact hbtw m (by rw [Nat.min_eq_left hlo_le_hi]; change (lo : ℕ) ≤ (kfin : ℕ); omega)
          (by rw [Nat.max_eq_right hlo_le_hi]; change (kfin : ℕ) + 1 ≤ (hi : ℕ); omega)
      have hstep_pow : M ^ (α k1 - α lo) ≤ h' * M ^ (α kfin - α lo + 1) := by
        have h1 : α k1 - α lo = (α kfin - α lo) + (α k1 - α kfin) := by
          have := hα.monotone hlo_le_kfin
          have := hα.monotone (le_of_lt hk1_gt)
          omega
        rw [h1, pow_add, pow_succ]
        have h2 : M ^ (α k1 - α kfin) ≤ h' * M :=
          (Nat.pow_le_pow_right hM_pos hstep_gap).trans
            (hh'.trans (Nat.le_mul_of_pos_right h' hM_pos))
        calc M ^ (α kfin - α lo) * M ^ (α k1 - α kfin)
            ≤ M ^ (α kfin - α lo) * (h' * M) := Nat.mul_le_mul_left _ h2
          _ = h' * (M ^ (α kfin - α lo) * M) := by ring
      have hsub_prod := scale_interval_step_subset hM_pos (hα.monotone hlo_le_kfin)
        (hα.monotone (le_of_lt hk1_gt)) hstep_pow
      refine Finset.Subset.trans hsub_prod ?_
      exact Finset.add_subset_add hsub_k Finset.Subset.rfl
  obtain ⟨kfin, hkfin_val, hres⟩ := hind ((hi : ℕ) - (lo : ℕ)) (by omega)
  have hkfin_eq : kfin = hi := Fin.ext (by omega)
  subst hkfin_eq
  exact hres

private lemma lem_sumset_at_scales_lower {d : ℕ} (α : Fin (d + 1) → ℕ) (hα : StrictMono α)
    {γ : ℕ} (hγ : 1 ≤ γ)
    (hgap : ∀ i j : Fin (d + 1),
      Int.natAbs ((α i : ℤ) - α j) ≤ γ - 1 ∨ γ + 2 ≤ Int.natAbs ((α i : ℤ) - α j))
    {M : ℕ} (hM : 2 * (d + 1) ≤ M) :
    let A : Finset ℤ := Finset.univ.biUnion (fun i ↦ scaleSet M (α i))
    let h : ℕ := M ^ γ
    ((2 * (d + 1) : ℝ) ^ (d + 1))⁻¹ *
      ∏ C : Quotient (clumpSetoid α γ), (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) ≤
        (#(h • A) : ℝ) := by
  intro A h
  have hM_pos : 0 < M := by omega
  have hM_gt1 : 1 < M := by omega
  have h0_each : ∀ i : Fin (d + 1), (0 : ℤ) ∈ scaleSet M (α i) := fun i ↦ zero_mem_scaleSet M (α i)
  have hQ_card : Fintype.card (Quotient (clumpSetoid α γ)) ≤ d + 1 := by
    simpa using Fintype.card_le_of_surjective _ (Quotient.mk_surjective (s := clumpSetoid α γ))
  let h' : ℕ := h / (d + 1)
  have hh_ge : 2 * (d + 1) ≤ h :=
    hM.trans ((pow_one M).symm.trans_le (Nat.pow_le_pow_right hM_pos hγ))
  have hh'_pos : 1 ≤ h' := Nat.div_pos (by omega) (by omega)
  have hh'_pow_le : M ^ (γ - 1) ≤ h' := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc M ^ (γ - 1) * (d + 1) ≤ M ^ (γ - 1) * M := Nat.mul_le_mul_left _ (by omega)
      _ = M ^ γ := by rw [← pow_succ, Nat.sub_add_cancel hγ]
  have hh_le_mul : h ≤ 2 * (d + 1) * h' := by
    have hdiv := Nat.div_add_mod h (d + 1)
    have hmod := Nat.mod_lt h (by omega : 0 < d + 1)
    change (d + 1) * h' + h % (d + 1) = h at hdiv
    have hlt : h < (h' + 1) * (d + 1) := by nlinarith
    have hle1 : h' + 1 ≤ 2 * h' := by omega
    calc h ≤ (h' + 1) * (d + 1) := Nat.le_of_lt hlt
      _ ≤ (2 * h') * (d + 1) := Nat.mul_le_mul_right _ hle1
      _ = 2 * (d + 1) * h' := by ring
  have hc_sum : ∑ _i : Fin (d + 1), h' ≤ h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    exact Nat.div_mul_le_self h (d + 1)
  have hsub_A : ∑ i : Fin (d + 1), h' • scaleSet M (α i) ⊆ h • A :=
    lem_sumset_of_union_superset (Nat.succ_pos d) (fun i ↦ scaleSet M (α i)) h0_each hc_sum
  let ω' : Quotient (clumpSetoid α γ) → Finset ℤ :=
    fun C ↦ ∑ i ∈ clumpFiber α γ C, h' • scaleSet M (α i)
  have hsum_fiber : ∑ i : Fin (d + 1), h' • scaleSet M (α i) =
      ∑ C : Quotient (clumpSetoid α γ), ω' C := by
    dsimp only [ω', clumpFiber]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (clumpSetoid α γ))
      (t := (Finset.univ : Finset (Quotient (clumpSetoid α γ)))) (fun _ _ ↦ Finset.mem_univ _)]
  have hω'_ne : ∀ C, (ω' C).Nonempty := fun C ↦ ⟨0, (mem_finset_sum_iff _ _ 0).mpr
    ⟨fun _ ↦ 0, fun i _ ↦ zero_mem_nsmul (h0_each i) h', by simp⟩⟩
  have hω'_sum_ne : ∀ S : Finset (Quotient (clumpSetoid α γ)), (∑ C ∈ S, ω' C).Nonempty :=
    fun S ↦ ⟨0, (mem_finset_sum_iff _ _ 0).mpr ⟨fun _ ↦ 0, fun C _ ↦
      (mem_finset_sum_iff _ _ 0).mpr ⟨fun _ ↦ 0, fun i _ ↦ zero_mem_nsmul (h0_each i) h', by simp⟩,
      by simp⟩⟩
  have hω'_bounds : ∀ C, ∀ x ∈ ω' C,
      0 ≤ x ∧ x ≤ (#(clumpFiber α γ C) : ℤ) * h' * (M : ℤ) ^ (clumpMax α γ C + 1) :=
    fun C x hx ↦ bounds_of_mem_sum_nsmul_scaleSet hM_pos
      (fun i hi ↦ alpha_le_clumpMax_of_mem hα γ hi) hx
  have hω'_dvd : ∀ C, ∀ x ∈ ω' C, (M : ℤ) ^ clumpMin α γ C ∣ x := fun C x hx ↦
    dvd_of_mem_sum_nsmul_scaleSet (fun i hi ↦ clumpMin_le_alpha_of_mem hα γ hi) hx
  have hprod_eq : ∀ S : Finset (Quotient (clumpSetoid α γ)),
      #(∑ C ∈ S, ω' C) = ∏ C ∈ S, #(ω' C) := by
    intro S
    have hstrong : ∀ k : ℕ, ∀ S : Finset (Quotient (clumpSetoid α γ)),
        #S = k → #(∑ C ∈ S, ω' C) = ∏ C ∈ S, #(ω' C) := by
      intro k
      induction k with
      | zero => intro S hScard; rw [Finset.card_eq_zero.mp hScard]; simp
      | succ k ih =>
        intro S hScard
        obtain ⟨C, hCS, hCmax⟩ := S.exists_max_image (clumpMin α γ) (Finset.card_pos.mp (by omega))
        let S' := S.erase C
        have hC_notin : C ∉ S' := Finset.notMem_erase C S
        rw [← Finset.insert_erase hCS, Finset.sum_insert hC_notin, Finset.prod_insert hC_notin,
          mul_comm, ← ih S' (by rw [Finset.card_erase_of_mem hCS, hScard, Nat.add_sub_cancel])]
        by_cases hS'empty : S' = ∅
        · rw [hS'empty]; simp
        · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'empty
          have hcard_sum_le : ∑ D ∈ S', #(clumpFiber α γ D) ≤ d := by
            have hdisj : ∀ D₁ ∈ S', ∀ D₂ ∈ S', D₁ ≠ D₂ →
                Disjoint (clumpFiber α γ D₁) (clumpFiber α γ D₂) := by
              intro D₁ _ D₂ _ hne
              rw [Finset.disjoint_left]
              intro i hi1 hi2
              exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
            have hbi_sub : S'.biUnion (clumpFiber α γ) ⊆ Finset.univ.erase
                ((clumpFiber α γ C).min' (clumpFiber_nonempty α γ C)) := by
              intro i hi
              obtain ⟨D, hDS', hiD⟩ := Finset.mem_biUnion.mp hi
              refine Finset.mem_erase.mpr ⟨fun h_eq ↦ ?_, Finset.mem_univ i⟩
              have hmin_mem : (clumpFiber α γ C).min' (clumpFiber_nonempty α γ C) ∈
                  clumpFiber α γ C := Finset.min'_mem _ _
              rw [← h_eq] at hmin_mem
              exact hC_notin (((Finset.mem_filter.mp hiD).2.symm.trans
                (Finset.mem_filter.mp hmin_mem).2) ▸ hDS')
            rw [← Finset.card_biUnion hdisj]
            have hce : #(Finset.univ.erase
                ((clumpFiber α γ C).min' (clumpFiber_nonempty α γ C))) = d := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin, Nat.add_sub_cancel]
            exact (Finset.card_le_card hbi_sub).trans hce.le
          obtain ⟨D₀, hD₀S'⟩ := hS'ne
          have hgap0 := clumpMax_add_gap_le_clumpMin hα hγ hgap (Finset.mem_erase.mp hD₀S').1
            (hCmax D₀ (Finset.mem_of_mem_erase hD₀S'))
          let E_prev := clumpMin α γ C - 1
          have hE_lt : E_prev + 1 ≤ clumpMin α γ C := by dsimp [E_prev]; omega
          have hE_ge : ∀ D ∈ S', clumpMax α γ D + γ + 1 ≤ E_prev := fun D hDS' ↦ by
            have := clumpMax_add_gap_le_clumpMin hα hγ hgap (Finset.mem_erase.mp hDS').1
              (hCmax D (Finset.mem_of_mem_erase hDS'))
            dsimp [E_prev]; omega
          have hA_ne : (∑ D ∈ S', ω' D).Nonempty := hω'_sum_ne S'
          have hdiam : (∑ D ∈ S', ω' D).max' hA_ne - (∑ D ∈ S', ω' D).min' hA_ne <
              (M : ℤ) ^ clumpMin α γ C := by
            have hmin_nn : 0 ≤ (∑ D ∈ S', ω' D).min' hA_ne := by
              obtain ⟨f, hf, hfeq⟩ := (mem_finset_sum_iff _ _ _).mp (Finset.min'_mem _ hA_ne)
              rw [← hfeq]
              exact Finset.sum_nonneg fun D hD ↦ (hω'_bounds D (f D) (hf D hD)).1
            obtain ⟨f, hf, hfeq⟩ := (mem_finset_sum_iff _ _ _).mp (Finset.max'_mem _ hA_ne)
            have hmax_le : (∑ D ∈ S', ω' D).max' hA_ne ≤
                ∑ D ∈ S', (#(clumpFiber α γ D) : ℤ) * h' * (M : ℤ) ^ (clumpMax α γ D + 1) := by
              rw [← hfeq]; exact Finset.sum_le_sum fun D hD ↦ (hω'_bounds D (f D) (hf D hD)).2
            have hsum_le_d :
                ∑ D ∈ S', (#(clumpFiber α γ D) : ℤ) * h' * (M : ℤ) ^ (clumpMax α γ D + 1) ≤
                  (d : ℤ) * h' * (M : ℤ) ^ (E_prev - γ) := by
              calc ∑ D ∈ S', (#(clumpFiber α γ D) : ℤ) * h' * (M : ℤ) ^ (clumpMax α γ D + 1)
                  ≤ ∑ D ∈ S', (#(clumpFiber α γ D) : ℤ) * h' * (M : ℤ) ^ (E_prev - γ) :=
                      Finset.sum_le_sum fun D hD ↦ mul_le_mul_of_nonneg_left
                        (pow_le_pow_right₀ (by exact_mod_cast hM_pos)
                          (by have := hE_ge D hD; omega))
                        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                _ = (∑ D ∈ S', (#(clumpFiber α γ D) : ℤ)) * h' * (M : ℤ) ^ (E_prev - γ) := by
                      simp only [← Finset.sum_mul]
                _ ≤ (d : ℤ) * h' * (M : ℤ) ^ (E_prev - γ) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sum_le)
                          (Nat.cast_nonneg h')) (pow_nonneg (Nat.cast_nonneg M) _)
            have hh'_mul_lt : (d : ℤ) * h' < (M : ℤ) ^ γ := by
              have h1 : (d : ℤ) * h' < (d + 1 : ℤ) * h' := by
                have : (0 : ℤ) < h' := by exact_mod_cast hh'_pos
                linarith
              have h2 : (d + 1 : ℤ) * h' ≤ (M : ℤ) ^ γ := by
                exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_le_self (M ^ γ) (d + 1))
              exact lt_of_lt_of_le h1 h2
            have hE_ge_γ : γ ≤ E_prev := by have := hE_ge D₀ hD₀S'; omega
            have hlt_M : (d : ℤ) * h' * (M : ℤ) ^ (E_prev - γ) < (M : ℤ) ^ clumpMin α γ C := by
              calc (d : ℤ) * h' * (M : ℤ) ^ (E_prev - γ)
                  < (M : ℤ) ^ γ * (M : ℤ) ^ (E_prev - γ) :=
                    mul_lt_mul_of_pos_right hh'_mul_lt (pow_pos (by exact_mod_cast hM_pos) _)
                _ = (M : ℤ) ^ E_prev := by rw [← pow_add, Nat.add_sub_cancel' hE_ge_γ]
                _ < (M : ℤ) ^ (E_prev + 1) := by
                    rw [pow_succ]
                    exact lt_mul_of_one_lt_right (pow_pos (by exact_mod_cast hM_pos) _)
                      (by exact_mod_cast hM_gt1)
                _ ≤ (M : ℤ) ^ clumpMin α γ C :=
                    pow_le_pow_right₀ (by exact_mod_cast hM_pos) hE_lt
            linarith
          have hsep : ∀ b₁ ∈ ω' C, ∀ b₂ ∈ ω' C, b₁ ≠ b₂ →
              (M : ℤ) ^ clumpMin α γ C ≤ |b₁ - b₂| := by
            intro b₁ hb₁ b₂ hb₂ hbne
            refine Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hbne)) ?_
            have hd : (M : ℤ) ^ clumpMin α γ C ∣ b₁ - b₂ :=
              dvd_sub (hω'_dvd C b₁ hb₁) (hω'_dvd C b₂ hb₂)
            rcases abs_choice (b₁ - b₂) with h_eq | h_eq <;> rw [h_eq]
            · exact hd
            · exact dvd_neg.mpr hd
          rw [add_comm]
          exact card_add_eq_mul_of_gap hA_ne (hω'_ne C) hdiam hsep
    exact hstrong (#S) S rfl
  have hcard_lower_nat : ∏ C : Quotient (clumpSetoid α γ), #(ω' C) ≤ #(h • A) := by
    rw [← hprod_eq Finset.univ, ← hsum_fiber]
    exact Finset.card_le_card hsub_A
  have hω'_card_lower : ∀ C : Quotient (clumpSetoid α γ),
      (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) ≤
        (2 * (d + 1) : ℝ) * (#(ω' C) : ℝ) := by
    intro C
    let lo := (clumpFiber α γ C).min' (clumpFiber_nonempty α γ C)
    let hi := (clumpFiber α γ C).max' (clumpFiber_nonempty α γ C)
    have hinj : Function.Injective (fun t : ℤ ↦ (M : ℤ) ^ α lo * t) := fun a b hab ↦
      mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hM_pos.ne')) hab
    have hIcc_le : (0 : ℤ) ≤ (h' : ℤ) * (M : ℤ) ^ (α hi - α lo + 1) + 1 := by
      have : (0 : ℤ) ≤ (h' : ℤ) * (M : ℤ) ^ (α hi - α lo + 1) :=
        mul_nonneg (Nat.cast_nonneg h') (pow_nonneg (Nat.cast_nonneg M) _)
      linarith
    have hcard_int := Int.card_Icc_of_le 0 ((h' : ℤ) * (M : ℤ) ^ (α hi - α lo + 1)) hIcc_le
    have h1 := Finset.card_le_card (omega'_interval_subset hα hγ hM hh'_pow_le C)
    rw [Finset.card_image_of_injective _ hinj] at h1
    have hω'_ge : h' * M ^ (clumpMax α γ C - clumpMin α γ C + 1) ≤ #(ω' C) := by
      rw [clumpMax_eq_alpha_max' hα, clumpMin_eq_alpha_min' hα]
      have hcard_nat : #(Finset.Icc 0 ((h' : ℤ) * (M : ℤ) ^ (α hi - α lo + 1))) =
          h' * M ^ (α hi - α lo + 1) + 1 := by
        zify; rw [hcard_int]; ring
      dsimp only [lo, hi] at hcard_nat
      dsimp only [ω'] at h1 ⊢
      omega
    have hexp : clumpMax α γ C - clumpMin α γ C + γ + 1 =
        γ + (clumpMax α γ C - clumpMin α γ C + 1) := by omega
    have hnat : M ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) ≤ 2 * (d + 1) * #(ω' C) := by
      calc M ^ (clumpMax α γ C - clumpMin α γ C + γ + 1)
          = M ^ γ * M ^ (clumpMax α γ C - clumpMin α γ C + 1) := by rw [hexp, pow_add]
        _ ≤ (2 * (d + 1) * h') * M ^ (clumpMax α γ C - clumpMin α γ C + 1) :=
            Nat.mul_le_mul_right _ hh_le_mul
        _ = 2 * (d + 1) * (h' * M ^ (clumpMax α γ C - clumpMin α γ C + 1)) := by ring
        _ ≤ 2 * (d + 1) * #(ω' C) := Nat.mul_le_mul_left _ hω'_ge
    exact_mod_cast hnat
  have hprod_real : ∏ C : Quotient (clumpSetoid α γ),
        (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) ≤
      ((2 * (d + 1) : ℝ) ^ (d + 1)) * (#(h • A) : ℝ) := by
    calc ∏ C : Quotient (clumpSetoid α γ),
          (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1)
        ≤ ∏ C : Quotient (clumpSetoid α γ), ((2 * (d + 1) : ℝ) * (#(ω' C) : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun C _ ↦ hω'_card_lower C)
      _ = (2 * (d + 1) : ℝ) ^ Fintype.card (Quotient (clumpSetoid α γ)) *
            ∏ C : Quotient (clumpSetoid α γ), (#(ω' C) : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ (2 * (d + 1) : ℝ) ^ (d + 1) * (#(h • A) : ℝ) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_cast; omega) hQ_card)
              (by exact_mod_cast hcard_lower_nat)
              (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
  have hpos_const : (0 : ℝ) < (2 * (d + 1) : ℝ) ^ (d + 1) := by positivity
  calc ((2 * (d + 1) : ℝ) ^ (d + 1))⁻¹ *
        ∏ C : Quotient (clumpSetoid α γ), (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1)
      ≤ ((2 * (d + 1) : ℝ) ^ (d + 1))⁻¹ * ((2 * (d + 1) : ℝ) ^ (d + 1) * (#(h • A) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_real (by positivity)
    _ = (#(h • A) : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hpos_const.ne', one_mul]

private lemma lem_sumset_at_scales_upper {d : ℕ} (α : Fin (d + 1) → ℕ) (hα : StrictMono α)
    (γ M : ℕ) (hM_pos : 0 < M) :
    let A : Finset ℤ := Finset.univ.biUnion (fun i ↦ scaleSet M (α i))
    let h : ℕ := M ^ γ
    (#(h • A) : ℝ) ≤
      (d + 2 : ℝ) ^ (d + 1) *
        ∏ C : Quotient (clumpSetoid α γ), (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) := by
  intro A h
  have h0_each : ∀ i : Fin (d + 1), (0 : ℤ) ∈ scaleSet M (α i) := fun i ↦ zero_mem_scaleSet M (α i)
  have hQ_card : Fintype.card (Quotient (clumpSetoid α γ)) ≤ d + 1 := by
    simpa using Fintype.card_le_of_surjective _ (Quotient.mk_surjective (s := clumpSetoid α γ))
  let ω : Quotient (clumpSetoid α γ) → Finset ℤ :=
    fun C ↦ ∑ i ∈ clumpFiber α γ C, h • scaleSet M (α i)
  have hsum_fiber : ∑ i : Fin (d + 1), h • scaleSet M (α i) =
      ∑ C : Quotient (clumpSetoid α γ), ω C := by
    dsimp only [ω, clumpFiber]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (clumpSetoid α γ))
      (t := (Finset.univ : Finset (Quotient (clumpSetoid α γ)))) (fun _ _ ↦ Finset.mem_univ _)]
  have hcard_upper : #(h • A) ≤ ∏ C : Quotient (clumpSetoid α γ), #(ω C) :=
    (Finset.card_le_card (lem_sumset_of_union_subset _ h0_each)).trans
      (hsum_fiber ▸ card_sum_le_prod_card Finset.univ ω)
  have hω_card_upper : ∀ C : Quotient (clumpSetoid α γ),
      #(ω C) ≤ (d + 2) * M ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) := by
    intro C
    have hdvd : ∀ x ∈ ω C, (M : ℤ) ^ clumpMin α γ C ∣ x := fun x hx ↦
      dvd_of_mem_sum_nsmul_scaleSet (fun i hi ↦ clumpMin_le_alpha_of_mem hα γ hi) hx
    have hbounds : ∀ x ∈ ω C,
        0 ≤ x ∧ x ≤ (#(clumpFiber α γ C) : ℤ) * h * (M : ℤ) ^ (clumpMax α γ C + 1) :=
      fun x hx ↦
        bounds_of_mem_sum_nsmul_scaleSet hM_pos (fun i hi ↦ alpha_le_clumpMax_of_mem hα γ hi) hx
    have hfiber_card : #(clumpFiber α γ C) ≤ d + 1 := by
      simpa using Finset.card_le_univ (clumpFiber α γ C)
    have hmin_le_max : clumpMin α γ C ≤ clumpMax α γ C :=
      Finset.min'_le _ _ (Finset.max'_mem _ _)
    let E := clumpMax α γ C - clumpMin α γ C + γ + 1
    have hsub_img : ω C ⊆ (Finset.Icc 0 ((d + 1 : ℤ) * (M : ℤ) ^ E)).image
        ((M : ℤ) ^ clumpMin α γ C * ·) := by
      intro x hx
      obtain ⟨q, hxq⟩ := hdvd x hx
      obtain ⟨_, hxhi⟩ := hbounds x hx
      have hpow_pos : (0 : ℤ) < (M : ℤ) ^ clumpMin α γ C :=
        pow_pos (by exact_mod_cast hM_pos) _
      have hq0 : 0 ≤ q := by
        by_contra hlt
        push Not at hlt
        have : (M : ℤ) ^ clumpMin α γ C * q < 0 := mul_neg_of_pos_of_neg hpow_pos hlt
        linarith
      have hexp : clumpMin α γ C + E = clumpMax α γ C + γ + 1 := by dsimp [E]; omega
      have hmul_eq : (M : ℤ) ^ clumpMin α γ C * ((d + 1 : ℤ) * (M : ℤ) ^ E) =
          (d + 1 : ℤ) * (M : ℤ) ^ γ * (M : ℤ) ^ (clumpMax α γ C + 1) := by
        calc (M : ℤ) ^ clumpMin α γ C * ((d + 1 : ℤ) * (M : ℤ) ^ E)
            = (d + 1 : ℤ) * (M : ℤ) ^ (clumpMin α γ C + E) := by rw [mul_left_comm, ← pow_add]
          _ = (d + 1 : ℤ) * (M : ℤ) ^ (clumpMax α γ C + γ + 1) := by rw [hexp]
          _ = (d + 1 : ℤ) * (M : ℤ) ^ γ * (M : ℤ) ^ (clumpMax α γ C + 1) := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
      have hq_le : q ≤ (d + 1 : ℤ) * (M : ℤ) ^ E := by
        rw [← mul_le_mul_iff_right₀ hpow_pos, hmul_eq, ← hxq]
        have hf_le : (#(clumpFiber α γ C) : ℤ) ≤ d + 1 := by exact_mod_cast hfiber_card
        have hh_eq : (h : ℤ) = (M : ℤ) ^ γ := rfl
        calc x ≤ (#(clumpFiber α γ C) : ℤ) * h * (M : ℤ) ^ (clumpMax α γ C + 1) := hxhi
          _ ≤ (d + 1 : ℤ) * (M : ℤ) ^ γ * (M : ℤ) ^ (clumpMax α γ C + 1) := by
              rw [hh_eq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hf_le (pow_nonneg (Nat.cast_nonneg M) _))
                (pow_nonneg (Nat.cast_nonneg M) _)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq0, hq_le⟩, hxq.symm⟩
    have hIcc_le : (0 : ℤ) ≤ (d + 1 : ℤ) * (M : ℤ) ^ E + 1 := by
      have : (0 : ℤ) ≤ (d + 1 : ℤ) * (M : ℤ) ^ E :=
        mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg M) _)
      linarith
    have hcard_int := Int.card_Icc_of_le 0 ((d + 1 : ℤ) * (M : ℤ) ^ E) hIcc_le
    have hcard_le : #(ω C) ≤ (d + 1) * M ^ E + 1 := by
      have h1 := (Finset.card_le_card hsub_img).trans Finset.card_image_le
      have hcard_nat : #(Finset.Icc 0 ((d + 1 : ℤ) * (M : ℤ) ^ E)) = (d + 1) * M ^ E + 1 := by
        zify; rw [hcard_int]; ring
      omega
    have hME_pos : 1 ≤ M ^ E := Nat.one_le_pow _ _ hM_pos
    calc #(ω C) ≤ (d + 1) * M ^ E + 1 := hcard_le
      _ ≤ (d + 1) * M ^ E + M ^ E := Nat.add_le_add_left hME_pos _
      _ = (d + 2) * M ^ E := by ring
  have hcard_upper_prod :
      (#(h • A) : ℝ) ≤
        (d + 2 : ℝ) ^ Fintype.card (Quotient (clumpSetoid α γ)) *
          ∏ C : Quotient (clumpSetoid α γ),
            (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) := by
    have hnat : #(h • A) ≤ ∏ C : Quotient (clumpSetoid α γ),
        ((d + 2) * M ^ (clumpMax α γ C - clumpMin α γ C + γ + 1)) :=
      hcard_upper.trans (Finset.prod_le_prod fun C _ ↦ hω_card_upper C)
    have hreal : (#(h • A) : ℝ) ≤ ∏ C : Quotient (clumpSetoid α γ),
        ((d + 2 : ℝ) * (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1)) := by
      exact_mod_cast hnat
    simpa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using hreal
  exact hcard_upper_prod.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_cast; omega) hQ_card)
    (Finset.prod_nonneg fun _ _ ↦ by positivity))

/-- Sumset estimate at scales `lem:sumset-at-scales`:
for every `d : ℕ`, there exist real constants `0 < c₁ ≤ c₂` such that for any strictly
increasing scales `0 = α 0 < α 1 < ⋯ < α d`, any `γ ≥ 1` satisfying the pairwise gap
condition `|α i - α j| ≤ γ - 1 ∨ γ + 2 ≤ |α i - α j|`, and any `M ≥ 2 * (d + 1)`, letting
`A := ⋃ i, M ^ α i • [0, M]` and `h := M ^ γ`, we have
`c₁ * ∏ C, M ^ (C_max - C_min + γ + 1) ≤ #(h • A) ≤ c₂ * ∏ C, M ^ (C_max - C_min + γ + 1)`. -/
theorem lem_sumset_at_scales (d : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (α : Fin (d + 1) → ℕ), α 0 = 0 → StrictMono α →
        ∀ (γ : ℕ), 1 ≤ γ →
          (∀ i j : Fin (d + 1),
            Int.natAbs ((α i : ℤ) - α j) ≤ γ - 1 ∨ γ + 2 ≤ Int.natAbs ((α i : ℤ) - α j)) →
          ∀ M : ℕ, 2 * (d + 1) ≤ M →
            let A : Finset ℤ :=
              Finset.univ.biUnion (fun i ↦ (Finset.Icc 0 (M : ℤ)).image ((M : ℤ) ^ α i * ·))
            let h : ℕ := M ^ γ
            c₁ * ∏ C : Quotient (clumpSetoid α γ),
                (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) ≤ (#(h • A) : ℝ) ∧
              (#(h • A) : ℝ) ≤ c₂ * ∏ C : Quotient (clumpSetoid α γ),
                (M : ℝ) ^ (clumpMax α γ C - clumpMin α γ C + γ + 1) := by
  refine ⟨((2 * (d + 1) : ℝ) ^ (d + 1))⁻¹, (d + 2 : ℝ) ^ (d + 1), by positivity, ?_, ?_⟩
  · have h1 : ((2 * (d + 1) : ℝ) ^ (d + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_cast; omega))
    exact h1.trans (one_le_pow₀ (by norm_cast; omega))
  · intro α _hα0 hα γ hγ hgap M hM
    exact ⟨lem_sumset_at_scales_lower α hα hγ hgap hM,
      lem_sumset_at_scales_upper α hα γ M (by omega)⟩

/-- Corollary of `lem_sumset_at_scales` phrased directly with `(M : ℝ) ^ clumpExponent α γ`. -/
theorem lem_sumset_at_scales_pow (d : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (α : Fin (d + 1) → ℕ), α 0 = 0 → StrictMono α →
        ∀ (γ : ℕ), 1 ≤ γ →
          (∀ i j : Fin (d + 1),
            Int.natAbs ((α i : ℤ) - α j) ≤ γ - 1 ∨ γ + 2 ≤ Int.natAbs ((α i : ℤ) - α j)) →
          ∀ M : ℕ, 2 * (d + 1) ≤ M →
            let A : Finset ℤ :=
              Finset.univ.biUnion (fun i ↦ (Finset.Icc 0 (M : ℤ)).image ((M : ℤ) ^ α i * ·))
            let h : ℕ := M ^ γ
            c₁ * (M : ℝ) ^ clumpExponent α γ ≤ (#(h • A) : ℝ) ∧
              (#(h • A) : ℝ) ≤ c₂ * (M : ℝ) ^ clumpExponent α γ := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hmain⟩ := lem_sumset_at_scales d
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun α hα0 hα γ hγ hgap M hM ↦ ?_⟩
  simpa [prod_clump_eq_pow_clumpExponent] using hmain α hα0 hα γ hγ hgap M hM

end MainEstimate


end Papers.arxiv_2412_18598

end
