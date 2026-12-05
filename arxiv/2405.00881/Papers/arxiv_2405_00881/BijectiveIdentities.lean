module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Doron Zeilberger, "Bijective and
   Automated Approaches to Abel Sums", arXiv:2405.00881, https://arxiv.org/abs/2405.00881v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Fin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bijective Proofs of Cauchy's and Kalai's Abel-Stirling Identities

This module formalizes Part I of Gil Kalai and Doron Zeilberger, *Bijective and Automated
Approaches to Abel Sums* (`arXiv:2405.00881v1`, lines 52–148), under standard Lean axioms.

Given nonnegative integers $n$ and $p$, we model $[n]$ as `Fin n` and $[n + p]$ as `Fin (n + p)`,
with canonical embeddings `Fin.castAddEmb p : Fin n ↪ Fin (n + p)` for $[n] \hookrightarrow [n + p]$
and `Fin.natAddEmb n : Fin p ↪ Fin (n + p)` for $[n + 1, n + p] \hookrightarrow [n + p]$. We
construct Foata-style fiberwise bijections between forward-invariant set splits and cycle-core /
surjective-core set splits for every fixed map $f$, deduce the double-counting identities of Kalai
and Cauchy, establish the Hurwitz-type vertex-weighted generalizations over arbitrary commutative
semirings, and provide explicit finite counterexamples documenting minor misstatements in the
informal bijection formulas of the source text.

## Main declarations

- `Papers.arxiv-2405.00881.IsInvariantSplit`, `Papers.arxiv-2405.00881.IsCycleCoreSplit`,
  `Papers.arxiv-2405.00881.IsExtendedInvariantSplit`,
  `Papers.arxiv-2405.00881.IsExtendedSurjSplit`: combinatorial split predicates on
  `Finset (Fin n)` together with `image_eq_self_iff_bijOn` and $p = 0$ bridge equivalences.
- `Papers.arxiv-2405.00881.augImage`, `Papers.arxiv-2405.00881.extendedSplitEquiv`,
  `Papers.arxiv-2405.00881.splitEquiv`,
  `Papers.arxiv-2405.00881.card_invariantSplit_eq_card_cycleCoreSplit`,
  `Papers.arxiv-2405.00881.card_extendedInvariantSplit_eq_card_extendedSurjSplit`: explicit
  fiberwise Foata-style bijections and cardinality equalities for every $f$.
- `Papers.arxiv-2405.00881.card_surjective_fin`,
  `Papers.arxiv-2405.00881.card_extendedInvariantSplit_triples`,
  `Papers.arxiv-2405.00881.card_extendedSurjSplit_triples`,
  `Papers.arxiv-2405.00881.kalai_abel_stirling_identity`,
  `Papers.arxiv-2405.00881.cauchy_abel_identity`: surjection enumeration via Stirling numbers of
  the second kind, stratified triple counts, Kalai's Abel-Stirling identity, and Cauchy's Abel
  identity.
- `Papers.arxiv-2405.00881.sum_extendedInvariantSplit_weight`,
  `Papers.arxiv-2405.00881.funcWeight`, `Papers.arxiv-2405.00881.weightedSurjSum`,
  `Papers.arxiv-2405.00881.hurwitz_weighted_stirling_identity`,
  `Papers.arxiv-2405.00881.hurwitz_weighted_cauchy_identity`: fiberwise weighted sum identity and
  Hurwitz-type vertex-weighted generalizations over any commutative semiring.
- `Papers.arxiv-2405.00881.preimage_eq_self_of_isInvariantSplit`,
  `Papers.arxiv-2405.00881.disproof_swapped_stirling_surjection_def`,
  `Papers.arxiv-2405.00881.disproof_literal_eq5_and_line115`,
  `Papers.arxiv-2405.00881.disproof_unaugmented_iter_eq7_of_pos_p`: compiling witnesses for the
  items recorded in `README.md#formalization-notes`.

## Source correspondence

- Equation (1) (line 57): `kalai_abel_stirling_identity`.
- Surjection characterization of $k!\,S(n, k)$ (line 61, repaired direction):
  `card_surjective_fin`.
- Equation (2) (line 66): `cauchy_abel_identity`.
- Equation (3) and LHS triple count (lines 84–90): `IsInvariantSplit`,
  `card_invariantSplit_triples`.
- Equation (4), bijection remark, and RHS triple count (lines 97–102): `IsCycleCoreSplit`,
  `image_eq_self_iff_bijOn`, `card_cycleCoreSplit_triples`.
- Fiberwise bijection for $f : [n] \to [n]$ and Equation (5) (lines 106–116, repaired):
  `splitEquiv`, `card_invariantSplit_eq_card_cycleCoreSplit`.
- Unnumbered Equation (6) and Equation (7) (lines 124, 130): `IsExtendedInvariantSplit`,
  `IsExtendedSurjSplit`, `card_extendedInvariantSplit_triples`, `card_extendedSurjSplit_triples`.
- Fiberwise bijection for $f : [n + p] \to [n]$ (lines 134–136, repaired via augmented image):
  `augImage`, `extendedSplitEquiv`, `card_extendedInvariantSplit_eq_card_extendedSurjSplit`.
- Weighted Hurwitz-type remark (lines 145–147): `funcWeight`, `weightedSurjSum`,
  `hurwitz_weighted_cauchy_identity`, `hurwitz_weighted_stirling_identity`.

## Formalization Notes

In `arXiv:2405.00881v1`, Part I contains four minor informal misstatements whose main identities
(Equations (1) and (2)) remain completely valid:
1. Line 61 states that $k!\,S(n, k)$ counts surjections from a set of size $k$ onto a set of size
   $n$ (swapping domain and codomain sizes; see `disproof_swapped_stirling_surjection_def`).
2. Equation (5) (line 110) defines $C = f^{-1}(\cdots(f^{-1}(A))\cdots)$, whereas for $(A, B)$
   satisfying Equation (3) one always has $f^{-1}(A) = A$ (`preimage_eq_self_of_isInvariantSplit`);
   iterated preimages belong to the inverse map $A = f^{-1}(\cdots(f^{-1}(C))\cdots)$, while forward
   $C$ is $[n] \setminus D$ (`disproof_literal_eq5_and_line115`).
3. Line 115 rewrites $D = \{d \in [n] : d = f^k(a) \text{ for some } a \in B \text{ and } k \ge 0\}$
   and $C = \{c \in [n] : f^k(c) \in B \text{ for some } k \ge 0\}$; including $k = 0$ collapses
   $D$ to $B$ rather than the eventual image $f^n(B)$, and the condition $f^k(c) \in D$ defines the
   inverse $B$ rather than $C$ (`disproof_literal_eq5_and_line115`).
4. Lines 134–135 state that for $f : [n + p] \to [n]$ the bijection is given again by Equation (5),
   whereas for $p > 0$ each forward step must iterate the augmented image
   $S \mapsto f(S \cup [n + 1, n + p])$ so that images of $[n + 1, n + p]$ are retained in $D$
   (`disproof_unaugmented_iter_eq7_of_pos_p`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2405_00881

/-! ### Section 1: Combinatorial split predicates and $p = 0$ bridge lemmas -/

/-- A pair $(A, B)$ of subsets of `Fin n` is a forward-invariant split for `f : Fin n → Fin n` if
$A$ and $B$ partition `Fin n` and both $f(A) \subseteq A$ and $f(B) \subseteq B$ hold. -/
def IsInvariantSplit {n : ℕ} (f : Fin n → Fin n) (A B : Finset (Fin n)) : Prop :=
  A ∪ B = Finset.univ ∧ Disjoint A B ∧ A.image f ⊆ A ∧ B.image f ⊆ B

/-- Definitional unfolding of `IsInvariantSplit`. -/
theorem isInvariantSplit_def {n : ℕ} (f : Fin n → Fin n) (A B : Finset (Fin n)) :
    IsInvariantSplit f A B =
      (A ∪ B = Finset.univ ∧ Disjoint A B ∧ A.image f ⊆ A ∧ B.image f ⊆ B) := by
  rfl

/-- Characterization of `IsInvariantSplit` by its four defining conditions. -/
@[simp, grind =]
theorem isInvariantSplit_iff {n : ℕ} (f : Fin n → Fin n) (A B : Finset (Fin n)) :
    IsInvariantSplit f A B ↔
      A ∪ B = Finset.univ ∧ Disjoint A B ∧ A.image f ⊆ A ∧ B.image f ⊆ B := by
  rfl

instance instDecidableIsInvariantSplit {n : ℕ} (f : Fin n → Fin n) (A B : Finset (Fin n)) :
    Decidable (IsInvariantSplit f A B) := by
  rw [isInvariantSplit_iff]; infer_instance

/-- A pair $(C, D)$ of subsets of `Fin n` is a cycle-core split for `f : Fin n → Fin n` if
$C$ and $D$ partition `Fin n` and $f(D) = D$. -/
def IsCycleCoreSplit {n : ℕ} (f : Fin n → Fin n) (C D : Finset (Fin n)) : Prop :=
  C ∪ D = Finset.univ ∧ Disjoint C D ∧ D.image f = D

/-- Definitional unfolding of `IsCycleCoreSplit`. -/
theorem isCycleCoreSplit_def {n : ℕ} (f : Fin n → Fin n) (C D : Finset (Fin n)) :
    IsCycleCoreSplit f C D = (C ∪ D = Finset.univ ∧ Disjoint C D ∧ D.image f = D) := by
  rfl

/-- Characterization of `IsCycleCoreSplit` by its three defining conditions. -/
@[simp, grind =]
theorem isCycleCoreSplit_iff {n : ℕ} (f : Fin n → Fin n) (C D : Finset (Fin n)) :
    IsCycleCoreSplit f C D ↔ C ∪ D = Finset.univ ∧ Disjoint C D ∧ D.image f = D := by
  rfl

instance instDecidableIsCycleCoreSplit {n : ℕ} (f : Fin n → Fin n) (C D : Finset (Fin n)) :
    Decidable (IsCycleCoreSplit f C D) := by
  rw [isCycleCoreSplit_iff]; infer_instance

/-- On a finite subset `D : Finset (Fin n)`, equality `D.image f = D` is equivalent to `f`
restricting to a bijection from `D` onto `D`. -/
theorem image_eq_self_iff_bijOn {n : ℕ} (f : Fin n → Fin n) (D : Finset (Fin n)) :
    D.image f = D ↔ Set.BijOn f (D : Set (Fin n)) (D : Set (Fin n)) := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, Finset.injOn_of_card_image_eq (congrArg Finset.card h),
      fun y hy ↦ ?_⟩,
    fun h ↦ Finset.coe_inj.1 (by simpa only [Finset.coe_image] using h.image_eq)⟩
  · exact Finset.mem_coe.2 (h ▸ Finset.mem_image_of_mem f (Finset.mem_coe.1 hx))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (h.symm ▸ Finset.mem_coe.1 hy)
    exact ⟨x, Finset.mem_coe.2 hx, rfl⟩

/-- A pair $(A, B)$ of subsets of `Fin n` is an extended invariant split for
`f : Fin (n + p) → Fin n` if $A$ and $B$ partition `Fin n`, $f$ maps $A \hookrightarrow [n + p]$
into $A$, and $f$ maps $B \cup [n + 1, n + p]$ into $B$. -/
def IsExtendedInvariantSplit {n p : ℕ} (f : Fin (n + p) → Fin n) (A B : Finset (Fin n)) : Prop :=
  A ∪ B = Finset.univ ∧ Disjoint A B ∧ (A.map (Fin.castAddEmb p)).image f ⊆ A ∧
    (B.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f ⊆ B

/-- Definitional unfolding of `IsExtendedInvariantSplit`. -/
theorem isExtendedInvariantSplit_def {n p : ℕ} (f : Fin (n + p) → Fin n)
    (A B : Finset (Fin n)) :
    IsExtendedInvariantSplit f A B =
      (A ∪ B = Finset.univ ∧ Disjoint A B ∧ (A.map (Fin.castAddEmb p)).image f ⊆ A ∧
        (B.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f ⊆ B) := by
  rfl

/-- Characterization of `IsExtendedInvariantSplit` by its four defining conditions. -/
@[simp, grind =]
theorem isExtendedInvariantSplit_iff {n p : ℕ} (f : Fin (n + p) → Fin n)
    (A B : Finset (Fin n)) :
    IsExtendedInvariantSplit f A B ↔
      A ∪ B = Finset.univ ∧ Disjoint A B ∧ (A.map (Fin.castAddEmb p)).image f ⊆ A ∧
        (B.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f ⊆ B := by
  rfl

instance instDecidableIsExtendedInvariantSplit {n p : ℕ} (f : Fin (n + p) → Fin n)
    (A B : Finset (Fin n)) : Decidable (IsExtendedInvariantSplit f A B) := by
  rw [isExtendedInvariantSplit_iff]; infer_instance

/-- A pair $(C, D)$ of subsets of `Fin n` is an extended surjective split for
`f : Fin (n + p) → Fin n` if $C$ and $D$ partition `Fin n` and the image under $f$ of
$D \cup [n + 1, n + p]$ equals $D$. -/
def IsExtendedSurjSplit {n p : ℕ} (f : Fin (n + p) → Fin n) (C D : Finset (Fin n)) : Prop :=
  C ∪ D = Finset.univ ∧ Disjoint C D ∧
    (D.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f = D

/-- Definitional unfolding of `IsExtendedSurjSplit`. -/
theorem isExtendedSurjSplit_def {n p : ℕ} (f : Fin (n + p) → Fin n) (C D : Finset (Fin n)) :
    IsExtendedSurjSplit f C D =
      (C ∪ D = Finset.univ ∧ Disjoint C D ∧
        (D.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f = D) := by
  rfl

/-- Characterization of `IsExtendedSurjSplit` by its three defining conditions. -/
@[simp, grind =]
theorem isExtendedSurjSplit_iff {n p : ℕ} (f : Fin (n + p) → Fin n) (C D : Finset (Fin n)) :
    IsExtendedSurjSplit f C D ↔
      C ∪ D = Finset.univ ∧ Disjoint C D ∧
        (D.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f = D := by
  rfl

instance instDecidableIsExtendedSurjSplit {n p : ℕ} (f : Fin (n + p) → Fin n)
    (C D : Finset (Fin n)) : Decidable (IsExtendedSurjSplit f C D) := by
  rw [isExtendedSurjSplit_iff]; infer_instance

private lemma image_map_castAddEmb_zero {n : ℕ} (f : Fin (n + 0) → Fin n) (S : Finset (Fin n)) :
    (S.map (Fin.castAddEmb 0)).image f =
      S.image (f ∘ (Fin.castOrderIso (Nat.add_zero n)).symm) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_map, Fin.castAddEmb_apply, Function.comp_apply]
  refine ⟨fun ⟨z, ⟨x, hx, hzx⟩, hfy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hfy⟩ ↦
    ⟨Fin.castAdd 0 x, ⟨x, hx, rfl⟩, ?_⟩⟩
  · subst hzx; congr 1
  · exact hfy

private lemma univ_map_natAddEmb_zero (n : ℕ) :
    (Finset.univ : Finset (Fin 0)).map (Fin.natAddEmb n) = ∅ := by
  simp

/-- At $p = 0$, `IsExtendedInvariantSplit` reduces via `Fin.castOrderIso (Nat.add_zero n)` to
`IsInvariantSplit`. -/
theorem isExtendedInvariantSplit_zero_iff {n : ℕ} (f : Fin (n + 0) → Fin n)
    (A B : Finset (Fin n)) :
    IsExtendedInvariantSplit f A B ↔
      IsInvariantSplit (f ∘ (Fin.castOrderIso (Nat.add_zero n)).symm) A B := by
  simp only [isExtendedInvariantSplit_iff, isInvariantSplit_iff, univ_map_natAddEmb_zero,
    Finset.union_empty, image_map_castAddEmb_zero]

/-- Composing `f : Fin n → Fin n` with `Fin.castOrderIso (Nat.add_zero n)` identifies
`IsExtendedInvariantSplit` at $p = 0$ with `IsInvariantSplit f`. -/
theorem isExtendedInvariantSplit_comp_castOrderIso_iff {n : ℕ} (f : Fin n → Fin n)
    (A B : Finset (Fin n)) :
    IsExtendedInvariantSplit (f ∘ Fin.castOrderIso (Nat.add_zero n)) A B ↔
      IsInvariantSplit f A B := by
  rw [isExtendedInvariantSplit_zero_iff]
  have hcomp : (f ∘ Fin.castOrderIso (Nat.add_zero n)) ∘
      (Fin.castOrderIso (Nat.add_zero n)).symm = f := by
    ext x; simp
  rw [hcomp]

/-- At $p = 0$, `IsExtendedSurjSplit` reduces via `Fin.castOrderIso (Nat.add_zero n)` to
`IsCycleCoreSplit`. -/
theorem isExtendedSurjSplit_zero_iff {n : ℕ} (f : Fin (n + 0) → Fin n)
    (C D : Finset (Fin n)) :
    IsExtendedSurjSplit f C D ↔
      IsCycleCoreSplit (f ∘ (Fin.castOrderIso (Nat.add_zero n)).symm) C D := by
  simp only [isExtendedSurjSplit_iff, isCycleCoreSplit_iff, univ_map_natAddEmb_zero,
    Finset.union_empty, image_map_castAddEmb_zero]

/-- Composing `f : Fin n → Fin n` with `Fin.castOrderIso (Nat.add_zero n)` identifies
`IsExtendedSurjSplit` at $p = 0$ with `IsCycleCoreSplit f`. -/
theorem isExtendedSurjSplit_comp_castOrderIso_iff {n : ℕ} (f : Fin n → Fin n)
    (C D : Finset (Fin n)) :
    IsExtendedSurjSplit (f ∘ Fin.castOrderIso (Nat.add_zero n)) C D ↔
      IsCycleCoreSplit f C D := by
  rw [isExtendedSurjSplit_zero_iff]
  have hcomp : (f ∘ Fin.castOrderIso (Nat.add_zero n)) ∘
      (Fin.castOrderIso (Nat.add_zero n)).symm = f := by
    ext x; simp
  rw [hcomp]

private lemma eq_univ_sdiff_of_union_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hu : A ∪ B = Finset.univ) (hd : Disjoint A B) :
    B = Finset.univ \ A ∧ A = Finset.univ \ B := by
  refine ⟨Finset.ext fun x ↦ ?_, Finset.ext fun x ↦ ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hxB hxA ↦ Finset.disjoint_left.1 hd hxA hxB, fun hxnotA ↦
      (Finset.mem_union.1 (hu ▸ Finset.mem_univ x)).resolve_left hxnotA⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hxA hxB ↦ Finset.disjoint_left.1 hd hxA hxB, fun hxnotB ↦
      (Finset.mem_union.1 (hu ▸ Finset.mem_univ x)).resolve_right hxnotB⟩

/-! ### Section 2: Explicit fiberwise Foata-style bijections -/

/-- The augmented forward-image operator sending `S : Finset (Fin n)` to the image under
`f : Fin (n + p) → Fin n` of $S \cup [n + 1, n + p]$. -/
def augImage {n p : ℕ} (f : Fin (n + p) → Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  (S.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f

/-- Definitional unfolding of `augImage`. -/
theorem augImage_def {n p : ℕ} (f : Fin (n + p) → Fin n) (S : Finset (Fin n)) :
    augImage f S = (S.map (Fin.castAddEmb p) ∪ Finset.univ.map (Fin.natAddEmb n)).image f := by
  rfl

/-- The augmented image operator `augImage f` is monotone with respect to subset inclusion. -/
theorem augImage_mono {n p : ℕ} (f : Fin (n + p) → Fin n) : Monotone (augImage f) :=
  fun _ _ h ↦ Finset.image_subset_image (Finset.union_subset_union_left (Finset.map_subset_map.2 h))

private lemma augImage_eq_union {n p : ℕ} (f : Fin (n + p) → Fin n) (S : Finset (Fin n)) :
    augImage f S =
      S.image (fun x ↦ f (Fin.castAdd p x)) ∪ Finset.univ.image (fun j ↦ f (Fin.natAdd n j)) := by
  ext y
  simp only [augImage_def, Finset.mem_image, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
    Fin.castAddEmb_apply, Fin.natAddEmb_apply, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, (⟨x, hx, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨j, rfl⟩]
  · rintro (⟨x, hx, rfl⟩ | ⟨j, rfl⟩)
    exacts [⟨Fin.castAdd p x, Or.inl ⟨x, hx, rfl⟩, rfl⟩,
      ⟨Fin.natAdd n j, Or.inr ⟨j, rfl⟩, rfl⟩]

private lemma image_castAdd_eq {n p : ℕ} (f : Fin (n + p) → Fin n) (S : Finset (Fin n)) :
    (S.map (Fin.castAddEmb p)).image f = S.image (fun x ↦ f (Fin.castAdd p x)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_map, Fin.castAddEmb_apply]
  exact ⟨fun ⟨_, ⟨x, hx, hzx⟩, hfy⟩ ↦ ⟨x, hx, hzx ▸ hfy⟩,
    fun ⟨x, hx, hfy⟩ ↦ ⟨Fin.castAdd p x, ⟨x, hx, rfl⟩, hfy⟩⟩

private lemma iterate_subset_of_mono_subset {α : Type*} {T : Finset α → Finset α}
    (hT : Monotone T) {B : Finset α} (hB : T B ⊆ B) : ∀ m : ℕ, T^[m] B ⊆ B
  | 0 => Finset.Subset.refl B
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hT (iterate_subset_of_mono_subset hT hB m)).trans hB

private lemma iterate_mono {α : Type*} {T : Finset α → Finset α} (hT : Monotone T) :
    ∀ m : ℕ, Monotone (T^[m])
  | 0 => monotone_id
  | m + 1 => fun _ _ h ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hT (iterate_mono hT m h)

private lemma iterate_fixed_of_mono_subset {α : Type*}
    {T : Finset α → Finset α} (hT : Monotone T) :
    ∀ (m : ℕ) (B : Finset α), T B ⊆ B → #B ≤ m → T (T^[m] B) = T^[m] B
  | 0, B, hB, hcard => by
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    have h0 : T ∅ = ∅ := Finset.subset_empty.1 hB
    simp [h0]
  | m + 1, B, hB, hcard => by
    classical
    rcases eq_or_ne (T B) B with heq | hne
    · rw [Function.iterate_fixed heq, heq]
    · have hlt : #(T B) < #B := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hB, hne⟩)
      rw [Function.iterate_succ_apply]
      exact iterate_fixed_of_mono_subset hT m (T B) (hT hB) (by omega)

private lemma iterate_mem_of_image_subset {n : ℕ} {g : Fin n → Fin n} {S : Finset (Fin n)}
    (hS : S.image g ⊆ S) : ∀ (m : ℕ) {x : Fin n}, x ∈ S → g^[m] x ∈ S
  | 0, _, hx => hx
  | m + 1, x, hx => by
    rw [Function.iterate_succ_apply']
    exact hS (Finset.mem_image_of_mem g (iterate_mem_of_image_subset hS m hx))

/-- For any `g : Fin n → Fin n` and `g`-forward-invariant subset `D : Finset (Fin n)`, an element
`x : Fin n` enters `D` at step `n` if and only if some nonnegative iterate of `x` lies in `D`. -/
theorem iterate_mem_iff_exists_iterate_mem {n : ℕ} {g : Fin n → Fin n} {D : Finset (Fin n)}
    (hD : D.image g ⊆ D) (x : Fin n) :
    g^[n] x ∈ D ↔ ∃ k : ℕ, g^[k] x ∈ D := by
  refine ⟨fun h ↦ ⟨n, h⟩, ?_⟩
  rintro ⟨k, hk⟩
  revert hk
  refine Nat.strong_induction_on k fun k ih hk ↦ ?_
  rcases le_or_gt k n with hkn | hnk
  · have hsplit : g^[n] x = g^[(n - k) + k] x :=
      congrArg (fun m ↦ g^[m] x) (Nat.sub_add_cancel hkn).symm
    rw [hsplit, Function.iterate_add_apply]
    exact iterate_mem_of_image_subset hD (n - k) hk
  · have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨i, j, hij_ne, hij_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ g^[i.1] x) hcard
    wlog hij : i.1 < j.1 generalizing i j
    · exact this j i hij_ne.symm hij_eq.symm
        (Nat.lt_of_le_of_ne (Nat.not_lt.1 hij) (Fin.val_ne_of_ne hij_ne.symm))
    have hj_le : j.1 ≤ n := Nat.lt_succ_iff.1 j.2
    have hsmall : g^[(k - j.1) + i.1] x ∈ D := by
      have heq : g^[(k - j.1) + i.1] x = g^[k] x := by
        calc
          g^[(k - j.1) + i.1] x = g^[k - j.1] (g^[i.1] x) := Function.iterate_add_apply _ _ _ _
          _ = g^[k - j.1] (g^[j.1] x) := by rw [hij_eq]
          _ = g^[(k - j.1) + j.1] x := (Function.iterate_add_apply _ _ _ _).symm
          _ = g^[k] x := congrArg (fun m ↦ g^[m] x) (Nat.sub_add_cancel (hj_le.trans hnk.le))
      exact heq.symm ▸ hk
    exact ih ((k - j.1) + i.1) (by omega) hsmall

private lemma forward_isExtendedSurjSplit {n p : ℕ} {f : Fin (n + p) → Fin n}
    {A B : Finset (Fin n)} (h : IsExtendedInvariantSplit f A B) :
    IsExtendedSurjSplit f (Finset.univ \ (augImage f)^[n] B) ((augImage f)^[n] B) := by
  set D := (augImage f)^[n] B
  have hcard : #B ≤ n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
  have hfix : augImage f D = D :=
    iterate_fixed_of_mono_subset (augImage_mono f) n B h.2.2.2 hcard
  exact ⟨Finset.sdiff_union_of_subset (Finset.subset_univ D), Finset.sdiff_disjoint, hfix⟩

private lemma inverse_isExtendedInvariantSplit {n p : ℕ} {f : Fin (n + p) → Fin n}
    {C D : Finset (Fin n)} (h : IsExtendedSurjSplit f C D) :
    let g : Fin n → Fin n := fun x ↦ f (Fin.castAdd p x)
    let B := Finset.univ.filter (fun x ↦ g^[n] x ∈ D)
    IsExtendedInvariantSplit f (Finset.univ \ B) B := by
  intro g B
  have hD_aug : augImage f D = D := h.2.2
  have hD_inv : D.image g ⊆ D := by
    have hsub : D.image g ⊆ augImage f D := by
      rw [augImage_eq_union]; exact Finset.subset_union_left
    exact hsub.trans_eq hD_aug
  refine ⟨Finset.sdiff_union_of_subset (Finset.subset_univ B), Finset.sdiff_disjoint, ?_, ?_⟩
  · rw [image_castAdd_eq]
    intro y hy
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.1 hy
    have hxnotB : g^[n] x ∉ D := by
      simpa [B, Finset.mem_sdiff, Finset.mem_filter] using hxA
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hgxB ↦ hxnotB ?_⟩
    have hsucc : g^[n + 1] x ∈ D := by
      rw [Function.iterate_succ_apply]; exact (Finset.mem_filter.1 hgxB).2
    exact (iterate_mem_iff_exists_iterate_mem hD_inv x).2 ⟨n + 1, hsucc⟩
  · change augImage f B ⊆ B
    rw [augImage_eq_union]
    refine Finset.union_subset (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact hD_inv (Finset.mem_image_of_mem g (Finset.mem_filter.1 hxB).2)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have hjD : f (Fin.natAdd n j) ∈ D := by
        rw [← hD_aug, augImage_eq_union]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, iterate_mem_of_image_subset hD_inv n hjD⟩

private lemma iterate_mem_augImage_of_mem {n p : ℕ} (f : Fin (n + p) → Fin n)
    (B : Finset (Fin n)) :
    ∀ (m : ℕ) {x : Fin n}, x ∈ B → (fun z ↦ f (Fin.castAdd p z))^[m] x ∈ (augImage f)^[m] B
  | 0, _, hx => hx
  | m + 1, x, hx => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', augImage_eq_union]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (iterate_mem_augImage_of_mem f B m hx))

private lemma mem_iterate_augImage_or_eq_iterate {n p : ℕ} {f : Fin (n + p) → Fin n}
    {D B : Finset (Fin n)} (hD : augImage f D = D) :
    ∀ (m : ℕ) {y : Fin n}, y ∈ (augImage f)^[m] B →
      y ∈ D ∨ ∃ x ∈ B, y = (fun z ↦ f (Fin.castAdd p z))^[m] x
  | 0, y, hy => Or.inr ⟨y, hy, rfl⟩
  | m + 1, z, hz => by
    have hD_inv : D.image (fun x ↦ f (Fin.castAdd p x)) ⊆ D := by
      have hsub : D.image (fun x ↦ f (Fin.castAdd p x)) ⊆ augImage f D := by
        rw [augImage_eq_union]; exact Finset.subset_union_left
      exact hsub.trans_eq hD
    rw [Function.iterate_succ_apply', augImage_eq_union] at hz
    rcases Finset.mem_union.1 hz with hz1 | hz2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz1
      rcases mem_iterate_augImage_or_eq_iterate hD m hy with hyD | ⟨x, hxB, rfl⟩
      · exact Or.inl (hD_inv (Finset.mem_image_of_mem _ hyD))
      · refine Or.inr ⟨x, hxB, ?_⟩
        rw [Function.iterate_succ_apply']
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz2
      refine Or.inl ?_
      rw [← hD, augImage_eq_union]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Fiberwise Foata-style bijection for a fixed map `f : Fin (n + p) → Fin n` between extended
invariant splits $(A, B)$ and extended surjective splits $(C, D)$. -/
def extendedSplitEquiv {n p : ℕ} (f : Fin (n + p) → Fin n) :
    {P : Finset (Fin n) × Finset (Fin n) // IsExtendedInvariantSplit f P.1 P.2} ≃
      {Q : Finset (Fin n) × Finset (Fin n) // IsExtendedSurjSplit f Q.1 Q.2} where
  toFun P :=
    ⟨(Finset.univ \ (augImage f)^[n] P.1.2, (augImage f)^[n] P.1.2),
      forward_isExtendedSurjSplit P.2⟩
  invFun Q :=
    let g : Fin n → Fin n := fun x ↦ f (Fin.castAdd p x)
    let B := Finset.univ.filter (fun x ↦ g^[n] x ∈ Q.1.2)
    ⟨(Finset.univ \ B, B), inverse_isExtendedInvariantSplit Q.2⟩
  left_inv := by
    rintro ⟨⟨A, B⟩, hAB⟩
    obtain ⟨hu, hd, hA_sub, hB_sub⟩ := (isExtendedInvariantSplit_iff f A B).1 hAB
    set D := (augImage f)^[n] B
    set g : Fin n → Fin n := fun x ↦ f (Fin.castAdd p x)
    have hDB : D ⊆ B := iterate_subset_of_mono_subset (augImage_mono f) hB_sub n
    have hA_inv : A.image g ⊆ A := by rw [← image_castAdd_eq]; exact hA_sub
    have hB_eq : Finset.univ.filter (fun x ↦ g^[n] x ∈ D) = B := Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hxD ↦ ?_, fun hxB ↦ iterate_mem_augImage_of_mem f B n hxB⟩
      by_contra hxnotB
      have hxA : x ∈ A := (Finset.mem_union.1 (hu ▸ Finset.mem_univ x)).resolve_right hxnotB
      exact Finset.disjoint_left.1 hd (iterate_mem_of_image_subset hA_inv n hxA) (hDB hxD)
    have hA_eq : Finset.univ \ B = A := (eq_univ_sdiff_of_union_disjoint hu hd).2.symm
    refine Subtype.ext ?_
    dsimp only
    exact Prod.ext (by rw [hB_eq, hA_eq]) hB_eq
  right_inv := by
    rintro ⟨⟨C, D⟩, hCD⟩
    obtain ⟨hu, hd, hD_aug⟩ := (isExtendedSurjSplit_iff f C D).1 hCD
    have hD_aug' : augImage f D = D := hD_aug
    set g : Fin n → Fin n := fun x ↦ f (Fin.castAdd p x)
    set B := Finset.univ.filter (fun x ↦ g^[n] x ∈ D)
    have hD_inv : D.image g ⊆ D := by
      have hsub : D.image g ⊆ augImage f D := by
        rw [augImage_eq_union]; exact Finset.subset_union_left
      exact hsub.trans_eq hD_aug'
    have hDB : D ⊆ B := fun x hxD ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ x, iterate_mem_of_image_subset hD_inv n hxD⟩
    have hD_eq : (augImage f)^[n] B = D := by
      refine Finset.Subset.antisymm (fun y hy ↦ ?_) ?_
      · rcases mem_iterate_augImage_or_eq_iterate hD_aug' n hy with hyD | ⟨x, hxB, rfl⟩
        exacts [hyD, (Finset.mem_filter.1 hxB).2]
      · calc
          D = (augImage f)^[n] D := (Function.iterate_fixed hD_aug' n).symm
          _ ⊆ (augImage f)^[n] B := iterate_mono (augImage_mono f) n hDB
    have hC_eq : Finset.univ \ D = C := (eq_univ_sdiff_of_union_disjoint hu hd).2.symm
    refine Subtype.ext ?_
    dsimp only
    exact Prod.ext (by rw [hD_eq, hC_eq]) hD_eq

/-- Forward evaluation formula for `extendedSplitEquiv`. -/
@[simp, grind =]
theorem extendedSplitEquiv_apply {n p : ℕ} (f : Fin (n + p) → Fin n)
    (P : {P : Finset (Fin n) × Finset (Fin n) // IsExtendedInvariantSplit f P.1 P.2}) :
    (extendedSplitEquiv f P).1 =
      (Finset.univ \ (augImage f)^[n] P.1.2, (augImage f)^[n] P.1.2) := by
  rfl

/-- Inverse evaluation formula for `extendedSplitEquiv`. -/
@[simp, grind =]
theorem extendedSplitEquiv_symm_apply {n p : ℕ} (f : Fin (n + p) → Fin n)
    (Q : {Q : Finset (Fin n) × Finset (Fin n) // IsExtendedSurjSplit f Q.1 Q.2}) :
    ((extendedSplitEquiv f).symm Q).1 =
      (Finset.univ \ Finset.univ.filter (fun x ↦ (fun z ↦ f (Fin.castAdd p z))^[n] x ∈ Q.1.2),
        Finset.univ.filter (fun x ↦ (fun z ↦ f (Fin.castAdd p z))^[n] x ∈ Q.1.2)) := by
  rfl

private lemma mem_iterate_preimage_filter {n : ℕ} (f : Fin n → Fin n) :
    ∀ (m : ℕ) (S : Finset (Fin n)) (x : Fin n),
      x ∈ (fun T : Finset (Fin n) ↦ Finset.univ.filter (f · ∈ T))^[m] S ↔ f^[m] x ∈ S
  | 0, _, _ => Iff.rfl
  | m + 1, S, x => by
    rw [Function.iterate_succ_apply', Finset.mem_filter,
      mem_iterate_preimage_filter f m S (f x), ← Function.iterate_succ_apply]
    simp

private lemma augImage_comp_castOrderIso_iterate {n : ℕ} (f : Fin n → Fin n) :
    ∀ (m : ℕ) (S : Finset (Fin n)),
      (augImage (f ∘ Fin.castOrderIso (Nat.add_zero n)))^[m] S =
        (fun T : Finset (Fin n) ↦ T.image f)^[m] S := by
  have hstep : augImage (f ∘ Fin.castOrderIso (Nat.add_zero n)) =
      fun T : Finset (Fin n) ↦ T.image f := by
    ext T y
    simp [augImage_eq_union]
  intro m S; rw [hstep]

/-- Fiberwise Foata-style bijection for a fixed map `f : Fin n → Fin n` between forward-invariant
splits $(A, B)$ and cycle-core splits $(C, D)$, sending $(A, B)$ to
$([n] \setminus f^n(B), f^n(B))$ and $(C, D)$ inversely to $((f^{-1})^n(C), (f^{-1})^n(D))$. -/
def splitEquiv {n : ℕ} (f : Fin n → Fin n) :
    {P : Finset (Fin n) × Finset (Fin n) // IsInvariantSplit f P.1 P.2} ≃
      {Q : Finset (Fin n) × Finset (Fin n) // IsCycleCoreSplit f Q.1 Q.2} where
  toFun P :=
    ⟨(Finset.univ \ (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2,
        (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2), by
      rw [← isExtendedSurjSplit_comp_castOrderIso_iff,
        ← augImage_comp_castOrderIso_iterate]
      exact forward_isExtendedSurjSplit
        ((isExtendedInvariantSplit_comp_castOrderIso_iff f P.1.1 P.1.2).2 P.2)⟩
  invFun Q :=
    ⟨((fun S : Finset (Fin n) ↦ Finset.univ.filter (f · ∈ S))^[n] Q.1.1,
        Finset.univ.filter (fun x ↦ f^[n] x ∈ Q.1.2)), by
      obtain ⟨hu, hd, _⟩ := (isCycleCoreSplit_iff f Q.1.1 Q.1.2).1 Q.2
      have hA_eq : (fun S : Finset (Fin n) ↦ Finset.univ.filter (f · ∈ S))^[n] Q.1.1 =
          Finset.univ \ Finset.univ.filter (fun x ↦ f^[n] x ∈ Q.1.2) := by
        have hC := (eq_univ_sdiff_of_union_disjoint hu hd).2
        ext x
        simp [mem_iterate_preimage_filter, hC]
      rw [hA_eq, ← isExtendedInvariantSplit_comp_castOrderIso_iff]
      exact inverse_isExtendedInvariantSplit
        ((isExtendedSurjSplit_comp_castOrderIso_iff f Q.1.1 Q.1.2).2 Q.2)⟩
  left_inv P := by
    obtain ⟨hu, hd, _, _⟩ := (isInvariantSplit_iff f P.1.1 P.1.2).1 P.2
    let f₀ := f ∘ Fin.castOrderIso (Nat.add_zero n)
    have hf₀ : (fun z ↦ f₀ (Fin.castAdd 0 z)) = f := by ext z; simp [f₀]
    have hP₀ : IsExtendedInvariantSplit f₀ P.1.1 P.1.2 :=
      (isExtendedInvariantSplit_comp_castOrderIso_iff f P.1.1 P.1.2).2 P.2
    have hB : Finset.univ.filter
        (fun x ↦ f^[n] x ∈ (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2) = P.1.2 := by
      have h0 := congrArg (fun R ↦ R.1.2)
        ((extendedSplitEquiv f₀).symm_apply_apply ⟨P.1, hP₀⟩)
      rw [extendedSplitEquiv_symm_apply, extendedSplitEquiv_apply, hf₀,
        augImage_comp_castOrderIso_iterate] at h0
      exact h0
    have hA : (fun S : Finset (Fin n) ↦ Finset.univ.filter (f · ∈ S))^[n]
        (Finset.univ \ (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2) = P.1.1 := by
      calc
        (fun S : Finset (Fin n) ↦ Finset.univ.filter (f · ∈ S))^[n]
            (Finset.univ \ (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2)
            = Finset.univ \ Finset.univ.filter
                (fun x ↦ f^[n] x ∈ (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2) := by
              ext x; simp [mem_iterate_preimage_filter]
        _ = Finset.univ \ P.1.2 := by rw [hB]
        _ = P.1.1 := (eq_univ_sdiff_of_union_disjoint hu hd).2.symm
    refine Subtype.ext ?_
    dsimp only
    exact Prod.ext hA hB
  right_inv Q := by
    obtain ⟨hu, hd, _⟩ := (isCycleCoreSplit_iff f Q.1.1 Q.1.2).1 Q.2
    let f₀ := f ∘ Fin.castOrderIso (Nat.add_zero n)
    have hf₀ : (fun z ↦ f₀ (Fin.castAdd 0 z)) = f := by ext z; simp [f₀]
    have hQ₀ : IsExtendedSurjSplit f₀ Q.1.1 Q.1.2 :=
      (isExtendedSurjSplit_comp_castOrderIso_iff f Q.1.1 Q.1.2).2 Q.2
    have hD : (fun S : Finset (Fin n) ↦ S.image f)^[n]
        (Finset.univ.filter (fun x ↦ f^[n] x ∈ Q.1.2)) = Q.1.2 := by
      have h0 := congrArg (fun R ↦ R.1.2)
        ((extendedSplitEquiv f₀).apply_symm_apply ⟨Q.1, hQ₀⟩)
      rw [extendedSplitEquiv_apply, extendedSplitEquiv_symm_apply, hf₀,
        augImage_comp_castOrderIso_iterate] at h0
      exact h0
    have hC : Finset.univ \ Q.1.2 = Q.1.1 :=
      (eq_univ_sdiff_of_union_disjoint hu hd).2.symm
    refine Subtype.ext ?_
    dsimp only
    exact Prod.ext (by rw [hD, hC]) hD

/-- Forward evaluation formula for `splitEquiv`, expressing $D$ as the $n$-fold forward image of
$B$ and $C$ as its complement. -/
@[simp, grind =]
theorem splitEquiv_apply {n : ℕ} (f : Fin n → Fin n)
    (P : {P : Finset (Fin n) × Finset (Fin n) // IsInvariantSplit f P.1 P.2}) :
    (splitEquiv f P).1 =
      (Finset.univ \ (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2,
        (fun S : Finset (Fin n) ↦ S.image f)^[n] P.1.2) := by
  rfl

/-- Inverse evaluation formula for `splitEquiv`, expressing $A$ as the $n$-fold preimage of $C$
and $B$ as the $n$-fold preimage of $D$. -/
@[simp, grind =]
theorem splitEquiv_symm_apply {n : ℕ} (f : Fin n → Fin n)
    (Q : {Q : Finset (Fin n) × Finset (Fin n) // IsCycleCoreSplit f Q.1 Q.2}) :
    ((splitEquiv f).symm Q).1 =
      ((fun S : Finset (Fin n) ↦ Finset.univ.filter (f · ∈ S))^[n] Q.1.1,
        Finset.univ.filter (fun x ↦ f^[n] x ∈ Q.1.2)) := by
  rfl

/-- For every `f : Fin n → Fin n`, the number of forward-invariant splits $(A, B)$ equals the
number of cycle-core splits $(C, D)$. -/
theorem card_invariantSplit_eq_card_cycleCoreSplit {n : ℕ} (f : Fin n → Fin n) :
    Fintype.card {P : Finset (Fin n) × Finset (Fin n) // IsInvariantSplit f P.1 P.2} =
      Fintype.card {Q : Finset (Fin n) × Finset (Fin n) // IsCycleCoreSplit f Q.1 Q.2} :=
  Fintype.card_congr (splitEquiv f)

/-- For every `f : Fin (n + p) → Fin n`, the number of extended invariant splits $(A, B)$ equals
the number of extended surjective splits $(C, D)$. -/
theorem card_extendedInvariantSplit_eq_card_extendedSurjSplit {n p : ℕ}
    (f : Fin (n + p) → Fin n) :
    Fintype.card {P : Finset (Fin n) × Finset (Fin n) // IsExtendedInvariantSplit f P.1 P.2} =
      Fintype.card {Q : Finset (Fin n) × Finset (Fin n) // IsExtendedSurjSplit f Q.1 Q.2} :=
  Fintype.card_congr (extendedSplitEquiv f)

/-! ### Section 3: Triple counting and Cauchy's and Kalai's identities -/

/-- The number of surjective functions from `Fin m` onto `Fin r` equals
`r.factorial * m.stirlingSecond r`. -/
theorem card_surjective_fin (m r : ℕ) :
    Fintype.card {f : Fin m → Fin r // Function.Surjective f} =
      r.factorial * m.stirlingSecond r := by
  simpa using Fintype.card_surjective (α := Fin m) (β := Fin r)

private def extInvTripleSigmaEquiv (n p : ℕ) :
    {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedInvariantSplit T.1 T.2.1 T.2.2} ≃
      Σ A : Finset (Fin n),
        {f : Fin (n + p) → Fin n // IsExtendedInvariantSplit f A (Finset.univ \ A)} where
  toFun T := ⟨T.1.2.1, ⟨T.1.1, by
    have hB := (eq_univ_sdiff_of_union_disjoint T.2.1 T.2.2.1).1
    exact hB ▸ T.2⟩⟩
  invFun S := ⟨(S.2.1, S.1, Finset.univ \ S.1), S.2.2⟩
  left_inv T := Subtype.ext <| Prod.ext rfl <| Prod.ext rfl
    (eq_univ_sdiff_of_union_disjoint T.2.1 T.2.2.1).1.symm
  right_inv _ := rfl

private def extSurjTripleSigmaEquiv (n p : ℕ) :
    {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedSurjSplit T.1 T.2.1 T.2.2} ≃
      Σ C : Finset (Fin n),
        {f : Fin (n + p) → Fin n // IsExtendedSurjSplit f C (Finset.univ \ C)} where
  toFun T := ⟨T.1.2.1, ⟨T.1.1, by
    have hD := (eq_univ_sdiff_of_union_disjoint T.2.1 T.2.2.1).1
    exact hD ▸ T.2⟩⟩
  invFun S := ⟨(S.2.1, S.1, Finset.univ \ S.1), S.2.2⟩
  left_inv T := Subtype.ext <| Prod.ext rfl <| Prod.ext rfl
    (eq_univ_sdiff_of_union_disjoint T.2.1 T.2.2.1).1.symm
  right_inv _ := rfl

private def extInvFuncEquiv {n p : ℕ} (A : Finset (Fin n)) :
    {f : Fin (n + p) → Fin n // IsExtendedInvariantSplit f A (Finset.univ \ A)} ≃
      (↥A → ↥A) × (↥(Finset.univ \ A) → ↥(Finset.univ \ A)) ×
        (Fin p → ↥(Finset.univ \ A)) where
  toFun f :=
    (fun a ↦ ⟨f.1 (Fin.castAdd p a.1), f.2.2.2.1 (by
        rw [image_castAdd_eq]; exact Finset.mem_image_of_mem _ a.2)⟩,
      fun b ↦ ⟨f.1 (Fin.castAdd p b.1), f.2.2.2.2 (by
        change _ ∈ augImage f.1 _
        rw [augImage_eq_union]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ b.2))⟩,
      fun j ↦ ⟨f.1 (Fin.natAdd n j), f.2.2.2.2 (by
        change _ ∈ augImage f.1 _
        rw [augImage_eq_union]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩)
  invFun g :=
    ⟨Sum.elim
        (fun x ↦ if hx : x ∈ A then (g.1 ⟨x, hx⟩).1
          else (g.2.1 ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩).1)
        (fun j ↦ (g.2.2 j).1) ∘ finSumFinEquiv.symm, by
      refine ⟨Finset.union_sdiff_of_subset (Finset.subset_univ A), Finset.disjoint_sdiff, ?_, ?_⟩
      · rw [image_castAdd_eq]
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        simp [hx, (g.1 ⟨x, hx⟩).2]
      · change augImage _ _ ⊆ _
        rw [augImage_eq_union]
        refine Finset.union_subset (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        · obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.1 hy
          have hxnotA : x ∉ A := (Finset.mem_sdiff.1 hxB).2
          simp [hxnotA]
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
          simp [(g.2.2 j).2]⟩
  left_inv f := Subtype.ext <| funext fun z ↦ by
    obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective z
    rcases w with x | j
    · simp only [Function.comp_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      split_ifs <;> rfl
    · simp only [Function.comp_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  right_inv g := by
    rcases g with ⟨gA, gB, gP⟩
    refine Prod.ext (funext fun a ↦ Subtype.ext ?_)
      (Prod.ext (funext fun b ↦ Subtype.ext ?_) (funext fun j ↦ Subtype.ext ?_))
    · simp [a.2]
    · have hb : b.1 ∉ A := (Finset.mem_sdiff.1 b.2).2
      simp [hb]
    · simp

private def extSurjFuncEquiv {n p : ℕ} (C : Finset (Fin n)) :
    {f : Fin (n + p) → Fin n // IsExtendedSurjSplit f C (Finset.univ \ C)} ≃
      (↥C → Fin n) ×
        {g : ↥(Finset.univ \ C) ⊕ Fin p → ↥(Finset.univ \ C) // Function.Surjective g} where
  toFun f :=
    (fun c ↦ f.1 (Fin.castAdd p c.1),
      ⟨Sum.elim
        (fun d ↦ ⟨f.1 (Fin.castAdd p d.1), f.2.2.2.le (by
          change _ ∈ augImage f.1 _; rw [augImage_eq_union]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ d.2))⟩)
        (fun j ↦ ⟨f.1 (Fin.natAdd n j), f.2.2.2.le (by
          change _ ∈ augImage f.1 _; rw [augImage_eq_union]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩),
        fun y ↦ by
          have hy : y.1 ∈ augImage f.1 (Finset.univ \ C) := f.2.2.2.ge y.2
          rw [augImage_eq_union] at hy
          rcases Finset.mem_union.1 hy with hy1 | hy2
          · obtain ⟨d, hd, hfd⟩ := Finset.mem_image.1 hy1
            exact ⟨Sum.inl ⟨d, hd⟩, Subtype.ext hfd⟩
          · obtain ⟨j, -, hfj⟩ := Finset.mem_image.1 hy2
            exact ⟨Sum.inr j, Subtype.ext hfj⟩⟩)
  invFun g :=
    ⟨Sum.elim
        (fun x ↦ if hx : x ∈ C then g.1 ⟨x, hx⟩
          else (g.2.1 (Sum.inl ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩)).1)
        (fun j ↦ (g.2.1 (Sum.inr j)).1) ∘ finSumFinEquiv.symm, by
      refine ⟨Finset.union_sdiff_of_subset (Finset.subset_univ C), Finset.disjoint_sdiff, ?_⟩
      change augImage _ _ = _
      rw [augImage_eq_union]
      refine Finset.Subset.antisymm
        (Finset.union_subset (fun y hy ↦ ?_) (fun y hy ↦ ?_)) (fun y hy ↦ ?_)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
        have hdnotC : d ∉ C := (Finset.mem_sdiff.1 hd).2
        simp [hdnotC]
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        simp [(g.2.1 (Sum.inr j)).2]
      · obtain ⟨u, hu⟩ := g.2.2 ⟨y, hy⟩
        rcases u with d | j
        · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨d.1, d.2, ?_⟩)
          have hdnotC : d.1 ∉ C := (Finset.mem_sdiff.1 d.2).2
          simpa [hdnotC] using congrArg Subtype.val hu
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩)
          simpa using congrArg Subtype.val hu⟩
  left_inv f := Subtype.ext <| funext fun z ↦ by
    obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective z
    rcases w with x | j
    · simp only [Function.comp_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      split_ifs <;> rfl
    · simp only [Function.comp_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  right_inv g := by
    rcases g with ⟨gC, gD, hgD⟩
    refine Prod.ext (funext fun c ↦ ?_) (Subtype.ext (funext fun u ↦ Subtype.ext ?_))
    · simp [c.2]
    · rcases u with d | j
      · have hd : d.1 ∉ C := (Finset.mem_sdiff.1 d.2).2
        simp [hd]
      · simp

private def extendedTripleBijection (n p : ℕ) :
    {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedInvariantSplit T.1 T.2.1 T.2.2} ≃
      {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedSurjSplit T.1 T.2.1 T.2.2} where
  toFun T :=
    let Q := extendedSplitEquiv T.1.1 ⟨T.1.2, T.2⟩
    ⟨(T.1.1, Q.1), Q.2⟩
  invFun T :=
    let P := (extendedSplitEquiv T.1.1).symm ⟨T.1.2, T.2⟩
    ⟨(T.1.1, P.1), P.2⟩
  left_inv T := Subtype.ext <| Prod.ext rfl <|
    congrArg Subtype.val ((extendedSplitEquiv T.1.1).left_inv ⟨T.1.2, T.2⟩)
  right_inv T := Subtype.ext <| Prod.ext rfl <|
    congrArg Subtype.val ((extendedSplitEquiv T.1.1).right_inv ⟨T.1.2, T.2⟩)

private lemma univ_finset_eq_powerset {α : Type*} [Fintype α] :
    (Finset.univ : Finset (Finset α)) = (Finset.univ : Finset α).powerset := by
  ext s; simp

private lemma card_univ_sdiff_fin {n : ℕ} (S : Finset (Fin n)) :
    #(Finset.univ \ S) = n - #S := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

/-- Total count of triples `(f, A, B)` satisfying `IsExtendedInvariantSplit f A B`, stratified by
`k = #A`. -/
theorem card_extendedInvariantSplit_triples (n p : ℕ) :
    Fintype.card {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedInvariantSplit T.1 T.2.1 T.2.2} =
      ∑ k ∈ Finset.range (n + 1), n.choose k * k ^ k * (n - k) ^ (n - k + p) := by
  rw [Fintype.card_congr (extInvTripleSigmaEquiv n p), Fintype.card_sigma]
  have hfib : ∀ A : Finset (Fin n),
      Fintype.card {f : Fin (n + p) → Fin n // IsExtendedInvariantSplit f A (Finset.univ \ A)} =
        (#A) ^ (#A) * (n - #A) ^ (n - #A + p) := fun A ↦ by
    rw [Fintype.card_congr (extInvFuncEquiv A)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      card_univ_sdiff_fin, ← pow_add]
  simp_rw [hfib]
  rw [univ_finset_eq_powerset,
    Finset.sum_powerset_apply_card (f := fun k ↦ k ^ k * (n - k) ^ (n - k + p))]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Total count of triples `(f, C, D)` satisfying `IsExtendedSurjSplit f C D`, stratified by
`k = #C`. -/
theorem card_extendedSurjSplit_triples (n p : ℕ) :
    Fintype.card {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedSurjSplit T.1 T.2.1 T.2.2} =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * n ^ k * (n - k).factorial * (p + n - k).stirlingSecond (n - k) := by
  rw [Fintype.card_congr (extSurjTripleSigmaEquiv n p), Fintype.card_sigma]
  have hfib : ∀ C : Finset (Fin n),
      Fintype.card {f : Fin (n + p) → Fin n // IsExtendedSurjSplit f C (Finset.univ \ C)} =
        n ^ (#C) * (n - #C).factorial * (p + n - #C).stirlingSecond (n - #C) := fun C ↦ by
    have hle : #C ≤ n := (Finset.card_le_univ C).trans_eq (Fintype.card_fin n)
    have hadd : n - #C + p = p + n - #C := by omega
    rw [Fintype.card_congr (extSurjFuncEquiv C)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_surjective, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_fin, card_univ_sdiff_fin, hadd, mul_assoc]
  simp_rw [hfib]
  rw [univ_finset_eq_powerset, Finset.sum_powerset_apply_card
    (f := fun k ↦ n ^ k * (n - k).factorial * (p + n - k).stirlingSecond (n - k))]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Total count of triples `(f, A, B)` for `f : Fin n → Fin n` satisfying `IsInvariantSplit f A B`,
stratified by `k = #A`. -/
theorem card_invariantSplit_triples (n : ℕ) :
    Fintype.card {T : (Fin n → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsInvariantSplit T.1 T.2.1 T.2.2} =
      ∑ k ∈ Finset.range (n + 1), n.choose k * k ^ k * (n - k) ^ (n - k) := by
  let eFin : (Fin (n + 0) → Fin n) ≃ (Fin n → Fin n) :=
    Equiv.arrowCongr (Fin.castOrderIso (Nat.add_zero n)).symm.toEquiv (Equiv.refl _)
  let e : {T : (Fin n → Fin n) × Finset (Fin n) × Finset (Fin n) //
      IsInvariantSplit T.1 T.2.1 T.2.2} ≃
    {T : (Fin (n + 0) → Fin n) × Finset (Fin n) × Finset (Fin n) //
      IsExtendedInvariantSplit T.1 T.2.1 T.2.2} :=
    { toFun := fun T ↦ ⟨(eFin.symm T.1.1, T.1.2),
        (isExtendedInvariantSplit_comp_castOrderIso_iff T.1.1 T.1.2.1 T.1.2.2).2 T.2⟩
      invFun := fun T ↦ ⟨(eFin T.1.1, T.1.2),
        (isExtendedInvariantSplit_zero_iff T.1.1 T.1.2.1 T.1.2.2).1 T.2⟩
      left_inv := fun T ↦ Subtype.ext (Prod.ext (eFin.apply_symm_apply T.1.1) rfl)
      right_inv := fun T ↦ Subtype.ext (Prod.ext (eFin.symm_apply_apply T.1.1) rfl) }
  rw [Fintype.card_congr e, card_extendedInvariantSplit_triples]
  simp only [Nat.add_zero]

/-- Total count of triples `(f, C, D)` for `f : Fin n → Fin n` satisfying `IsCycleCoreSplit f C D`,
stratified by `k = #C`. -/
theorem card_cycleCoreSplit_triples (n : ℕ) :
    Fintype.card {T : (Fin n → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsCycleCoreSplit T.1 T.2.1 T.2.2} =
      ∑ k ∈ Finset.range (n + 1), n.choose k * n ^ k * (n - k).factorial := by
  let eFin : (Fin (n + 0) → Fin n) ≃ (Fin n → Fin n) :=
    Equiv.arrowCongr (Fin.castOrderIso (Nat.add_zero n)).symm.toEquiv (Equiv.refl _)
  let e : {T : (Fin n → Fin n) × Finset (Fin n) × Finset (Fin n) //
      IsCycleCoreSplit T.1 T.2.1 T.2.2} ≃
    {T : (Fin (n + 0) → Fin n) × Finset (Fin n) × Finset (Fin n) //
      IsExtendedSurjSplit T.1 T.2.1 T.2.2} :=
    { toFun := fun T ↦ ⟨(eFin.symm T.1.1, T.1.2),
        (isExtendedSurjSplit_comp_castOrderIso_iff T.1.1 T.1.2.1 T.1.2.2).2 T.2⟩
      invFun := fun T ↦ ⟨(eFin T.1.1, T.1.2),
        (isExtendedSurjSplit_zero_iff T.1.1 T.1.2.1 T.1.2.2).1 T.2⟩
      left_inv := fun T ↦ Subtype.ext (Prod.ext (eFin.apply_symm_apply T.1.1) rfl)
      right_inv := fun T ↦ Subtype.ext (Prod.ext (eFin.symm_apply_apply T.1.1) rfl) }
  rw [Fintype.card_congr e, card_extendedSurjSplit_triples]
  simp only [Nat.zero_add, Nat.stirlingSecond_self, mul_one]

/-- Kalai's Abel-Stirling identity: for all nonnegative integers `n` and `p`,
$$\sum_{k=0}^n \binom{n}{k} k^k (n - k)^{n - k + p} =
  \sum_{k=0}^n \binom{n}{k} n^k (n - k)!\, S(p + n - k, n - k).$$ -/
theorem kalai_abel_stirling_identity (n p : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * k ^ k * (n - k) ^ (n - k + p) =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * n ^ k * (n - k).factorial * (p + n - k).stirlingSecond (n - k) := by
  rw [← card_extendedInvariantSplit_triples, ← card_extendedSurjSplit_triples]
  exact Fintype.card_congr (extendedTripleBijection n p)

/-- Cauchy's Abel identity: for every nonnegative integer `n`,
$$\sum_{k=0}^n \binom{n}{k} k^k (n - k)^{n - k} = \sum_{k=0}^n \binom{n}{k} n^k (n - k)!.$$ -/
theorem cauchy_abel_identity (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * k ^ k * (n - k) ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * n ^ k * (n - k).factorial := by
  simpa only [Nat.add_zero, Nat.zero_add, Nat.stirlingSecond_self, mul_one] using
    kalai_abel_stirling_identity n 0

/-! ### Section 4: Hurwitz-type weighted generalizations -/

/-- Because `extendedSplitEquiv f` preserves the underlying function `f`, the sum of any function
weight `W f` over all extended invariant split triples equals its sum over all extended surjective
split triples. -/
theorem sum_extendedInvariantSplit_weight {R : Type*} [CommSemiring R] {n p : ℕ}
    (W : (Fin (n + p) → Fin n) → R) :
    (∑ T : {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedInvariantSplit T.1 T.2.1 T.2.2}, W T.1.1) =
      ∑ T : {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
        IsExtendedSurjSplit T.1 T.2.1 T.2.2}, W T.1.1 :=
  Fintype.sum_equiv (extendedTripleBijection n p) _ _ fun _ ↦ rfl

/-- The multiplicative vertex weight of `f : Fin (n + p) → Fin n` associated with `w : Fin n → R`,
defined by $\prod_{i \in [n]} w_{f(i)}$. -/
def funcWeight {R : Type*} [CommSemiring R] {n p : ℕ} (w : Fin n → R)
    (f : Fin (n + p) → Fin n) : R :=
  ∏ i : Fin n, w (f (Fin.castAdd p i))

/-- Definitional unfolding of `funcWeight`. -/
theorem funcWeight_def {R : Type*} [CommSemiring R] {n p : ℕ} (w : Fin n → R)
    (f : Fin (n + p) → Fin n) :
    funcWeight w f = ∏ i : Fin n, w (f (Fin.castAdd p i)) := by
  rfl

/-- Weighted surjection sum on `D : Finset (Fin n)` with `p` auxiliary domain elements, summing
$\prod_{d \in D} w_{g(d)}$ over all surjective maps $g : D \sqcup [n + 1, n + p] \twoheadrightarrow
D$. -/
def weightedSurjSum {R : Type*} [CommSemiring R] {n : ℕ} (p : ℕ) (w : Fin n → R)
    (D : Finset (Fin n)) : R :=
  ∑ g : {g : ↥D ⊕ Fin p → ↥D // Function.Surjective g}, ∏ d : ↥D, w (g.1 (Sum.inl d)).1

/-- Definitional unfolding of `weightedSurjSum`. -/
theorem weightedSurjSum_def {R : Type*} [CommSemiring R] {n : ℕ} (p : ℕ) (w : Fin n → R)
    (D : Finset (Fin n)) :
    weightedSurjSum p w D =
      ∑ g : {g : ↥D ⊕ Fin p → ↥D // Function.Surjective g}, ∏ d : ↥D, w (g.1 (Sum.inl d)).1 := by
  rfl

/-- At unit vertex weights `w = 1`, `weightedSurjSum` recovers `(#D)! * S(p + #D, #D)`. -/
@[simp, grind =]
theorem weightedSurjSum_one {R : Type*} [CommSemiring R] {n : ℕ} (p : ℕ)
    (D : Finset (Fin n)) :
    weightedSurjSum p (fun _ : Fin n ↦ (1 : R)) D =
      ((#D).factorial : R) * ((p + #D).stirlingSecond (#D) : R) := by
  rw [weightedSurjSum_def]
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_surjective, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, add_comm (#D) p,
    Nat.cast_mul]

/-- At unit vertex weights `w = 1` on `D = Finset.univ \ C`, `weightedSurjSum` recovers
`(n - #C)! * S(p + n - #C, n - #C)`. -/
theorem weightedSurjSum_one_sdiff {R : Type*} [CommSemiring R] {n : ℕ} (p : ℕ)
    (C : Finset (Fin n)) :
    weightedSurjSum p (fun _ : Fin n ↦ (1 : R)) (Finset.univ \ C) =
      ((n - #C).factorial : R) * ((p + n - #C).stirlingSecond (n - #C) : R) := by
  have hle : #C ≤ n := (Finset.card_le_univ C).trans_eq (Fintype.card_fin n)
  have hadd : p + (n - #C) = p + n - #C := by omega
  rw [weightedSurjSum_one, card_univ_sdiff_fin, hadd]

/-- At $p = 0$, surjective maps $D \sqcup \emptyset \twoheadrightarrow D$ are permutations of $D$,
so `weightedSurjSum 0 w D` evaluates to `(#D)! * ∏ d ∈ D, w d`. -/
theorem weightedSurjSum_zero {R : Type*} [CommSemiring R] {n : ℕ} (w : Fin n → R)
    (D : Finset (Fin n)) :
    weightedSurjSum 0 w D = ((#D).factorial : R) * ∏ d ∈ D, w d := by
  let e : (↥D ≃ ↥D) ≃ {g : ↥D ⊕ Fin 0 → ↥D // Function.Surjective g} :=
    { toFun := fun σ ↦ ⟨Sum.elim σ Fin.elim0, fun y ↦ ⟨Sum.inl (σ.symm y), by simp⟩⟩
      invFun := fun g ↦ Equiv.ofBijective (fun d ↦ g.1 (Sum.inl d)) <|
        (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y ↦ by
          obtain ⟨u, hu⟩ := g.2 y
          rcases u with d | j
          · exact ⟨d, hu⟩
          · exact Fin.elim0 j, rfl⟩
      left_inv := fun σ ↦ Equiv.ext fun _ ↦ rfl
      right_inv := fun g ↦ Subtype.ext <| funext fun u ↦ by
        rcases u with d | j
        · rfl
        · exact Fin.elim0 j }
  rw [weightedSurjSum_def, ← Fintype.sum_equiv e _ _ (fun σ ↦ rfl)]
  have hprod : ∀ σ : ↥D ≃ ↥D, (∏ d : ↥D, w ((e σ).1 (Sum.inl d)).1) = ∏ d ∈ D, w d := fun σ ↦ by
    change (∏ d : ↥D, w (σ d).1) = ∏ d ∈ D, w d
    rw [Equiv.prod_comp σ (fun d : ↥D ↦ w d.1), Finset.prod_coe_sort]
  rw [Finset.sum_congr rfl fun σ _ ↦ hprod σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul]

private lemma sum_fun_prod_weight {R : Type*} [CommSemiring R] {α β : Type*}
    [Fintype α] [DecidableEq α] (s : Finset β) (v : β → R) :
    (∑ g : α → ↥s, ∏ a : α, v (g a).1) = (∑ b ∈ s, v b) ^ Fintype.card α := by
  calc
    (∑ g : α → ↥s, ∏ a : α, v (g a).1) = ∏ _a : α, ∑ b : ↥s, v b.1 :=
      (Fintype.prod_sum (fun (_ : α) (b : ↥s) ↦ v b.1)).symm
    _ = ∏ _a : α, ∑ b ∈ s, v b :=
      Finset.prod_congr rfl fun _ _ ↦ Finset.sum_coe_sort s v
    _ = (∑ b ∈ s, v b) ^ Fintype.card α := by
      rw [Finset.prod_const, Finset.card_univ]

private lemma funcWeight_split_finset {R : Type*} [CommSemiring R] {n p : ℕ} (w : Fin n → R)
    (f : Fin (n + p) → Fin n) (S : Finset (Fin n)) :
    funcWeight w f =
      (∏ s : ↥S, w (f (Fin.castAdd p s.1))) *
        ∏ t : ↥(Finset.univ \ S), w (f (Fin.castAdd p t.1)) := by
  calc
    funcWeight w f = ∏ i ∈ S ∪ (Finset.univ \ S), w (f (Fin.castAdd p i)) := by
      rw [funcWeight_def, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    _ = (∏ i ∈ S, w (f (Fin.castAdd p i))) *
          ∏ i ∈ Finset.univ \ S, w (f (Fin.castAdd p i)) :=
      Finset.prod_union Finset.disjoint_sdiff
    _ = (∏ s : ↥S, w (f (Fin.castAdd p s.1))) *
          ∏ t : ↥(Finset.univ \ S), w (f (Fin.castAdd p t.1)) := by
      rw [← Finset.prod_coe_sort S, ← Finset.prod_coe_sort (Finset.univ \ S)]

/-- Hurwitz-type vertex-weighted generalization of Kalai's Abel-Stirling identity over any
commutative semiring `R`. -/
theorem hurwitz_weighted_stirling_identity {R : Type*} [CommSemiring R] (n p : ℕ)
    (w : Fin n → R) :
    ∑ A : Finset (Fin n),
        (∑ i ∈ A, w i) ^ #A * (∑ j ∈ Finset.univ \ A, w j) ^ (n - #A) * ((n - #A) ^ p : R) =
      ∑ C : Finset (Fin n),
        (∑ i : Fin n, w i) ^ #C * weightedSurjSum p w (Finset.univ \ C) := by
  have hlhs :
      (∑ T : {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
          IsExtendedInvariantSplit T.1 T.2.1 T.2.2}, funcWeight w T.1.1) =
        ∑ A : Finset (Fin n),
          (∑ i ∈ A, w i) ^ #A * (∑ j ∈ Finset.univ \ A, w j) ^ (n - #A) *
            ((n - #A) ^ p : R) := by
    rw [Fintype.sum_equiv (extInvTripleSigmaEquiv n p) (fun T ↦ funcWeight w T.1.1)
      (fun S ↦ funcWeight w S.2.1) (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Fintype.sum_equiv (extInvFuncEquiv A) (fun f ↦ funcWeight w f.1)
      (fun g ↦ (∏ a : ↥A, w (g.1 a).1) * ∏ b : ↥(Finset.univ \ A), w (g.2.1 b).1)
      (fun f ↦ funcWeight_split_finset w f.1 A)]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, card_univ_sdiff_fin, nsmul_eq_mul, mul_comm ((_ ^ p : ℕ) : R)]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_fun_prod_weight A w, sum_fun_prod_weight (Finset.univ \ A) w,
      Fintype.card_coe, Fintype.card_coe, card_univ_sdiff_fin]
  have hrhs :
      (∑ T : {T : (Fin (n + p) → Fin n) × Finset (Fin n) × Finset (Fin n) //
          IsExtendedSurjSplit T.1 T.2.1 T.2.2}, funcWeight w T.1.1) =
        ∑ C : Finset (Fin n),
          (∑ i : Fin n, w i) ^ #C * weightedSurjSum p w (Finset.univ \ C) := by
    rw [Fintype.sum_equiv (extSurjTripleSigmaEquiv n p) (fun T ↦ funcWeight w T.1.1)
      (fun S ↦ funcWeight w S.2.1) (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Fintype.sum_equiv (extSurjFuncEquiv C) (fun f ↦ funcWeight w f.1)
      (fun g ↦ (∏ c : ↥C, w (g.1 c)) * ∏ d : ↥(Finset.univ \ C), w (g.2.1 (Sum.inl d)).1)
      (fun f ↦ funcWeight_split_finset w f.1 C)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← weightedSurjSum_def, ← Finset.sum_mul]
    congr 1
    calc
      (∑ gC : ↥C → Fin n, ∏ c : ↥C, w (gC c)) = ∏ _c : ↥C, ∑ i : Fin n, w i :=
        (Fintype.prod_sum (fun (_ : ↥C) (i : Fin n) ↦ w i)).symm
      _ = (∑ i : Fin n, w i) ^ #C := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [← hlhs, ← hrhs]
  exact sum_extendedInvariantSplit_weight (funcWeight w)

/-- Hurwitz's vertex-weighted generalization of Cauchy's Abel identity over any commutative
semiring `R`. -/
theorem hurwitz_weighted_cauchy_identity {R : Type*} [CommSemiring R] (n : ℕ)
    (w : Fin n → R) :
    ∑ A : Finset (Fin n),
        (∑ i ∈ A, w i) ^ #A * (∑ j ∈ Finset.univ \ A, w j) ^ (n - #A) =
      ∑ C : Finset (Fin n),
        (∑ i : Fin n, w i) ^ #C * ((n - #C).factorial : R) *
          ∏ d ∈ Finset.univ \ C, w d := by
  have h0 := hurwitz_weighted_stirling_identity n 0 w
  simp only [pow_zero, Nat.cast_one, mul_one, weightedSurjSum_zero, card_univ_sdiff_fin,
    ← mul_assoc] at h0
  exact h0

/-! ### Section 5: Counterexamples for source discrepancies and non-vacuity witnesses -/

/-- Whenever $(A, B)$ is a forward-invariant split for `f : Fin n → Fin n`, the preimage $f^{-1}(A)$
equals $A$ itself. -/
theorem preimage_eq_self_of_isInvariantSplit {n : ℕ} {f : Fin n → Fin n}
    {A B : Finset (Fin n)} (h : IsInvariantSplit f A B) :
    Finset.univ.filter (fun x ↦ f x ∈ A) = A := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hfxA ↦ ?_, fun hxA ↦ h.2.2.1 (Finset.mem_image_of_mem f hxA)⟩
  by_contra hxnotA
  have hxB : x ∈ B := (Finset.mem_union.1 (h.1 ▸ Finset.mem_univ x)).resolve_left hxnotA
  exact Finset.disjoint_left.1 h.2.1 hfxA (h.2.2.2 (Finset.mem_image_of_mem f hxB))

/-- Iterating $S \mapsto f^{-1}(S)$ any number of times on $A$ leaves $A$ unchanged whenever
`IsInvariantSplit f A B` holds. -/
theorem iterate_preimage_eq_self_of_isInvariantSplit {n : ℕ} {f : Fin n → Fin n}
    {A B : Finset (Fin n)} (h : IsInvariantSplit f A B) (k : ℕ) :
    (fun S : Finset (Fin n) ↦ Finset.univ.filter (f · ∈ S))^[k] A = A :=
  @Function.iterate_fixed (Finset (Fin n)) (fun S ↦ Finset.univ.filter (f · ∈ S)) A
    (preimage_eq_self_of_isInvariantSplit h) k

/-- At $n = 1, p = 1$, replacing $(1 - k)!\, S(2 - k, 1 - k)$ by the count of surjections from a
domain of size $1 - k$ onto a codomain of size $2 - k$ makes the right-hand sum vanish while the
left-hand sum equals $1$. -/
theorem disproof_swapped_stirling_surjection_def :
    (∑ k ∈ Finset.range (1 + 1),
        (1 : ℕ).choose k * 1 ^ k *
          Fintype.card {g : Fin (1 - k) → Fin (1 + 1 - k) // Function.Surjective g}) = 0 ∧
      (∑ k ∈ Finset.range (1 + 1),
        (1 : ℕ).choose k * k ^ k * (1 - k) ^ (1 - k + 1)) = 1 ∧
      (∑ k ∈ Finset.range (1 + 1),
          (1 : ℕ).choose k * k ^ k * (1 - k) ^ (1 - k + 1)) ≠
        ∑ k ∈ Finset.range (1 + 1),
          (1 : ℕ).choose k * 1 ^ k *
            Fintype.card {g : Fin (1 - k) → Fin (1 + 1 - k) // Function.Surjective g} := by
  simp_rw [card_surjective_fin]
  decide

/-- On $n = 2$ with the constant map $f \equiv 1$ and $(A, B) = (\emptyset, \mathrm{univ})$,
`IsInvariantSplit f A B` holds, yet all preimage iterates of $A$ are $\emptyset$ (so pairing with
$D = \{1\}$ fails $C \cup D = \mathrm{univ}$), and the set $\{d : \exists a \in B,\, \exists k \ge
0,\, d = f^k(a)\}$ equals $\mathrm{univ}$, whose image under $f$ is $\{1\} \neq \mathrm{univ}$. -/
theorem disproof_literal_eq5_and_line115 :
    let f : Fin 2 → Fin 2 := fun _ ↦ 1
    let A : Finset (Fin 2) := ∅
    let B : Finset (Fin 2) := Finset.univ
    IsInvariantSplit f A B ∧
      (∀ k : ℕ, (fun S : Finset (Fin 2) ↦ Finset.univ.filter (f · ∈ S))^[k] A = ∅) ∧
      ¬ IsCycleCoreSplit f ∅ {1} ∧
      {d : Fin 2 | ∃ a ∈ B, ∃ k : ℕ, d = f^[k] a} = Set.univ ∧
      (Finset.univ : Finset (Fin 2)).image f ≠ Finset.univ := by
  intro f A B
  have hinv : IsInvariantSplit f A B := by decide
  refine ⟨hinv, fun k ↦ iterate_preimage_eq_self_of_isInvariantSplit hinv k, by decide, ?_,
    by decide⟩
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨d, Finset.mem_univ d, 0, rfl⟩

/-- On $n = 2, p = 1$ with $f(0) = 1, f(1) = 1, f(2) = 0$ and $(A, B) = (\emptyset, \mathrm{univ})$,
`IsExtendedInvariantSplit f A B` holds, yet iterating the unaugmented image $S \mapsto f(S)$ yields
$\{1\}$, which fails `IsExtendedSurjSplit`, whereas iterating `augImage f` yields $\mathrm{univ}$,
which satisfies `IsExtendedSurjSplit`. -/
theorem disproof_unaugmented_iter_eq7_of_pos_p :
    let f : Fin (2 + 1) → Fin 2 := ![1, 1, 0]
    let A : Finset (Fin 2) := ∅
    let B : Finset (Fin 2) := Finset.univ
    IsExtendedInvariantSplit f A B ∧
      (fun S : Finset (Fin 2) ↦ (S.map (Fin.castAddEmb 1)).image f)^[2] B = {1} ∧
      ¬ IsExtendedSurjSplit f (Finset.univ \ {1}) {1} ∧
      (augImage f)^[2] B = Finset.univ ∧
      IsExtendedSurjSplit f (Finset.univ \ (augImage f)^[2] B) ((augImage f)^[2] B) := by
  intro f A B
  have hinv : IsExtendedInvariantSplit f A B := by decide
  exact ⟨hinv, by decide, by decide, by decide, forward_isExtendedSurjSplit hinv⟩

end Papers.arxiv_2405_00881
