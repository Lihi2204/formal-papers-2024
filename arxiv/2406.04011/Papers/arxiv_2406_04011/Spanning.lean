module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "The spanning number and the
   independence number of a subset of an abelian group", arXiv:2406.04011 (v1),
   https://arxiv.org/abs/2406.04011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spanning Numbers and Perfect Spanning Sets in Finite Abelian Groups

This module formalizes Section 2 (`\label{s-span}` through `\label{perfex}`) of Béla Bajnok,
*"The spanning number and the independence number of a subset of an abelian group"*
(`arXiv:2406.04011v1`):

1. **`s`-spanning sets and spanning numbers**: `IsSpanning`, `spanningNumber`,
   `minSpanningSize` ($p(G, s)$), the multiset signed-sum characterization
   (`isSpanning_iff_exists_sub_sum`), and exact formulas for $p(G, 1)$ and $p(\mathbb{Z}_n, 1)$.
2. **Delannoy upper bound (`delannoyBound`)**: recursive and binomial expressions for $a(m, s)$
   (`delannoyBound_eq_sum`) and the bound $|G| \le a(|A|, s)$ for any $s$-spanning subset
   $A \subseteq G$ (`card_le_delannoyBound_of_isSpanning`).
3. **Exact cyclic values and perfect spanning sets**: `minSpanningSize` for $\mathbb{Z}_n$ in
   the regimes $2 \le n \le 2s + 1$, $2s + 2 \le n \le 2s^2 + 2s + 1$, and $n \ge 2s^2 + 2s + 2$,
   together with `IsPerfectSpanning` and the three families of perfect spanning sets in
   $\mathbb{Z}_n$.

## Main declarations

* `Papers.«arxiv-2406.04011».IsSpanning`, `Papers.«arxiv-2406.04011».spanningNumber`,
  `Papers.«arxiv-2406.04011».minSpanningSize`: $s$-spanning sets, spanning number, and minimum
  $s$-spanning cardinality $p(G, s)$.
* `Papers.«arxiv-2406.04011».orderTwoSet`,
  `Papers.«arxiv-2406.04011».two_mul_minSpanningSize_one`,
  `Papers.«arxiv-2406.04011».minSpanningSize_one`,
  `Papers.«arxiv-2406.04011».minSpanningSize_zmod_one`: exact formula for $p(G, 1)$ and
  $p(\mathbb{Z}_n, 1)$.
* `Papers.«arxiv-2406.04011».delannoyBound`,
  `Papers.«arxiv-2406.04011».delannoyBound_eq_sum`,
  `Papers.«arxiv-2406.04011».card_le_delannoyBound_of_isSpanning`: recursive and binomial forms of
  $a(m, s)$ and the upper bound $|G| \le a(m, s)$.
* `Papers.«arxiv-2406.04011».minSpanningSize_zmod_eq_one`,
  `Papers.«arxiv-2406.04011».minSpanningSize_zmod_eq_two`,
  `Papers.«arxiv-2406.04011».three_le_minSpanningSize_zmod`: cyclic spanning numbers for
  general $s \ge 1$.
* `Papers.«arxiv-2406.04011».IsPerfectSpanning`,
  `Papers.«arxiv-2406.04011».isPerfectSpanning_zmod_one_empty`,
  `Papers.«arxiv-2406.04011».isPerfectSpanning_zmod_Icc`,
  `Papers.«arxiv-2406.04011».isPerfectSpanning_zmod_singleton`,
  `Papers.«arxiv-2406.04011».isPerfectSpanning_zmod_pair`,
  `Papers.«arxiv-2406.04011».isPerfectSpanning_zmod_one_two_mul_add_one`: perfect $s$-spanning sets
  and explicit cyclic constructions.

## Source correspondence

* Definition 1 (`\label{s-span}`): `IsSpanning`, `spanningNumber`, `minSpanningSize`,
  `isSpanning_iff_exists_sub_sum`.
* Equations (1)–(2) (`\label{p(G,1)}`, `\label{p(Z,1)}`): `orderTwoSet`,
  `two_mul_minSpanningSize_one`, `minSpanningSize_one`, `minSpanningSize_zmod_one`.
* Theorem 2 (`\label{span-bound}`): `delannoyBound`, `delannoyBound_eq_sum`,
  `card_le_delannoyBound_of_isSpanning`.
* Proposition 3 (`\label{monotone}`): `isSpanning_zmod_singleton_one`,
  `minSpanningSize_zmod_eq_one`, `isSpanning_zmod_pair_succ`, `minSpanningSize_zmod_eq_two`,
  `three_le_minSpanningSize_zmod`.
* Definition 4 (`\label{perfect}`): `IsPerfectSpanning`, `isPerfectSpanning_zmod_one_empty`.
* Proposition 5 (`\label{perfex}`) and closing remarks (`main.tex:240`):
  `isPerfectSpanning_zmod_Icc`, `isPerfectSpanning_zmod_singleton`, `isPerfectSpanning_zmod_pair`,
  `isPerfectSpanning_zmod_one_two_mul_add_one`, `not_isSpanning_zmod_six_one_five`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2406_04011

section SpanningDefs

/-- A finite subset `A` of an additive abelian group `G` is `s`-spanning in `G` if every
`g : G` is an integer linear combination `∑ a ∈ A, c a • a` with `∑ a ∈ A, |c a| ≤ s`. -/
def IsSpanning (G : Type*) [AddCommGroup G] (s : ℕ) (A : Finset G) : Prop :=
  ∀ g : G, ∃ c : A → ℤ, ∑ a : A, (c a).natAbs ≤ s ∧ ∑ a : A, c a • (a : G) = g

section

variable {G : Type*} [AddCommGroup G]

/-- Definitional unfolding of `IsSpanning`. -/
theorem isSpanning_def (s : ℕ) (A : Finset G) :
    IsSpanning G s A =
      (∀ g : G, ∃ c : A → ℤ, ∑ a : A, (c a).natAbs ≤ s ∧ ∑ a : A, c a • (a : G) = g) :=
  rfl

/-- Logical characterization of `IsSpanning`. -/
@[grind =]
theorem isSpanning_iff {s : ℕ} {A : Finset G} :
    IsSpanning G s A ↔
      ∀ g : G, ∃ c : A → ℤ, ∑ a : A, (c a).natAbs ≤ s ∧ ∑ a : A, c a • (a : G) = g :=
  Iff.rfl

/-- An `s`-spanning set is also `s'`-spanning whenever `s ≤ s'`. -/
theorem IsSpanning.mono {s s' : ℕ} {A : Finset G} (hss' : s ≤ s') (hA : IsSpanning G s A) :
    IsSpanning G s' A := fun g ↦ by
  obtain ⟨c, hc, hsum⟩ := hA g
  exact ⟨c, hc.trans hss', hsum⟩

/-- A subset is `0`-spanning in `G` if and only if `G` is a subsingleton. -/
theorem isSpanning_zero_iff {A : Finset G} : IsSpanning G 0 A ↔ Subsingleton G := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h g ↦ ⟨fun _ ↦ 0, by simp, Subsingleton.elim _ _⟩⟩
  have h0 : ∀ g : G, g = 0 := fun g ↦ by
    obtain ⟨c, hc, hsum⟩ := h g
    have hc0 : ∀ a : A, c a = 0 := fun a ↦
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (f := fun x : A ↦ (c x).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans hc))
    simpa [hc0] using hsum.symm
  rw [h0 x, h0 y]

/-- Every finite abelian group is `s`-spanned by `Finset.univ` whenever `1 ≤ s`. -/
theorem isSpanning_univ [Fintype G] {s : ℕ} (hs : 1 ≤ s) :
    IsSpanning G s (Finset.univ : Finset G) := by
  classical
  intro g
  refine ⟨fun a ↦ if (a : G) = g then 1 else 0, ?_, ?_⟩
  · calc
      ∑ a : (Finset.univ : Finset G), (if (a : G) = g then (1 : ℤ) else 0).natAbs
        = ∑ a : (Finset.univ : Finset G), if a = ⟨g, mem_univ g⟩ then 1 else 0 := by
          refine sum_congr rfl fun a _ ↦ ?_
          by_cases hag : (a : G) = g
          · have ha : a = ⟨g, mem_univ g⟩ := Subtype.ext hag
            simp [ha]
          · have ha : a ≠ ⟨g, mem_univ g⟩ := fun h ↦ hag (congrArg Subtype.val h)
            simp [hag, ha]
      _ = 1 := by simp
      _ ≤ s := hs
  · rw [Finset.sum_eq_single ⟨g, mem_univ g⟩]
    · simp
    · intro a _ ha
      have hag : (a : G) ≠ g := fun h ↦ ha (Subtype.ext h)
      simp [hag]
    · intro hmem
      exact False.elim (hmem (mem_univ _))

omit [AddCommGroup G] in
/-- Helper: given multiplicities `w : A → ℕ`, build a tuple `u : Fin (∑ a, w a) → A` realizing
each fiber cardinality `#{i | u i = a} = w a`. -/
private lemma exists_tuple_with_counts [DecidableEq G] {A : Finset G} (w : A → ℕ) :
    ∃ u : Fin (∑ a : A, w a) → A,
      ∀ a : A, #(univ.filter fun i ↦ u i = a) = w a := by
  suffices h : ∀ S : Finset A,
      ∃ u : Fin (∑ a ∈ S, w a) → A,
        ∀ a : A, #(univ.filter fun i ↦ u i = a) = if a ∈ S then w a else 0 by
    obtain ⟨u, hu⟩ := h Finset.univ
    exact ⟨u, fun a ↦ by simpa using hu a⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∑ a ∈ (∅ : Finset A), w a = 0 := sum_empty
    refine ⟨fun i ↦ Fin.elim0 (Fin.cast h0 i), fun a ↦ ?_⟩
    rw [Finset.filter_eq_empty_iff.mpr (fun i _ ↦ Fin.elim0 (Fin.cast h0 i))]
    simp
    rfl
  | @insert x S hx ih =>
    obtain ⟨u₀, hu₀⟩ := ih
    let m₀ := ∑ a ∈ S, w a
    have hsum_ins : ∑ a ∈ insert x S, w a = w x + m₀ := sum_insert hx
    let u : Fin (∑ a ∈ insert x S, w a) → A := fun i ↦
      Fin.addCases (fun _ ↦ x) u₀ (Fin.cast hsum_ins i)
    refine ⟨u, fun a ↦ ?_⟩
    have hcard_bij :
        #(univ.filter fun i : Fin (∑ a ∈ insert x S, w a) ↦ u i = a) =
        #(univ.filter fun j : Fin (w x + m₀) ↦ Fin.addCases (fun _ ↦ x) u₀ j = a) := by
      refine Finset.card_bij (fun i _ ↦ Fin.cast hsum_ins i)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h12 ↦ Fin.ext (by simpa using congrArg Fin.val h12))
        (fun j hj ↦ ⟨Fin.cast hsum_ins.symm j, ?_, by ext; simp⟩)
      · simp only [mem_filter, mem_univ, true_and, u] at hi ⊢
        exact hi
      · simp only [mem_filter, mem_univ, true_and, u] at hj ⊢
        simpa using hj
    rw [hcard_bij]
    let L := (univ.filter fun _ : Fin (w x) ↦ x = a).image (Fin.castAdd m₀)
    let R := (univ.filter fun j : Fin m₀ ↦ u₀ j = a).image (Fin.natAdd (w x))
    have hunion :
        (univ.filter fun j : Fin (w x + m₀) ↦ Fin.addCases (fun _ ↦ x) u₀ j = a) = L ∪ R := by
      ext j
      refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
      · simp only [mem_filter, mem_univ, true_and, Fin.addCases_left, L, R, mem_union, mem_image,
          Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
        refine ⟨fun hxa ↦ Or.inl ⟨k, hxa, rfl⟩, fun h ↦ ?_⟩
        rcases h with ⟨_, hxa, _⟩ | ⟨k', _, hk'⟩
        · exact hxa
        · omega
      · simp only [mem_filter, mem_univ, true_and, Fin.addCases_right, L, R, mem_union, mem_image,
          Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
        refine ⟨fun hu ↦ Or.inr ⟨k, hu, rfl⟩, fun h ↦ ?_⟩
        rcases h with ⟨k', _, hk'⟩ | ⟨k', hu, hk'⟩
        · omega
        · have : k' = k := Fin.ext (by omega)
          rwa [← this]
    have hdisj : Disjoint L R := by
      rw [disjoint_left]
      intro j hjL hjR
      obtain ⟨k₁, _, rfl⟩ := mem_image.mp hjL
      obtain ⟨k₂, _, hk⟩ := mem_image.mp hjR
      have := congrArg Fin.val hk
      simp at this
      omega
    rw [hunion, card_union_of_disjoint hdisj,
      card_image_of_injective _ (Fin.castAdd_injective _ _),
      card_image_of_injective _ (Fin.natAdd_injective _ _), hu₀ a]
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · have hxa : x ≠ a := Ne.symm hax
      simp [hxa, hax]

/-- Equivalence between `s`-spanning via integer coefficients and differences of two sums of
`h` and `k` (not necessarily distinct) elements of `A` with `h + k ≤ s`. -/
theorem isSpanning_iff_exists_sub_sum {s : ℕ} {A : Finset G} :
    IsSpanning G s A ↔
      ∀ g : G, ∃ h k : ℕ, ∃ u : Fin h → A, ∃ v : Fin k → A,
        h + k ≤ s ∧ g = (∑ i, (u i : G)) - ∑ j, (v j : G) := by
  classical
  refine ⟨fun hA g ↦ ?_, fun hA g ↦ ?_⟩
  · obtain ⟨c, hc, hsum⟩ := hA g
    let posPart (a : A) : ℕ := (c a).toNat
    let negPart (a : A) : ℕ := (-c a).toNat
    have hparts (a : A) : (posPart a : ℤ) - (negPart a : ℤ) = c a ∧
        posPart a + negPart a = (c a).natAbs := by
      dsimp [posPart, negPart]
      omega
    let h := ∑ a : A, posPart a
    let k := ∑ a : A, negPart a
    have hhk : h + k ≤ s := by
      calc
        h + k = ∑ a : A, (posPart a + negPart a) := (Finset.sum_add_distrib).symm
        _ = ∑ a : A, (c a).natAbs := sum_congr rfl fun a _ ↦ (hparts a).2
        _ ≤ s := hc
    obtain ⟨u, hu⟩ := exists_tuple_with_counts posPart
    obtain ⟨v, hv⟩ := exists_tuple_with_counts negPart
    refine ⟨h, k, u, v, hhk, ?_⟩
    have hsum_u : ∑ i : Fin h, (u i : G) = ∑ a : A, (posPart a : ℤ) • (a : G) := by
      classical
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := u) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_congr rfl (fun i hi ↦ by rw [(mem_filter.mp hi).2]), sum_const, hu a, natCast_zsmul]
    have hsum_v : ∑ j : Fin k, (v j : G) = ∑ a : A, (negPart a : ℤ) • (a : G) := by
      classical
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := v) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_congr rfl (fun j hj ↦ by rw [(mem_filter.mp hj).2]), sum_const, hv a, natCast_zsmul]
    rw [hsum_u, hsum_v, ← Finset.sum_sub_distrib, ← hsum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sub_smul, (hparts a).1]
  · obtain ⟨h, k, u, v, hhk, hg⟩ := hA g
    classical
    let c : A → ℤ := fun a ↦
      (#(univ.filter fun i : Fin h ↦ u i = a) : ℤ) - (#(univ.filter fun j : Fin k ↦ v j = a) : ℤ)
    refine ⟨c, ?_, ?_⟩
    · have habs (a : A) : (c a).natAbs ≤
          #(univ.filter fun i : Fin h ↦ u i = a) + #(univ.filter fun j : Fin k ↦ v j = a) := by
        dsimp [c]
        omega
      calc
        ∑ a : A, (c a).natAbs ≤
            ∑ a : A, (#(univ.filter fun i : Fin h ↦ u i = a) +
              #(univ.filter fun j : Fin k ↦ v j = a)) :=
          sum_le_sum fun a _ ↦ habs a
        _ = (∑ a : A, #(univ.filter fun i : Fin h ↦ u i = a)) +
              (∑ a : A, #(univ.filter fun j : Fin k ↦ v j = a)) := Finset.sum_add_distrib
        _ = h + k := by
          have hu' : ∑ a : A, #(univ.filter fun i : Fin h ↦ u i = a) = h := by
            have := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin h)))
              (t := (univ : Finset A)) (f := u) (fun _ _ ↦ mem_univ _)).symm
            simpa using this
          have hv' : ∑ a : A, #(univ.filter fun j : Fin k ↦ v j = a) = k := by
            have := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
              (t := (univ : Finset A)) (f := v) (fun _ _ ↦ mem_univ _)).symm
            simpa using this
          rw [hu', hv']
        _ ≤ s := hhk
    · have hsum_u : ∑ a : A, (#(univ.filter fun i : Fin h ↦ u i = a) : ℤ) • (a : G) =
          ∑ i : Fin h, (u i : G) := by
        rw [← sum_fiberwise_of_maps_to (t := univ) (g := u) (fun _ _ ↦ mem_univ _)]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_congr rfl (fun i hi ↦ by rw [(mem_filter.mp hi).2]), sum_const, natCast_zsmul]
      have hsum_v : ∑ a : A, (#(univ.filter fun j : Fin k ↦ v j = a) : ℤ) • (a : G) =
          ∑ j : Fin k, (v j : G) := by
        rw [← sum_fiberwise_of_maps_to (t := univ) (g := v) (fun _ _ ↦ mem_univ _)]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_congr rfl (fun j hj ↦ by rw [(mem_filter.mp hj).2]), sum_const, natCast_zsmul]
      calc
        ∑ a : A, c a • (a : G) =
            ∑ a : A, ((#(univ.filter fun i : Fin h ↦ u i = a) : ℤ) • (a : G) -
              (#(univ.filter fun j : Fin k ↦ v j = a) : ℤ) • (a : G)) :=
          sum_congr rfl fun a _ ↦ sub_smul _ _ _
        _ = (∑ a : A, (#(univ.filter fun i : Fin h ↦ u i = a) : ℤ) • (a : G)) -
              (∑ a : A, (#(univ.filter fun j : Fin k ↦ v j = a) : ℤ) • (a : G)) :=
          Finset.sum_sub_distrib
            (f := fun a : A ↦ (#(univ.filter fun i : Fin h ↦ u i = a) : ℤ) • (a : G))
            (g := fun a : A ↦ (#(univ.filter fun j : Fin k ↦ v j = a) : ℤ) • (a : G))
        _ = g := by rw [hsum_u, hsum_v, ← hg]

end

/-- The spanning number `spanningNumber G A` is the least `s : ℕ` for which `A` is
`s`-spanning in `G` (defaulting to `0` when `A` does not generate `G`). -/
noncomputable def spanningNumber (G : Type*) [AddCommGroup G] (A : Finset G) : ℕ :=
  by classical exact if h : ∃ s, IsSpanning G s A then Nat.find h else 0

section

variable {G : Type*} [AddCommGroup G]

/-- When `A` spans `G` for some `s`, `A` is `(spanningNumber G A)`-spanning. -/
theorem spanningNumber_spec {A : Finset G} (h : ∃ s, IsSpanning G s A) :
    IsSpanning G (spanningNumber G A) A := by
  classical
  have heq : spanningNumber G A = Nat.find h := by simp [spanningNumber, h]
  rw [heq]
  exact Nat.find_spec h

/-- If `A` is `s`-spanning in `G`, then `spanningNumber G A ≤ s`. -/
theorem spanningNumber_le {A : Finset G} {s : ℕ} (hs : IsSpanning G s A) :
    spanningNumber G A ≤ s := by
  classical
  have h : ∃ s', IsSpanning G s' A := ⟨s, hs⟩
  have heq : spanningNumber G A = Nat.find h := by simp [spanningNumber, h]
  rw [heq]
  exact Nat.find_le hs

/-- Characterization of `spanningNumber G A = s` when `A` spans `G`. -/
theorem spanningNumber_eq_iff {A : Finset G} (h : ∃ s, IsSpanning G s A) (s : ℕ) :
    spanningNumber G A = s ↔ IsSpanning G s A ∧ ∀ s' < s, ¬ IsSpanning G s' A := by
  classical
  have heq : spanningNumber G A = Nat.find h := by simp [spanningNumber, h]
  rw [heq]
  exact Nat.find_eq_iff h

/-- If `spanningNumber G A` is nonzero, then `A` spans `G` (in fact it is
`(spanningNumber G A)`-spanning). -/
theorem exists_isSpanning_of_spanningNumber_ne_zero {A : Finset G}
    (h : spanningNumber G A ≠ 0) : ∃ s, IsSpanning G s A := by
  classical
  by_contra hnone
  apply h
  simp [spanningNumber, hnone]

/-- Any set with positive spanning number `1 ≤ spanningNumber G A` is nonempty (and
`¬ Subsingleton G`). -/
theorem nonempty_of_one_le_spanningNumber {A : Finset G}
    (h : 1 ≤ spanningNumber G A) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exfalso
    have hex := exists_isSpanning_of_spanningNumber_ne_zero (by omega : spanningNumber G ∅ ≠ 0)
    obtain ⟨s, hs⟩ := hex
    have hsub : Subsingleton G := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : ∃ c : (∅ : Finset G) → ℤ, _ := hs x
      have hy : ∃ c : (∅ : Finset G) → ℤ, _ := hs y
      obtain ⟨cx, -, hsumx⟩ := hx
      obtain ⟨cy, -, hsumy⟩ := hy
      have hx0 : x = 0 := by simpa using hsumx.symm
      have hy0 : y = 0 := by simpa using hsumy.symm
      rw [hx0, hy0]
    have h0 : IsSpanning G 0 (∅ : Finset G) := isSpanning_zero_iff.mpr hsub
    have hle := spanningNumber_le h0
    omega
  · exact hne

end

/-- The minimum cardinality `p(G, s)` of an `s`-spanning subset of an abelian group `G`. -/
noncomputable def minSpanningSize (G : Type*) [AddCommGroup G] (s : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Finset G, #A = m ∧ IsSpanning G s A}

section

variable {G : Type*} [AddCommGroup G]

/-- Existence of an `s`-spanning subset of `G` when `1 ≤ s` or `Subsingleton G`. -/
theorem exists_isSpanning [Finite G] {s : ℕ} (hs : 1 ≤ s ∨ Subsingleton G) :
    ∃ A : Finset G, IsSpanning G s A := by
  cases nonempty_fintype G
  rcases hs with hs1 | hsub
  · exact ⟨Finset.univ, isSpanning_univ hs1⟩
  · exact ⟨∅, fun g ↦ ⟨fun _ ↦ 0, by simp, Subsingleton.elim _ _⟩⟩

/-- When an `s`-spanning set exists in `G`, there is one of cardinality `minSpanningSize G s`. -/
theorem minSpanningSize_spec {s : ℕ} (h : ∃ A : Finset G, IsSpanning G s A) :
    ∃ A : Finset G, #A = minSpanningSize G s ∧ IsSpanning G s A := by
  obtain ⟨A₀, hA₀⟩ := h
  exact Nat.sInf_mem (s := {m : ℕ | ∃ A : Finset G, #A = m ∧ IsSpanning G s A})
    ⟨#A₀, A₀, rfl, hA₀⟩

/-- Any `s`-spanning set `A` satisfies `minSpanningSize G s ≤ #A`. -/
theorem minSpanningSize_le {s : ℕ} {A : Finset G} (hA : IsSpanning G s A) :
    minSpanningSize G s ≤ #A :=
  Nat.sInf_le ⟨A, rfl, hA⟩

/-- If every `s`-spanning set in `G` has size at least `k` and at least one exists, then
`k ≤ minSpanningSize G s`. -/
theorem le_minSpanningSize {s k : ℕ} (h : ∃ A : Finset G, IsSpanning G s A)
    (hk : ∀ A : Finset G, IsSpanning G s A → k ≤ #A) :
    k ≤ minSpanningSize G s := by
  obtain ⟨A, hcard, hA⟩ := minSpanningSize_spec h
  rw [← hcard]
  exact hk A hA

end

end SpanningDefs

section OneSpanning

/-- Characterization of `1`-spanning subsets of an additive abelian group `G`: every `g : G`
satisfies `g = 0`, `g ∈ A`, or `-g ∈ A`. -/
theorem isSpanning_one_iff {G : Type*} [AddCommGroup G] {A : Finset G} :
    IsSpanning G 1 A ↔ ∀ g : G, g = 0 ∨ g ∈ A ∨ -g ∈ A := by
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨c, hc, hsum⟩ := h g
    by_cases hall : ∀ a : A, c a = 0
    · left
      simpa [hall] using hsum.symm
    · push Not at hall
      obtain ⟨a₀, ha₀⟩ := hall
      have ha₀_abs : 1 ≤ (c a₀).natAbs := Int.natAbs_pos.mpr ha₀
      have hsingle := Finset.single_le_sum (f := fun x : A ↦ (c x).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ a₀)
      have ha₀_eq : (c a₀).natAbs = 1 := by omega
      have hothers : ∀ a : A, a ≠ a₀ → c a = 0 := fun a ha ↦ by
        by_contra hne
        have h1 : 1 ≤ (c a).natAbs := Int.natAbs_pos.mpr hne
        have hpair : (c a₀).natAbs + (c a).natAbs ≤ ∑ x : A, (c x).natAbs :=
          Finset.add_le_sum (f := fun x : A ↦ (c x).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ a₀) (mem_univ a) ha.symm
        omega
      have hg_eq : c a₀ • (a₀ : G) = g := by
        rw [← hsum, Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [hothers a ha])
          (fun hmem ↦ False.elim (hmem (mem_univ a₀)))]
      rcases Int.natAbs_eq_iff.mp ha₀_eq with hpos | hneg
      · right; left
        have h1 : (a₀ : G) = g := by simpa [hpos] using hg_eq
        rw [← h1]
        exact a₀.2
      · right; right
        have h1 : -(a₀ : G) = g := by simpa [hneg] using hg_eq
        rw [← h1, neg_neg]
        exact a₀.2
  · classical
    rcases h g with rfl | hg | hneg
    · exact ⟨fun _ ↦ 0, by simp, by simp⟩
    · refine ⟨fun a ↦ if a = ⟨g, hg⟩ then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single ⟨g, hg⟩ (fun a _ ha ↦ by simp [ha])
          (fun hmem ↦ False.elim (hmem (mem_univ _)))]
        simp
      · rw [Finset.sum_eq_single ⟨g, hg⟩ (fun a _ ha ↦ by simp [ha])
          (fun hmem ↦ False.elim (hmem (mem_univ _)))]
        simp
    · refine ⟨fun a ↦ if a = ⟨-g, hneg⟩ then -1 else 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single ⟨-g, hneg⟩ (fun a _ ha ↦ by simp [ha])
          (fun hmem ↦ False.elim (hmem (mem_univ _)))]
        simp
      · rw [Finset.sum_eq_single ⟨-g, hneg⟩ (fun a _ ha ↦ by simp [ha])
          (fun hmem ↦ False.elim (hmem (mem_univ _)))]
        simp

/-- The set `O(G, 2)` of elements of exact order `2` in a finite abelian group `G`. -/
def orderTwoSet (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Finset G :=
  Finset.univ.filter fun g ↦ g ≠ 0 ∧ (2 : ℕ) • g = 0

/-- Definitional unfolding of `orderTwoSet`. -/
theorem orderTwoSet_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    orderTwoSet G = Finset.univ.filter fun g ↦ g ≠ 0 ∧ (2 : ℕ) • g = 0 :=
  rfl

/-- Membership characterization of `orderTwoSet`. -/
@[simp]
theorem mem_orderTwoSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {g : G} :
    g ∈ orderTwoSet G ↔ g ≠ 0 ∧ (2 : ℕ) • g = 0 := by
  simp [orderTwoSet_def]

/-- Exact formula `2 * p(G, 1) = |G| + |O(G, 2)| - 1` for any finite abelian group `G`. -/
theorem two_mul_minSpanningSize_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    2 * minSpanningSize G 1 = Fintype.card G + #(orderTwoSet G) - 1 := by
  have hlower : ∀ A : Finset G, IsSpanning G 1 A →
      Fintype.card G + #(orderTwoSet G) - 1 ≤ 2 * #A := by
    intro A hA
    rw [isSpanning_one_iff] at hA
    let A0 := A.erase 0
    have hA0_le : #A0 ≤ #A := card_erase_le
    have hO2_sub : orderTwoSet G ⊆ A0 := by
      intro g hg
      rw [mem_orderTwoSet] at hg
      have hneg_eq : -g = g := by
        rw [two_nsmul] at hg
        exact eq_neg_iff_add_eq_zero.mpr hg.2 |>.symm
      rcases hA g with rfl | hmem | hneg_mem
      · exact False.elim (hg.1 rfl)
      · exact mem_erase.mpr ⟨hg.1, hmem⟩
      · rw [hneg_eq] at hneg_mem
        exact mem_erase.mpr ⟨hg.1, hneg_mem⟩
    have hcov : Finset.univ.erase (0 : G) ⊆ A0 ∪ A0.image Neg.neg := by
      intro g hg
      have hg0 : g ≠ 0 := (mem_erase.mp hg).1
      rcases hA g with rfl | hmem | hneg_mem
      · exact False.elim (hg0 rfl)
      · exact mem_union_left _ (mem_erase.mpr ⟨hg0, hmem⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨-g, mem_erase.mpr ⟨neg_ne_zero.mpr hg0, hneg_mem⟩,
          neg_neg g⟩)
    have hinter_sub : orderTwoSet G ⊆ A0 ∩ A0.image Neg.neg := by
      intro g hg
      have hmem := hO2_sub hg
      rw [mem_orderTwoSet] at hg
      have hneg_eq : -g = g := by
        rw [two_nsmul] at hg
        exact eq_neg_iff_add_eq_zero.mpr hg.2 |>.symm
      exact mem_inter.mpr ⟨hmem, mem_image.mpr ⟨g, hmem, hneg_eq⟩⟩
    have hcard_cov : Fintype.card G - 1 ≤ #(A0 ∪ A0.image Neg.neg) := by
      simpa [card_erase_of_mem (mem_univ (0 : G))] using card_le_card hcov
    have hcard_union := card_union_add_card_inter A0 (A0.image Neg.neg)
    have himg_le : #(A0.image Neg.neg) ≤ #A0 := card_image_le
    have hinter_ge : #(orderTwoSet G) ≤ #(A0 ∩ A0.image Neg.neg) := card_le_card hinter_sub
    have hpos : 1 ≤ Fintype.card G := Fintype.card_pos
    omega
  have hex : ∃ A : Finset G, IsSpanning G 1 A ∧
      2 * #A = Fintype.card G + #(orderTwoSet G) - 1 := by
    let R0 := (Finset.univ.erase (0 : G)) \ orderTwoSet G
    have hR0_neg : ∀ g ∈ R0, -g ∈ R0 ∧ -g ≠ g := by
      intro g hg
      simp only [R0, mem_sdiff, mem_erase, mem_univ, and_true, mem_orderTwoSet, not_and] at hg
      have hneg0 : -g ≠ 0 := neg_ne_zero.mpr hg.1
      have hnot2 : ¬(2 : ℕ) • g = 0 := hg.2 hg.1
      have hne : -g ≠ g := fun h ↦ by
        refine hnot2 ?_
        rw [two_nsmul]
        nth_rw 1 [← h]
        exact neg_add_cancel g
      exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hneg0, mem_univ _⟩, by
        simp [hneg0, hnot2]⟩, hne⟩
    have hex_half : ∀ R : Finset G, R ⊆ R0 → (∀ g ∈ R, -g ∈ R) →
        ∃ S : Finset G, S ⊆ R ∧ (∀ g ∈ R, g ∈ S ∨ -g ∈ S) ∧ 2 * #S = #R := by
      intro R
      induction R using Finset.strongInduction with
      | H R ih =>
        intro hsub hR_neg
        rcases R.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact ⟨∅, Subset.rfl, by simp, rfl⟩
        · have hx_prop := hR0_neg x (hsub hx)
          let R' := (R.erase x).erase (-x)
          have hR'_sub : R' ⊂ R := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨(erase_subset _ _).trans (erase_subset _ _), fun heq ↦ ?_⟩
            have : x ∈ R' := heq ▸ hx
            exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
          have hR'_neg : ∀ g ∈ R', -g ∈ R' := by
            intro g hg
            simp only [R', mem_erase] at hg ⊢
            refine ⟨fun h1 ↦ hg.2.1 (neg_inj.mp h1), fun h2 ↦ hg.1 ?_, hR_neg g hg.2.2⟩
            rw [← neg_neg g, h2]
          obtain ⟨S', hS'_sub, hS'_cov, hS'_card⟩ :=
            ih R' hR'_sub (hR'_sub.subset.trans hsub) hR'_neg
          refine ⟨insert x S', insert_subset hx (hS'_sub.trans hR'_sub.subset), ?_, ?_⟩
          · intro g hg
            by_cases hgx : g = x
            · subst hgx; exact Or.inl (mem_insert_self _ _)
            · by_cases hgnx : g = -x
              · subst hgnx; right; rw [neg_neg]; exact mem_insert_self _ _
              · have hgR' : g ∈ R' := mem_erase.mpr ⟨hgnx, mem_erase.mpr ⟨hgx, hg⟩⟩
                rcases hS'_cov g hgR' with h1 | h2
                · exact Or.inl (mem_insert_of_mem h1)
                · exact Or.inr (mem_insert_of_mem h2)
          · have hx_not_S' : x ∉ S' := fun h ↦
              (mem_erase.mp (mem_erase.mp (hS'_sub h)).2).1 rfl
            have hnx_mem : -x ∈ R := hR_neg x hx
            have hnx_in : -x ∈ R.erase x := mem_erase.mpr ⟨hx_prop.2, hnx_mem⟩
            have he1 : #(R.erase x) + 1 = #R := card_erase_add_one hx
            have he2 : #R' + 1 = #(R.erase x) := card_erase_add_one hnx_in
            calc
              2 * #(insert x S') = 2 * (#S' + 1) := by rw [card_insert_of_notMem hx_not_S']
              _ = 2 * #S' + 2 := by ring
              _ = #R' + 2 := by rw [hS'_card]
              _ = #R := by omega
    obtain ⟨S, hS_sub, hS_cov, hS_card⟩ :=
      hex_half R0 Subset.rfl (fun g hg ↦ (hR0_neg g hg).1)
    refine ⟨orderTwoSet G ∪ S, ?_, ?_⟩
    · rw [isSpanning_one_iff]
      intro g
      by_cases hg0 : g = 0
      · exact Or.inl hg0
      · by_cases hg2 : g ∈ orderTwoSet G
        · exact Or.inr (Or.inl (mem_union_left _ hg2))
        · have hgR : g ∈ R0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hg0, mem_univ _⟩, hg2⟩
          rcases hS_cov g hgR with h1 | h2
          · exact Or.inr (Or.inl (mem_union_right _ h1))
          · exact Or.inr (Or.inr (mem_union_right _ h2))
    · have hdisj : Disjoint (orderTwoSet G) S :=
        disjoint_left.mpr fun g hg1 hg2 ↦ (mem_sdiff.mp (hS_sub hg2)).2 hg1
      have hO2_sub_u : orderTwoSet G ⊆ Finset.univ.erase (0 : G) := fun g hg ↦
        mem_erase.mpr ⟨(mem_orderTwoSet.mp hg).1, mem_univ _⟩
      have hR_card : #R0 = Fintype.card G - 1 - #(orderTwoSet G) := by
        rw [card_sdiff_of_subset hO2_sub_u, card_erase_of_mem (mem_univ (0 : G)), card_univ]
      have hO2_le : #(orderTwoSet G) ≤ Fintype.card G - 1 := by
        simpa [card_erase_of_mem (mem_univ (0 : G))] using card_le_card hO2_sub_u
      have hpos : 1 ≤ Fintype.card G := Fintype.card_pos
      rw [card_union_of_disjoint hdisj]
      omega
  obtain ⟨A₀, hA₀_span, hA₀_card⟩ := hex
  have hle : minSpanningSize G 1 ≤ #A₀ := minSpanningSize_le hA₀_span
  have hle2 : 2 * minSpanningSize G 1 ≤ 2 * #A₀ := Nat.mul_le_mul_left 2 hle
  obtain ⟨Amin, hAmin_card, hAmin_span⟩ := minSpanningSize_spec ⟨A₀, hA₀_span⟩
  have hAmin_low := hlower Amin hAmin_span
  omega

/-- Direct formula `p(G, 1) = (|G| + |O(G, 2)| - 1) / 2` for any finite abelian group `G`. -/
theorem minSpanningSize_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    minSpanningSize G 1 = (Fintype.card G + #(orderTwoSet G) - 1) / 2 := by
  have h := two_mul_minSpanningSize_one G
  omega

/-- For the cyclic group `ZMod n` (`1 ≤ n`, `[NeZero n]`), `p(ZMod n, 1) = n / 2`. -/
theorem minSpanningSize_zmod_one {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    minSpanningSize (ZMod n) 1 = n / 2 := by
  have h := two_mul_minSpanningSize_one (ZMod n)
  rw [ZMod.card n] at h
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk_pos : 1 ≤ k := by omega
    have hO2 : orderTwoSet (ZMod (2 * k)) = {(k : ZMod (2 * k))} := by
      ext x
      simp only [mem_orderTwoSet, mem_singleton]
      refine ⟨fun ⟨hx0, hx2⟩ ↦ ?_, fun hxk ↦ ?_⟩
      · have hval : x.val < 2 * k := ZMod.val_lt x
        have hval_pos : 1 ≤ x.val :=
          Nat.pos_of_ne_zero fun hv ↦ hx0 ((ZMod.val_eq_zero x).mp hv)
        have hdvd : 2 * k ∣ 2 * x.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [two_nsmul, two_mul] using hx2
        obtain ⟨q, hq⟩ := hdvd
        have hq_ne0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hq; omega
        have hq_le1 : q ≤ 1 := by
          by_contra hq2
          have : 2 * k * 2 ≤ 2 * k * q := Nat.mul_le_mul_left (2 * k) (by omega)
          linarith
        have hq1 : q = 1 := by omega
        have hx_eq_k : x.val = k := by
          rw [hq1, mul_one] at hq
          omega
        rw [← ZMod.natCast_zmod_val x, hx_eq_k]
      · subst hxk
        refine ⟨?_, ?_⟩
        · rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt hk_pos (by omega)
        · rw [two_nsmul, ← two_mul]
          norm_cast
          exact ZMod.natCast_self (2 * k)
    rw [hO2, card_singleton] at h
    rw [Nat.mul_div_cancel_left k (by omega)]
    omega
  · have hO2 : orderTwoSet (ZMod (2 * k + 1)) = ∅ := by
      ext x
      simp only [mem_orderTwoSet, notMem_empty, iff_false, not_and]
      intro hx0 hx2
      have hval : x.val < 2 * k + 1 := ZMod.val_lt x
      have hval_pos : 1 ≤ x.val :=
        Nat.pos_of_ne_zero fun hv ↦ hx0 ((ZMod.val_eq_zero x).mp hv)
      have hdvd : 2 * k + 1 ∣ 2 * x.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [two_nsmul, two_mul] using hx2
      obtain ⟨q, hq⟩ := hdvd
      have hq_ne0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hq; omega
      have hq_le1 : q ≤ 1 := by
        by_contra hq2
        have : (2 * k + 1) * 2 ≤ (2 * k + 1) * q := Nat.mul_le_mul_left (2 * k + 1) (by omega)
        linarith
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq
      omega
    rw [hO2, card_empty] at h
    omega

end OneSpanning

section DelannoyBound

/-- The Delannoy-type array `a(m, s)` defined recursively by `a(m, 0) = a(0, s) = 1` and
`a(m + 1, s + 1) = a(m, s + 1) + a(m + 1, s) + a(m, s)`. -/
def delannoyBound : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | m + 1, s + 1 => delannoyBound m (s + 1) + delannoyBound (m + 1) s + delannoyBound m s

@[simp]
theorem delannoyBound_zero_right (m : ℕ) : delannoyBound m 0 = 1 := by
  simp [delannoyBound]

@[simp]
theorem delannoyBound_zero_left (s : ℕ) : delannoyBound 0 s = 1 := by
  cases s <;> simp [delannoyBound]

theorem delannoyBound_succ_succ (m s : ℕ) :
    delannoyBound (m + 1) (s + 1) =
      delannoyBound m (s + 1) + delannoyBound (m + 1) s + delannoyBound m s := by
  simp [delannoyBound]

@[simp]
theorem delannoyBound_one_left (s : ℕ) : delannoyBound 1 s = 2 * s + 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [delannoyBound_succ_succ, delannoyBound_zero_left, ih, delannoyBound_zero_left]
    omega

@[simp]
theorem delannoyBound_two_left (s : ℕ) : delannoyBound 2 s = 2 * s ^ 2 + 2 * s + 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [delannoyBound_succ_succ, delannoyBound_one_left, ih, delannoyBound_one_left]
    ring

/-- Every entry `delannoyBound m s` is at least `1`. -/
theorem one_le_delannoyBound (m s : ℕ) : 1 ≤ delannoyBound m s := by
  induction m generalizing s with
  | zero => simp
  | succ m ihm =>
    cases s with
    | zero => simp
    | succ s =>
      rw [delannoyBound_succ_succ]
      have h1 := ihm (s + 1)
      omega

/-- For `1 ≤ m`, `delannoyBound m` is strictly increasing in the second argument. -/
theorem delannoyBound_lt_succ_right {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    delannoyBound m s < delannoyBound m (s + 1) := by
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.succ_eq_add_one] at hm'
  subst hm'
  rw [delannoyBound_succ_succ]
  have h1 := one_le_delannoyBound m' (s + 1)
  have h2 := one_le_delannoyBound m' s
  omega

/-- For `1 ≤ m`, `delannoyBound m` is strictly monotone in its second argument. -/
theorem delannoyBound_strictMono_right {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (delannoyBound m) :=
  strictMono_nat_of_lt_succ (delannoyBound_lt_succ_right hm)

/-- `delannoyBound m` is monotone in its second argument for all `m`. -/
theorem delannoyBound_mono_right (m : ℕ) : Monotone (delannoyBound m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro s₁ s₂ _
    simp
  · exact (delannoyBound_strictMono_right hm).monotone

/-- `delannoyBound · s` is monotone in its first argument for all `s`. -/
theorem delannoyBound_mono_left (s : ℕ) : Monotone (fun m ↦ delannoyBound m s) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  cases s with
  | zero => simp
  | succ s =>
    rw [delannoyBound_succ_succ]
    omega

/-- Closed-form binomial identity `a(m, s) = ∑_{k=0}^s C(s, k) * C(m, k) * 2^k`. -/
theorem delannoyBound_eq_sum (m s : ℕ) :
    delannoyBound m s =
      ∑ k ∈ Finset.range (s + 1), Nat.choose s k * Nat.choose m k * 2 ^ k := by
  let a' (m s : ℕ) : ℕ :=
    ∑ k ∈ Finset.range (s + 1), Nat.choose s k * Nat.choose m k * 2 ^ k
  have ha'_zero_right (m : ℕ) : a' m 0 = 1 := by simp [a']
  have ha'_zero_left (s : ℕ) : a' 0 s = 1 := by
    simp [a', Finset.sum_range_succ']
  have ha'_rec (m s : ℕ) : a' (m + 1) (s + 1) = a' m (s + 1) + a' (m + 1) s + a' m s := by
    have h1 : a' (m + 1) (s + 1) =
        1 + ∑ k ∈ Finset.range (s + 1),
          Nat.choose (s + 1) (k + 1) * Nat.choose (m + 1) (k + 1) * 2 ^ (k + 1) := by
      simp only [a', Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, mul_one]
      ring
    have h2 : a' m (s + 1) =
        1 + ∑ k ∈ Finset.range (s + 1),
          Nat.choose (s + 1) (k + 1) * Nat.choose m (k + 1) * 2 ^ (k + 1) := by
      simp only [a', Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, mul_one]
      ring
    have h3 : a' (m + 1) s =
        1 + ∑ k ∈ Finset.range s,
          Nat.choose s (k + 1) * Nat.choose (m + 1) (k + 1) * 2 ^ (k + 1) := by
      simp only [a', Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, mul_one]
      ring
    have h3' : ∑ k ∈ Finset.range (s + 1),
        Nat.choose s (k + 1) * Nat.choose (m + 1) (k + 1) * 2 ^ (k + 1) =
        ∑ k ∈ Finset.range s,
          Nat.choose s (k + 1) * Nat.choose (m + 1) (k + 1) * 2 ^ (k + 1) := by
      rw [Finset.sum_range_succ]
      simp
    have h4 : 2 * a' m s =
        ∑ k ∈ Finset.range (s + 1), Nat.choose s k * Nat.choose m k * 2 ^ (k + 1) := by
      simp only [a', Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    have hdiff1 :
        ∑ k ∈ Finset.range (s + 1),
          Nat.choose (s + 1) (k + 1) * Nat.choose (m + 1) (k + 1) * 2 ^ (k + 1) =
        (∑ k ∈ Finset.range (s + 1),
          Nat.choose (s + 1) (k + 1) * Nat.choose m (k + 1) * 2 ^ (k + 1)) +
        (∑ k ∈ Finset.range (s + 1),
          Nat.choose (s + 1) (k + 1) * Nat.choose m k * 2 ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ m k]
      ring
    have hdiff2 :
        ∑ k ∈ Finset.range (s + 1),
          Nat.choose (s + 1) (k + 1) * Nat.choose m k * 2 ^ (k + 1) =
        (∑ k ∈ Finset.range (s + 1),
          Nat.choose s k * Nat.choose m k * 2 ^ (k + 1)) +
        (∑ k ∈ Finset.range (s + 1),
          Nat.choose s (k + 1) * Nat.choose m k * 2 ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ s k]
      ring
    have hdiff3 :
        ∑ k ∈ Finset.range (s + 1),
          Nat.choose s (k + 1) * Nat.choose (m + 1) (k + 1) * 2 ^ (k + 1) =
        (∑ k ∈ Finset.range (s + 1),
          Nat.choose s (k + 1) * Nat.choose m (k + 1) * 2 ^ (k + 1)) +
        (∑ k ∈ Finset.range (s + 1),
          Nat.choose s (k + 1) * Nat.choose m k * 2 ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ m k]
      ring
    have hms : a' m s =
        1 + ∑ k ∈ Finset.range (s + 1),
          Nat.choose s (k + 1) * Nat.choose m (k + 1) * 2 ^ (k + 1) := by
      have hms' : a' m s =
          1 + ∑ k ∈ Finset.range s,
            Nat.choose s (k + 1) * Nat.choose m (k + 1) * 2 ^ (k + 1) := by
        simp only [a', Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, mul_one]
        ring
      have hms'' : ∑ k ∈ Finset.range (s + 1),
          Nat.choose s (k + 1) * Nat.choose m (k + 1) * 2 ^ (k + 1) =
          ∑ k ∈ Finset.range s,
            Nat.choose s (k + 1) * Nat.choose m (k + 1) * 2 ^ (k + 1) := by
        rw [Finset.sum_range_succ]
        simp
      omega
    omega
  change delannoyBound m s = a' m s
  induction m generalizing s with
  | zero => rw [delannoyBound_zero_left, ha'_zero_left]
  | succ m ihm =>
    induction s with
    | zero => rw [delannoyBound_zero_right, ha'_zero_right]
    | succ s ihs => rw [delannoyBound_succ_succ, ha'_rec, ihm (s + 1), ihs, ihm s]

/-- The finite `ℓ¹`-ball `{c : Fin m → ℤ | ∑ i, |c i| ≤ s}`. -/
def intL1Ball (m s : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m ↦
    ((Finset.range (2 * s + 1)).image fun k : ℕ ↦ (k : ℤ) - (s : ℤ))).filter
      fun c ↦ ∑ i : Fin m, (c i).natAbs ≤ s

/-- Membership characterization for `intL1Ball m s`. -/
@[simp]
theorem mem_intL1Ball {m s : ℕ} {c : Fin m → ℤ} :
    c ∈ intL1Ball m s ↔ ∑ i : Fin m, (c i).natAbs ≤ s := by
  simp only [intL1Ball, mem_filter, Fintype.mem_piFinset, mem_image, mem_range,
    and_iff_right_iff_imp]
  intro hc i
  have hi : (c i).natAbs ≤ s :=
    (Finset.single_le_sum (f := fun j : Fin m ↦ (c j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hc
  refine ⟨(c i + (s : ℤ)).toNat, ?_, ?_⟩ <;> omega

/-- The cardinality of the `m`-dimensional integer `ℓ¹`-ball of radius `s` equals `a(m, s)`. -/
theorem card_intL1Ball (m s : ℕ) : #(intL1Ball m s) = delannoyBound m s := by
  induction m generalizing s with
  | zero =>
    have huniv : intL1Ball 0 s = Finset.univ := by
      ext c
      simp only [intL1Ball, mem_filter, Fintype.mem_piFinset, mem_univ, iff_true]
      exact ⟨fun a ↦ Fin.elim0 a, by simp⟩
    rw [huniv, card_univ, delannoyBound_zero_left]
    exact Fintype.card_unique
  | succ m ihm =>
    induction s with
    | zero =>
      have hsingle : intL1Ball (m + 1) 0 = {0} := by
        ext c
        simp only [mem_intL1Ball, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff, mem_univ,
          forall_true_left, Int.natAbs_eq_zero, mem_singleton, funext_iff, Pi.zero_apply]
      rw [hsingle, card_singleton, delannoyBound_zero_right]
    | succ s ihs =>
      let B0 := (intL1Ball (m + 1) (s + 1)).filter fun c ↦ c 0 = 0
      let Bpos := (intL1Ball (m + 1) (s + 1)).filter fun c ↦ 1 ≤ c 0
      let Bneg := (intL1Ball (m + 1) (s + 1)).filter fun c ↦ c 0 ≤ -1
      have hB0 : #B0 = #(intL1Ball m (s + 1)) := by
        refine Finset.card_bij (fun c _ ↦ Fin.tail c) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_)
          (fun d hd ↦ ?_)
        · simp only [B0, mem_filter, mem_intL1Ball, Fin.sum_univ_succ] at hc ⊢
          have hc0 : (c 0).natAbs = 0 := Int.natAbs_eq_zero.mpr hc.2
          change ∑ i : Fin m, (c i.succ).natAbs ≤ s + 1
          omega
        · simp only [B0, mem_filter] at hc₁ hc₂
          ext i
          refine Fin.cases ?_ (fun j ↦ congrFun h12 j) i
          rw [hc₁.2, hc₂.2]
        · refine ⟨Fin.cons (0 : ℤ) d, ?_, ?_⟩
          · simp only [B0, mem_filter, mem_intL1Ball, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ] at hd ⊢
            exact by simpa using hd
          · ext j
            simp [Fin.tail]
      let Cnonneg := (intL1Ball (m + 1) s).filter fun c ↦ 0 ≤ c 0
      let Cnonpos := (intL1Ball (m + 1) s).filter fun c ↦ c 0 ≤ 0
      have hBpos : #Bpos = #Cnonneg := by
        refine Finset.card_bij
          (fun c _ ↦ Fin.cons (c 0 - 1) (Fin.tail c))
          (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_) (fun d hd ↦ ?_)
        · simp only [Bpos, Cnonneg, mem_filter, mem_intL1Ball, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ] at hc ⊢
          change (c 0 - 1).natAbs + ∑ i : Fin m, (c i.succ).natAbs ≤ s ∧ 0 ≤ c 0 - 1
          omega
        · ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · have h0 := congrFun h12 0
            simp only [Fin.cons_zero] at h0
            omega
          · have hj := congrFun h12 j.succ
            simpa [Fin.tail] using hj
        · refine ⟨Fin.cons (d 0 + 1) (Fin.tail d), ?_, ?_⟩
          · simp only [Bpos, Cnonneg, mem_filter, mem_intL1Ball, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ] at hd ⊢
            change (d 0 + 1).natAbs + ∑ i : Fin m, (d i.succ).natAbs ≤ s + 1 ∧ 1 ≤ d 0 + 1
            omega
          · ext i
            refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i
            simp
      have hBneg : #Bneg = #Cnonpos := by
        refine Finset.card_bij
          (fun c _ ↦ Fin.cons (c 0 + 1) (Fin.tail c))
          (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_) (fun d hd ↦ ?_)
        · simp only [Bneg, Cnonpos, mem_filter, mem_intL1Ball, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ] at hc ⊢
          change (c 0 + 1).natAbs + ∑ i : Fin m, (c i.succ).natAbs ≤ s ∧ c 0 + 1 ≤ 0
          omega
        · ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · have h0 := congrFun h12 0
            simp only [Fin.cons_zero] at h0
            omega
          · have hj := congrFun h12 j.succ
            simpa [Fin.tail] using hj
        · refine ⟨Fin.cons (d 0 - 1) (Fin.tail d), ?_, ?_⟩
          · simp only [Bneg, Cnonpos, mem_filter, mem_intL1Ball, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ] at hd ⊢
            change (d 0 - 1).natAbs + ∑ i : Fin m, (d i.succ).natAbs ≤ s + 1 ∧ d 0 - 1 ≤ -1
            omega
          · ext i
            refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i
            simp
      have hunion_C : Cnonneg ∪ Cnonpos = intL1Ball (m + 1) s := by
        ext c
        simp only [Cnonneg, Cnonpos, mem_union, mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun h ↦ if h0 : 0 ≤ c 0 then Or.inl ⟨h, h0⟩ else Or.inr ⟨h, by omega⟩⟩
      have hinter_C : Cnonneg ∩ Cnonpos = (intL1Ball (m + 1) s).filter fun c ↦ c 0 = 0 := by
        ext c
        simp only [Cnonneg, Cnonpos, mem_inter, mem_filter]
        exact ⟨fun ⟨⟨h, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h, by omega⟩,
          fun ⟨h, h0⟩ ↦ ⟨⟨h, by omega⟩, ⟨h, by omega⟩⟩⟩
      have hinter_C_card : #((intL1Ball (m + 1) s).filter fun c ↦ c 0 = 0) = #(intL1Ball m s) := by
        refine Finset.card_bij (fun c _ ↦ Fin.tail c) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_)
          (fun d hd ↦ ?_)
        · simp only [mem_filter, mem_intL1Ball, Fin.sum_univ_succ] at hc ⊢
          have hc0 : (c 0).natAbs = 0 := Int.natAbs_eq_zero.mpr hc.2
          change ∑ i : Fin m, (c i.succ).natAbs ≤ s
          omega
        · simp only [mem_filter] at hc₁ hc₂
          ext i
          refine Fin.cases ?_ (fun j ↦ congrFun h12 j) i
          rw [hc₁.2, hc₂.2]
        · refine ⟨Fin.cons (0 : ℤ) d, ?_, ?_⟩
          · simp only [mem_filter, mem_intL1Ball, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ] at hd ⊢
            exact by simpa using hd
          · ext j
            simp [Fin.tail]
      have hC_sum : #Cnonneg + #Cnonpos = #(intL1Ball (m + 1) s) + #(intL1Ball m s) := by
        have h := (card_union_add_card_inter Cnonneg Cnonpos).symm
        rw [hunion_C, hinter_C, hinter_C_card] at h
        exact h
      have hunion_B : B0 ∪ (Bpos ∪ Bneg) = intL1Ball (m + 1) (s + 1) := by
        ext c
        simp only [B0, Bpos, Bneg, mem_union, mem_filter]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with h1 | h2 | h3
          · exact h1.1
          · exact h2.1
          · exact h3.1
        · by_cases h0 : c 0 = 0
          · exact Or.inl ⟨h, h0⟩
          · by_cases hp : 1 ≤ c 0
            · exact Or.inr (Or.inl ⟨h, hp⟩)
            · exact Or.inr (Or.inr ⟨h, by omega⟩)
      have hdisj_B1 : Disjoint B0 (Bpos ∪ Bneg) := by
        rw [disjoint_left]
        intro c hc1 hc2
        simp only [B0, Bpos, Bneg, mem_union, mem_filter] at hc1 hc2
        omega
      have hdisj_B2 : Disjoint Bpos Bneg := by
        rw [disjoint_left]
        intro c hc1 hc2
        simp only [Bpos, Bneg, mem_filter] at hc1 hc2
        omega
      have hB_card : #(intL1Ball (m + 1) (s + 1)) = #B0 + #Bpos + #Bneg := by
        rw [← hunion_B, card_union_of_disjoint hdisj_B1, card_union_of_disjoint hdisj_B2, add_assoc]
      calc
        #(intL1Ball (m + 1) (s + 1)) = #B0 + (#Bpos + #Bneg) := by omega
        _ = #(intL1Ball m (s + 1)) + (#(intL1Ball (m + 1) s) + #(intL1Ball m s)) := by
          rw [hB0, hBpos, hBneg, hC_sum]
        _ = delannoyBound (m + 1) (s + 1) := by
          rw [ihm (s + 1), ihs, ihm s, delannoyBound_succ_succ, add_assoc]

/-- **Delannoy upper bound on spanned group order**: if a finite abelian group `G` contains an
`s`-spanning subset `A`, then `Fintype.card G ≤ delannoyBound #A s`. -/
theorem card_le_delannoyBound_of_isSpanning {G : Type*} [AddCommGroup G] [Fintype G]
    {s : ℕ} {A : Finset G} (hA : IsSpanning G s A) :
    Fintype.card G ≤ delannoyBound #A s := by
  classical
  let e : Fin #A ≃ A := A.equivFin.symm
  let f : (Fin #A → ℤ) → G := fun c ↦ ∑ i : Fin #A, c i • (e i : G)
  have hsurj : Finset.univ ⊆ (intL1Ball #A s).image f := by
    intro g _
    obtain ⟨c, hc, hsum⟩ := hA g
    refine mem_image.mpr ⟨fun i ↦ c (e i), mem_intL1Ball.mpr ?_, ?_⟩
    · simpa [Equiv.sum_comp e (fun a : A ↦ (c a).natAbs)] using hc
    · simpa [f, Equiv.sum_comp e (fun a : A ↦ c a • (a : G))] using hsum
  calc
    Fintype.card G = #(Finset.univ : Finset G) := (card_univ).symm
    _ ≤ #((intL1Ball #A s).image f) := card_le_card hsurj
    _ ≤ #(intL1Ball #A s) := card_image_le
    _ = delannoyBound #A s := card_intL1Ball #A s

end DelannoyBound

section CyclicMonotoneAndPerfect

/-- For `n ≤ 2 * s + 1` (`[NeZero n]`), `{1}` is `s`-spanning in `ZMod n`. -/
theorem isSpanning_zmod_singleton_one {n s : ℕ} [NeZero n] (hn2 : n ≤ 2 * s + 1) :
    IsSpanning (ZMod n) s {(1 : ZMod n)} := by
  intro g
  let r : ℕ := g.val
  have hr : r < n := ZMod.val_lt g
  by_cases hle : r ≤ s
  · refine ⟨fun _ ↦ (r : ℤ), by simp [hle], ?_⟩
    simp [r]
  · have hneg_le : n - r ≤ s := by omega
    refine ⟨fun _ ↦ -((n - r : ℕ) : ℤ), by simp [hneg_le], ?_⟩
    rw [Finset.sum_eq_single ⟨(1 : ZMod n), mem_singleton_self _⟩
      (fun a _ ha ↦ False.elim (ha (Subsingleton.elim a _)))
      (fun hm ↦ False.elim (hm (mem_univ _)))]
    simp only [neg_smul, natCast_zsmul, nsmul_eq_mul, mul_one]
    have hcast : ((n - r : ℕ) : ZMod n) = (n : ZMod n) - (r : ZMod n) := Nat.cast_sub (by omega)
    rw [hcast, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]

/-- If `2 ≤ n ≤ 2 * s + 1` (`[NeZero n]`), then `p(ZMod n, s) = 1`. -/
theorem minSpanningSize_zmod_eq_one {n s : ℕ} [NeZero n] (hn1 : 2 ≤ n) (hn2 : n ≤ 2 * s + 1) :
    minSpanningSize (ZMod n) s = 1 := by
  have hspan := isSpanning_zmod_singleton_one hn2
  have hle : minSpanningSize (ZMod n) s ≤ 1 := by
    simpa using minSpanningSize_le hspan
  have hge : 1 ≤ minSpanningSize (ZMod n) s := by
    refine le_minSpanningSize ⟨{(1 : ZMod n)}, hspan⟩ fun A hA ↦ ?_
    by_contra hlt
    have h0 : #A = 0 := by omega
    have hbound := card_le_delannoyBound_of_isSpanning hA
    rw [ZMod.card n, h0, delannoyBound_zero_left] at hbound
    omega
  omega

/-- Every integer `r` with `|r| ≤ s^2 + s` can be written as `c₁ * s + c₂ * (s + 1)` with
`|c₁| + |c₂| ≤ s`. -/
private lemma exists_pair_coeffs_int {s : ℕ} (hs : 1 ≤ s) {r : ℤ}
    (hr : r.natAbs ≤ s ^ 2 + s) :
    ∃ c₁ c₂ : ℤ, c₁.natAbs + c₂.natAbs ≤ s ∧
      c₁ * (s : ℤ) + c₂ * ((s + 1 : ℕ) : ℤ) = r := by
  suffices hnonneg : ∀ m : ℕ, m ≤ s ^ 2 + s →
      ∃ c₁ c₂ : ℤ, c₁.natAbs + c₂.natAbs ≤ s ∧
        c₁ * (s : ℤ) + c₂ * ((s + 1 : ℕ) : ℤ) = (m : ℤ) by
    obtain ⟨c₁, c₂, hnorm, heq⟩ := hnonneg r.natAbs hr
    rcases Int.natAbs_eq r with hpos | hneg
    · exact ⟨c₁, c₂, hnorm, by rw [heq, ← hpos]⟩
    · refine ⟨-c₁, -c₂, by simpa using hnorm, ?_⟩
      calc
        (-c₁) * (s : ℤ) + (-c₂) * ((s + 1 : ℕ) : ℤ)
            = -(c₁ * (s : ℤ) + c₂ * ((s + 1 : ℕ) : ℤ)) := by ring
        _ = -(r.natAbs : ℤ) := by rw [heq]
        _ = r := by omega
  intro m hm
  let u : ℕ := (m + s / 2) / s
  have hhalf_le : s / 2 ≤ s := Nat.div_le_self s 2
  have hu_le : u ≤ s + 1 := by
    dsimp [u]
    have h1 : m + s / 2 < (s + 2) * s := by
      have hsq : (s + 2) * s = s ^ 2 + s + s := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).mpr h1)
  by_cases hu_top : u = s + 1
  · have hm_ge : (s + 1) * s ≤ m + s / 2 :=
      (Nat.le_div_iff_mul_le hs).mp (by omega : s + 1 ≤ u)
    have hsq_eq : (s + 1) * s = s ^ 2 + s := by ring
    have h2half : 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
    zify at hm hm_ge hsq_eq h2half
    let v : ℤ := (m : ℤ) - ((s + 1 : ℕ) : ℤ) * (s : ℤ)
    refine ⟨-v, (s : ℤ) + v, ?_, ?_⟩
    · have hv_bounds : -((s / 2 : ℕ) : ℤ) ≤ v ∧ v ≤ 0 := by
        dsimp [v]
        omega
      omega
    · push_cast at v ⊢
      dsimp [v]
      ring
  · have hu_le_s : u ≤ s := by omega
    have hlo_nat : u * s ≤ m + s / 2 := Nat.div_mul_le_self (m + s / 2) s
    have hhi_nat : m + s / 2 < (u + 1) * s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self u)
    have h2lo : 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
    have h2hi : s ≤ 2 * ((s + 1) / 2) := by omega
    have hhi_exp : (u + 1) * s = u * s + s := by ring
    zify at hm hlo_nat hhi_nat h2lo h2hi hhi_exp
    let v : ℤ := (m : ℤ) - ((u * s : ℕ) : ℤ)
    have hv_lo : -((s / 2 : ℕ) : ℤ) ≤ v := by dsimp [v]; omega
    have hv_hi : v ≤ ((s + 1) / 2 : ℕ) := by dsimp [v]; omega
    have hv_eq : v = (m : ℤ) - (u : ℤ) * (s : ℤ) := by dsimp [v]
    have hsz : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
    have huz : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
    have husz : (u : ℤ) ≤ (s : ℤ) := Int.ofNat_le.mpr hu_le_s
    by_cases hv_nonneg : 0 ≤ v
    · by_cases hv_le_u : v ≤ (u : ℤ)
      · refine ⟨(u : ℤ) - v, v, ?_, ?_⟩
        · omega
        · push_cast; rw [hv_eq]; ring
      · by_cases h2v : 2 * v - (u : ℤ) ≤ (s : ℤ)
        · refine ⟨(u : ℤ) - v, v, ?_, ?_⟩
          · omega
          · push_cast; rw [hv_eq]; ring
        · refine ⟨(u : ℤ) + 1 - (v - (s : ℤ)), v - (s : ℤ), ?_, ?_⟩
          · omega
          · push_cast; rw [hv_eq]; ring
    · by_cases hu2v : (u : ℤ) - 2 * v ≤ (s : ℤ)
      · refine ⟨(u : ℤ) - v, v, ?_, ?_⟩
        · omega
        · push_cast; rw [hv_eq]; ring
      · refine ⟨(u : ℤ) - 1 - (v + (s : ℤ)), v + (s : ℤ), ?_, ?_⟩
        · omega
        · push_cast; rw [hv_eq]; ring

/-- Helper: consecutive natural casts are distinct in `ZMod n` whenever `2 ≤ n`. -/
private lemma zmod_cast_ne_succ {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    (s : ZMod n) ≠ ((s + 1 : ℕ) : ZMod n) := by
  intro h
  have h1 : ((s + 1 : ℕ) : ZMod n) - (s : ZMod n) = 0 := sub_eq_zero.mpr h.symm
  push_cast at h1
  have h1' : (1 : ZMod n) = 0 := by linear_combination h1
  have hdvd : n ∣ 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using h1'
  have := Nat.le_of_dvd Nat.zero_lt_one hdvd
  omega

/-- For `2 ≤ n ≤ 2 * s ^ 2 + 2 * s + 1` (`1 ≤ s`, `[NeZero n]`), `{s, s + 1}` is `s`-spanning
in `ZMod n`. -/
theorem isSpanning_zmod_pair_succ {n s : ℕ} [NeZero n] (hs : 1 ≤ s) (hn1 : 2 ≤ n)
    (hn2 : n ≤ 2 * s ^ 2 + 2 * s + 1) :
    IsSpanning (ZMod n) s {(s : ZMod n), ((s + 1 : ℕ) : ZMod n)} := by
  have hne : (s : ZMod n) ≠ ((s + 1 : ℕ) : ZMod n) := zmod_cast_ne_succ hn1 s
  intro g
  let half : ℕ := n / 2
  let r : ℤ := if g.val ≤ half then (g.val : ℤ) else (g.val : ℤ) - (n : ℤ)
  have hr_abs : r.natAbs ≤ s ^ 2 + s := by
    have hval : g.val < n := ZMod.val_lt g
    have h2half : 2 * half ≤ n := Nat.mul_div_le n 2
    have h2half' : n ≤ 2 * half + 1 := by dsimp [half]; omega
    have hhalf_le : half ≤ s ^ 2 + s := by omega
    have hr_nat : r.natAbs ≤ half := by
      dsimp [r]
      split_ifs with hle
      · rw [Int.natAbs_natCast]; exact hle
      · omega
    omega
  obtain ⟨c₁, c₂, hnorm, heq⟩ := exists_pair_coeffs_int hs hr_abs
  let A : Finset (ZMod n) := {(s : ZMod n), ((s + 1 : ℕ) : ZMod n)}
  let a₁ : A := ⟨(s : ZMod n), mem_insert_self _ _⟩
  let a₂ : A := ⟨((s + 1 : ℕ) : ZMod n), mem_insert_of_mem (mem_singleton_self _)⟩
  have ha12 : a₁ ≠ a₂ := fun h ↦ hne (congrArg Subtype.val h)
  refine ⟨fun a ↦ if a = a₁ then c₁ else c₂, ?_, ?_⟩
  · have hsum_univ : (Finset.univ : Finset A) = {a₁, a₂} := by
      ext a
      rcases a with ⟨x, hx⟩
      simp only [A, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [a₁]
      · simp [a₂]
    rw [hsum_univ, sum_pair ha12]
    simpa [↓reduceIte, ne_comm.mp ha12] using hnorm
  · have hsum_univ : (Finset.univ : Finset A) = {a₁, a₂} := by
      ext a
      rcases a with ⟨x, hx⟩
      simp only [A, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [a₁]
      · simp [a₂]
    rw [hsum_univ, sum_pair ha12]
    simp only [↓reduceIte, ne_comm.mp ha12, a₁, a₂, zsmul_eq_mul]
    have hcast : (r : ZMod n) = g := by
      dsimp [r]
      split_ifs with hle
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_self, sub_zero]
    rw [← hcast, ← heq]
    push_cast
    ring

/-- If `2 * s + 2 ≤ n ≤ 2 * s ^ 2 + 2 * s + 1` (`[NeZero n]`), then `p(ZMod n, s) = 2`. -/
theorem minSpanningSize_zmod_eq_two {n s : ℕ} [NeZero n] (hn1 : 2 * s + 2 ≤ n)
    (hn2 : n ≤ 2 * s ^ 2 + 2 * s + 1) :
    minSpanningSize (ZMod n) s = 2 := by
  have hs : 1 ≤ s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    omega
  have hspan := isSpanning_zmod_pair_succ hs (by omega : 2 ≤ n) hn2
  have hne : (s : ZMod n) ≠ ((s + 1 : ℕ) : ZMod n) := zmod_cast_ne_succ (by omega : 2 ≤ n) s
  have hcard : #({(s : ZMod n), ((s + 1 : ℕ) : ZMod n)} : Finset (ZMod n)) = 2 :=
    card_pair hne
  have hle : minSpanningSize (ZMod n) s ≤ 2 := hcard ▸ minSpanningSize_le hspan
  have hge : 2 ≤ minSpanningSize (ZMod n) s := by
    refine le_minSpanningSize ⟨_, hspan⟩ fun A hA ↦ ?_
    by_contra hlt
    have hA_le1 : #A ≤ 1 := by omega
    have hbound := card_le_delannoyBound_of_isSpanning hA
    rw [ZMod.card n] at hbound
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA_le1 with h0 | h1
    · rw [h0, delannoyBound_zero_left] at hbound
      omega
    · rw [h1, delannoyBound_one_left] at hbound
      omega
  omega

/-- If `n ≥ 2 * s ^ 2 + 2 * s + 2` (`1 ≤ s`, `[NeZero n]`), then `3 ≤ p(ZMod n, s)`. -/
theorem three_le_minSpanningSize_zmod {n s : ℕ} [NeZero n] (hs : 1 ≤ s)
    (hn : 2 * s ^ 2 + 2 * s + 2 ≤ n) :
    3 ≤ minSpanningSize (ZMod n) s := by
  refine le_minSpanningSize (exists_isSpanning (Or.inl hs)) fun A hA ↦ ?_
  by_contra hlt
  have hA_le2 : #A ≤ 2 := by omega
  have hbound := card_le_delannoyBound_of_isSpanning hA
  rw [ZMod.card n] at hbound
  have ha2 : delannoyBound #A s ≤ 2 * s ^ 2 + 2 * s + 1 := by
    rcases (show #A = 0 ∨ #A = 1 ∨ #A = 2 by omega) with h0 | h1 | h2
    · rw [h0, delannoyBound_zero_left]
      nlinarith
    · rw [h1, delannoyBound_one_left]
      nlinarith
    · rw [h2, delannoyBound_two_left]
  omega

/-- An `s`-spanning subset `A` of a finite abelian group `G` is **perfect** if
`Fintype.card G = delannoyBound #A s`. -/
def IsPerfectSpanning (G : Type*) [AddCommGroup G] [Fintype G] (s : ℕ) (A : Finset G) : Prop :=
  IsSpanning G s A ∧ Fintype.card G = delannoyBound #A s

/-- Definitional unfolding of `IsPerfectSpanning`. -/
theorem isPerfectSpanning_def (G : Type*) [AddCommGroup G] [Fintype G] (s : ℕ) (A : Finset G) :
    IsPerfectSpanning G s A = (IsSpanning G s A ∧ Fintype.card G = delannoyBound #A s) :=
  rfl

/-- Logical characterization of `IsPerfectSpanning`. -/
@[simp]
theorem isPerfectSpanning_iff {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ} {A : Finset G} :
    IsPerfectSpanning G s A ↔ IsSpanning G s A ∧ Fintype.card G = delannoyBound #A s :=
  Iff.rfl

/-- If `n = 2 * m + 1` (`1 ≤ m`), then `{1, 2, ..., m}` is a perfect `1`-spanning set in
`ZMod n`. -/
theorem isPerfectSpanning_zmod_Icc {m : ℕ} (hm : 1 ≤ m) :
    IsPerfectSpanning (ZMod (2 * m + 1)) 1
      ((Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod (2 * m + 1))) := by
  let n := 2 * m + 1
  have : NeZero n := ⟨by omega⟩
  let A := (Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod n)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod n) (Finset.Icc 1 m) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_Icc] at ha hb
    have ha_val : ((a : ZMod n)).val = a := ZMod.val_natCast_of_lt (by omega)
    have hb_val : ((b : ZMod n)).val = b := ZMod.val_natCast_of_lt (by omega)
    rw [← ha_val, ← hb_val, hab]
  have hcard : #A = m := by
    rw [card_image_of_injOn hinj, Nat.card_Icc]
    omega
  refine ⟨?_, ?_⟩
  · rw [isSpanning_one_iff]
    intro g
    have hlt : g.val < 2 * m + 1 := ZMod.val_lt g
    by_cases hg0 : g.val = 0
    · exact Or.inl ((ZMod.val_eq_zero g).mp hg0)
    · by_cases hle : g.val ≤ m
      · right; left
        refine mem_image.mpr ⟨g.val, mem_Icc.mpr ⟨by omega, hle⟩, ZMod.natCast_zmod_val g⟩
      · right; right
        have hcomp : 1 ≤ n - g.val ∧ n - g.val ≤ m := by omega
        refine mem_image.mpr ⟨n - g.val, mem_Icc.mpr hcomp, ?_⟩
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  · rw [ZMod.card n, hcard, delannoyBound_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_self, Nat.choose_one_right,
      pow_one]
    ring

/-- If `n = 2 * s + 1` (`1 ≤ s`), then `{1}` is a perfect `s`-spanning set in `ZMod n`. -/
theorem isPerfectSpanning_zmod_singleton {s : ℕ} (hs : 1 ≤ s) :
    IsPerfectSpanning (ZMod (2 * s + 1)) s {(1 : ZMod (2 * s + 1))} := by
  have : NeZero (2 * s + 1) := ⟨by omega⟩
  refine ⟨isSpanning_zmod_singleton_one le_rfl, ?_⟩
  rw [ZMod.card, card_singleton, delannoyBound_one_left]

/-- If `n = 2 * s ^ 2 + 2 * s + 1` (`1 ≤ s`), then `{s, s + 1}` is a perfect `s`-spanning set in
`ZMod n`. -/
theorem isPerfectSpanning_zmod_pair {s : ℕ} (hs : 1 ≤ s) :
    IsPerfectSpanning (ZMod (2 * s ^ 2 + 2 * s + 1)) s
      {(s : ZMod (2 * s ^ 2 + 2 * s + 1)), ((s + 1 : ℕ) : ZMod (2 * s ^ 2 + 2 * s + 1))} := by
  let n := 2 * s ^ 2 + 2 * s + 1
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by dsimp [n]; nlinarith
  have hne : (s : ZMod n) ≠ ((s + 1 : ℕ) : ZMod n) := zmod_cast_ne_succ hn2 s
  refine ⟨isSpanning_zmod_pair_succ hs hn2 le_rfl, ?_⟩
  rw [ZMod.card n, card_pair hne, delannoyBound_two_left]

/-- The empty set is a perfect `s`-spanning set in `ZMod 1` for every `s`. -/
theorem isPerfectSpanning_zmod_one_empty (s : ℕ) :
    IsPerfectSpanning (ZMod 1) s (∅ : Finset (ZMod 1)) := by
  refine ⟨fun g ↦ ⟨fun _ ↦ 0, by simp, Subsingleton.elim _ g⟩, ?_⟩
  rw [ZMod.card, card_empty, delannoyBound_zero_left]

/-- For `1 ≤ s`, `{1, 2 * s + 1}` is also a perfect `s`-spanning set in
`ZMod (2 * s ^ 2 + 2 * s + 1)`. -/
theorem isPerfectSpanning_zmod_one_two_mul_add_one {s : ℕ} (hs : 1 ≤ s) :
    IsPerfectSpanning (ZMod (2 * s ^ 2 + 2 * s + 1)) s
      {(1 : ZMod (2 * s ^ 2 + 2 * s + 1)),
       ((2 * s + 1 : ℕ) : ZMod (2 * s ^ 2 + 2 * s + 1))} := by
  let n := 2 * s ^ 2 + 2 * s + 1
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by dsimp [n]; nlinarith
  have hne_pair : (s : ZMod n) ≠ ((s + 1 : ℕ) : ZMod n) := zmod_cast_ne_succ hn2 s
  have hne : (1 : ZMod n) ≠ ((2 * s + 1 : ℕ) : ZMod n) := fun h ↦ by
    have hdvd : n ∣ 2 * s := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h0 : ((2 * s + 1 : ℕ) : ZMod n) - (1 : ZMod n) = 0 := sub_eq_zero.mpr h.symm
      push_cast at h0 ⊢
      linear_combination h0
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by dsimp [n]; nlinarith) hdvd
  let u : ZMod n := -((2 * s + 2 : ℕ) : ZMod n)
  have hn0 : ((2 * s ^ 2 + 2 * s + 1 : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
  have hus : u * (s : ZMod n) = 1 := by
    dsimp only [u]; push_cast at hn0 ⊢; linear_combination -hn0
  have hus1 : u * ((s + 1 : ℕ) : ZMod n) = -((2 * s + 1 : ℕ) : ZMod n) := by
    dsimp only [u]; push_cast at hn0 ⊢; linear_combination -hn0
  let A : Finset (ZMod n) := {(1 : ZMod n), ((2 * s + 1 : ℕ) : ZMod n)}
  let a₁ : A := ⟨1, mem_insert_self _ _⟩
  let a₂ : A := ⟨((2 * s + 1 : ℕ) : ZMod n), mem_insert_of_mem (mem_singleton_self _)⟩
  have ha12 : a₁ ≠ a₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hunivA : (Finset.univ : Finset A) = {a₁, a₂} := by
    ext ⟨x, hx⟩; simp only [A, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [a₁, a₂]
  let B : Finset (ZMod n) := {(s : ZMod n), ((s + 1 : ℕ) : ZMod n)}
  let b₁ : B := ⟨(s : ZMod n), mem_insert_self _ _⟩
  let b₂ : B := ⟨((s + 1 : ℕ) : ZMod n), mem_insert_of_mem (mem_singleton_self _)⟩
  have hb12 : b₁ ≠ b₂ := fun h ↦ hne_pair (congrArg Subtype.val h)
  have hunivB : (Finset.univ : Finset B) = {b₁, b₂} := by
    ext ⟨x, hx⟩; simp only [B, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [b₁, b₂]
  refine ⟨fun g ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hsum⟩ := isSpanning_zmod_pair_succ hs hn2 le_rfl ((s : ZMod n) * g)
    rw [hunivB, sum_pair hb12] at hc hsum
    refine ⟨fun a ↦ if a = a₁ then c b₁ else -c b₂, ?_, ?_⟩
    · rw [hunivA, sum_pair ha12]
      simpa [↓reduceIte, ne_comm.mp ha12] using hc
    · rw [hunivA, sum_pair ha12]
      simp only [↓reduceIte, ne_comm.mp ha12, a₁, a₂, zsmul_eq_mul]
      have hmul := congrArg (u * ·) hsum
      simp only [b₁, b₂, zsmul_eq_mul] at hmul
      calc
        (c b₁ : ZMod n) * 1 + (-(c b₂) : ℤ) * ((2 * s + 1 : ℕ) : ZMod n)
            = (c b₁ : ZMod n) * (u * (s : ZMod n)) +
                (c b₂ : ZMod n) * (u * ((s + 1 : ℕ) : ZMod n)) := by
          rw [hus, hus1]; push_cast; ring
        _ = u * ((c b₁ : ZMod n) * (s : ZMod n) +
                (c b₂ : ZMod n) * ((s + 1 : ℕ) : ZMod n)) := by ring
        _ = u * ((s : ZMod n) * g) := hmul
        _ = (u * (s : ZMod n)) * g := by ring
        _ = g := by rw [hus, one_mul]
  · rw [ZMod.card n, card_pair hne, delannoyBound_two_left]

/-- At `s = 2` and `n = 6 = 2 * s + 2`, `{1, 2 * s + 1} = {1, 5}` is not `2`-spanning in
`ZMod 6`, showing `{s, s + 1}` cannot be replaced by `{1, 2 * s + 1}` on `2 * s + 2 ≤ n`. -/
theorem not_isSpanning_zmod_six_one_five :
    ¬ IsSpanning (ZMod 6) 2 ({1, 5} : Finset (ZMod 6)) := by
  intro hspan
  obtain ⟨c, hc, hsum⟩ := hspan 3
  let A : Finset (ZMod 6) := {1, 5}
  let a₁ : A := ⟨1, by decide⟩
  let a₂ : A := ⟨5, by decide⟩
  have ha12 : a₁ ≠ a₂ := by decide
  have huniv : (Finset.univ : Finset A) = {a₁, a₂} := by
    ext ⟨x, hx⟩; simp only [A, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [a₁, a₂]
  rw [huniv, sum_pair ha12] at hc hsum
  set x : ℤ := c a₁
  set y : ℤ := c a₂
  have hxy : x.natAbs + y.natAbs ≤ 2 := hc
  have hdvd : ((6 : ℕ) : ℤ) ∣ x + 5 * y - 3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [a₁, a₂, zsmul_eq_mul] at hsum
    linear_combination hsum
  obtain ⟨q, hq⟩ := hdvd
  have hq' : x + 5 * y - 3 = 6 * q := by simpa using hq
  rcases (by omega : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2) with
    hy | hy | hy | hy | hy <;> omega

end CyclicMonotoneAndPerfect

end Papers.arxiv_2406_04011
