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

public import Papers.arxiv_2406_04011.Spanning

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independence Numbers of Subsets of Abelian Groups (`t ≤ 2` and General Bounds)

This module formalizes the foundational definitions and `t ≤ 2` results of Section 3
(`\label{t-independent}` through Proposition 7 at lines 288–292) of Béla Bajnok, *"The spanning
number and the independence number of a subset of an abelian group"* (`arXiv:2406.04011v1`):

1. **`t`-independent sets and independence numbers**: `IsIndependent`, `independenceNumber`
   ($\mathrm{ind}(A)$), and `maxIndependentSize` ($q(G, t)$).
2. **Exact values for small `t` and large `t`**: $q(G, 0) = |G|$, $q(G, t) = 0$ for $t \ge |G|$,
   $q(G, 1) = |G| - 1$, $2 q(G, 2) = |G| - |O(G, 2)| - 1$, and
   $q(\mathbb{Z}_n, 2) = \lfloor (n - 1)/2 \rfloor$.
3. **Quarter-to-half group-order bounds for `q(G, 2)`**: $q(G, 2) = 0$ if $G$ is an elementary
   abelian 2-group, and $\frac{1}{4}|G| \le q(G, 2) \le \frac{1}{2}|G|$ otherwise.

## Main declarations

* `Papers.«arxiv-2406.04011».IsIndependent`, `Papers.«arxiv-2406.04011».independenceNumber`,
  `Papers.«arxiv-2406.04011».maxIndependentSize`: $t$-independent sets, independence number, and
  maximum $t$-independent cardinality $q(G, t)$.
* `Papers.«arxiv-2406.04011».isIndependent_iff_forall_sum_eq`: multiset signed-sum
  characterization of $t$-independence.
* `Papers.«arxiv-2406.04011».maxIndependentSize_zero`,
  `Papers.«arxiv-2406.04011».maxIndependentSize_of_card_le`,
  `Papers.«arxiv-2406.04011».maxIndependentSize_one`,
  `Papers.«arxiv-2406.04011».two_mul_maxIndependentSize_two`,
  `Papers.«arxiv-2406.04011».maxIndependentSize_two`,
  `Papers.«arxiv-2406.04011».maxIndependentSize_zmod_two`,
  `Papers.«arxiv-2406.04011».maxIndependentSize_two_bounds`: exact values and bounds for $t \le 2$.

## Source correspondence

* Definition 6 (`\label{t-independent}`): `IsIndependent`, `independenceNumber`,
  `maxIndependentSize`, `isIndependent_iff_forall_sum_eq`.
* Equations (5)–(8) (`\label{ob}`, `\label{obs}`, `\label{q(Z,2)}`):
  `maxIndependentSize_zero`, `maxIndependentSize_of_card_le`, `maxIndependentSize_one`,
  `two_mul_maxIndependentSize_two`, `maxIndependentSize_two`, `maxIndependentSize_zmod_two`.
* Proposition 7 (lines 288–292): `maxIndependentSize_two_bounds`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2406_04011

section IndependenceDefs

/-- Helper: sum of a `ℕ`-valued function over a two-element subset is bounded by the total sum. -/
private lemma pair_le_sum {α : Type*} (f : α → ℕ) (s : Finset α) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    f x + f y ≤ ∑ i ∈ s, f i := by
  classical
  have hs : ({x, y} : Finset α) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  simpa [sum_pair hxy] using Finset.sum_le_sum_of_subset hs

/-- A finite subset `A` of an additive abelian group `G` is `t`-independent in `G` if the only
integer relation `∑ a ∈ A, c a • a = 0` with `∑ a ∈ A, |c a| ≤ t` is `c = 0`. -/
def IsIndependent (G : Type*) [AddCommGroup G] (t : ℕ) (A : Finset G) : Prop :=
  ∀ c : A → ℤ, ∑ a : A, c a • (a : G) = 0 → ∑ a : A, (c a).natAbs ≤ t → ∀ a : A, c a = 0

section

variable {G : Type*} [AddCommGroup G]

/-- Definitional unfolding of `IsIndependent`. -/
theorem isIndependent_def (t : ℕ) (A : Finset G) :
    IsIndependent G t A =
      (∀ c : A → ℤ, ∑ a : A, c a • (a : G) = 0 → ∑ a : A, (c a).natAbs ≤ t → ∀ a : A, c a = 0) :=
  rfl

/-- Logical characterization of `IsIndependent`. -/
@[grind =]
theorem isIndependent_iff {t : ℕ} {A : Finset G} :
    IsIndependent G t A ↔
      ∀ c : A → ℤ, ∑ a : A, c a • (a : G) = 0 → ∑ a : A, (c a).natAbs ≤ t → ∀ a : A, c a = 0 :=
  Iff.rfl

/-- A `t`-independent set is `t'`-independent whenever `t' ≤ t`. -/
theorem IsIndependent.anti {t t' : ℕ} {A : Finset G} (ht't : t' ≤ t) (hA : IsIndependent G t A) :
    IsIndependent G t' A := fun c hsum hc ↦ hA c hsum (hc.trans ht't)

/-- Every subset is `0`-independent. -/
theorem isIndependent_zero (A : Finset G) : IsIndependent G 0 A := fun _ _ hc a ↦
  Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans hc))

/-- The empty set is `t`-independent for every `t : ℕ`. -/
theorem isIndependent_empty (t : ℕ) : IsIndependent G t (∅ : Finset G) := fun _ _ _ a ↦
  isEmptyElim a

/-- Any subset of a `t`-independent set is `t`-independent. -/
theorem IsIndependent.subset {t : ℕ} {A B : Finset G} (hBA : B ⊆ A) (hA : IsIndependent G t A) :
    IsIndependent G t B := by
  classical
  intro c hsum hc b
  let c' : A → ℤ := fun a ↦ if ha : (a : G) ∈ B then c ⟨a, ha⟩ else 0
  let ι : B → A := fun x ↦ ⟨x.1, hBA x.2⟩
  let B' : Finset A := Finset.univ.filter fun a : A ↦ (a : G) ∈ B
  have hsum' : ∑ a : A, c' a • (a : G) = 0 := by
    have hsub : ∑ a ∈ B', c' a • (a : G) = ∑ a : A, c' a • (a : G) :=
      Finset.sum_subset (filter_subset _ _) fun a _ ha ↦ by
        simp only [B', mem_filter, mem_univ, true_and] at ha
        simp [c', ha]
    have hbij : ∑ x : B, c x • (x : G) = ∑ a ∈ B', c' a • (a : G) :=
      Finset.sum_bij (fun x _ ↦ ι x) (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, x.2⟩)
        (fun x₁ _ x₂ _ h12 ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h12))
        (fun a ha ↦ ⟨⟨a.1, (mem_filter.mp ha).2⟩, mem_univ _, Subtype.ext rfl⟩)
        (fun x _ ↦ by simp [c', ι, x.2])
    rw [← hsub, ← hbij, hsum]
  have hsum_abs : ∑ a : A, (c' a).natAbs = ∑ x : B, (c x).natAbs := by
    have hsub : ∑ a ∈ B', (c' a).natAbs = ∑ a : A, (c' a).natAbs :=
      Finset.sum_subset (filter_subset _ _) fun a _ ha ↦ by
        simp only [B', mem_filter, mem_univ, true_and] at ha
        simp [c', ha]
    have hbij : ∑ x : B, (c x).natAbs = ∑ a ∈ B', (c' a).natAbs :=
      Finset.sum_bij (fun x _ ↦ ι x) (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, x.2⟩)
        (fun x₁ _ x₂ _ h12 ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h12))
        (fun a ha ↦ ⟨⟨a.1, (mem_filter.mp ha).2⟩, mem_univ _, Subtype.ext rfl⟩)
        (fun x _ ↦ by simp [c', ι, x.2])
    rw [← hsub, ← hbij]
  have h0 := hA c' hsum' (hsum_abs.le.trans hc) ⟨b.1, hBA b.2⟩
  simpa [c', b.2] using h0

/-- A `1`-independent set cannot contain `0`. -/
theorem IsIndependent.zero_notMem {t : ℕ} {A : Finset G} (ht : 1 ≤ t) (hA : IsIndependent G t A) :
    (0 : G) ∉ A := by
  classical
  intro h0
  let a₀ : A := ⟨0, h0⟩
  let c : A → ℤ := fun a ↦ if a = a₀ then 1 else 0
  have hsum : ∑ a : A, c a • (a : G) = 0 := by
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [c, ha])
      (fun hm ↦ False.elim (hm (mem_univ a₀)))]
    simp [c, a₀]
  have hc : ∑ a : A, (c a).natAbs ≤ t := by
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [c, ha])
      (fun hm ↦ False.elim (hm (mem_univ a₀)))]
    simpa [c] using ht
  have := hA c hsum hc a₀
  simp [c] at this

/-- No nonempty subset of a finite abelian group `G` is `|G|`-independent. -/
theorem not_isIndependent_card [Fintype G] {A : Finset G} (hA : A.Nonempty) :
    ¬ IsIndependent G (Fintype.card G) A := by
  classical
  intro hind
  obtain ⟨a₀, ha₀⟩ := hA
  let n := Fintype.card G
  let f : Fin (n + 1) → G := fun i ↦ (i.1 : ℕ) • a₀
  have hlt : Fintype.card G < Fintype.card (Fin (n + 1)) := by simp [n]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hpair : ∃ i' j' : Fin (n + 1), i'.1 < j'.1 ∧ f i' = f j' := by
    rcases Nat.lt_trichotomy i.1 j.1 with h1 | h2 | h3
    · exact ⟨i, j, h1, heq⟩
    · exact False.elim (hij (Fin.ext h2))
    · exact ⟨j, i, h3, heq.symm⟩
  obtain ⟨i', j', hlt_ij, heq'⟩ := hpair
  let d : ℕ := j'.1 - i'.1
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ n := by omega
  have hd_smul : (d : ℤ) • a₀ = 0 := by
    rw [natCast_zsmul]
    have hadd : (d + i'.1) • a₀ = j'.1 • a₀ := by
      rw [show d + i'.1 = j'.1 by omega]
    rw [add_nsmul] at hadd
    have hi_eq : i'.1 • a₀ = j'.1 • a₀ := heq'
    rw [hi_eq] at hadd
    calc
      d • a₀ = d • a₀ + j'.1 • a₀ - j'.1 • a₀ := (add_sub_cancel_right _ _).symm
      _ = j'.1 • a₀ - j'.1 • a₀ := by rw [hadd]
      _ = 0 := sub_self _
  let a₀' : A := ⟨a₀, ha₀⟩
  let c : A → ℤ := fun a ↦ if a = a₀' then (d : ℤ) else 0
  have hsum : ∑ a : A, c a • (a : G) = 0 := by
    rw [Finset.sum_eq_single a₀' (fun a _ ha ↦ by simp [c, ha])
      (fun hm ↦ False.elim (hm (mem_univ a₀')))]
    simpa [c, a₀'] using hd_smul
  have hc : ∑ a : A, (c a).natAbs ≤ n := by
    rw [Finset.sum_eq_single a₀' (fun a _ ha ↦ by simp [c, ha])
      (fun hm ↦ False.elim (hm (mem_univ a₀')))]
    simpa [c] using hd_le
  have := hind c hsum hc a₀'
  simp only [c, ↓reduceIte, Int.natCast_eq_zero] at this
  omega

/-- Equivalence between `t`-independence via integer coefficients and uniqueness of
multiset sums: for any `h + k ≤ t`, two sums of `h` and `k` (not necessarily distinct)
elements of `A` coincide only when `h = k` and the tuples agree up to permutation. -/
theorem isIndependent_iff_forall_sum_eq {t : ℕ} {A : Finset G} :
    IsIndependent G t A ↔
      ∀ h k : ℕ, h + k ≤ t → ∀ u : Fin h → A, ∀ v : Fin k → A,
        ∑ i, (u i : G) = ∑ j, (v j : G) →
          h = k ∧ ∃ e : Fin h ≃ Fin k, ∀ i, u i = v (e i) := by
  classical
  refine ⟨fun hA h k hhk u v heq ↦ ?_, fun hsum c hsum0 hc a ↦ ?_⟩
  · let c : A → ℤ := fun a ↦
      (#(univ.filter fun i : Fin h ↦ u i = a) : ℤ) - (#(univ.filter fun j : Fin k ↦ v j = a) : ℤ)
    have hc_sum : ∑ a : A, c a • (a : G) = 0 := by
      have hu : ∑ a : A, (#(univ.filter fun i : Fin h ↦ u i = a) : ℤ) • (a : G) =
          ∑ i : Fin h, (u i : G) := by
        rw [← sum_fiberwise_of_maps_to (t := univ) (g := u) (fun _ _ ↦ mem_univ _)]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_congr rfl (fun i hi ↦ by rw [(mem_filter.mp hi).2]), sum_const, natCast_zsmul]
      have hv : ∑ a : A, (#(univ.filter fun j : Fin k ↦ v j = a) : ℤ) • (a : G) =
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
        _ = 0 := by rw [hu, hv, heq, sub_self]
    have hc_norm : ∑ a : A, (c a).natAbs ≤ t := by
      have habs (a : A) : (c a).natAbs ≤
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
        _ ≤ t := hhk
    have hc0 := hA c hc_sum hc_norm
    have hcnt : ∀ a : A,
        #(univ.filter fun i : Fin h ↦ u i = a) = #(univ.filter fun j : Fin k ↦ v j = a) := by
      intro a
      have ha0 := hc0 a
      dsimp [c] at ha0
      omega
    have hhk_eq : h = k := by
      have hu' : ∑ a : A, #(univ.filter fun i : Fin h ↦ u i = a) = h := by
        have := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin h)))
          (t := (univ : Finset A)) (f := u) (fun _ _ ↦ mem_univ _)).symm
        simpa using this
      have hv' : ∑ a : A, #(univ.filter fun j : Fin k ↦ v j = a) = k := by
        have := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
          (t := (univ : Finset A)) (f := v) (fun _ _ ↦ mem_univ _)).symm
        simpa using this
      rw [← hu', ← hv']
      exact sum_congr rfl fun a _ ↦ hcnt a
    refine ⟨hhk_eq, ?_⟩
    have hfib : ∀ a : A,
        Nonempty ({i : Fin h // u i = a} ≃ {j : Fin k // v j = a}) := fun a ↦ by
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simpa [Fintype.card_subtype] using hcnt a
    let eFib : ∀ a : A, {i : Fin h // u i = a} ≃ {j : Fin k // v j = a} :=
      fun a ↦ Classical.choice (hfib a)
    let e : Fin h ≃ Fin k :=
      (Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight eFib).trans
        (Equiv.sigmaFiberEquiv v))
    refine ⟨e, fun i ↦ ?_⟩
    dsimp [e]
    exact ((eFib _ _).2).symm
  · let posPart (x : A) : ℕ := (c x).toNat
    let negPart (x : A) : ℕ := (-c x).toNat
    have hparts (x : A) : (posPart x : ℤ) - (negPart x : ℤ) = c x ∧
        posPart x + negPart x = (c x).natAbs := by
      dsimp [posPart, negPart]
      omega
    let h := ∑ x : A, posPart x
    let k := ∑ x : A, negPart x
    have hhk : h + k ≤ t := by
      calc
        h + k = ∑ x : A, (posPart x + negPart x) := (Finset.sum_add_distrib).symm
        _ = ∑ x : A, (c x).natAbs := sum_congr rfl fun x _ ↦ (hparts x).2
        _ ≤ t := hc
    let T1 := Σ x : A, Fin (posPart x)
    let T2 := Σ x : A, Fin (negPart x)
    have hcard1 : Fintype.card T1 = h := by simp [T1, h]
    have hcard2 : Fintype.card T2 = k := by simp [T2, k]
    let e1 : Fin h ≃ T1 := (Fintype.equivFinOfCardEq hcard1).symm
    let e2 : Fin k ≃ T2 := (Fintype.equivFinOfCardEq hcard2).symm
    let u : Fin h → A := fun i ↦ (e1 i).1
    let v : Fin k → A := fun j ↦ (e2 j).1
    have hu_cnt : ∀ x : A, #(univ.filter fun i : Fin h ↦ u i = x) = posPart x := by
      intro x
      symm
      rw [← Fintype.card_fin (posPart x), ← card_univ (α := Fin (posPart x))]
      refine Finset.card_bij (fun r _ ↦ e1.symm ⟨x, r⟩)
        (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, by simp [u]⟩)
        (fun r₁ _ r₂ _ h12 ↦ ?_) (fun i hi ↦ ?_)
      · have hsig : (⟨x, r₁⟩ : T1) = ⟨x, r₂⟩ := e1.symm.injective h12
        simpa using hsig
      · have hi' : (e1 i).1 = x := (mem_filter.mp hi).2
        rcases hri : e1 i with ⟨y, r⟩
        have hyx : y = x := by rw [← hi', hri]
        subst hyx
        refine ⟨r, mem_univ _, ?_⟩
        rw [← hri, e1.symm_apply_apply]
    have hv_cnt : ∀ x : A, #(univ.filter fun j : Fin k ↦ v j = x) = negPart x := by
      intro x
      symm
      rw [← Fintype.card_fin (negPart x), ← card_univ (α := Fin (negPart x))]
      refine Finset.card_bij (fun r _ ↦ e2.symm ⟨x, r⟩)
        (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, by simp [v]⟩)
        (fun r₁ _ r₂ _ h12 ↦ ?_) (fun j hj ↦ ?_)
      · have hsig : (⟨x, r₁⟩ : T2) = ⟨x, r₂⟩ := e2.symm.injective h12
        simpa using hsig
      · have hj' : (e2 j).1 = x := (mem_filter.mp hj).2
        rcases hrj : e2 j with ⟨y, r⟩
        have hyx : y = x := by rw [← hj', hrj]
        subst hyx
        refine ⟨r, mem_univ _, ?_⟩
        rw [← hrj, e2.symm_apply_apply]
    have hsum_u : ∑ i : Fin h, (u i : G) = ∑ x : A, (posPart x : ℤ) • (x : G) := by
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := u) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_congr rfl (fun i hi ↦ by rw [(mem_filter.mp hi).2]), sum_const, hu_cnt x,
        natCast_zsmul]
    have hsum_v : ∑ j : Fin k, (v j : G) = ∑ x : A, (negPart x : ℤ) • (x : G) := by
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := v) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_congr rfl (fun j hj ↦ by rw [(mem_filter.mp hj).2]), sum_const, hv_cnt x,
        natCast_zsmul]
    have huv_sum : ∑ i : Fin h, (u i : G) = ∑ j : Fin k, (v j : G) := by
      apply sub_eq_zero.mp
      calc
        (∑ i : Fin h, (u i : G)) - ∑ j : Fin k, (v j : G) =
            (∑ x : A, (posPart x : ℤ) • (x : G)) - ∑ x : A, (negPart x : ℤ) • (x : G) := by
          rw [hsum_u, hsum_v]
        _ = ∑ x : A, ((posPart x : ℤ) - (negPart x : ℤ)) • (x : G) := by
          rw [← Finset.sum_sub_distrib]
          refine sum_congr rfl fun x _ ↦ (sub_smul _ _ _).symm
        _ = ∑ x : A, c x • (x : G) := sum_congr rfl fun x _ ↦ by rw [(hparts x).1]
        _ = 0 := hsum0
    obtain ⟨_, e, he⟩ := hsum h k hhk u v huv_sum
    have hcnt_eq : #(univ.filter fun i : Fin h ↦ u i = a) =
        #(univ.filter fun j : Fin k ↦ v j = a) := by
      refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h12 ↦ e.injective h12) (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        rw [← he i, hi]
      · simp only [mem_filter, mem_univ, true_and] at hj ⊢
        rw [he (e.symm j), e.apply_symm_apply, hj]
    rw [hu_cnt a, hv_cnt a] at hcnt_eq
    have ha_part := (hparts a).1
    omega

end

/-- The independence number `independenceNumber G A` is the largest `t : ℕ` for which `A` is
`t`-independent in `G` (defaulting to `0` on `∅`, which is `t`-independent for all `t`). -/
noncomputable def independenceNumber (G : Type*) [AddCommGroup G] (A : Finset G) : ℕ :=
  sSup {t : ℕ | IsIndependent G t A}

section

variable {G : Type*} [AddCommGroup G]

/-- The independence number of the empty set defaults to `0` (as `{t | True}` is unbounded). -/
@[simp]
theorem independenceNumber_empty :
    independenceNumber G (∅ : Finset G) = 0 := by
  have huniv : {t : ℕ | IsIndependent G t (∅ : Finset G)} = Set.univ := by
    ext t
    simp [isIndependent_empty]
  simp [independenceNumber, huniv]

/-- Any set with positive independence number `1 ≤ independenceNumber G A` is nonempty. -/
theorem nonempty_of_one_le_independenceNumber {A : Finset G}
    (h : 1 ≤ independenceNumber G A) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp at h
  · exact hne

/-- For any nonempty `A : Finset G`, `{t | IsIndependent G t A}` is bounded above by `|G| - 1`. -/
theorem bddAbove_isIndependent [Finite G] {A : Finset G} (hA : A.Nonempty) :
    BddAbove {t : ℕ | IsIndependent G t A} := by
  cases nonempty_fintype G
  refine ⟨Fintype.card G - 1, fun t ht ↦ ?_⟩
  by_contra hgt
  have hge : Fintype.card G ≤ t := by omega
  exact not_isIndependent_card hA (ht.anti hge)

/-- Any nonempty subset `A` is `(independenceNumber G A)`-independent. -/
theorem independenceNumber_spec [Finite G] {A : Finset G} (hA : A.Nonempty) :
    IsIndependent G (independenceNumber G A) A :=
  Nat.sSup_mem ⟨0, isIndependent_zero A⟩ (bddAbove_isIndependent hA)

/-- If `A` is nonempty and `t`-independent, then `t ≤ independenceNumber G A`. -/
theorem le_independenceNumber [Finite G] {A : Finset G} (hA : A.Nonempty) {t : ℕ}
    (ht : IsIndependent G t A) : t ≤ independenceNumber G A :=
  le_csSup (bddAbove_isIndependent hA) ht

/-- For nonempty `A`, `independenceNumber G A ≤ Fintype.card G - 1`. -/
theorem independenceNumber_le_card_sub_one [Fintype G] {A : Finset G} (hA : A.Nonempty) :
    independenceNumber G A ≤ Fintype.card G - 1 :=
  csSup_le ⟨0, isIndependent_zero A⟩ fun t ht ↦ by
    by_contra hgt
    exact not_isIndependent_card hA (ht.anti (by omega))

/-- For nonempty `A`, `independenceNumber G A = t` iff `A` is `t`-independent and not
`(t + 1)`-independent. -/
theorem independenceNumber_eq_iff [Finite G] {A : Finset G} (hA : A.Nonempty) (t : ℕ) :
    independenceNumber G A = t ↔ IsIndependent G t A ∧ ¬ IsIndependent G (t + 1) A := by
  refine ⟨fun h ↦ ⟨h ▸ independenceNumber_spec hA, fun h1 ↦ ?_⟩, fun ⟨ht, hnt⟩ ↦ ?_⟩
  · have hle := le_independenceNumber hA h1
    omega
  · apply le_antisymm
    · refine csSup_le ⟨0, isIndependent_zero A⟩ fun s hs ↦ ?_
      by_contra hgt
      exact hnt (hs.anti (by omega))
    · exact le_independenceNumber hA ht

/-- For nonempty `A`, `independenceNumber G A = 0 ↔ (0 : G) ∈ A`. -/
theorem independenceNumber_eq_zero_iff [Finite G] {A : Finset G} (hA : A.Nonempty) :
    independenceNumber G A = 0 ↔ (0 : G) ∈ A := by
  classical
  refine ⟨fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · by_contra hnot
    have h1 : IsIndependent G 1 A := by
      intro c hsum hc a
      by_cases hall : ∀ b : A, c b = 0
      · exact hall a
      · push Not at hall
        obtain ⟨b₀, hb₀⟩ := hall
        have hb₀_abs : (c b₀).natAbs = 1 := by
          have h1 := Int.natAbs_pos.mpr hb₀
          have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ b₀)).trans hc
          omega
        have hothers : ∀ b : A, b ≠ b₀ → c b = 0 := fun b hb ↦ by
          by_contra hne
          have h1 := Int.natAbs_pos.mpr hne
          have hpair := pair_le_sum (fun x : A ↦ (c x).natAbs) univ (mem_univ b₀) (mem_univ b)
            hb.symm
          omega
        have hb₀_smul : c b₀ • (b₀ : G) = 0 := by
          rw [← hsum, Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [hothers b hb])
            (fun hm ↦ False.elim (hm (mem_univ b₀)))]
        have hb₀_zero : (b₀ : G) = 0 := by
          rcases (show c b₀ = 1 ∨ c b₀ = -1 by omega) with hpos | hneg
          · simpa [hpos] using hb₀_smul
          · have : -(b₀ : G) = 0 := by simpa [hneg] using hb₀_smul
            exact neg_eq_zero.mp this
        exact False.elim (hnot (hb₀_zero ▸ b₀.2))
    have := le_independenceNumber hA h1
    omega
  · apply Nat.eq_zero_of_le_zero
    by_contra hpos
    have hge1 : 1 ≤ independenceNumber G A := by omega
    exact ((independenceNumber_spec hA).anti hge1).zero_notMem le_rfl hmem

end

/-- The maximum cardinality `q(G, t)` of a `t`-independent subset of an abelian group `G`. -/
noncomputable def maxIndependentSize (G : Type*) [AddCommGroup G] (t : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset G, #A = m ∧ IsIndependent G t A}

section

variable {G : Type*} [AddCommGroup G]

/-- `{m | ∃ A : Finset G, #A = m ∧ IsIndependent G t A}` is bounded above by group cardinality. -/
theorem bddAbove_maxIndependentSize [Finite G] (t : ℕ) :
    BddAbove {m : ℕ | ∃ A : Finset G, #A = m ∧ IsIndependent G t A} := by
  cases nonempty_fintype G
  exact ⟨Fintype.card G, fun _ ⟨A, hcard, _⟩ ↦ hcard ▸ Finset.card_le_univ A⟩

/-- There exists a `t`-independent subset of `G` of cardinality `maxIndependentSize G t`. -/
theorem maxIndependentSize_spec [Finite G] (t : ℕ) :
    ∃ A : Finset G, #A = maxIndependentSize G t ∧ IsIndependent G t A :=
  show maxIndependentSize G t ∈ {m : ℕ | ∃ A : Finset G, #A = m ∧ IsIndependent G t A} from
    Nat.sSup_mem ⟨0, ∅, rfl, isIndependent_empty t⟩ (bddAbove_maxIndependentSize t)

/-- Any `t`-independent subset `A` satisfies `#A ≤ maxIndependentSize G t`. -/
theorem le_maxIndependentSize [Finite G] {t : ℕ} {A : Finset G} (hA : IsIndependent G t A) :
    #A ≤ maxIndependentSize G t :=
  le_csSup (bddAbove_maxIndependentSize t) ⟨A, rfl, hA⟩

/-- If every `t`-independent subset of `G` has cardinality at most `k`, then
`maxIndependentSize G t ≤ k`. -/
theorem maxIndependentSize_le {t k : ℕ}
    (hk : ∀ A : Finset G, IsIndependent G t A → #A ≤ k) :
    maxIndependentSize G t ≤ k :=
  csSup_le ⟨0, ∅, rfl, isIndependent_empty t⟩ fun _ ⟨A, hcard, hA⟩ ↦ hcard ▸ hk A hA

end

end IndependenceDefs

section SmallTAndOrderTwo

/-- `q(G, 0) = |G|`. -/
theorem maxIndependentSize_zero (G : Type*) [AddCommGroup G] [Fintype G] :
    maxIndependentSize G 0 = Fintype.card G :=
  le_antisymm (maxIndependentSize_le fun A _ ↦ Finset.card_le_univ A)
    (by simpa using le_maxIndependentSize (isIndependent_zero (Finset.univ : Finset G)))

/-- If `|G| ≤ t`, then `q(G, t) = 0`. -/
theorem maxIndependentSize_of_card_le {G : Type*} [AddCommGroup G] [Fintype G] {t : ℕ}
    (ht : Fintype.card G ≤ t) :
    maxIndependentSize G t = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine maxIndependentSize_le fun A hA ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact False.elim (not_isIndependent_card hne (hA.anti ht))

/-- `q(G, 1) = |G| - 1`. -/
theorem maxIndependentSize_one (G : Type*) [AddCommGroup G] [Fintype G] :
    maxIndependentSize G 1 = Fintype.card G - 1 := by
  classical
  apply le_antisymm
  · refine maxIndependentSize_le fun A hA ↦ ?_
    have hsub : A ⊆ Finset.univ.erase (0 : G) := fun a ha ↦
      mem_erase.mpr ⟨fun h ↦ hA.zero_notMem le_rfl (h ▸ ha), mem_univ _⟩
    simpa [card_erase_of_mem (mem_univ (0 : G))] using card_le_card hsub
  · let A := Finset.univ.erase (0 : G)
    have hA : IsIndependent G 1 A := by
      intro c hsum hc a
      by_cases hall : ∀ b : A, c b = 0
      · exact hall a
      · push Not at hall
        obtain ⟨b₀, hb₀⟩ := hall
        have hb₀_abs : (c b₀).natAbs = 1 := by
          have h1 := Int.natAbs_pos.mpr hb₀
          have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ b₀)).trans hc
          omega
        have hothers : ∀ b : A, b ≠ b₀ → c b = 0 := fun b hb ↦ by
          by_contra hne
          have h1 := Int.natAbs_pos.mpr hne
          have hpair := pair_le_sum (fun x : A ↦ (c x).natAbs) univ (mem_univ b₀) (mem_univ b)
            hb.symm
          omega
        have hb₀_smul : c b₀ • (b₀ : G) = 0 := by
          rw [← hsum, Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [hothers b hb])
            (fun hm ↦ False.elim (hm (mem_univ b₀)))]
        have hb₀_zero : (b₀ : G) = 0 := by
          rcases (show c b₀ = 1 ∨ c b₀ = -1 by omega) with hpos | hneg
          · simpa [hpos] using hb₀_smul
          · have : -(b₀ : G) = 0 := by simpa [hneg] using hb₀_smul
            exact neg_eq_zero.mp this
        exact False.elim ((mem_erase.mp b₀.2).1 hb₀_zero)
    simpa [A, card_erase_of_mem (mem_univ (0 : G))] using le_maxIndependentSize hA

/-- Characterization of `2`-independent subsets of an abelian group `G`: `0 ∉ A`, `A` contains no
element of order `2`, and `A` and `-A` are disjoint. -/
theorem isIndependent_two_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} :
    IsIndependent G 2 A ↔
      (0 : G) ∉ A ∧ (∀ a ∈ A, (2 : ℕ) • a ≠ 0) ∧ Disjoint A (A.image Neg.neg) := by
  refine ⟨fun hA ↦ ?_, fun ⟨h0, hord2, hdisj⟩ ↦ ?_⟩
  · have h0 : (0 : G) ∉ A := hA.zero_notMem (by omega)
    have hord2 : ∀ a ∈ A, (2 : ℕ) • a ≠ 0 := fun a ha h2a ↦ by
      let a' : A := ⟨a, ha⟩
      let c : A → ℤ := fun x ↦ if x = a' then 2 else 0
      have hsum : ∑ x : A, c x • (x : G) = 0 := by
        rw [Finset.sum_eq_single a' (fun x _ hx ↦ by simp [c, hx])
          (fun hm ↦ False.elim (hm (mem_univ a')))]
        simp only [c, ↓reduceIte, two_zsmul, ← two_nsmul]
        exact h2a
      have hc : ∑ x : A, (c x).natAbs ≤ 2 := by
        rw [Finset.sum_eq_single a' (fun x _ hx ↦ by simp [c, hx])
          (fun hm ↦ False.elim (hm (mem_univ a')))]
        simp [c]
      have := hA c hsum hc a'
      simp [c] at this
    refine ⟨h0, hord2, ?_⟩
    rw [disjoint_left]
    intro a ha hneg
    obtain ⟨b, hb, hba⟩ := mem_image.mp hneg
    have hab_ne : a ≠ b := fun h ↦ by
      subst h
      apply hord2 a ha
      rw [two_nsmul]
      exact eq_neg_iff_add_eq_zero.mp hba.symm
    let a' : A := ⟨a, ha⟩
    let b' : A := ⟨b, hb⟩
    have ha'b' : a' ≠ b' := fun h ↦ hab_ne (congrArg Subtype.val h)
    let c : A → ℤ := fun x ↦ if x = a' ∨ x = b' then 1 else 0
    have hsum : ∑ x : A, c x • (x : G) = 0 := by
      have hpair : ∑ x ∈ ({a', b'} : Finset A), c x • (x : G) = ∑ x : A, c x • (x : G) := by
        refine Finset.sum_subset (subset_univ _) fun x _ hx ↦ ?_
        simp only [mem_insert, mem_singleton, not_or] at hx
        simp [c, hx.1, hx.2]
      rw [← hpair, sum_pair ha'b']
      simp only [c, true_or, ↓reduceIte, or_true, one_smul, a', b']
      rw [← hba]
      exact neg_add_cancel b
    have hc : ∑ x : A, (c x).natAbs ≤ 2 := by
      have hpair : ∑ x ∈ ({a', b'} : Finset A), (c x).natAbs = ∑ x : A, (c x).natAbs := by
        refine Finset.sum_subset (subset_univ _) fun x _ hx ↦ ?_
        simp only [mem_insert, mem_singleton, not_or] at hx
        simp [c, hx.1, hx.2]
      rw [← hpair, sum_pair ha'b']
      simp [c]
    have := hA c hsum hc a'
    simp [c] at this
  · intro c hsum hc
    have hzero : ∀ x : A, c x = 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨x₀, hx₀⟩ := hall
      have hx₀_abs : 1 ≤ (c x₀).natAbs := Int.natAbs_pos.mpr hx₀
      have hx₀_le2 : (c x₀).natAbs ≤ 2 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ x₀)).trans hc
      by_cases hex2 : ∃ x₁ : A, x₁ ≠ x₀ ∧ c x₁ ≠ 0
      · obtain ⟨x₁, hx₁_ne, hx₁⟩ := hex2
        have hx₁_abs : 1 ≤ (c x₁).natAbs := Int.natAbs_pos.mpr hx₁
        have hpair_le : (c x₀).natAbs + (c x₁).natAbs ≤ ∑ x : A, (c x).natAbs :=
          pair_le_sum (fun x : A ↦ (c x).natAbs) univ (mem_univ x₀) (mem_univ x₁) hx₁_ne.symm
        have hx₀_eq1 : (c x₀).natAbs = 1 := by omega
        have hx₁_eq1 : (c x₁).natAbs = 1 := by omega
        have hothers : ∀ x : A, x ≠ x₀ → x ≠ x₁ → c x = 0 := by
          intro x h0' h1'
          by_contra hne
          have h1 := Int.natAbs_pos.mpr hne
          have hs : ({x₀, x₁, x} : Finset A) ⊆ univ := subset_univ _
          have hle := Finset.sum_le_sum_of_subset hs (f := fun y : A ↦ (c y).natAbs)
          have hx₀_not : x₀ ∉ ({x₁, x} : Finset A) := by simp [hx₁_ne.symm, h0'.symm]
          have hx₁_not : x₁ ∉ ({x} : Finset A) := by simp [h1'.symm]
          rw [sum_insert hx₀_not, sum_insert hx₁_not, sum_singleton] at hle
          omega
        have hpair_sum : c x₀ • (x₀ : G) + c x₁ • (x₁ : G) = 0 := by
          have hsub : ∑ x ∈ ({x₀, x₁} : Finset A), c x • (x : G) = ∑ x : A, c x • (x : G) := by
            refine Finset.sum_subset (subset_univ _) fun x _ hx ↦ ?_
            simp only [mem_insert, mem_singleton, not_or] at hx
            rw [hothers x hx.1 hx.2, zero_smul]
          rw [← hsub, sum_pair hx₁_ne.symm] at hsum
          exact hsum
        rcases (show c x₀ = 1 ∨ c x₀ = -1 by omega) with h0p | h0n <;>
          rcases (show c x₁ = 1 ∨ c x₁ = -1 by omega) with h1p | h1n
        · rw [h0p, h1p, one_smul, one_smul] at hpair_sum
          have : -(x₀ : G) = (x₁ : G) := neg_eq_iff_add_eq_zero.mpr hpair_sum
          exact disjoint_left.mp hdisj x₁.2 (mem_image.mpr ⟨x₀.1, x₀.2, this⟩)
        · rw [h0p, h1n, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hpair_sum
          exact hx₁_ne.symm (Subtype.ext hpair_sum)
        · rw [h0n, h1p, neg_one_smul, one_smul, neg_add_eq_zero] at hpair_sum
          exact hx₁_ne.symm (Subtype.ext hpair_sum)
        · rw [h0n, h1n, neg_one_smul, neg_one_smul, ← neg_add, neg_eq_zero] at hpair_sum
          have : -(x₀ : G) = (x₁ : G) := neg_eq_iff_add_eq_zero.mpr hpair_sum
          exact disjoint_left.mp hdisj x₁.2 (mem_image.mpr ⟨x₀.1, x₀.2, this⟩)
      · push Not at hex2
        have hx₀_sum : c x₀ • (x₀ : G) = 0 := by
          rw [← hsum, Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [hex2 x hx])
            (fun hm ↦ False.elim (hm (mem_univ x₀)))]
        rcases (show (c x₀).natAbs = 1 ∨ (c x₀).natAbs = 2 by omega) with h1 | h2
        · have hx₀_zero : (x₀ : G) = 0 := by
            rcases (show c x₀ = 1 ∨ c x₀ = -1 by omega) with hp | hn
            · simpa [hp] using hx₀_sum
            · have : -(x₀ : G) = 0 := by simpa [hn] using hx₀_sum
              exact neg_eq_zero.mp this
          exact h0 (hx₀_zero ▸ x₀.2)
        · apply hord2 x₀.1 x₀.2
          rcases (show c x₀ = 2 ∨ c x₀ = -2 by omega) with hp | hn
          · simpa [hp, two_nsmul, two_zsmul] using hx₀_sum
          · have : -((2 : ℕ) • (x₀ : G)) = 0 := by
              simpa [hn, two_nsmul, two_zsmul] using hx₀_sum
            exact neg_eq_zero.mp this
    exact hzero

/-- Exact formula `2 * q(G, 2) = |G| - |O(G, 2)| - 1` for any finite abelian group `G`. -/
theorem two_mul_maxIndependentSize_two (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    2 * maxIndependentSize G 2 = Fintype.card G - #(orderTwoSet G) - 1 := by
  let R := (Finset.univ.erase (0 : G)) \ orderTwoSet G
  have hO2_sub_u : orderTwoSet G ⊆ Finset.univ.erase (0 : G) := fun g hg ↦
    mem_erase.mpr ⟨(mem_orderTwoSet.mp hg).1, mem_univ _⟩
  have hR_card : #R = Fintype.card G - 1 - #(orderTwoSet G) := by
    rw [card_sdiff_of_subset hO2_sub_u, card_erase_of_mem (mem_univ (0 : G)), card_univ]
  have hupper : ∀ A : Finset G, IsIndependent G 2 A → 2 * #A ≤ #R := by
    intro A hA
    rw [isIndependent_two_iff] at hA
    obtain ⟨h0, hord2, hdisj⟩ := hA
    have hA_sub : A ⊆ R := by
      intro a ha
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h ↦ h0 (h ▸ ha), mem_univ _⟩, ?_⟩
      simp [hord2 a ha]
    have hneg_sub : A.image Neg.neg ⊆ R := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      have haR := hA_sub ha
      simp only [R, mem_sdiff, mem_erase, mem_univ, and_true, mem_orderTwoSet, not_and] at haR ⊢
      have hnot2 : ¬(2 : ℕ) • a = 0 := haR.2 haR.1
      refine ⟨neg_ne_zero.mpr haR.1, fun _ h2 ↦ hnot2 ?_⟩
      rw [two_nsmul, ← neg_add, neg_eq_zero, ← two_nsmul] at h2
      exact h2
    have hunion_sub : A ∪ A.image Neg.neg ⊆ R := union_subset hA_sub hneg_sub
    have hcard_neg : #(A.image Neg.neg) = #A :=
      card_image_of_injective A neg_injective
    have hcard_le := card_le_card hunion_sub
    rw [card_union_of_disjoint hdisj, hcard_neg] at hcard_le
    omega
  have hR_neg : ∀ g ∈ R, -g ∈ R ∧ -g ≠ g := by
    intro g hg
    simp only [R, mem_sdiff, mem_erase, mem_univ, and_true, mem_orderTwoSet, not_and] at hg
    have hneg0 : -g ≠ 0 := neg_ne_zero.mpr hg.1
    have hnot2 : ¬(2 : ℕ) • g = 0 := hg.2 hg.1
    have h2neg : (2 : ℕ) • (-g) ≠ 0 := by
      intro h0
      apply hnot2
      rw [two_nsmul, ← neg_add, neg_eq_zero, ← two_nsmul] at h0
      exact h0
    have hne : -g ≠ g := fun h ↦ by
      apply hnot2
      rw [two_nsmul]
      nth_rw 1 [← h]
      exact neg_add_cancel g
    exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hneg0, mem_univ _⟩, by
      simp [hneg0, hnot2]⟩, hne⟩
  have hex_half : ∀ R0 : Finset G, R0 ⊆ R → (∀ g ∈ R0, -g ∈ R0) →
      ∃ S : Finset G, S ⊆ R0 ∧ Disjoint S (S.image Neg.neg) ∧ 2 * #S = #R0 := by
    intro R0
    induction R0 using Finset.strongInduction with
    | H R0 ih =>
      intro hsub hR0_neg
      rcases R0.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨∅, Subset.rfl, disjoint_empty_left _, rfl⟩
      · have hx_prop := hR_neg x (hsub hx)
        let R' := (R0.erase x).erase (-x)
        have hR'_sub : R' ⊂ R0 := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨(erase_subset _ _).trans (erase_subset _ _), fun heq ↦ ?_⟩
          have : x ∈ R' := heq ▸ hx
          exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
        have hR'_neg : ∀ g ∈ R', -g ∈ R' := by
          intro g hg
          simp only [R', mem_erase] at hg ⊢
          refine ⟨fun h1 ↦ hg.2.1 (neg_inj.mp h1), fun h2 ↦ hg.1 ?_, hR0_neg g hg.2.2⟩
          rw [← neg_neg g, h2]
        obtain ⟨S', hS'_sub, hS'_disj, hS'_card⟩ :=
          ih R' hR'_sub (hR'_sub.subset.trans hsub) hR'_neg
        refine ⟨insert x S', insert_subset hx (hS'_sub.trans hR'_sub.subset), ?_, ?_⟩
        · rw [image_insert, disjoint_insert_left, disjoint_insert_right]
          refine ⟨?_, ?_, hS'_disj⟩
          · simp only [mem_insert, mem_image, not_or, not_exists, not_and]
            refine ⟨hx_prop.2.symm, fun y hy hxy ↦ ?_⟩
            have hyR' := hS'_sub hy
            have : y = -x := by
              rw [← neg_neg y, hxy]
            exact (mem_erase.mp hyR').1 this
          · intro hnxS'
            exact (mem_erase.mp (hS'_sub hnxS')).1 rfl
        · have hx_not_S' : x ∉ S' := fun h ↦
            (mem_erase.mp (mem_erase.mp (hS'_sub h)).2).1 rfl
          have hnx_in : -x ∈ R0.erase x := mem_erase.mpr ⟨hx_prop.2, hR0_neg x hx⟩
          have he1 : #(R0.erase x) + 1 = #R0 := card_erase_add_one hx
          have he2 : #R' + 1 = #(R0.erase x) := card_erase_add_one hnx_in
          calc
            2 * #(insert x S') = 2 * (#S' + 1) := by rw [card_insert_of_notMem hx_not_S']
            _ = 2 * #S' + 2 := by ring
            _ = #R' + 2 := by rw [hS'_card]
            _ = #R0 := by omega
  obtain ⟨S, hS_sub, hS_disj, hS_card⟩ :=
    hex_half R Subset.rfl (fun g hg ↦ (hR_neg g hg).1)
  have hS_ind : IsIndependent G 2 S := by
    rw [isIndependent_two_iff]
    refine ⟨fun h0 ↦ (mem_erase.mp (mem_sdiff.mp (hS_sub h0)).1).1 rfl, fun a ha h2 ↦ ?_, hS_disj⟩
    have haR := mem_sdiff.mp (hS_sub ha)
    exact haR.2 (mem_orderTwoSet.mpr ⟨(mem_erase.mp haR.1).1, h2⟩)
  have hge : #S ≤ maxIndependentSize G 2 := le_maxIndependentSize hS_ind
  obtain ⟨Amax, hAmax_card, hAmax_ind⟩ := maxIndependentSize_spec (G := G) 2
  have hAmax_up := hupper Amax hAmax_ind
  omega

/-- Direct formula `q(G, 2) = (|G| - |O(G, 2)| - 1) / 2` for any finite abelian group `G`. -/
theorem maxIndependentSize_two (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    maxIndependentSize G 2 = (Fintype.card G - #(orderTwoSet G) - 1) / 2 := by
  have h := two_mul_maxIndependentSize_two G
  omega

/-- For `ZMod n` (`[NeZero n]`), `q(ZMod n, 2) = (n - 1) / 2`. -/
theorem maxIndependentSize_zmod_two {n : ℕ} [NeZero n] :
    maxIndependentSize (ZMod n) 2 = (n - 1) / 2 := by
  have hn : 1 ≤ n := NeZero.pos n
  have h := two_mul_maxIndependentSize_two (ZMod n)
  rw [ZMod.card n] at h
  rcases Nat.even_or_odd' n with ⟨k, hnk | hnk⟩
  · subst hnk
    have hk_pos : 1 ≤ k := by omega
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
    omega
  · subst hnk
    have hO2 : orderTwoSet (ZMod (2 * k + 1)) = ∅ := by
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

/-- If `G` is an elementary abelian `2`-group, then `q(G, 2) = 0`; otherwise
`|G| / 4 ≤ q(G, 2) ≤ |G| / 2`. -/
theorem maxIndependentSize_two_bounds (G : Type*) [AddCommGroup G] [Fintype G] :
    ((∀ g : G, (2 : ℕ) • g = 0) → maxIndependentSize G 2 = 0) ∧
    ((¬ ∀ g : G, (2 : ℕ) • g = 0) →
      Fintype.card G ≤ 4 * maxIndependentSize G 2 ∧
      2 * maxIndependentSize G 2 ≤ Fintype.card G) := by
  classical
  have h := two_mul_maxIndependentSize_two G
  refine ⟨fun helem ↦ ?_, fun hnot ↦ ?_⟩
  · have hO2 : orderTwoSet G = Finset.univ.erase (0 : G) := by
      ext g
      simp only [mem_orderTwoSet, mem_erase, mem_univ, and_true]
      exact ⟨fun hg ↦ hg.1, fun hg0 ↦ ⟨hg0, helem g⟩⟩
    rw [hO2, card_erase_of_mem (mem_univ (0 : G)), card_univ] at h
    omega
  · let H : AddSubgroup G :=
      { carrier := {g : G | (2 : ℕ) • g = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change (2 : ℕ) • (a + b) = 0
          change (2 : ℕ) • a = 0 at ha
          change (2 : ℕ) • b = 0 at hb
          rw [smul_add, ha, hb, add_zero]
        neg_mem' := fun {a} ha ↦ by
          change (2 : ℕ) • (-a) = 0
          change (2 : ℕ) • a = 0 at ha
          rw [smul_neg, ha, neg_zero] }
    have hmemH : ∀ g : G, g ∈ H ↔ (2 : ℕ) • g = 0 := fun _ ↦ Iff.rfl
    have hH_card : #(insert (0 : G) (orderTwoSet G)) = Nat.card H := by
      have hset : (insert (0 : G) (orderTwoSet G) : Finset G) =
          Finset.univ.filter (fun g ↦ g ∈ H) := by
        ext g
        simp only [mem_insert, mem_orderTwoSet, mem_filter, mem_univ, true_and, hmemH]
        by_cases hg0 : g = 0 <;> simp [hg0]
      rw [hset, Nat.card_eq_fintype_card, Fintype.card_of_subtype]
      intro x
      simp
    have h0_not : (0 : G) ∉ orderTwoSet G := by simp
    rw [card_insert_of_notMem h0_not] at hH_card
    have hdvd : Nat.card H ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact AddSubgroup.card_addSubgroup_dvd_card H
    have hne_card : Nat.card H ≠ Fintype.card G := by
      intro heq
      have hcard_flt : #(Finset.univ.filter fun g : G ↦ g ∈ H) = #(Finset.univ : Finset G) := by
        rw [card_univ, ← heq, Nat.card_eq_fintype_card, Fintype.card_of_subtype]
        intro x
        simp
      have huniv : Finset.univ.filter (fun g : G ↦ g ∈ H) = Finset.univ :=
        Finset.eq_univ_of_card _ hcard_flt
      apply hnot
      intro g
      have hg : g ∈ Finset.univ.filter (fun x : G ↦ x ∈ H) := by rw [huniv]; exact mem_univ g
      exact (mem_filter.mp hg).2
    have hlt_card : Nat.card H < Fintype.card G :=
      lt_of_le_of_ne (Nat.le_of_dvd Fintype.card_pos hdvd) hne_card
    obtain ⟨k, hk⟩ := hdvd
    have hk_ge2 : 2 ≤ k := by
      have hH_pos : 1 ≤ Nat.card H := Nat.card_pos
      nlinarith
    have hH_le_half : 2 * (#(orderTwoSet G) + 1) ≤ Fintype.card G := by
      rw [hH_card, hk]
      nlinarith
    omega

end SmallTAndOrderTwo

end Papers.arxiv_2406_04011
