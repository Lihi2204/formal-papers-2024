module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Neubauer, Harmony Vargas, "A note
   on Diagonal sequences of integer partitions", arXiv:2412.06856 (v1),
   https://arxiv.org/abs/2412.06856. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Pi

/-!
# Bounded-Step Arrangements of Interval Multisets

This module formalizes vn-arrangements and $k$-vn-arrangements of finite multisets of integers (and
natural numbers), together with exact product and multinomial enumeration formulas on multisets
supported on integer intervals, proved under standard Lean axioms.

Given a finite multiset $M$ of integers and a step bound $k \in \mathbb{N}$, a $k$-vn-arrangement
of $M$ is a list $v$ realizing $M$ as a multiset such that $v_{i+1} - v_i \le k$ for every adjacent
pair of entries; a vn-arrangement is the case $k = 1$.

## Main declarations

* `Papers.arxiv_2412_06856.IsKVnArrangement`: predicate that `v : List ℤ` is a permutation of
  `M : Multiset ℤ` satisfying `v[i + 1] - v[i] ≤ k` for all `i + 1 < v.length`.
* `Papers.arxiv_2412_06856.IsVnArrangement`: specialization of `IsKVnArrangement` to `k = 1`.
* `Papers.arxiv_2412_06856.kVnArrangements` / `Papers.arxiv_2412_06856.vnArrangements`: finite
  sets of all $k$-vn-arrangements and vn-arrangements of `M : Multiset ℤ`.
* `Papers.arxiv_2412_06856.IsVnArrangementNat` / `Papers.arxiv_2412_06856.vnArrangementsNat`:
  natural-number counterparts on `Multiset ℕ` and `List ℕ`, bridged to `vnArrangements` via
  `Nat.cast`.
* `Papers.arxiv_2412_06856.intervalMultiset` / `Papers.arxiv_2412_06856.zeroIntervalMultiset`:
  multisets $\{(a + i)^{(b_i)} : 0 \le i \le t\}$ and $\{i^{(b_i)} : 0 \le i \le t\}$.
* `Papers.arxiv_2412_06856.card_vnArrangements_zeroIntervalMultiset` and
  `Papers.arxiv_2412_06856.card_vnArrangements_intervalMultiset`: the count of vn-arrangements
  of $\{(a + i)^{(b_i)} : 0 \le i \le t\}$ is $\prod_{i=0}^{t-1} \binom{b_i + b_{i+1}}{b_i}$.
* `Papers.arxiv_2412_06856.card_vnArrangementsNat_interval` and
  `Papers.arxiv_2412_06856.card_vnArrangementsNat_Icc`: natural-number interval enumeration
  formulas.
* `Papers.arxiv_2412_06856.consecutiveMultiset`,
  `Papers.arxiv_2412_06856.card_vnArrangements_consecutiveMultiset`, and
  `Papers.arxiv_2412_06856.card_vnArrangements_intervalMultiset_const_one`: enumeration of
  vn-arrangements of sets of consecutive integers ($2^{m-1}$ for cardinality $m \ge 1$, and $2^t$
  for $\{a, a + 1, \dots, a + t\}$).
* `Papers.arxiv_2412_06856.vnArrangements_zero_one_counterexample`: witness on $\{0, 1\}$ (`t = 1`
  in `zeroIntervalMultiset 1 (fun _ ↦ 1)`) having $2 \ne 2^{1 - 1}$ vn-arrangements.
* `Papers.arxiv_2412_06856.card_kVnArrangements_zeroIntervalMultiset` and
  `Papers.arxiv_2412_06856.card_kVnArrangements_intervalMultiset`: general $k$-vn-arrangement
  enumeration formula for $k \le t$, together with the unconstrained multinomial regime $t \le k$
  (`card_kVnArrangements_zeroIntervalMultiset_of_le`).

## Source correspondence

* `main.tex` (`arXiv:2412.06856v1`), Section 4, lines 424–463:
  - Definition of vn-arrangement (line 427): `IsVnArrangement`, `vnArrangements`.
  - Proposition (`\label{prop:vn-arrangements}`, lines 429–437):
    `card_vnArrangements_zeroIntervalMultiset`, `card_vnArrangements_intervalMultiset`,
    `card_vnArrangementsNat_interval`.
  - Unlabelled corollary on consecutive integers (lines 439–441):
    `card_vnArrangements_consecutiveMultiset`, `card_vnArrangements_intervalMultiset_const_one`,
    `vnArrangements_zero_one_counterexample`.
  - Definition of $k$-vn-arrangement (line 449): `IsKVnArrangement`, `kVnArrangements`.
  - Unlabelled proposition on $k$-vn-arrangements (lines 453–462):
    `card_kVnArrangements_zeroIntervalMultiset`, `card_kVnArrangements_intervalMultiset`,
    `card_kVnArrangements_zeroIntervalMultiset_of_le`.

## Formalization Notes

* In `arXiv:2412.06856v1`, Section 4, lines 437–441, the sentence preceding the unlabelled
  corollary highlights $b_i = 1$ for $1 \le i \le t$, and the corollary states without rebinding
  $t$ that any set $M$ of consecutive integers has $2^{t-1}$ vn-arrangements. When $t$ denotes the
  cardinality $m = |M| \ge 1$ (corresponding to $b_0 = 0$ and $b_i = 1$ for $1 \le i \le t$), the
  count is indeed $2^{m-1}$ (`card_vnArrangements_consecutiveMultiset`); whereas under the standing
  notation $M = \{a, a + 1, \dots, a + t\}$ with $b_i = 1$ for all $0 \le i \le t$ (cardinality
  $t + 1$), the count is $2^t$ (`card_vnArrangements_intervalMultiset_const_one`), witnessed at
  $t = 1$ on $\{0, 1\}$ by $2 \ne 2^{1 - 1}$ (`vnArrangements_zero_one_counterexample`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2412_06856

/-! ### Definitions and Basic Properties of Arrangements -/

/-- A list `v : List ℤ` is a `k`-vn-arrangement of a multiset `M : Multiset ℤ` if `v` realizes `M`
as a multiset and every adjacent step satisfies `v[i + 1] - v[i] ≤ k`. -/
def IsKVnArrangement (k : ℕ) (M : Multiset ℤ) (v : List ℤ) : Prop :=
  (v : Multiset ℤ) = M ∧ ∀ i (hi : i + 1 < v.length), v[i + 1] - v[i] ≤ (k : ℤ)

/-- A list `v : List ℤ` is a vn-arrangement of `M : Multiset ℤ` if it is a `1`-vn-arrangement of
`M`, i.e., `(v : Multiset ℤ) = M` and `v[i + 1] - v[i] ≤ 1` for all `i + 1 < v.length`. -/
def IsVnArrangement (M : Multiset ℤ) (v : List ℤ) : Prop :=
  IsKVnArrangement 1 M v

theorem isKVnArrangement_def (k : ℕ) (M : Multiset ℤ) (v : List ℤ) :
    IsKVnArrangement k M v ↔
      (v : Multiset ℤ) = M ∧ ∀ i (hi : i + 1 < v.length), v[i + 1] - v[i] ≤ (k : ℤ) := by
  rfl

theorem isVnArrangement_def (M : Multiset ℤ) (v : List ℤ) :
    IsVnArrangement M v ↔
      (v : Multiset ℤ) = M ∧ ∀ i (hi : i + 1 < v.length), v[i + 1] - v[i] ≤ 1 := by
  rfl

@[simp, grind =]
theorem isVnArrangement_iff_isKVnArrangement_one (M : Multiset ℤ) (v : List ℤ) :
    IsVnArrangement M v ↔ IsKVnArrangement 1 M v := by
  rfl

/-- Every `k`-vn-arrangement `v` of `M` has length equal to `M.card`. -/
theorem IsKVnArrangement.length_eq {k : ℕ} {M : Multiset ℤ} {v : List ℤ}
    (h : IsKVnArrangement k M v) : v.length = M.card := by
  rw [← h.1, Multiset.coe_card]

/-- Every vn-arrangement `v` of `M` has length equal to `M.card`. -/
theorem IsVnArrangement.length_eq {M : Multiset ℤ} {v : List ℤ} (h : IsVnArrangement M v) :
    v.length = M.card :=
  IsKVnArrangement.length_eq h

/-- Translating all entries of `M` and `v` by a constant integer `a` preserves the
`k`-vn-arrangement condition. -/
@[simp]
theorem isKVnArrangement_map_add_iff (k : ℕ) (a : ℤ) (M : Multiset ℤ) (v : List ℤ) :
    IsKVnArrangement k (M.map (· + a)) (v.map (· + a)) ↔ IsKVnArrangement k M v := by
  have hinj : Function.Injective (· + a : ℤ → ℤ) := add_left_injective a
  simp only [IsKVnArrangement, ← Multiset.map_coe, (Multiset.map_injective hinj).eq_iff,
    List.length_map, List.getElem_map]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  omega

/-- Translating all entries of `M` and `v` by a constant integer `a` preserves the
vn-arrangement condition. -/
theorem isVnArrangement_map_add_iff (a : ℤ) (M : Multiset ℤ) (v : List ℤ) :
    IsVnArrangement (M.map (· + a)) (v.map (· + a)) ↔ IsVnArrangement M v :=
  isKVnArrangement_map_add_iff 1 a M v

/-! ### Finite Sets of Arrangements -/

private def multisetPerms {α : Type*} [DecidableEq α] (M : Multiset α) : Finset (List α) :=
  ((Fintype.piFinset fun _ : Fin M.card ↦ M.toFinset).map
    ⟨List.ofFn, List.ofFn_injective⟩).filter fun v ↦ (v : Multiset α) = M

private theorem mem_multisetPerms_iff {α : Type*} [DecidableEq α] {M : Multiset α} {v : List α} :
    v ∈ multisetPerms M ↔ (v : Multiset α) = M := by
  simp only [multisetPerms, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset,
    Multiset.mem_toFinset, Function.Embedding.coeFn_mk]
  refine ⟨fun h ↦ h.2, fun hv ↦ ⟨?_, hv⟩⟩
  have hlen : v.length = M.card := by rw [← hv, Multiset.coe_card]
  refine ⟨fun i ↦ v[i.1]'(i.2.trans_eq hlen.symm), fun i ↦ ?_, ?_⟩
  · have hmem : v[i.1]'(i.2.trans_eq hlen.symm) ∈ (v : Multiset α) :=
      Multiset.mem_coe.mpr (List.getElem_mem _)
    exact hv ▸ hmem
  · exact List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ by simp

/-- The finite set of all `k`-vn-arrangements of a multiset `M : Multiset ℤ`. -/
def kVnArrangements (k : ℕ) (M : Multiset ℤ) : Finset (List ℤ) :=
  (multisetPerms M).filter fun v ↦
    ∀ i : Fin v.length, ∀ hi : (i : ℕ) + 1 < v.length, v[(i : ℕ) + 1] - v[(i : ℕ)] ≤ (k : ℤ)

/-- The finite set of all vn-arrangements of a multiset `M : Multiset ℤ`. -/
def vnArrangements (M : Multiset ℤ) : Finset (List ℤ) :=
  kVnArrangements 1 M

@[simp, grind =]
theorem mem_kVnArrangements_iff {k : ℕ} {M : Multiset ℤ} {v : List ℤ} :
    v ∈ kVnArrangements k M ↔ IsKVnArrangement k M v := by
  simp only [kVnArrangements, Finset.mem_filter, mem_multisetPerms_iff, IsKVnArrangement]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.1 hi⟩

@[simp, grind =]
theorem mem_vnArrangements_iff {M : Multiset ℤ} {v : List ℤ} :
    v ∈ vnArrangements M ↔ IsVnArrangement M v :=
  mem_kVnArrangements_iff

/-- Translating a multiset `M` by an integer `a` preserves the number of `k`-vn-arrangements. -/
theorem card_kVnArrangements_map_add (k : ℕ) (a : ℤ) (M : Multiset ℤ) :
    #(kVnArrangements k (M.map (· + a))) = #(kVnArrangements k M) := by
  let emb : List ℤ ↪ List ℤ := ⟨List.map (· + a), List.map_injective_iff.mpr (add_left_injective a)⟩
  have hmap : (kVnArrangements k M).map emb = kVnArrangements k (M.map (· + a)) := by
    ext w
    simp only [Finset.mem_map, mem_kVnArrangements_iff, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (isKVnArrangement_map_add_iff k a M v).mpr hv
    · intro hw
      refine ⟨w.map (· + -a), ?_, ?_⟩
      · have hcancel : (w.map (· + -a)).map (· + a) = w := by
          simp [List.map_map, Function.comp_def]
        rw [← isKVnArrangement_map_add_iff k a M, hcancel]
        exact hw
      · simp [List.map_map, Function.comp_def]
  rw [← hmap, Finset.card_map]

/-- Translating a multiset `M` by an integer `a` preserves the number of vn-arrangements. -/
theorem card_vnArrangements_map_add (a : ℤ) (M : Multiset ℤ) :
    #(vnArrangements (M.map (· + a))) = #(vnArrangements M) :=
  card_kVnArrangements_map_add 1 a M

/-! ### Natural-Number Bridge -/

/-- A list `v : List ℕ` is a natural-number vn-arrangement of `M : Multiset ℕ` if `v` realizes `M`
as a multiset and every adjacent step satisfies `v[i + 1] ≤ v[i] + 1`. -/
def IsVnArrangementNat (M : Multiset ℕ) (v : List ℕ) : Prop :=
  (v : Multiset ℕ) = M ∧ ∀ i (hi : i + 1 < v.length), v[i + 1] ≤ v[i] + 1

theorem isVnArrangementNat_def (M : Multiset ℕ) (v : List ℕ) :
    IsVnArrangementNat M v ↔
      (v : Multiset ℕ) = M ∧ ∀ i (hi : i + 1 < v.length), v[i + 1] ≤ v[i] + 1 := by
  rfl

/-- Every natural-number vn-arrangement `v` of `M` has length equal to `M.card`. -/
theorem IsVnArrangementNat.length_eq {M : Multiset ℕ} {v : List ℕ}
    (h : IsVnArrangementNat M v) : v.length = M.card := by
  rw [← h.1, Multiset.coe_card]

theorem isVnArrangement_map_natCast_iff (M : Multiset ℕ) (v : List ℕ) :
    IsVnArrangement (M.map Nat.cast) (v.map Nat.cast) ↔ IsVnArrangementNat M v := by
  simp only [IsVnArrangement, IsKVnArrangement, IsVnArrangementNat, ← Multiset.map_coe,
    (Multiset.map_injective Nat.cast_injective).eq_iff, List.length_map, List.getElem_map]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  omega

/-- The finite set of all natural-number vn-arrangements of `M : Multiset ℕ`. -/
def vnArrangementsNat (M : Multiset ℕ) : Finset (List ℕ) :=
  (multisetPerms M).filter fun v ↦
    ∀ i : Fin v.length, ∀ hi : (i : ℕ) + 1 < v.length, v[(i : ℕ) + 1] ≤ v[(i : ℕ)] + 1

@[simp, grind =]
theorem mem_vnArrangementsNat_iff {M : Multiset ℕ} {v : List ℕ} :
    v ∈ vnArrangementsNat M ↔ IsVnArrangementNat M v := by
  simp only [vnArrangementsNat, Finset.mem_filter, mem_multisetPerms_iff, IsVnArrangementNat]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.1 hi⟩

/-- Mapping entries via `Nat.cast : ℕ → ℤ` gives a bijection from `vnArrangementsNat M` onto
`vnArrangements (M.map Nat.cast)`. -/
theorem map_natCast_vnArrangementsNat (M : Multiset ℕ) :
    (vnArrangementsNat M).map ⟨List.map Nat.cast, List.map_injective_iff.mpr Nat.cast_injective⟩ =
      vnArrangements (M.map Nat.cast) := by
  ext w
  simp only [Finset.mem_map, mem_vnArrangementsNat_iff, mem_vnArrangements_iff,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (isVnArrangement_map_natCast_iff M v).mpr hv
  · intro hw
    have hnonneg : ∀ z ∈ w, 0 ≤ z := by
      intro z hz
      have hzM : z ∈ M.map Nat.cast := by rw [← hw.1]; exact Multiset.mem_coe.mpr hz
      rcases Multiset.mem_map.mp hzM with ⟨n, _, rfl⟩
      exact Nat.cast_nonneg n
    have hcast : (w.map Int.toNat).map Nat.cast = w :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
        simp only [List.getElem_map]
        exact Int.toNat_of_nonneg (hnonneg _ (List.getElem_mem _))
    refine ⟨w.map Int.toNat, ?_, hcast⟩
    rw [← isVnArrangement_map_natCast_iff, hcast]
    exact hw

/-- The number of natural-number vn-arrangements of `M` equals the number of integer
vn-arrangements of `M.map Nat.cast`. -/
theorem card_vnArrangementsNat_eq (M : Multiset ℕ) :
    #(vnArrangementsNat M) = #(vnArrangements (M.map Nat.cast)) := by
  rw [← map_natCast_vnArrangementsNat, Finset.card_map]

/-! ### Interval Multisets -/

/-- The multiset `{(a + 0)^(b 0), (a + 1)^(b 1), ..., (a + t)^(b t)}` supported on the integer
interval `[a, a + t]` with multiplicities given by `b`. -/
def intervalMultiset (a : ℤ) (t : ℕ) (b : ℕ → ℕ) : Multiset ℤ :=
  ∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) (a + (i : ℤ))

/-- The multiset `{0^(b 0), 1^(b 1), ..., t^(b t)}` supported on `[0, t]` with multiplicities `b`.
-/
def zeroIntervalMultiset (t : ℕ) (b : ℕ → ℕ) : Multiset ℤ :=
  intervalMultiset 0 t b

theorem intervalMultiset_def (a : ℤ) (t : ℕ) (b : ℕ → ℕ) :
    intervalMultiset a t b =
      ∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) (a + (i : ℤ)) := by
  rfl

theorem zeroIntervalMultiset_def (t : ℕ) (b : ℕ → ℕ) :
    zeroIntervalMultiset t b = intervalMultiset 0 t b := by
  rfl

@[simp]
theorem intervalMultiset_zero (a : ℤ) (b : ℕ → ℕ) :
    intervalMultiset a 0 b = Multiset.replicate (b 0) a := by
  simp [intervalMultiset]

/-- Step decomposition of `intervalMultiset a (t + 1) b` by adjoining `b (t + 1)` copies of
`a + (t + 1)`. -/
theorem intervalMultiset_succ (a : ℤ) (t : ℕ) (b : ℕ → ℕ) :
    intervalMultiset a (t + 1) b =
      intervalMultiset a t b + Multiset.replicate (b (t + 1)) (a + ((t + 1 : ℕ) : ℤ)) := by
  simp [intervalMultiset, Finset.sum_range_succ]

@[simp]
theorem zeroIntervalMultiset_zero (b : ℕ → ℕ) :
    zeroIntervalMultiset 0 b = Multiset.replicate (b 0) 0 := by
  simp [zeroIntervalMultiset]

/-- Step decomposition of `zeroIntervalMultiset (t + 1) b` by adjoining `b (t + 1)` copies of
`t + 1`. -/
theorem zeroIntervalMultiset_succ (t : ℕ) (b : ℕ → ℕ) :
    zeroIntervalMultiset (t + 1) b =
      zeroIntervalMultiset t b + Multiset.replicate (b (t + 1)) ((t + 1 : ℕ) : ℤ) := by
  simp [zeroIntervalMultiset, intervalMultiset_succ]

/-- The cardinality of `intervalMultiset a t b` is `∑ i ∈ Finset.range (t + 1), b i`. -/
@[simp]
theorem card_intervalMultiset (a : ℤ) (t : ℕ) (b : ℕ → ℕ) :
    (intervalMultiset a t b).card = ∑ i ∈ Finset.range (t + 1), b i := by
  induction t with
  | zero => simp
  | succ t ih => simp [intervalMultiset_succ, ih, Finset.sum_range_succ]

/-- The cardinality of `zeroIntervalMultiset t b` is `∑ i ∈ Finset.range (t + 1), b i`. -/
@[simp]
theorem card_zeroIntervalMultiset (t : ℕ) (b : ℕ → ℕ) :
    (zeroIntervalMultiset t b).card = ∑ i ∈ Finset.range (t + 1), b i :=
  card_intervalMultiset 0 t b

/-- Multiplicity of an arbitrary integer `x` in `intervalMultiset a t b`. -/
theorem count_intervalMultiset (a : ℤ) (t : ℕ) (b : ℕ → ℕ) (x : ℤ) :
    (intervalMultiset a t b).count x =
      if a ≤ x ∧ x ≤ a + (t : ℤ) then b (x - a).toNat else 0 := by
  induction t with
  | zero =>
    rw [intervalMultiset_zero, Multiset.count_replicate]
    split_ifs with h₁ h₂
    · subst h₁; simp
    · omega
    · have hx : x = a := by omega
      exact (h₁ hx.symm).elim
    · rfl
  | succ t ih =>
    rw [intervalMultiset_succ, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases hx : a + ((t + 1 : ℕ) : ℤ) = x
    · subst hx
      have hfalse : ¬(a ≤ a + ((t + 1 : ℕ) : ℤ) ∧ a + ((t + 1 : ℕ) : ℤ) ≤ a + (t : ℤ)) := by omega
      have htrue : a ≤ a + ((t + 1 : ℕ) : ℤ) ∧
          a + ((t + 1 : ℕ) : ℤ) ≤ a + ((t + 1 : ℕ) : ℤ) := by omega
      have hsub : (a + ((t + 1 : ℕ) : ℤ) - a).toNat = t + 1 := by omega
      rw [ite_eq_right hfalse, ite_eq_left rfl, ite_eq_left htrue, zero_add, hsub]
    · rw [ite_eq_right hx, add_zero]
      have heq : (a ≤ x ∧ x ≤ a + (t : ℤ)) ↔ (a ≤ x ∧ x ≤ a + ((t + 1 : ℕ) : ℤ)) := by
        push_cast; omega
      by_cases h : a ≤ x ∧ x ≤ a + (t : ℤ)
      · rw [ite_eq_left h, ite_eq_left (heq.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt heq.mpr h)]

@[simp]
theorem count_intervalMultiset_add_nat (a : ℤ) {t i : ℕ} (hi : i ≤ t) (b : ℕ → ℕ) :
    (intervalMultiset a t b).count (a + (i : ℤ)) = b i := by
  rw [count_intervalMultiset, ite_eq_left (by omega)]
  congr 1
  omega

/-- Translating `zeroIntervalMultiset t b` by `a` yields `intervalMultiset a t b`. -/
@[simp]
theorem map_add_zeroIntervalMultiset (a : ℤ) (t : ℕ) (b : ℕ → ℕ) :
    (zeroIntervalMultiset t b).map (· + a) = intervalMultiset a t b := by
  induction t with
  | zero => simp [add_comm]
  | succ t ih =>
    rw [zeroIntervalMultiset_succ, Multiset.map_add, ih, Multiset.map_replicate,
      intervalMultiset_succ, add_comm ((t + 1 : ℕ) : ℤ) a]

/-- The number of `k`-vn-arrangements of `intervalMultiset a t b` equals that of
`zeroIntervalMultiset t b`. -/
theorem card_kVnArrangements_intervalMultiset_eq_zero (k : ℕ) (a : ℤ) (t : ℕ) (b : ℕ → ℕ) :
    #(kVnArrangements k (intervalMultiset a t b)) =
      #(kVnArrangements k (zeroIntervalMultiset t b)) := by
  rw [← map_add_zeroIntervalMultiset a t b, card_kVnArrangements_map_add]

/-- The number of vn-arrangements of `intervalMultiset a t b` equals that of
`zeroIntervalMultiset t b`. -/
theorem card_vnArrangements_intervalMultiset_eq_zero (a : ℤ) (t : ℕ) (b : ℕ → ℕ) :
    #(vnArrangements (intervalMultiset a t b)) =
      #(vnArrangements (zeroIntervalMultiset t b)) :=
  card_kVnArrangements_intervalMultiset_eq_zero 1 a t b

/-! ### Bucket-Insertion Bijection for `k`-vn-Arrangements -/

private def StepBound (k : ℤ) : List ℤ → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y - x ≤ k ∧ StepBound k (y :: rest)

private theorem stepBound_iff_getElem (k : ℤ) (v : List ℤ) :
    StepBound k v ↔ ∀ i (hi : i + 1 < v.length), v[i + 1] - v[i] ≤ k := by
  induction v with
  | nil => simp [StepBound]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [StepBound, List.length_singleton, true_iff]
      intro i hi; omega
    | cons y rest' =>
      simp only [StepBound, ih]
      constructor
      · rintro ⟨hxy, hrest⟩ i hi
        cases i with
        | zero => exact hxy
        | succ i' => exact hrest i' (by simpa using hi)
      · intro h
        exact ⟨h 0 (by simp), fun i' hi' ↦ h (i' + 1) (by simpa using hi')⟩

private def ValidPredecessors (x : ℤ) (p : ℤ → Bool) : List ℤ → Prop
  | [] => True
  | [_] => True
  | z₁ :: z₂ :: rest => (z₂ = x → z₁ = x ∨ p z₁ = true) ∧ ValidPredecessors x p (z₂ :: rest)

private theorem validPredecessors_tail {x : ℤ} {p : ℤ → Bool} {z : ℤ} {rest : List ℤ}
    (h : ValidPredecessors x p (z :: rest)) : ValidPredecessors x p rest := by
  cases rest with
  | nil => trivial
  | cons z₂ rest' => exact h.2

private theorem validPredecessors_cons_self (x : ℤ) (p : ℤ → Bool) (rest : List ℤ) :
    ValidPredecessors x p (x :: rest) ↔ ValidPredecessors x p rest := by
  cases rest with
  | nil => simp [ValidPredecessors]
  | cons z₂ rest' =>
    simp [ValidPredecessors]

private theorem validPredecessors_replicate_append (x : ℤ) (p : ℤ → Bool) (c : ℕ) (w : List ℤ) :
    ValidPredecessors x p (List.replicate c x ++ w) ↔ ValidPredecessors x p w := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ, List.cons_append, validPredecessors_cons_self, ih]

private theorem stepBound_cons_max {k : ℕ} {x : ℤ} {rest : List ℤ} (hmax : ∀ z ∈ rest, z ≤ x) :
    StepBound (k : ℤ) (x :: rest) ↔ StepBound (k : ℤ) rest := by
  cases rest with
  | nil => simp [StepBound]
  | cons y rest' =>
    simp only [StepBound, and_iff_right_iff_imp]
    intro _
    have hy : y ≤ x := hmax y (List.mem_cons_self ..)
    omega

/-- Structural decomposition of `StepBound` when erasing all copies of the maximum element `x`. -/
private theorem stepBound_iff_filter_and_validPredecessors (k : ℕ) (x : ℤ) (v : List ℤ)
    (hmax : ∀ z ∈ v, z ≤ x) :
    StepBound (k : ℤ) v ↔
      StepBound (k : ℤ) (v.filter (· ≠ x)) ∧
        ValidPredecessors x (fun y ↦ decide (x - y ≤ (k : ℤ))) v := by
  let p : ℤ → Bool := fun y ↦ decide (x - y ≤ (k : ℤ))
  change StepBound (k : ℤ) v ↔ StepBound (k : ℤ) (v.filter (· ≠ x)) ∧ ValidPredecessors x p v
  induction v with
  | nil => simp [StepBound, ValidPredecessors]
  | cons a rest ih =>
    have hmax_rest : ∀ z ∈ rest, z ≤ x := fun z hz ↦ hmax z (List.mem_cons_of_mem a hz)
    by_cases hax : a = x
    · subst hax
      have hfilt : (a :: rest).filter (· ≠ a) = rest.filter (· ≠ a) := by simp
      rw [stepBound_cons_max hmax_rest, hfilt, validPredecessors_cons_self]
      exact ih hmax_rest
    · have hfilt_cons : (a :: rest).filter (· ≠ x) = a :: rest.filter (· ≠ x) := by
        simp [hax]
      rw [hfilt_cons]
      cases rest with
      | nil => simp [StepBound, ValidPredecessors]
      | cons b rest' =>
        by_cases hbx : b = x
        · subst hbx
          have hmax_rest' : ∀ z ∈ rest', z ≤ b :=
            fun z hz ↦ hmax_rest z (List.mem_cons_of_mem b hz)
          have hvp : ValidPredecessors b p (a :: b :: rest') ↔
              p a = true ∧ ValidPredecessors b p rest' := by
            simp [ValidPredecessors, hax, validPredecessors_cons_self]
          have hsb_lhs : StepBound (k : ℤ) (a :: b :: rest') ↔
              p a = true ∧ StepBound (k : ℤ) rest' := by
            simp only [StepBound, stepBound_cons_max hmax_rest', p, decide_eq_true_eq]
          have hfilt' : (b :: rest').filter (· ≠ b) = rest'.filter (· ≠ b) := by simp
          rw [hsb_lhs, hvp, hfilt']
          have ih' : StepBound (k : ℤ) rest' ↔
              StepBound (k : ℤ) (rest'.filter (· ≠ b)) ∧ ValidPredecessors b p rest' := by
            simpa [stepBound_cons_max hmax_rest', validPredecessors_cons_self] using ih hmax_rest
          rw [ih']
          have hdrop : p a = true →
              (StepBound (k : ℤ) (a :: rest'.filter (· ≠ b)) ↔
                StepBound (k : ℤ) (rest'.filter (· ≠ b))) := by
            intro hpa
            have hpa' : b - a ≤ (k : ℤ) := of_decide_eq_true hpa
            cases hwf : rest'.filter (· ≠ b) with
            | nil => simp [StepBound]
            | cons c tail =>
              simp only [StepBound, and_iff_right_iff_imp]
              intro _
              have hc_mem : c ∈ rest'.filter (· ≠ b) := hwf ▸ List.mem_cons_self ..
              rcases List.mem_filter.mp hc_mem with ⟨hc_in, hc_ne⟩
              have hcb_le : c ≤ b := hmax_rest' c hc_in
              have hcb_ne : c ≠ b := by simpa using hc_ne
              omega
          constructor
          · rintro ⟨hpa, hs, hv⟩
            exact ⟨(hdrop hpa).mpr hs, hpa, hv⟩
          · rintro ⟨hs, hpa, hv⟩
            exact ⟨hpa, (hdrop hpa).mp hs, hv⟩
        · have hfilt' : (b :: rest').filter (· ≠ x) = b :: rest'.filter (· ≠ x) := by simp [hbx]
          have hvp : ValidPredecessors x p (a :: b :: rest') ↔
              ValidPredecessors x p (b :: rest') := by
            simp [ValidPredecessors, hbx]
          simp only [StepBound, ih hmax_rest, hfilt', hvp, and_assoc]

/-- Constructive enumeration of all lists obtained from `u` by inserting `s` copies of `x` strictly
after elements `y` of `u` satisfying `p y = true` (never before the head of `u`). -/
private def insertAfter (x : ℤ) (p : ℤ → Bool) : List ℤ → ℕ → Finset (List ℤ)
  | [], s => if s = 0 then {[]} else ∅
  | y :: u', s =>
    if p y then
      (Finset.range (s + 1)).biUnion fun j ↦
        (insertAfter x p u' j).image fun w ↦ y :: (List.replicate (s - j) x ++ w)
    else
      (insertAfter x p u' s).image fun w ↦ y :: w

/-- Constructive enumeration of all lists obtained from `u` by inserting `s` copies of `x` at the
front or immediately after elements `y` of `u` satisfying `p y = true`. -/
private def insertFrontAndAfter (x : ℤ) (p : ℤ → Bool) (u : List ℤ) (s : ℕ) : Finset (List ℤ) :=
  (Finset.range (s + 1)).biUnion fun j ↦
    (insertAfter x p u j).image fun w ↦ List.replicate (s - j) x ++ w

private theorem image_cons_insertFrontAndAfter (x y : ℤ) (p : ℤ → Bool) (u' : List ℤ) (s : ℕ) :
    ((Finset.range (s + 1)).biUnion fun j ↦
        (insertAfter x p u' j).image fun w ↦ y :: (List.replicate (s - j) x ++ w)) =
      (insertFrontAndAfter x p u' s).image (fun w ↦ y :: w) := by
  ext z
  simp only [insertFrontAndAfter, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, w, hw, rfl⟩
    exact ⟨_, ⟨j, hj, w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, w, hw, rfl⟩, rfl⟩
    exact ⟨j, hj, w, hw, rfl⟩

private theorem exists_replicate_append_of_head_ne (x : ℤ) :
    ∀ v : List ℤ, ∃ c : ℕ, ∃ w : List ℤ, v = List.replicate c x ++ w ∧ ∀ w', w ≠ x :: w'
  | [] => ⟨0, [], by simp, by simp⟩
  | z :: rest => by
    by_cases hzx : z = x
    · subst hzx
      rcases exists_replicate_append_of_head_ne z rest with ⟨c, w, rfl, hw⟩
      exact ⟨c + 1, w, by simp [List.replicate_succ], hw⟩
    · exact ⟨0, z :: rest, by simp, fun w' h ↦ hzx (List.cons.inj h).1⟩

private theorem replicate_append_inj_of_head_ne {x : ℤ} {c₁ c₂ : ℕ} {w₁ w₂ : List ℤ}
    (hw₁ : ∀ w', w₁ ≠ x :: w') (hw₂ : ∀ w', w₂ ≠ x :: w')
    (heq : List.replicate c₁ x ++ w₁ = List.replicate c₂ x ++ w₂) : c₁ = c₂ ∧ w₁ = w₂ := by
  induction c₁ generalizing c₂ with
  | zero =>
    cases c₂ with
    | zero => exact ⟨rfl, by simpa using heq⟩
    | succ c₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      exact (hw₁ _ heq).elim
  | succ c₁ ih =>
    cases c₂ with
    | zero =>
      simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at heq
      exact (hw₂ _ heq.symm).elim
    | succ c₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨rfl, rfl⟩ := ih heq
      exact ⟨rfl, rfl⟩

private theorem mem_insertFrontAndAfter_of_mem_insertAfter_iff {x : ℤ} {p : ℤ → Bool}
    {u : List ℤ} (ih : ∀ s v, v ∈ insertAfter x p u s ↔
      v.filter (· ≠ x) = u ∧ v.count x = s ∧ ValidPredecessors x p v ∧ ∀ v', v ≠ x :: v')
    (s : ℕ) (v : List ℤ) :
    v ∈ insertFrontAndAfter x p u s ↔
      v.filter (· ≠ x) = u ∧ v.count x = s ∧ ValidPredecessors x p v := by
  simp only [insertFrontAndAfter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, w, hw, rfl⟩
    rcases (ih j w).mp hw with ⟨hfilt, hcnt, hvp, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [List.filter_append, List.filter_replicate, ite_eq_right (by simp), List.nil_append,
        hfilt]
    · rw [List.count_append, List.count_replicate_self, hcnt]
      omega
    · exact (validPredecessors_replicate_append x p (s - j) w).mpr hvp
  · rintro ⟨hfilt, hcnt, hvp⟩
    rcases exists_replicate_append_of_head_ne x v with ⟨c, w, rfl, hw⟩
    have hw_filt : w.filter (· ≠ x) = u := by
      simpa [List.filter_append, List.filter_replicate] using hfilt
    have hcnt' : c + w.count x = s := by
      simpa [List.count_append] using hcnt
    have hw_vp : ValidPredecessors x p w :=
      (validPredecessors_replicate_append x p c w).mp hvp
    refine ⟨w.count x, by omega, w, (ih (w.count x) w).mpr ⟨hw_filt, rfl, hw_vp, hw⟩, ?_⟩
    have hc : s - w.count x = c := by omega
    rw [hc]

private theorem mem_insertAfter_iff {x : ℤ} {p : ℤ → Bool} {u : List ℤ} (hx : x ∉ u)
    (s : ℕ) (v : List ℤ) :
    v ∈ insertAfter x p u s ↔
      v.filter (· ≠ x) = u ∧ v.count x = s ∧ ValidPredecessors x p v ∧ ∀ v', v ≠ x :: v' := by
  induction u generalizing s v with
  | nil =>
    simp only [insertAfter]
    split_ifs with hs
    · subst hs
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; simp [ValidPredecessors]
      · rintro ⟨hfilt, _, _, hhead⟩
        cases v with
        | nil => rfl
        | cons z rest =>
          have hzx : z ≠ x := fun h ↦ hhead rest (by rw [h])
          simp [hzx] at hfilt
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hfilt, hcnt, _, hhead⟩
      cases v with
      | nil => simp at hcnt; exact hs hcnt.symm
      | cons z rest =>
        have hzx : z ≠ x := fun h ↦ hhead rest (by rw [h])
        simp [hzx] at hfilt
  | cons y u' ih =>
    have hyx : y ≠ x := fun h ↦ hx (by simp [h])
    have hxu' : x ∉ u' := fun h ↦ hx (List.mem_cons_of_mem y h)
    have ih' := ih hxu'
    have ih_front := mem_insertFrontAndAfter_of_mem_insertAfter_iff ih'
    simp only [insertAfter]
    split_ifs with hpy
    · rw [image_cons_insertFrontAndAfter, Finset.mem_image]
      cases v with
      | nil => simp
      | cons z w =>
        simp only [List.cons.injEq, exists_eq_right_right]
        by_cases hzy : z = y
        · subst hzy
          rw [ih_front]
          have hvp_eq : ValidPredecessors x p (z :: w) ↔ ValidPredecessors x p w := by
            cases w with
            | nil => simp [ValidPredecessors]
            | cons z₂ rest => simp [ValidPredecessors, hpy]
          have hhead : ∀ v', z :: w ≠ x :: v' := fun v' h ↦ hyx (List.cons.inj h).1
          simp [hyx, hvp_eq, hhead]
        · constructor
          · rintro ⟨_, h⟩; exact (hzy h.symm).elim
          · rintro ⟨hfilt, _, _, hhead⟩
            have hzx : z ≠ x := fun h ↦ hhead w (by rw [h])
            rw [List.filter_cons_of_pos (p := (· ≠ x)) (decide_eq_true hzx)] at hfilt
            exact (hzy (List.cons.inj hfilt).1).elim
    · rw [Finset.mem_image]
      cases v with
      | nil => simp
      | cons z w =>
        simp only [List.cons.injEq, exists_eq_right_right]
        by_cases hzy : z = y
        · subst hzy
          rw [ih']
          have hpy' : p z = false := Bool.eq_false_iff.mpr hpy
          have hvp_eq : ValidPredecessors x p (z :: w) ↔
              ValidPredecessors x p w ∧ ∀ w', w ≠ x :: w' := by
            cases w with
            | nil => simp [ValidPredecessors]
            | cons z₂ rest =>
              simp only [ValidPredecessors, hpy', hyx, false_or, Bool.false_eq_true, imp_false]
              constructor
              · rintro ⟨hz₂, hrest⟩
                exact ⟨hrest, fun w' h ↦ hz₂ (List.cons.inj h).1⟩
              · rintro ⟨hrest, hne⟩
                exact ⟨fun h ↦ hne rest (by rw [h]), hrest⟩
          have hhead : ∀ v', z :: w ≠ x :: v' := fun v' h ↦ hyx (List.cons.inj h).1
          have hf_eq : (z :: w).filter (· ≠ x) = z :: w.filter (· ≠ x) := by simp [hyx]
          have hc_eq : (z :: w).count x = w.count x := by simp [hyx]
          rw [hf_eq, List.cons.injEq, hc_eq, hvp_eq]
          constructor
          · rintro ⟨⟨h1, h2, h3, h4⟩, _⟩
            exact ⟨⟨rfl, h1⟩, h2, ⟨h3, h4⟩, hhead⟩
          · rintro ⟨⟨_, h1⟩, h2, ⟨h3, h4⟩, _⟩
            exact ⟨⟨h1, h2, h3, h4⟩, rfl⟩
        · constructor
          · rintro ⟨_, h⟩; exact (hzy h.symm).elim
          · rintro ⟨hfilt, _, _, hhead⟩
            have hzx : z ≠ x := fun h ↦ hhead w (by rw [h])
            rw [List.filter_cons_of_pos (p := (· ≠ x)) (decide_eq_true hzx)] at hfilt
            exact (hzy (List.cons.inj hfilt).1).elim

private theorem mem_insertFrontAndAfter_iff {x : ℤ} {p : ℤ → Bool} {u : List ℤ} (hx : x ∉ u)
    (s : ℕ) (v : List ℤ) :
    v ∈ insertFrontAndAfter x p u s ↔
      v.filter (· ≠ x) = u ∧ v.count x = s ∧ ValidPredecessors x p v :=
  mem_insertFrontAndAfter_of_mem_insertAfter_iff (mem_insertAfter_iff hx) s v

private def starsAndBarsAux : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | r + 1, s => (r + s).choose s

private theorem sum_range_starsAndBarsAux (m s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), starsAndBarsAux m j = (m + s).choose s := by
  induction s with
  | zero =>
    cases m <;> simp [starsAndBarsAux]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero => simp [starsAndBarsAux]
    | succ r =>
      simp only [starsAndBarsAux]
      have h1 : r + 1 + s = r + s + 1 := by omega
      have h2 : r + (s + 1) = r + s + 1 := by omega
      have h3 : r + 1 + (s + 1) = (r + s + 1) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (r + s + 1) s]

private theorem card_insertFrontAndAfter_of_card_insertAfter {x : ℤ} {p : ℤ → Bool}
    {u : List ℤ} (hx : x ∉ u) (hcard : ∀ j, #(insertAfter x p u j) = starsAndBarsAux (u.countP p) j)
    (s : ℕ) :
    #(insertFrontAndAfter x p u s) = (u.countP p + s).choose s := by
  rw [insertFrontAndAfter, Finset.card_biUnion]
  · calc
      ∑ j ∈ Finset.range (s + 1),
          #((insertAfter x p u j).image fun w ↦ List.replicate (s - j) x ++ w)
        = ∑ j ∈ Finset.range (s + 1), #(insertAfter x p u j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.card_image_of_injective _ ?_
          intro w₁ w₂ h
          exact List.append_cancel_left h
      _ = ∑ j ∈ Finset.range (s + 1), starsAndBarsAux (u.countP p) j := by
          refine Finset.sum_congr rfl fun j _ ↦ hcard j
      _ = (u.countP p + s).choose s := sum_range_starsAndBarsAux (u.countP p) s
  · intro j₁ hj₁ j₂ hj₂ hjne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rw [Finset.mem_image] at hv₁ hv₂
    rcases hv₁ with ⟨w₁, hw₁, rfl⟩
    rcases hv₂ with ⟨w₂, hw₂, heq⟩
    have hh₁ := ((mem_insertAfter_iff hx j₁ w₁).mp hw₁).2.2.2
    have hh₂ := ((mem_insertAfter_iff hx j₂ w₂).mp hw₂).2.2.2
    have hc := (replicate_append_inj_of_head_ne hh₂ hh₁ heq).1
    omega

private theorem card_insertAfter {x : ℤ} {p : ℤ → Bool} {u : List ℤ} (hx : x ∉ u) (s : ℕ) :
    #(insertAfter x p u s) = starsAndBarsAux (u.countP p) s := by
  induction u generalizing s with
  | nil =>
    simp only [insertAfter, List.countP_nil, starsAndBarsAux]
    split_ifs <;> simp
  | cons y u' ih =>
    have hxu' : x ∉ u' := fun h ↦ hx (List.mem_cons_of_mem y h)
    simp only [insertAfter]
    split_ifs with hpy
    · rw [image_cons_insertFrontAndAfter, Finset.card_image_of_injective _ List.cons_injective,
        card_insertFrontAndAfter_of_card_insertAfter hxu' (ih hxu') s,
        List.countP_cons_of_pos hpy, starsAndBarsAux]
    · rw [Finset.card_image_of_injective _ List.cons_injective, ih hxu' s,
        List.countP_cons_of_neg hpy]

private theorem card_insertFrontAndAfter {x : ℤ} {p : ℤ → Bool} {u : List ℤ} (hx : x ∉ u) (s : ℕ) :
    #(insertFrontAndAfter x p u s) = (u.countP p + s).choose s :=
  card_insertFrontAndAfter_of_card_insertAfter hx (card_insertAfter hx) s

/-! ### Step Recurrence on `zeroIntervalMultiset` -/

private theorem mem_zeroIntervalMultiset_bounds {t : ℕ} {b : ℕ → ℕ} {z : ℤ}
    (hz : z ∈ zeroIntervalMultiset t b) : 0 ≤ z ∧ z ≤ (t : ℤ) := by
  have hcnt : 0 < (zeroIntervalMultiset t b).count z := Multiset.count_pos.mpr hz
  rw [zeroIntervalMultiset, count_intervalMultiset] at hcnt
  split_ifs at hcnt with h
  · omega
  · omega

private theorem multiset_filter_replicate {α : Type*} (p : α → Prop) [DecidablePred p]
    (n : ℕ) (a : α) :
    (Multiset.replicate n a).filter p = if p a then Multiset.replicate n a else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons, ih]
    by_cases h : p a
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, Multiset.singleton_add]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_add]

private theorem countP_zeroIntervalMultiset {t : ℕ} {b : ℕ → ℕ} {u : List ℤ}
    (hu : (u : Multiset ℤ) = zeroIntervalMultiset t b) (p : ℤ → Bool) :
    u.countP p = ∑ j ∈ (Finset.range (t + 1)).filter (fun j : ℕ ↦ p (j : ℤ) = true), b j := by
  have hfilt_eq : u.filter p = u.filter (fun z ↦ decide (p z = true)) := by simp
  rw [List.countP_eq_length_filter, hfilt_eq, ← Multiset.coe_card,
    ← Multiset.filter_coe (fun z : ℤ ↦ p z = true) u, hu]
  clear u hu hfilt_eq
  induction t with
  | zero =>
    rw [zeroIntervalMultiset_zero, multiset_filter_replicate]
    have hr : Finset.range 1 = {0} := rfl
    rw [hr, Finset.filter_singleton, Nat.cast_zero]
    by_cases hp : p (0 : ℤ) = true
    · rw [ite_eq_left hp, ite_eq_left hp, Finset.sum_singleton, Multiset.card_replicate]
    · rw [ite_eq_right hp, ite_eq_right hp, Finset.sum_empty, Multiset.card_zero]
  | succ t ih =>
    have hr : Finset.range (t + 1 + 1) = insert (t + 1) (Finset.range (t + 1)) :=
      Finset.range_add_one
    rw [zeroIntervalMultiset_succ, Multiset.filter_add, Multiset.card_add, ih,
      multiset_filter_replicate, hr, Finset.filter_insert]
    by_cases hp : p ((t + 1 : ℕ) : ℤ) = true
    · rw [ite_eq_left hp, ite_eq_left hp, Finset.sum_insert (by simp), Multiset.card_replicate,
        add_comm]
    · rw [ite_eq_right hp, ite_eq_right hp, Multiset.card_zero, add_zero]

private theorem kVnArrangements_zeroIntervalMultiset_zero (k : ℕ) (b : ℕ → ℕ) :
    kVnArrangements k (zeroIntervalMultiset 0 b) = {List.replicate (b 0) 0} := by
  ext v
  simp only [mem_kVnArrangements_iff, IsKVnArrangement, zeroIntervalMultiset_zero,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hv, _⟩
    have hlen : v.length = b 0 := by
      simpa using congrArg Multiset.card hv
    rw [← hlen, List.eq_replicate_iff]
    refine ⟨rfl, fun z hz ↦ ?_⟩
    have hz' : z ∈ (Multiset.replicate (b 0) (0 : ℤ)) := by
      rw [← hv]; exact Multiset.mem_coe.mpr hz
    exact Multiset.eq_of_mem_replicate hz'
  · rintro rfl
    refine ⟨Multiset.coe_replicate (b 0) (0 : ℤ), fun i hi ↦ ?_⟩
    rw [List.getElem_replicate, List.getElem_replicate, sub_self]
    exact Nat.cast_nonneg k

private theorem card_kVnArrangements_zeroIntervalMultiset_zero (k : ℕ) (b : ℕ → ℕ) :
    #(kVnArrangements k (zeroIntervalMultiset 0 b)) = 1 := by
  rw [kVnArrangements_zeroIntervalMultiset_zero, Finset.card_singleton]

private theorem kVnArrangements_zeroIntervalMultiset_succ_eq_biUnion (k t : ℕ) (b : ℕ → ℕ) :
    kVnArrangements k (zeroIntervalMultiset (t + 1) b) =
      (kVnArrangements k (zeroIntervalMultiset t b)).biUnion fun u ↦
        insertFrontAndAfter ((t + 1 : ℕ) : ℤ)
          (fun y ↦ decide (((t + 1 : ℕ) : ℤ) - y ≤ (k : ℤ))) u (b (t + 1)) := by
  let x : ℤ := ((t + 1 : ℕ) : ℤ)
  let p : ℤ → Bool := fun y ↦ decide (x - y ≤ (k : ℤ))
  ext v
  simp only [Finset.mem_biUnion, mem_kVnArrangements_iff, IsKVnArrangement,
    ← stepBound_iff_getElem]
  have hnotMem : ∀ u : List ℤ, (u : Multiset ℤ) = zeroIntervalMultiset t b → x ∉ u := by
    intro u hu hxu
    have hxu' : x ∈ zeroIntervalMultiset t b := by rw [← hu]; exact Multiset.mem_coe.mpr hxu
    have hbnd := mem_zeroIntervalMultiset_bounds hxu'
    omega
  constructor
  · rintro ⟨hvm, hvsb⟩
    have hmax : ∀ z ∈ v, z ≤ x := by
      intro z hz
      have hzM : z ∈ zeroIntervalMultiset (t + 1) b := by rw [← hvm]; exact Multiset.mem_coe.mpr hz
      exact (mem_zeroIntervalMultiset_bounds hzM).2
    rcases (stepBound_iff_filter_and_validPredecessors k x v hmax).mp hvsb with ⟨hfilt_sb, hvp⟩
    have hfilt_m : ((v.filter (· ≠ x) : List ℤ) : Multiset ℤ) = zeroIntervalMultiset t b := by
      ext z
      rw [← Multiset.filter_coe (· ≠ x) v, Multiset.count_filter]
      split_ifs with hzx
      · have hcnt :
            (zeroIntervalMultiset (t + 1) b).count z = (zeroIntervalMultiset t b).count z := by
          rw [zeroIntervalMultiset_succ, Multiset.count_add, Multiset.count_replicate,
            ite_eq_right (Ne.symm hzx), add_zero]
        rw [← hcnt, ← hvm, Multiset.coe_count]
      · push Not at hzx
        subst hzx
        symm
        rw [Multiset.count_eq_zero]
        intro hmem
        have hbnd := mem_zeroIntervalMultiset_bounds hmem
        omega
    have hcnt : v.count x = b (t + 1) := by
      have hx0 : x = 0 + ((t + 1 : ℕ) : ℤ) := by simp [x]
      rw [← Multiset.coe_count, hvm, zeroIntervalMultiset, hx0,
        count_intervalMultiset_add_nat 0 le_rfl b]
    refine ⟨v.filter (· ≠ x), ⟨hfilt_m, hfilt_sb⟩, ?_⟩
    exact (mem_insertFrontAndAfter_iff (hnotMem _ hfilt_m) (b (t + 1)) v).mpr ⟨rfl, hcnt, hvp⟩
  · rintro ⟨u, ⟨hum, husb⟩, hvins⟩
    rcases (mem_insertFrontAndAfter_iff (hnotMem u hum) (b (t + 1)) v).mp hvins with
      ⟨hfilt, hcnt, hvp⟩
    have hvm : (v : Multiset ℤ) = zeroIntervalMultiset (t + 1) b := by
      ext z
      rw [zeroIntervalMultiset_succ, Multiset.count_add, Multiset.count_replicate]
      by_cases hzx : x = z
      · subst hzx
        have hu0 : (zeroIntervalMultiset t b).count x = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          have hbnd := mem_zeroIntervalMultiset_bounds hmem
          omega
        rw [ite_eq_left rfl, hu0, zero_add, Multiset.coe_count, hcnt]
      · rw [ite_eq_right hzx, add_zero, ← hum, ← hfilt, ← Multiset.filter_coe (· ≠ x) v,
          Multiset.count_filter, ite_eq_left (Ne.symm hzx), Multiset.coe_count]
    have hmax : ∀ z ∈ v, z ≤ x := by
      intro z hz
      have hzM : z ∈ zeroIntervalMultiset (t + 1) b := by rw [← hvm]; exact Multiset.mem_coe.mpr hz
      exact (mem_zeroIntervalMultiset_bounds hzM).2
    refine ⟨hvm, (stepBound_iff_filter_and_validPredecessors k x v hmax).mpr ?_⟩
    rw [hfilt]
    exact ⟨husb, hvp⟩

private theorem card_kVnArrangements_zeroIntervalMultiset_succ (k t : ℕ) (b : ℕ → ℕ) :
    #(kVnArrangements k (zeroIntervalMultiset (t + 1) b)) =
      #(kVnArrangements k (zeroIntervalMultiset t b)) *
        ((∑ j ∈ (Finset.range (t + 1)).filter (fun j ↦ t + 1 ≤ j + k), b j) + b (t + 1)).choose
          (b (t + 1)) := by
  let x : ℤ := ((t + 1 : ℕ) : ℤ)
  let p : ℤ → Bool := fun y ↦ decide (x - y ≤ (k : ℤ))
  have hnotMem : ∀ u ∈ kVnArrangements k (zeroIntervalMultiset t b), x ∉ u := by
    intro u hu hxu
    rw [mem_kVnArrangements_iff] at hu
    have hxu' : x ∈ zeroIntervalMultiset t b := by rw [← hu.1]; exact Multiset.mem_coe.mpr hxu
    have hbnd := mem_zeroIntervalMultiset_bounds hxu'
    omega
  rw [kVnArrangements_zeroIntervalMultiset_succ_eq_biUnion, Finset.card_biUnion]
  · have hconst : ∀ u ∈ kVnArrangements k (zeroIntervalMultiset t b),
        #(insertFrontAndAfter x p u (b (t + 1))) =
          ((∑ j ∈ (Finset.range (t + 1)).filter (fun j ↦ t + 1 ≤ j + k), b j) + b (t + 1)).choose
            (b (t + 1)) := by
      intro u hu
      rw [card_insertFrontAndAfter (hnotMem u hu)]
      rw [mem_kVnArrangements_iff] at hu
      rw [countP_zeroIntervalMultiset hu.1]
      have hset : (Finset.range (t + 1)).filter (fun j : ℕ ↦ p (j : ℤ) = true) =
          (Finset.range (t + 1)).filter (fun j : ℕ ↦ t + 1 ≤ j + k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, p, x, decide_eq_true_eq]
        omega
      rw [hset]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  · intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    have hf₁ := ((mem_insertFrontAndAfter_iff (hnotMem u₁ hu₁) (b (t + 1)) v).mp hv₁).1
    have hf₂ := ((mem_insertFrontAndAfter_iff (hnotMem u₂ hu₂) (b (t + 1)) v).mp hv₂).1
    exact hne (hf₁.symm.trans hf₂)

/-! ### Enumeration of vn-Arrangements -/

/-- The number of vn-arrangements of `zeroIntervalMultiset t b` (`{0^(b 0), ..., t^(b t)}`) is
`∏ i ∈ Finset.range t, (b i + b (i + 1)).choose (b i)`. -/
theorem card_vnArrangements_zeroIntervalMultiset (t : ℕ) (b : ℕ → ℕ) :
    #(vnArrangements (zeroIntervalMultiset t b)) =
      ∏ i ∈ Finset.range t, (b i + b (i + 1)).choose (b i) := by
  simp only [vnArrangements]
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty]
    exact card_kVnArrangements_zeroIntervalMultiset_zero 1 b
  | succ t ih =>
    rw [card_kVnArrangements_zeroIntervalMultiset_succ, ih, Finset.prod_range_succ]
    congr 1
    have hfilt : (Finset.range (t + 1)).filter (fun j ↦ t + 1 ≤ j + 1) = {t} := by
      ext j; simp; omega
    rw [hfilt, Finset.sum_singleton, Nat.choose_symm_add]

/-- The number of vn-arrangements of `intervalMultiset a t b` (`{(a + i)^(b i) : 0 ≤ i ≤ t}`) is
`∏ i ∈ Finset.range t, (b i + b (i + 1)).choose (b i)`. -/
theorem card_vnArrangements_intervalMultiset (a : ℤ) (t : ℕ) (b : ℕ → ℕ) :
    #(vnArrangements (intervalMultiset a t b)) =
      ∏ i ∈ Finset.range t, (b i + b (i + 1)).choose (b i) := by
  rw [card_vnArrangements_intervalMultiset_eq_zero, card_vnArrangements_zeroIntervalMultiset]

/-- Natural-number interval enumeration: the multiset `∑ i ∈ Finset.range (t + 1), replicate (b i)
(q + i)` has `∏ i ∈ Finset.range t, (b i + b (i + 1)).choose (b i)` vn-arrangements. -/
theorem card_vnArrangementsNat_interval (q t : ℕ) (b : ℕ → ℕ) :
    #(vnArrangementsNat (∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) (q + i))) =
      ∏ i ∈ Finset.range t, (b i + b (i + 1)).choose (b i) := by
  rw [card_vnArrangementsNat_eq]
  have hmap : (∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) (q + i)).map Nat.cast =
      intervalMultiset (q : ℤ) t b := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, Multiset.map_add, ih, Multiset.map_replicate,
        intervalMultiset_succ, Nat.cast_add]
  rw [hmap, card_vnArrangements_intervalMultiset]

/-- Natural-number closed-interval enumeration: for `q ≤ L`, the multiset
`∑ i ∈ Finset.Icc q L, replicate (b i) i` has `∏ i ∈ Finset.Ico q L, (b i + b (i + 1)).choose (b i)`
vn-arrangements. -/
theorem card_vnArrangementsNat_Icc {q L : ℕ} (hqL : q ≤ L) (b : ℕ → ℕ) :
    #(vnArrangementsNat (∑ i ∈ Finset.Icc q L, Multiset.replicate (b i) i)) =
      ∏ i ∈ Finset.Ico q L, (b i + b (i + 1)).choose (b i) := by
  have hsum : ∑ i ∈ Finset.Icc q L, Multiset.replicate (b i) i =
      ∑ j ∈ Finset.range (L - q + 1), Multiset.replicate (b (q + j)) (q + j) := by
    apply Finset.sum_bij (fun i _ ↦ i - q)
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨q + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      have hqi : q + (i - q) = i := by omega
      rw [hqi]
  rw [hsum, card_vnArrangementsNat_interval]
  symm
  apply Finset.prod_bij (fun i _ ↦ i - q)
  · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨q + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Ico] at hi
    have h1 : q + (i - q) = i := by omega
    have h2 : q + (i - q + 1) = i + 1 := by omega
    rw [h1, h2]

/-! ### Consecutive Integer Sets and Indexing Discrepancy Witness -/

/-- The nodup multiset `{a, a + 1, ..., a + m - 1}` of `m` consecutive integers starting at `a`. -/
def consecutiveMultiset (a : ℤ) (m : ℕ) : Multiset ℤ :=
  (Finset.range m).val.map fun i : ℕ ↦ a + (i : ℤ)

theorem consecutiveMultiset_def (a : ℤ) (m : ℕ) :
    consecutiveMultiset a m = (Finset.range m).val.map fun i : ℕ ↦ a + (i : ℤ) := by
  rfl

@[simp]
theorem consecutiveMultiset_zero (a : ℤ) : consecutiveMultiset a 0 = 0 := by
  simp [consecutiveMultiset]

@[simp]
theorem card_consecutiveMultiset (a : ℤ) (m : ℕ) : (consecutiveMultiset a m).card = m := by
  simp [consecutiveMultiset]

/-- The multiset `consecutiveMultiset a m` has no duplicate elements. -/
theorem nodup_consecutiveMultiset (a : ℤ) (m : ℕ) : (consecutiveMultiset a m).Nodup := by
  refine (Finset.range m).nodup.map ?_
  intro i j (h : a + (i : ℤ) = a + (j : ℤ))
  omega

/-- For `1 ≤ m`, `consecutiveMultiset a m` coincides with `intervalMultiset a (m - 1) (fun _ ↦ 1)`.
-/
theorem consecutiveMultiset_eq_intervalMultiset (a : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    consecutiveMultiset a m = intervalMultiset a (m - 1) (fun _ ↦ 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [add_tsub_cancel_right]
  clear hm
  induction t with
  | zero => simp [consecutiveMultiset]
  | succ t ih =>
    rw [intervalMultiset_succ, ← ih, Multiset.replicate_one, add_comm _ {a + ↑(t + 1)},
      Multiset.singleton_add]
    simp [consecutiveMultiset, Finset.range_add_one]

/-- Under `intervalMultiset a t (fun _ ↦ 1)` (`{a, a + 1, ..., a + t}`, of cardinality `t + 1`),
the number of vn-arrangements is `2 ^ t`. -/
theorem card_vnArrangements_intervalMultiset_const_one (a : ℤ) (t : ℕ) :
    #(vnArrangements (intervalMultiset a t (fun _ ↦ 1))) = 2 ^ t := by
  rw [card_vnArrangements_intervalMultiset]
  simp

/-- Any set of `m ≥ 1` consecutive integers `{a, a + 1, ..., a + m - 1}` has `2 ^ (m - 1)`
vn-arrangements. -/
theorem card_vnArrangements_consecutiveMultiset (a : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    #(vnArrangements (consecutiveMultiset a m)) = 2 ^ (m - 1) := by
  rw [consecutiveMultiset_eq_intervalMultiset a hm, card_vnArrangements_intervalMultiset_const_one]

/-- Counterexample witness for `t = 1` under `zeroIntervalMultiset 1 (fun _ ↦ 1)` (`{0, 1}`):
the multiset `{0, 1}` of consecutive integers has `2` vn-arrangements (`[0, 1]` and `[1, 0]`),
which does not equal `2 ^ (1 - 1) = 1`. -/
theorem vnArrangements_zero_one_counterexample :
    #(vnArrangements (zeroIntervalMultiset 1 (fun _ ↦ 1))) = 2 ∧
      #(vnArrangements (zeroIntervalMultiset 1 (fun _ ↦ 1))) ≠ 2 ^ (1 - 1) := by
  have h : #(vnArrangements (zeroIntervalMultiset 1 (fun _ ↦ 1))) = 2 := by
    simpa [zeroIntervalMultiset] using card_vnArrangements_intervalMultiset_const_one 0 1
  exact ⟨h, by omega⟩

/-! ### General `k`-vn-Arrangements Formula -/

/-- When `t ≤ k`, the step bound `k` imposes no constraint on `zeroIntervalMultiset t b`, so the
number of `k`-vn-arrangements equals the multinomial coefficient
`Nat.multinomial (Finset.range (t + 1)) b`. -/
theorem card_kVnArrangements_zeroIntervalMultiset_of_le {k t : ℕ} (htk : t ≤ k) (b : ℕ → ℕ) :
    #(kVnArrangements k (zeroIntervalMultiset t b)) =
      Nat.multinomial (Finset.range (t + 1)) b := by
  induction t with
  | zero =>
    rw [card_kVnArrangements_zeroIntervalMultiset_zero, Finset.range_one, Nat.multinomial_singleton]
  | succ t ih =>
    have htk' : t ≤ k := by omega
    rw [card_kVnArrangements_zeroIntervalMultiset_succ, ih htk']
    have hfilt : (Finset.range (t + 1)).filter (fun j ↦ t + 1 ≤ j + k) = Finset.range (t + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      omega
    have hr : Finset.range (t + 1 + 1) = insert (t + 1) (Finset.range (t + 1)) :=
      Finset.range_add_one
    rw [hfilt, hr, Nat.multinomial_insert (by simp), add_comm (b (t + 1)), mul_comm]

/-- When `t ≤ k`, the number of `k`-vn-arrangements of `intervalMultiset a t b` equals
`Nat.multinomial (Finset.range (t + 1)) b`. -/
theorem card_kVnArrangements_intervalMultiset_of_le (a : ℤ) {k t : ℕ} (htk : t ≤ k)
    (b : ℕ → ℕ) :
    #(kVnArrangements k (intervalMultiset a t b)) =
      Nat.multinomial (Finset.range (t + 1)) b := by
  rw [card_kVnArrangements_intervalMultiset_eq_zero,
    card_kVnArrangements_zeroIntervalMultiset_of_le htk]

/-- For `k ≤ t`, the number of `k`-vn-arrangements of `zeroIntervalMultiset t b`
(`{0^(b 0), 1^(b 1), ..., t^(b t)}`) is the product of the initial multinomial coefficient
`Nat.multinomial (Finset.range (k + 1)) b` and
`∏ i ∈ Finset.Icc 1 (t - k), (∑ j ∈ Finset.Icc i (i + k), b j).choose (b (i + k))`. -/
theorem card_kVnArrangements_zeroIntervalMultiset {k t : ℕ} (hkt : k ≤ t) (b : ℕ → ℕ) :
    #(kVnArrangements k (zeroIntervalMultiset t b)) =
      Nat.multinomial (Finset.range (k + 1)) b *
        ∏ i ∈ Finset.Icc 1 (t - k), (∑ j ∈ Finset.Icc i (i + k), b j).choose (b (i + k)) := by
  induction t, hkt using Nat.le_induction with
  | base =>
    rw [card_kVnArrangements_zeroIntervalMultiset_of_le le_rfl, Nat.sub_self]
    simp
  | succ t hkt ih =>
    rw [card_kVnArrangements_zeroIntervalMultiset_succ, ih, mul_assoc]
    congr 1
    have hsub : t + 1 - k = (t - k) + 1 := by omega
    have hIcc : Finset.Icc 1 (t + 1 - k) = insert (t + 1 - k) (Finset.Icc 1 (t - k)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm]
    congr 1
    have hfilt : (Finset.range (t + 1)).filter (fun j ↦ t + 1 ≤ j + k) =
        Finset.Icc (t + 1 - k) t := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have hik : t + 1 - k + k = t + 1 := by omega
    have hIcc_sum : Finset.Icc (t + 1 - k) (t + 1) =
        insert (t + 1) (Finset.Icc (t + 1 - k) t) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hfilt, hik, hIcc_sum, Finset.sum_insert (by simp), add_comm (b (t + 1))]

/-- For `k ≤ t`, the number of `k`-vn-arrangements of `intervalMultiset a t b`
(`{(a + i)^(b i) : 0 ≤ i ≤ t}`) is the product of `Nat.multinomial (Finset.range (k + 1)) b` and
`∏ i ∈ Finset.Icc 1 (t - k), (∑ j ∈ Finset.Icc i (i + k), b j).choose (b (i + k))`. -/
theorem card_kVnArrangements_intervalMultiset (a : ℤ) {k t : ℕ} (hkt : k ≤ t) (b : ℕ → ℕ) :
    #(kVnArrangements k (intervalMultiset a t b)) =
      Nat.multinomial (Finset.range (k + 1)) b *
        ∏ i ∈ Finset.Icc 1 (t - k), (∑ j ∈ Finset.Icc i (i + k), b j).choose (b (i + k)) := by
  rw [card_kVnArrangements_intervalMultiset_eq_zero,
    card_kVnArrangements_zeroIntervalMultiset hkt]

end Papers.arxiv_2412_06856
