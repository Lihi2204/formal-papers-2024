module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Sorting.Counting
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Stable Counting Sort, Base-`B` Radix Sort, Suffix Order, and Kasai LCP Array

This module provides the linear-time bucket/radix sorting primitives, zero-padded suffix
lexicographic order, array scatter helpers, and Kasai's linear-time LCP array constructor used by
`SuffixArrayDC3.lean` and `LinearAC.lean`.

## Main definitions

* `countingSortPass`, `radixSortBase`, `radixSortTriple`: executable linear-time bucket/radix sorts.
* `charAt`, `tripleAt`, `suffixLt`, `AllPos`, `lcpLen`: zero-padded suffix order and LCP length.
* `scatterArray`: deterministic array scatter helper for linear-time rank tables.
* `kasaiLCP`: executable Kasai linear-time LCP array constructor with exact step counter.

## Main results

* `countingSortPass_spec`, `radixSortBase_spec`, `radixSortTriple_spec`: permutation, sortedness,
  stability, and exact RAM operation counts.
* `suffixLt_iff_listLex`, `lcpLen_le_of_suffixLt`, `kasai_shift`: suffix order and LCP properties.
* `kasaiLCP_spec`: exact `lcpLen` specification and `≤ 4 * T.size` step bound for `kasaiLCP`.
-/

public section

namespace Papers.arxiv_2407_17814

/-! ## Section 1: Stable Counting Sort & Base-`B` Radix Sort -/

section RadixSort

variable {β : Type}

/-- Insert each element of `ys` at the head of its bucket `buckets[key x]`. -/
def bucketScatter (key : β → ℕ) (buckets : Array (List β)) : List β → Array (List β)
  | [] => buckets
  | x :: rest =>
    let b := key x
    let buckets' :=
      if h : b < buckets.size then buckets.set b (x :: buckets[b]) else buckets
    bucketScatter key buckets' rest

private theorem bucketScatter_size (key : β → ℕ) (buckets : Array (List β)) (ys : List β) :
    (bucketScatter key buckets ys).size = buckets.size := by
  induction ys generalizing buckets with
  | nil => rfl
  | cons x rest ih =>
    unfold bucketScatter
    dsimp only
    split_ifs with h
    · rw [ih, Array.size_set]
    · exact ih _

private theorem bucketScatter_getElem (key : β → ℕ) (buckets : Array (List β)) (ys : List β)
    (b : ℕ) (hb : b < buckets.size) :
    (bucketScatter key buckets ys)[b]'(by rw [bucketScatter_size]; exact hb) =
      ys.reverse.filter (fun x => key x == b) ++ buckets[b] := by
  induction ys generalizing buckets with
  | nil => simp [bucketScatter]
  | cons x rest ih =>
    unfold bucketScatter
    dsimp only
    have hb' : b < (if h : key x < buckets.size then
        buckets.set (key x) (x :: buckets[key x]) else buckets).size := by
      split_ifs with h <;> simp [hb]
    rw [ih _ hb']
    simp only [List.reverse_cons, List.filter_append, List.filter_cons, List.filter_nil,
      List.append_assoc]
    by_cases hkx : key x = b
    · subst hkx
      simp only [beq_self_eq_true, ↓reduceIte, hb, ↓reduceDIte, Array.getElem_set_self,
        List.singleton_append]
    · split_ifs with hlt
      · have hne : key x ≠ b := hkx
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [Array.getElem_set_ne hlt hb hne]
      · simp [beq_false_of_ne hkx]

/-- One stable counting-sort pass over keys in `[0, K)` using `K` bucket lists.
Exact RAM cost: `K` (init buckets) + `xs.length` (reverse/scatter) + `K + xs.length` (flatten)
`= 2 * (K + xs.length)`. -/
def countingSortPass (K : ℕ) (key : β → ℕ) (xs : List β) : List β × ℕ :=
  let buckets := bucketScatter key (Array.replicate K []) xs.reverse
  (buckets.toList.flatten, 2 * (K + xs.length))

private theorem countingSortPass_eq_flatMap (K : ℕ) (key : β → ℕ) (xs : List β) :
    (countingSortPass K key xs).1 =
      (List.range K).flatMap (fun b => xs.filter (fun x => key x == b)) := by
  unfold countingSortPass
  dsimp only
  set buckets := bucketScatter key (Array.replicate K []) xs.reverse
  have hsz : buckets.size = K := by
    rw [bucketScatter_size, Array.size_replicate]
  have htoList : buckets.toList =
      (List.range K).map (fun b => xs.filter (fun x => key x == b)) := by
    refine List.ext_getElem (by simp [hsz]) fun b hb1 hb2 => ?_
    have hbK : b < K := by simpa using hb2
    rw [Array.getElem_toList, List.getElem_map, List.getElem_range]
    have hget := bucketScatter_getElem key (Array.replicate K []) xs.reverse b
      (by simp [hbK])
    simpa [buckets, List.reverse_reverse, Array.getElem_replicate] using hget
  rw [htoList]
  have hfm : ∀ (L : List ℕ) (f : ℕ → List β), (L.map f).flatten = L.flatMap f := by
    intro L f; induction L <;> simp [*]
  exact hfm _ _

/-- Splitting a list by a Boolean predicate preserves permutation. -/
theorem list_perm_filter_not (p : β → Bool) (l : List β) :
    (l.filter p ++ l.filter (fun x => !p x)).Perm l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, List.cons_append]
    · exact List.perm_middle.trans (ih.cons a)
    · exact ih.cons a

/-- Stable counting-sort pass preserves permutation (when all keys are `< K`), sorts by `key`,
preserves relative order `R` within equal keys, and runs in `2 * (K + xs.length)` operations. -/
theorem countingSortPass_spec (K : ℕ) (key : β → ℕ) (xs : List β)
    (hbound : ∀ x ∈ xs, key x < K) :
    let (ys, cost) := countingSortPass K key xs
    ys.Perm xs ∧
    ys.Pairwise (fun x y => key x ≤ key y) ∧
    (∀ R : β → β → Prop, xs.Pairwise R →
      ys.Pairwise (fun x y => key x < key y ∨ (key x = key y ∧ R x y))) ∧
    cost = 2 * (K + xs.length) := by
  have heq := countingSortPass_eq_flatMap K key xs
  have hperm : ∀ M (ys : List β), (∀ x ∈ ys, key x < M) →
      ((List.range M).flatMap fun b => ys.filter (fun x => key x == b)).Perm ys := by
    intro M
    induction M with
    | zero =>
      intro ys hbd
      cases ys with
      | nil => simp
      | cons x _ => exact absurd (hbd x List.mem_cons_self) (Nat.not_lt_zero _)
    | succ M ih =>
      intro ys hbd
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hpart : (ys.filter (fun x => decide (key x < M)) ++
          ys.filter (fun x => key x == M)).Perm ys := by
        have h1 := list_perm_filter_not (fun x => decide (key x < M)) ys
        have hfilt : ys.filter (fun x => !decide (key x < M)) =
            ys.filter (fun x => key x == M) := by
          refine List.filter_congr fun x hx => ?_
          have hlt := hbd x hx
          by_cases h : key x = M
          · simp [h]
          · have : key x < M := by omega
            simp [this, beq_false_of_ne h]
        rwa [hfilt] at h1
      have hsub : ∀ x ∈ ys.filter (fun x => decide (key x < M)), key x < M := by
        intro x hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      have hih := ih (ys.filter (fun x => decide (key x < M))) hsub
      have hsame : (List.range M).flatMap (fun b => ys.filter (fun x => key x == b)) =
          (List.range M).flatMap (fun b =>
            (ys.filter (fun x => decide (key x < M))).filter (fun x => key x == b)) := by
        refine List.flatMap_congr fun b hb => ?_
        have hbM : b < M := List.mem_range.mp hb
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases hkb : key x = b
        · simp [hkb, hbM]
        · simp [beq_false_of_ne hkb]
      rw [hsame]
      exact (hih.append_right _).trans hpart
  have hperm0 := hperm K xs hbound
  have hstab : ∀ R : β → β → Prop, xs.Pairwise R →
      ((List.range K).flatMap fun b => xs.filter (fun x => key x == b)).Pairwise
        (fun x y => key x < key y ∨ (key x = key y ∧ R x y)) := by
    intro R hR
    rw [List.pairwise_flatMap]
    refine ⟨fun b _ => ?_, ?_⟩
    · have hpf : (xs.filter (fun x => key x == b)).Pairwise R := hR.filter _
      have hmem : ∀ x ∈ xs.filter (fun x => key x == b), key x = b := fun x hx =>
        beq_iff_eq.mp (List.mem_filter.mp hx).2
      exact (hpf.imp_of_mem fun hx hy hr => Or.inr ⟨(hmem _ hx).trans (hmem _ hy).symm, hr⟩)
    · refine List.pairwise_lt_range.imp fun {b₁ b₂} hlt x hx y hy => ?_
      have hx' : key x = b₁ := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have hy' : key y = b₂ := beq_iff_eq.mp (List.mem_filter.mp hy).2
      exact Or.inl (by omega)
  have hsort : ((List.range K).flatMap fun b => xs.filter (fun x => key x == b)).Pairwise
      (fun x y => key x ≤ key y) := by
    have htriv : xs.Pairwise (fun _ _ => True) :=
      List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
    exact (hstab (fun _ _ => True) htriv).imp fun h => by rcases h with hlt | ⟨heq, _⟩ <;> omega
  unfold countingSortPass at heq ⊢
  dsimp only at heq ⊢
  rw [heq]
  exact ⟨hperm0, hsort, hstab, rfl⟩

/-- Compatibility bridge with `Cslib.Algorithms.CountingSort`: bucket `b` in `countingSortPass`
has exact cardinality `Nat.count (fun i => key i = b) n`. -/
theorem countingSortPass_bucket_count_eq (key : ℕ → ℕ) (n b : ℕ) :
    ((List.range n).filter (fun i => key i == b)).length =
      Nat.count (fun i => key i = b) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons,
      List.filter_nil, Nat.count_succ]
    by_cases h : key n = b <;> simp [h]

/-- `d`-pass LSD radix sort in base `B` on `key : β → ℕ` (for keys `< B^d`). -/
def radixSortBaseAux (B : ℕ) (key : β → ℕ) : ℕ → ℕ → List β → ℕ → List β × ℕ
  | 0, _, xs, cost => (xs, cost)
  | rem + 1, powB, xs, cost =>
    let (xs', stepCost) := countingSortPass B (fun x => (key x / powB) % B) xs
    radixSortBaseAux B key rem (powB * B) xs' (cost + stepCost)

/-- LSD radix sort in base `B` with `d` passes. -/
def radixSortBase (B d : ℕ) (key : β → ℕ) (xs : List β) : List β × ℕ :=
  radixSortBaseAux B key d 1 xs 0

/-- Specification of `radixSortBase`: for `B ≥ 2` and keys `< B^d`, produces a stable permutation
sorted by `key` in exact cost `2 * d * (B + xs.length)`. -/
theorem radixSortBase_spec (B d : ℕ) (hB : 2 ≤ B) (key : β → ℕ) (xs : List β)
    (hbound : ∀ x ∈ xs, key x < B ^ d) :
    let (ys, cost) := radixSortBase B d key xs
    ys.Perm xs ∧
    ys.Pairwise (fun x y => key x ≤ key y) ∧
    (∀ R : β → β → Prop, xs.Pairwise R →
      ys.Pairwise (fun x y => key x < key y ∨ (key x = key y ∧ R x y))) ∧
    cost = 2 * d * (B + xs.length) := by
  have hBpos : 0 < B := by omega
  have hmod_decomp : ∀ (m p : ℕ), m % B ^ (p + 1) = (m / B ^ p) % B * B ^ p + m % B ^ p := by
    intro m p
    have hbp : 0 < B ^ p := pow_pos hBpos p
    have h1 := Nat.div_add_mod m (B ^ p)
    have h2 := Nat.div_add_mod (m / B ^ p) B
    have hm_eq : m = (B ^ p * B) * (m / B ^ p / B) + ((m / B ^ p) % B * B ^ p + m % B ^ p) := by
      have : B ^ p * (m / B ^ p) = B ^ p * (B * (m / B ^ p / B) + (m / B ^ p) % B) := by
        rw [h2]
      nlinarith
    have hlt_rem : (m / B ^ p) % B * B ^ p + m % B ^ p < B ^ p * B := by
      have hdm : (m / B ^ p) % B < B := Nat.mod_lt _ hBpos
      have hrm : m % B ^ p < B ^ p := Nat.mod_lt _ hbp
      have hle : ((m / B ^ p) % B + 1) * B ^ p ≤ B * B ^ p := Nat.mul_le_mul_right _ hdm
      nlinarith
    rw [pow_succ]
    conv_lhs => rw [hm_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
  have haux : ∀ (rem p : ℕ) (cur : List β) (cost : ℕ),
      (∀ x ∈ cur, key x < B ^ (p + rem)) →
      cur.Pairwise (fun x y => key x % B ^ p ≤ key y % B ^ p) →
      let (ys, cost') := radixSortBaseAux B key rem (B ^ p) cur cost
      ys.Perm cur ∧
      (∀ R : β → β → Prop,
        cur.Pairwise (fun x y => key x % B ^ p < key y % B ^ p ∨
          (key x % B ^ p = key y % B ^ p ∧ R x y)) →
        ys.Pairwise (fun x y => key x < key y ∨ (key x = key y ∧ R x y))) ∧
      cost' = cost + 2 * rem * (B + cur.length) := by
    intro rem
    induction rem with
    | zero =>
      intro p cur cost hbd _
      rw [radixSortBaseAux]
      refine ⟨List.Perm.refl _, fun R hR => hR.imp_of_mem fun {x y} hx hy h => ?_, by simp⟩
      have hxlt : key x < B ^ p := by simpa using hbd x hx
      have hylt : key y < B ^ p := by simpa using hbd y hy
      rwa [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at h
    | succ rem ih =>
      intro p cur cost hbd hcur_sort
      have hmod : ∀ x ∈ cur, (key x / B ^ p) % B < B := fun _ _ => Nat.mod_lt _ hBpos
      have hcs := countingSortPass_spec B (fun x => (key x / B ^ p) % B) cur hmod
      rcases hcs_eq : countingSortPass B (fun x => (key x / B ^ p) % B) cur with ⟨cur', sc⟩
      rw [hcs_eq] at hcs
      obtain ⟨hperm1, _, hstab1, hsc⟩ := hcs
      have hbd' : ∀ x ∈ cur', key x < B ^ (p + 1 + rem) := by
        intro x hx
        have := hbd x (hperm1.subset hx)
        rwa [show p + 1 + rem = p + (rem + 1) by omega]
      have hlen' : cur'.length = cur.length := hperm1.length_eq
      have hsort' : cur'.Pairwise (fun x y => key x % B ^ (p + 1) ≤ key y % B ^ (p + 1)) := by
        have hstep := hstab1 (fun x y => key x % B ^ p ≤ key y % B ^ p) hcur_sort
        refine hstep.imp fun {x y} hxy => ?_
        have hx := hmod_decomp (key x) p
        have hy := hmod_decomp (key y) p
        have hxm : key x % B ^ p < B ^ p := Nat.mod_lt _ (pow_pos hBpos p)
        have hym : key y % B ^ p < B ^ p := Nat.mod_lt _ (pow_pos hBpos p)
        rw [hx, hy]
        rcases hxy with hlt | ⟨heq, hle⟩
        · have hmul : ((key x / B ^ p) % B + 1) * B ^ p ≤ (key y / B ^ p) % B * B ^ p :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at hmul
          have h0y := Nat.zero_le (key y % B ^ p)
          omega
        · rw [heq]; omega
      have hrec := ih (p + 1) cur' (cost + sc) hbd' hsort'
      unfold radixSortBaseAux
      rw [hcs_eq]
      dsimp only
      rw [← pow_succ]
      rcases hrx : radixSortBaseAux B key rem (B ^ (p + 1)) cur' (cost + sc) with ⟨ys, cost'⟩
      rw [hrx] at hrec
      dsimp only
      refine ⟨hrec.1.trans hperm1, fun R hR => ?_, ?_⟩
      · refine hrec.2.1 R ?_
        have hstep := hstab1 _ hR
        refine hstep.imp fun {x y} hxy => ?_
        have hx := hmod_decomp (key x) p
        have hy := hmod_decomp (key y) p
        have hxm : key x % B ^ p < B ^ p := Nat.mod_lt _ (pow_pos hBpos p)
        rw [hx, hy]
        rcases hxy with hlt | ⟨heq, hlow⟩
        · left
          have hmul : ((key x / B ^ p) % B + 1) * B ^ p ≤ (key y / B ^ p) % B * B ^ p :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at hmul
          have h0y := Nat.zero_le (key y % B ^ p)
          omega
        · rw [heq]
          rcases hlow with hlt | ⟨heqm, hr⟩
          · left; omega
          · right; exact ⟨by rw [heqm], hr⟩
      · rw [hrec.2.2, hsc, hlen']
        nlinarith
  have hpw0 : xs.Pairwise (fun x y => key x % B ^ 0 ≤ key y % B ^ 0) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => by simp [Nat.mod_one]
  have h0 := haux d 0 xs 0 (by simpa using hbound) hpw0
  simp only [pow_zero, Nat.mod_one] at h0
  unfold radixSortBase
  rcases hr : radixSortBaseAux B key d 1 xs 0 with ⟨ys, cost⟩
  rw [hr] at h0
  dsimp only at h0 ⊢
  have hstab : ∀ R : β → β → Prop, xs.Pairwise R →
      ys.Pairwise (fun x y => key x < key y ∨ (key x = key y ∧ R x y)) := fun R hR =>
    h0.2.1 R (hR.imp fun hr => Or.inr ⟨trivial, hr⟩)
  have hsort : ys.Pairwise (fun x y => key x ≤ key y) :=
    (hstab (fun _ _ => True) (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)).imp
      fun h => by rcases h with hlt | ⟨heq, _⟩ <;> omega
  exact ⟨h0.1, hsort, hstab, by simpa using h0.2.2⟩

/-- Lexicographic strict order on triples of natural numbers. -/
def tripleLt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- Unfolding characterization of `tripleLt`. -/
theorem tripleLt_iff (a b : ℕ × ℕ × ℕ) :
    tripleLt a b ↔
      a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))) := by
  rfl

/-- Three-pass stable counting sort on triples `(c0, c1, c2)` with entries `< K`,
running in exact cost `6 * (K + xs.length)`. -/
def radixSortTriple (K : ℕ) (key : β → ℕ × ℕ × ℕ) (xs : List β) : List β × ℕ :=
  let (xs2, c2) := countingSortPass K (fun x => (key x).2.2) xs
  let (xs1, c1) := countingSortPass K (fun x => (key x).2.1) xs2
  let (xs0, c0) := countingSortPass K (fun x => (key x).1) xs1
  (xs0, c2 + c1 + c0)

/-- Specification of `radixSortTriple`. -/
theorem radixSortTriple_spec (K : ℕ) (key : β → ℕ × ℕ × ℕ) (xs : List β)
    (hbound : ∀ x ∈ xs, (key x).1 < K ∧ (key x).2.1 < K ∧ (key x).2.2 < K) :
    let (ys, cost) := radixSortTriple K key xs
    ys.Perm xs ∧
    ys.Pairwise (fun x y => tripleLt (key x) (key y) ∨ key x = key y) ∧
    cost = 6 * (K + xs.length) := by
  have h2 := countingSortPass_spec K (fun x => (key x).2.2) xs (fun x hx => (hbound x hx).2.2)
  rcases e2 : countingSortPass K (fun x => (key x).2.2) xs with ⟨xs2, c2⟩
  rw [e2] at h2
  have h1 := countingSortPass_spec K (fun x => (key x).2.1) xs2
    (fun x hx => (hbound x (h2.1.subset hx)).2.1)
  rcases e1 : countingSortPass K (fun x => (key x).2.1) xs2 with ⟨xs1, c1⟩
  rw [e1] at h1
  have h0 := countingSortPass_spec K (fun x => (key x).1) xs1
    (fun x hx => (hbound x (h2.1.subset (h1.1.subset hx))).1)
  rcases e0 : countingSortPass K (fun x => (key x).1) xs1 with ⟨xs0, c0⟩
  rw [e0] at h0
  unfold radixSortTriple
  rw [e2]; dsimp only; rw [e1]; dsimp only; rw [e0]; dsimp only
  have hpw2 : xs2.Pairwise (fun x y => (key x).2.2 < (key y).2.2 ∨ (key x).2.2 = (key y).2.2) :=
    h2.2.1.imp fun h => by omega
  have hpw1 := h1.2.2.1 _ hpw2
  have hpw0 := h0.2.2.1 _ hpw1
  refine ⟨h0.1.trans (h1.1.trans h2.1), ?_, ?_⟩
  · refine hpw0.imp fun {x y} h => ?_
    rcases h with hlt0 | ⟨heq0, hlt1 | ⟨heq1, hlt2 | heq2⟩⟩
    · exact Or.inl (Or.inl hlt0)
    · exact Or.inl (Or.inr ⟨heq0, Or.inl hlt1⟩)
    · exact Or.inl (Or.inr ⟨heq0, Or.inr ⟨heq1, hlt2⟩⟩)
    · exact Or.inr (Prod.ext heq0 (Prod.ext heq1 heq2))
  · have l2 := h2.1.length_eq
    have l1 := h1.1.length_eq
    rw [h2.2.2.2, h1.2.2.2, h0.2.2.2, l1, l2]
    omega

end RadixSort

/-! ## Section 2: Zero-Padded Suffix Lexicographic Order and LCP Length -/

section SuffixOrder

/-- Zero-padded character access into `T`: returns `T[i]` for `i < T.size` and sentinel `0`
otherwise. -/
def charAt (T : Array ℕ) (i : ℕ) : ℕ :=
  if h : i < T.size then T[i] else 0

/-- `charAt T i = T[i]` when `i < T.size`. -/
theorem charAt_of_lt {T : Array ℕ} {i : ℕ} (hi : i < T.size) : charAt T i = T[i] := by
  simp [charAt, hi]

/-- `charAt T i = 0` when `T.size ≤ i`. -/
theorem charAt_of_ge {T : Array ℕ} {i : ℕ} (hi : T.size ≤ i) : charAt T i = 0 := by
  simp [charAt, show ¬ i < T.size by omega]

/-- Triple of zero-padded characters starting at position `i`. -/
def tripleAt (T : Array ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  (charAt T i, charAt T (i + 1), charAt T (i + 2))

/-- Component equation for `tripleAt`. -/
theorem tripleAt_eq (T : Array ℕ) (i : ℕ) :
    tripleAt T i = (charAt T i, charAt T (i + 1), charAt T (i + 2)) := by
  rfl

/-- Zero-padded suffix lexicographic strict order on positions `i, j` of `T`. -/
def suffixLt (T : Array ℕ) (i j : ℕ) : Prop :=
  ∃ k, (∀ t < k, charAt T (i + t) = charAt T (j + t)) ∧ charAt T (i + k) < charAt T (j + k)

/-- Unfolding characterization of `suffixLt`. -/
theorem suffixLt_iff_exists (T : Array ℕ) (i j : ℕ) :
    suffixLt T i j ↔
      ∃ k, (∀ t < k, charAt T (i + t) = charAt T (j + t)) ∧
        charAt T (i + k) < charAt T (j + k) := by
  rfl

/-- All entries of `T` are strictly positive (`≥ 1`), so out-of-bounds sentinel `0` is strictly
smaller than every character of `T`. -/
def AllPos (T : Array ℕ) : Prop :=
  ∀ i (hi : i < T.size), 0 < T[i]

/-- Unfolding characterization of `AllPos`. -/
theorem allPos_iff (T : Array ℕ) : AllPos T ↔ ∀ i (hi : i < T.size), 0 < T[i] := by
  rfl

theorem charAt_pos_iff {T : Array ℕ} (hpos : AllPos T) (i : ℕ) :
    0 < charAt T i ↔ i < T.size := by
  unfold charAt
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => hpos i h⟩
  · simp [h]

theorem charAt_eq_zero_iff {T : Array ℕ} (hpos : AllPos T) (i : ℕ) :
    charAt T i = 0 ↔ T.size ≤ i := by
  have := charAt_pos_iff hpos i
  omega

theorem suffixLt_irrefl (T : Array ℕ) (i : ℕ) : ¬ suffixLt T i i := by
  rintro ⟨k, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

theorem suffixLt_trans {T : Array ℕ} {i j k : ℕ} (h1 : suffixLt T i j) (h2 : suffixLt T j k) :
    suffixLt T i k := by
  rcases h1 with ⟨k₁, heq₁, hlt₁⟩
  rcases h2 with ⟨k₂, heq₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun t ht => (heq₁ t ht).trans (heq₂ t (lt_trans ht hlt)),
      (heq₂ k₁ hlt) ▸ hlt₁⟩
  · exact ⟨k₁, fun t ht => (heq₁ t ht).trans (heq₂ t ht), lt_trans hlt₁ hlt₂⟩
  · exact ⟨k₂, fun t ht => (heq₁ t (lt_trans ht hgt)).trans (heq₂ t ht),
      (heq₁ k₂ hgt).symm ▸ hlt₂⟩

theorem suffixLt_asymm {T : Array ℕ} {i j : ℕ} (h : suffixLt T i j) : ¬ suffixLt T j i :=
  fun h' => suffixLt_irrefl T i (suffixLt_trans h h')

/-- For positive arrays, distinct positions `i, j ≤ T.size` are strictly comparable under
`suffixLt`. -/
theorem suffixLt_trichotomy {T : Array ℕ} (hpos : AllPos T) {i j : ℕ}
    (hi : i ≤ T.size) (hj : j ≤ T.size) :
    suffixLt T i j ∨ i = j ∨ suffixLt T j i := by
  by_cases hij : i = j
  · exact Or.inr (Or.inl hij)
  · have hex : ∃ k, charAt T (i + k) ≠ charAt T (j + k) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨T.size - j, ?_⟩
        have h1 : 0 < charAt T (i + (T.size - j)) := (charAt_pos_iff hpos _).mpr (by omega)
        have h2 : charAt T (j + (T.size - j)) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
        omega
      · refine ⟨T.size - i, ?_⟩
        have h1 : charAt T (i + (T.size - i)) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
        have h2 : 0 < charAt T (j + (T.size - i)) := (charAt_pos_iff hpos _).mpr (by omega)
        omega
    classical
    let k := Nat.find hex
    have hk_ne : charAt T (i + k) ≠ charAt T (j + k) := Nat.find_spec hex
    have hk_min : ∀ t < k, charAt T (i + t) = charAt T (j + t) := fun t ht =>
      Classical.not_not.mp (Nat.find_min hex ht)
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨k, hk_min, hlt⟩
    · exact Or.inr (Or.inr ⟨k, fun t ht => (hk_min t ht).symm, hgt⟩)

/-- One-step character unfolding of `suffixLt`. -/
theorem suffixLt_iff_step (T : Array ℕ) (i j : ℕ) :
    suffixLt T i j ↔
      charAt T i < charAt T j ∨ (charAt T i = charAt T j ∧ suffixLt T (i + 1) (j + 1)) := by
  constructor
  · rintro ⟨k, heq, hlt⟩
    cases k with
    | zero => exact Or.inl (by simpa using hlt)
    | succ k =>
      right
      refine ⟨by simpa using heq 0 (Nat.zero_lt_succ k), k, fun t ht => ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1 t] using heq (t + 1) (Nat.succ_lt_succ ht)
      · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hlt
  · rintro (hlt | ⟨heq0, k, heq, hlt⟩)
    · exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), by simpa using hlt⟩
    · refine ⟨k + 1, fun t ht => ?_, ?_⟩
      · cases t with
        | zero => simpa using heq0
        | succ t =>
          simpa [Nat.add_assoc, Nat.add_comm 1 t] using heq t (Nat.lt_of_succ_lt_succ ht)
      · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hlt

/-- Two-step unfolding of `suffixLt`. -/
theorem suffixLt_iff_step2 (T : Array ℕ) (i j : ℕ) :
    suffixLt T i j ↔
      charAt T i < charAt T j ∨
        (charAt T i = charAt T j ∧
          (charAt T (i + 1) < charAt T (j + 1) ∨
            (charAt T (i + 1) = charAt T (j + 1) ∧ suffixLt T (i + 2) (j + 2)))) := by
  rw [suffixLt_iff_step, suffixLt_iff_step T (i + 1) (j + 1)]

/-- Three-step (triple) unfolding of `suffixLt`, used by DC3. -/
theorem suffixLt_iff_triple (T : Array ℕ) (i j : ℕ) :
    suffixLt T i j ↔
      tripleLt (tripleAt T i) (tripleAt T j) ∨
        (tripleAt T i = tripleAt T j ∧ suffixLt T (i + 3) (j + 3)) := by
  rw [suffixLt_iff_step2, suffixLt_iff_step T (i + 2) (j + 2)]
  simp only [tripleLt, tripleAt, Prod.mk.injEq]
  tauto

private theorem list_lex_cons_cons_iff {a b : ℕ} {l₁ l₂ : List ℕ} :
    List.Lex (· < ·) (a :: l₁) (b :: l₂) ↔ a < b ∨ (a = b ∧ List.Lex (· < ·) l₁ l₂) := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact Or.inl hlt
    | cons hrest => exact Or.inr ⟨rfl, hrest⟩
  · rintro (hlt | ⟨rfl, hrest⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons hrest

/-- Equivalence between `suffixLt` on a positive array `T` and standard `List.Lex (· < ·)` on
`T.toList.drop`. -/
theorem suffixLt_iff_listLex {T : Array ℕ} (hpos : AllPos T) (i j : ℕ) :
    suffixLt T i j ↔ List.Lex (· < ·) (T.toList.drop i) (T.toList.drop j) := by
  suffices h : ∀ d i j, T.size - i + (T.size - j) = d →
      (suffixLt T i j ↔ List.Lex (· < ·) (T.toList.drop i) (T.toList.drop j)) from
    h _ i j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd
    by_cases hi : i < T.size
    · by_cases hj : j < T.size
      · have hdi : T.toList.drop i = T[i] :: T.toList.drop (i + 1) := by
          rw [← Array.getElem_toList (h := hi)]
          exact List.drop_eq_getElem_cons (by simpa using hi)
        have hdj : T.toList.drop j = T[j] :: T.toList.drop (j + 1) := by
          rw [← Array.getElem_toList (h := hj)]
          exact List.drop_eq_getElem_cons (by simpa using hj)
        rw [hdi, hdj, suffixLt_iff_step, list_lex_cons_cons_iff]
        have hci : charAt T i = T[i] := by simp [charAt, hi]
        have hcj : charAt T j = T[j] := by simp [charAt, hj]
        rw [hci, hcj, ih (T.size - (i + 1) + (T.size - (j + 1))) (by omega) (i + 1) (j + 1) rfl]
      · have hdi : T.toList.drop i = T[i] :: T.toList.drop (i + 1) := by
          rw [← Array.getElem_toList (h := hi)]
          exact List.drop_eq_getElem_cons (by simpa using hi)
        have hdj : T.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
        rw [hdi, hdj]
        simp only [List.not_lex_nil, iff_false]
        intro hlt
        rw [suffixLt_iff_step] at hlt
        have hci : 0 < charAt T i := (charAt_pos_iff hpos i).mpr hi
        have hcj : charAt T j = 0 := (charAt_eq_zero_iff hpos j).mpr (by omega)
        omega
    · by_cases hj : j < T.size
      · have hdi : T.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
        have hdj : T.toList.drop j = T[j] :: T.toList.drop (j + 1) := by
          rw [← Array.getElem_toList (h := hj)]
          exact List.drop_eq_getElem_cons (by simpa using hj)
        rw [hdi, hdj]
        refine ⟨fun _ => List.Lex.nil, fun _ => ?_⟩
        rw [suffixLt_iff_step]
        left
        have hci : charAt T i = 0 := (charAt_eq_zero_iff hpos i).mpr (by omega)
        have hcj : 0 < charAt T j := (charAt_pos_iff hpos j).mpr hj
        omega
      · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
        simp only [List.not_lex_nil, iff_false]
        rintro ⟨k, _, hlt⟩
        have h1 : charAt T (i + k) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
        have h2 : charAt T (j + k) = 0 := (charAt_eq_zero_iff hpos _).mpr (by omega)
        omega

/-- Longest common prefix length of suffixes `i` and `j` of `T`, computed with fuel. -/
def lcpFrom (T : Array ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    if hi : i < T.size then
      if hj : j < T.size then
        if T[i] = T[j] then 1 + lcpFrom T (i + 1) (j + 1) fuel else 0
      else 0
    else 0

/-- Longest common prefix length of `T[i..]` and `T[j..]`. -/
def lcpLen (T : Array ℕ) (i j : ℕ) : ℕ :=
  lcpFrom T i j T.size

private theorem lcpFrom_spec (T : Array ℕ) :
    ∀ (fuel i j : ℕ), T.size - i ≤ fuel →
      (∀ t < lcpFrom T i j fuel, i + t < T.size ∧ j + t < T.size ∧
        charAt T (i + t) = charAt T (j + t)) ∧
      (i + lcpFrom T i j fuel ≥ T.size ∨ j + lcpFrom T i j fuel ≥ T.size ∨
        charAt T (i + lcpFrom T i j fuel) ≠ charAt T (j + lcpFrom T i j fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j hfuel
    refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), Or.inl (by simp [lcpFrom]; omega)⟩
  | succ fuel ih =>
    intro i j hfuel
    unfold lcpFrom
    split_ifs with hi hj heq
    · have hrec := ih (i + 1) (j + 1) (by omega)
      refine ⟨fun t ht => ?_, ?_⟩
      · cases t with
        | zero => simp [charAt, hi, hj, heq]
        | succ t =>
          have := hrec.1 t (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
      · rcases hrec.2 with h1 | h2 | h3
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by simpa [Nat.add_assoc, Nat.add_comm 1] using h3))
    · refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), Or.inr (Or.inr ?_)⟩
      simp [charAt, hi, hj, heq]
    · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), Or.inr (Or.inl (by omega))⟩
    · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), Or.inl (by omega)⟩

/-- Exact characterization of `lcpLen T i j`: `T[i..]` and `T[j..]` agree on all offsets
`< lcpLen T i j` and disagree (or terminate) at `lcpLen T i j`. -/
theorem lcpLen_spec (T : Array ℕ) (i j : ℕ) :
    (∀ t < lcpLen T i j, i + t < T.size ∧ j + t < T.size ∧
      charAt T (i + t) = charAt T (j + t)) ∧
    (i + lcpLen T i j ≥ T.size ∨ j + lcpLen T i j ≥ T.size ∨
      charAt T (i + lcpLen T i j) ≠ charAt T (j + lcpLen T i j)) :=
  lcpFrom_spec T T.size i j (Nat.sub_le _ _)

/-- Exact equality characterization of `lcpLen T i j`. -/
theorem lcpLen_eq_iff (T : Array ℕ) (i j m : ℕ) :
    lcpLen T i j = m ↔
      (∀ t < m, i + t < T.size ∧ j + t < T.size ∧ charAt T (i + t) = charAt T (j + t)) ∧
      (i + m ≥ T.size ∨ j + m ≥ T.size ∨ charAt T (i + m) ≠ charAt T (j + m)) := by
  constructor
  · rintro rfl; exact lcpLen_spec T i j
  · rintro ⟨hmatch, hstop⟩
    obtain ⟨hm', hs'⟩ := lcpLen_spec T i j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmatch (lcpLen T i j) hlt
      rcases hs' with h1 | h2 | h3 <;> omega
    · have := hm' m hgt
      rcases hstop with h1 | h2 | h3 <;> omega

theorem lcpLen_symm (T : Array ℕ) (i j : ℕ) : lcpLen T i j = lcpLen T j i := by
  rw [lcpLen_eq_iff]
  obtain ⟨hm, hs⟩ := lcpLen_spec T j i
  exact ⟨fun t ht => ⟨(hm t ht).2.1, (hm t ht).1, (hm t ht).2.2.symm⟩, by
    rcases hs with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3.symm)⟩

/-- Monotonicity of `lcpLen` along suffix lexicographic order: if `T[i..] < T[j..] < T[k..]`,
then `lcpLen T i k = min (lcpLen T i j) (lcpLen T j k)`, and in particular
`lcpLen T i k ≤ lcpLen T j k` and `lcpLen T i k ≤ lcpLen T i j`. -/
theorem lcpLen_le_of_suffixLt {T : Array ℕ} (hpos : AllPos T) {i j k : ℕ}
    (hij : suffixLt T i j) (hjk : suffixLt T j k) :
    lcpLen T i k ≤ lcpLen T i j ∧ lcpLen T i k ≤ lcpLen T j k := by
  obtain ⟨hmik, _⟩ := lcpLen_spec T i k
  have h1 : lcpLen T i k ≤ lcpLen T i j := by
    by_contra hgt
    have hlt : lcpLen T i j < lcpLen T i k := by omega
    obtain ⟨hmij, hsij⟩ := lcpLen_spec T i j
    have htik := hmik (lcpLen T i j) hlt
    have hlt_ij : charAt T (i + lcpLen T i j) < charAt T (j + lcpLen T i j) := by
      rcases hij with ⟨m, hm, hmlt⟩
      have hm_eq : m = lcpLen T i j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hml | hmg
        · have := hmij m hml; omega
        · have h1 := hm (lcpLen T i j) hmg
          rcases hsij with ha | hb | hc
          · omega
          · have hzero : charAt T (j + lcpLen T i j) = 0 := (charAt_eq_zero_iff hpos _).mpr hb
            have hpos_i : 0 < charAt T (i + lcpLen T i j) := (charAt_pos_iff hpos _).mpr htik.1
            omega
          · exact hc h1
      subst hm_eq; exact hmlt
    have hlt_jk : suffixLt T k j := by
      refine ⟨lcpLen T i j, fun t ht => ?_, ?_⟩
      · exact ((hmik t (lt_trans ht hlt)).2.2.symm).trans (hmij t ht).2.2
      · rw [← htik.2.2]; exact hlt_ij
    exact suffixLt_asymm hjk hlt_jk
  have h2 : lcpLen T i k ≤ lcpLen T j k := by
    by_contra hgt
    have hlt : lcpLen T j k < lcpLen T i k := by omega
    obtain ⟨hmjk, hsjk⟩ := lcpLen_spec T j k
    have htik := hmik (lcpLen T j k) hlt
    have hlt_jk : charAt T (j + lcpLen T j k) < charAt T (k + lcpLen T j k) := by
      rcases hjk with ⟨m, hm, hmlt⟩
      have hm_eq : m = lcpLen T j k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hml | hmg
        · have := hmjk m hml; omega
        · have h1 := hm (lcpLen T j k) hmg
          rcases hsjk with ha | hb | hc
          · have hzero : charAt T (j + lcpLen T j k) = 0 := (charAt_eq_zero_iff hpos _).mpr ha
            have hpos_k : 0 < charAt T (k + lcpLen T j k) := (charAt_pos_iff hpos _).mpr htik.2.1
            omega
          · omega
          · exact hc h1
      subst hm_eq; exact hmlt
    have hlt_ji : suffixLt T j i := by
      refine ⟨lcpLen T j k, fun t ht => ?_, ?_⟩
      · exact (hmjk t ht).2.2.trans (hmik t (lt_trans ht hlt)).2.2.symm
      · rw [htik.2.2]; exact hlt_jk
    exact suffixLt_asymm hij hlt_ji
  exact ⟨h1, h2⟩

/-- `lcpLen T i j` never exceeds `T.size`. -/
theorem lcpLen_le_size (T : Array ℕ) (i j : ℕ) : lcpLen T i j ≤ T.size := by
  by_contra hgt
  have := (lcpLen_spec T i j).1 T.size (by omega)
  omega

/-- Kasai's shift lemma: if `T[j..] < T[i..]` and `lcpLen T j i ≥ 1`, then
`T[j+1..] < T[i+1..]` and `lcpLen T j i - 1 ≤ lcpLen T (j + 1) (i + 1)`.
Moreover, if `lcpLen T j i ≥ 2`, then `j + 1 < T.size` and `i + 1 < T.size`. -/
theorem kasai_shift {T : Array ℕ} {i j : ℕ} (hji : suffixLt T j i) (h1 : 1 ≤ lcpLen T j i) :
    suffixLt T (j + 1) (i + 1) ∧
    lcpLen T j i - 1 ≤ lcpLen T (j + 1) (i + 1) ∧
    (2 ≤ lcpLen T j i → j + 1 < T.size ∧ i + 1 < T.size) := by
  obtain ⟨hm, _⟩ := lcpLen_spec T j i
  have h0 := hm 0 (by omega)
  have hchar0 : charAt T j = charAt T i := by simpa using h0.2.2
  have hlt1 : suffixLt T (j + 1) (i + 1) := by
    rw [suffixLt_iff_step] at hji
    rcases hji with hlt | ⟨_, hrest⟩
    · omega
    · exact hrest
  have hle : lcpLen T j i - 1 ≤ lcpLen T (j + 1) (i + 1) := by
    by_contra hgt
    have hlt : lcpLen T (j + 1) (i + 1) < lcpLen T j i - 1 := by omega
    obtain ⟨_, hs1⟩ := lcpLen_spec T (j + 1) (i + 1)
    have hmt := hm (lcpLen T (j + 1) (i + 1) + 1) (by omega)
    rcases hs1 with h1 | h2 | h3
    · omega
    · omega
    · have : charAt T (j + 1 + lcpLen T (j + 1) (i + 1)) =
          charAt T (i + 1 + lcpLen T (j + 1) (i + 1)) := by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hmt.2.2
      exact h3 this
  refine ⟨hlt1, hle, fun h2 => ?_⟩
  have h1' := hm 1 (by omega)
  exact ⟨h1'.1, h1'.2.1⟩

end SuffixOrder


/-! ## Section 3: Array Scatter Helpers -/

section Scatter

/-- Applies a list of in-bounds `(index, value)` assignments sequentially to an `Array ℕ`. -/
def scatterArray (arr : Array ℕ) : List (ℕ × ℕ) → Array ℕ
  | [] => arr
  | (i, v) :: rest =>
    let arr' := if h : i < arr.size then arr.set i v else arr
    scatterArray arr' rest

theorem scatterArray_size (arr : Array ℕ) (ps : List (ℕ × ℕ)) :
    (scatterArray arr ps).size = arr.size := by
  induction ps generalizing arr with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, v⟩
    unfold scatterArray
    split_ifs with h
    · rw [ih, Array.size_set]
    · exact ih _

theorem scatterArray_getElem_of_not_mem (arr : Array ℕ) (ps : List (ℕ × ℕ))
    {i : ℕ} (hi : i < arr.size) (hnot : i ∉ ps.map Prod.fst) :
    (scatterArray arr ps)[i]'(by rw [scatterArray_size]; exact hi) = arr[i] := by
  induction ps generalizing arr with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, u⟩
    have hne : k ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : i ∉ rest.map Prod.fst := fun h => hnot (List.mem_cons_of_mem _ h)
    unfold scatterArray
    have hi' : i < (if h : k < arr.size then arr.set k u else arr).size := by
      split_ifs with h <;> simp [hi]
    rw [ih _ hi' hnot']
    split_ifs with hk
    · exact Array.getElem_set_ne hk hi hne
    · rfl

theorem scatterArray_getElem_of_nodup (arr : Array ℕ) (ps : List (ℕ × ℕ))
    (hnd : (ps.map Prod.fst).Nodup) {i v : ℕ} (hi : i < arr.size) (hmem : (i, v) ∈ ps) :
    (scatterArray arr ps)[i]'(by rw [scatterArray_size]; exact hi) = v := by
  induction ps generalizing arr with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨j, w⟩
    have hnd' := List.nodup_cons.mp hnd
    unfold scatterArray
    have hi' : i < (if h : j < arr.size then arr.set j w else arr).size := by
      split_ifs with h <;> simp [hi]
    rcases List.mem_cons.mp hmem with heq | hmem'
    · injection heq with hji hwv; subst hji; subst hwv
      rw [scatterArray_getElem_of_not_mem _ rest hi' hnd'.1]
      simp [hi]
    · exact ih _ hnd'.2 hi' hmem'


end Scatter

/-! ## Section 4: Kasai's Linear-Time LCP Algorithm -/

section Kasai

/-- Advance `h` while `T[i + h] = T[j + h]`, returning `(finalH, steps)`. -/
def kasaiExtend (T : Array ℕ) (i j : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, h => (h, 0)
  | fuel + 1, h =>
    if hi : i + h < T.size then
      if hj : j + h < T.size then
        if T[i + h] = T[j + h] then
          let (h', steps) := kasaiExtend T i j fuel (h + 1)
          (h', steps + 1)
        else (h, 1)
      else (h, 1)
    else (h, 1)

private theorem kasaiExtend_spec (T : Array ℕ) (i j : ℕ) :
    ∀ (fuel h : ℕ), T.size - (i + h) ≤ fuel → h ≤ lcpLen T i j →
      let (h', steps) := kasaiExtend T i j fuel h
      h' = lcpLen T i j ∧ steps ≤ (h' - h) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hfuel hle
    have hi : T.size ≤ i + h := by omega
    obtain ⟨hm, _⟩ := lcpLen_spec T i j
    have heq : h = lcpLen T i j := by
      by_contra hne
      have := hm h (by omega)
      omega
    simp [kasaiExtend, heq]
  | succ fuel ih =>
    intro h hfuel hle
    unfold kasaiExtend
    obtain ⟨hm, hs⟩ := lcpLen_spec T i j
    split_ifs with hi hj heq
    · have hlt : h < lcpLen T i j := by
        by_contra hge
        have heqh : lcpLen T i j = h := by omega
        rw [heqh] at hs
        rcases hs with h1 | h2 | h3
        · omega
        · omega
        · simp [charAt, hi, hj, heq] at h3
      have hrec := ih (h + 1) (by omega) (by omega)
      rcases hke : kasaiExtend T i j fuel (h + 1) with ⟨h', steps⟩
      rw [hke] at hrec
      dsimp only
      exact ⟨hrec.1, by omega⟩
    · have heqh : h = lcpLen T i j := by
        by_contra hne
        have hmh := hm h (by omega)
        simp only [charAt, hi, hj, ↓reduceDIte, true_and] at hmh
        exact heq hmh
      exact ⟨heqh, by omega⟩
    · have heqh : h = lcpLen T i j := by
        by_contra hne
        have hmh := hm h (by omega)
        omega
      exact ⟨heqh, by omega⟩
    · have heqh : h = lcpLen T i j := by
        by_contra hne
        have hmh := hm h (by omega)
        omega
      exact ⟨heqh, by omega⟩

/-- Main Kasai loop over text positions `i = 0 .. T.size - 1`. -/
def kasaiLoop (T sa rank : Array ℕ) : ℕ → ℕ → Array ℕ → ℕ → Array ℕ × ℕ
  | 0, _, lcp, cost => (lcp, cost)
  | rem + 1, h, lcp, cost =>
    let i := T.size - (rem + 1)
    let r := rank.getD i 0
    if hr : 0 < r ∧ r < sa.size then
      let j := sa[r - 1]'(by omega)
      let (h', steps) := kasaiExtend T i j (T.size - h + 1) h
      let lcp' := if hl : r < lcp.size then lcp.set r h' else lcp
      kasaiLoop T sa rank rem (h' - 1) lcp' (cost + steps + 1)
    else
      kasaiLoop T sa rank rem 0 lcp (cost + 1)

/-- **Kasai's Linear-Time LCP Algorithm**: computes `lcp : Array ℕ` of size `T.size` where
`lcp[0] = 0` and `lcp[r] = lcpLen T sa[r - 1] sa[r]` for `1 ≤ r < T.size`, in `≤ 5 * T.size`
operations. -/
def kasaiLCP (T sa : Array ℕ) : Array ℕ × ℕ :=
  let N := T.size
  let rank := scatterArray (Array.replicate N 0) (sa.toList.zipIdx 0)
  let (lcp, loopCost) := kasaiLoop T sa rank N 0 (Array.replicate N 0) 0
  (lcp, N + loopCost)

/-- `List.zipIdx` preserves elements in the first component. -/
theorem list_map_fst_zipIdx {γ : Type*} (L : List γ) (k : ℕ) :
    (L.zipIdx k).map Prod.fst = L := by
  induction L generalizing k with
  | nil => rfl
  | cons a rest ih => simp [List.zipIdx_cons, ih]

/-- Every indexed element `(L[i], k + i)` belongs to `L.zipIdx k`. -/
theorem list_mem_zipIdx_of_getElem {γ : Type*} (L : List γ) (k i : ℕ) (hi : i < L.length) :
    (L[i], k + i) ∈ L.zipIdx k := by
  induction L generalizing k i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp [List.zipIdx_cons]
    | succ i =>
      rw [List.zipIdx_cons]
      have hrec := ih (k + 1) i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using List.mem_cons_of_mem (a, k) hrec

/-- Correctness and `≤ 5 * T.size` linear time bound of `kasaiLCP`. -/
theorem kasaiLCP_spec {T sa : Array ℕ} (hpos : AllPos T)
    (hperm : sa.toList.Perm (List.range T.size))
    (hsort : sa.toList.Pairwise (suffixLt T)) :
    let (lcp, cost) := kasaiLCP T sa
    (∃ hsz : lcp.size = T.size,
      (∀ h0 : 0 < T.size, lcp[0]'(by omega) = 0) ∧
      (∀ r (hr : r < T.size), 0 < r →
        lcp[r]'(by omega) = lcpLen T (sa[r - 1]'(by
          have := hperm.length_eq; simp at this; omega))
          (sa[r]'(by have := hperm.length_eq; simp at this; omega)))) ∧
    cost ≤ 5 * T.size := by
  set N := T.size
  have hsalen : sa.size = N := by
    have := hperm.length_eq; simpa using this
  have hsalen_list : sa.toList.length = N := by simpa using hsalen
  have hsa_nd : sa.toList.Nodup := hperm.nodup_iff.mpr List.nodup_range
  set rank := scatterArray (Array.replicate N 0) (sa.toList.zipIdx 0)
  have hrank_sz : rank.size = N := by simp [rank, scatterArray_size]
  have hzip_nd : ((sa.toList.zipIdx 0).map Prod.fst).Nodup := by
    rwa [list_map_fst_zipIdx]
  have hrank_spec : ∀ r (hr : r < N),
      rank.getD (sa[r]'(by omega)) 0 = r := by
    intro r hr
    have hmem : (sa[r]'(by omega), r) ∈ sa.toList.zipIdx 0 := by
      have hm := list_mem_zipIdx_of_getElem sa.toList 0 r (by simpa [hsalen] using hr)
      simpa [Array.getElem_toList] using hm
    have hi_lt : sa[r]'(by omega) < N := by
      have hm : sa[r]'(by omega) ∈ sa.toList := by
        rw [← Array.getElem_toList]; exact List.getElem_mem _
      exact List.mem_range.mp (hperm.subset hm)
    have hget := scatterArray_getElem_of_nodup (Array.replicate N 0) (sa.toList.zipIdx 0)
      hzip_nd (by simp [hi_lt]) hmem
    simp only [Array.getD, show sa[r]'(by omega) < rank.size by omega, ↓reduceDIte]
    exact hget
  have hsa_rank : ∀ i (hi : i < N),
      ∃ hr : rank.getD i 0 < N, sa[rank.getD i 0]'(by omega) = i := by
    intro i hi
    have hm : i ∈ sa.toList := hperm.symm.subset (List.mem_range.mpr hi)
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hm
    have hrN : r < N := by simpa [hsalen] using hr
    have hget' : sa[r]'(by omega) = i := by simpa [Array.getElem_toList] using hget
    have hrk : rank.getD i 0 = r := hget' ▸ hrank_spec r hrN
    refine ⟨by omega, ?_⟩
    simpa [hrk] using hget'
  have hrank_inj : ∀ a b, a < N → b < N → rank.getD a 0 = rank.getD b 0 → a = b := by
    intro a b ha hb heq
    have h1 := (hsa_rank a ha).2
    have h2 := (hsa_rank b hb).2
    have h3 : sa.getD (rank.getD a 0) 0 = sa.getD (rank.getD b 0) 0 := congrArg (sa.getD · 0) heq
    simp only [Array.getD, show rank.getD a 0 < sa.size by have := (hsa_rank a ha).1; omega,
      show rank.getD b 0 < sa.size by have := (hsa_rank b hb).1; omega, ↓reduceDIte] at h3
    exact h1.symm.trans (h3.trans h2)
  have hpw_sa := List.pairwise_iff_getElem.mp hsort
  have hloop : ∀ (rem h : ℕ) (lcp : Array ℕ) (cost : ℕ)
      (hrem : rem ≤ N) (_hhN : h ≤ N) (hsz : lcp.size = N),
      (∀ h0 : 0 < N, lcp[0]'(by omega) = 0) →
      (∀ i (hi : i < N - rem), 0 < rank.getD i 0 →
        lcp[rank.getD i 0]'(by have := (hsa_rank i (by omega)).1; omega) =
          lcpLen T (sa[rank.getD i 0 - 1]'(by have := (hsa_rank i (by omega)).1; omega)) i) →
      (rem > 0 → rank.getD (N - rem) 0 = 0 → h = 0) →
      (∀ (hrem_pos : rem > 0), 0 < rank.getD (N - rem) 0 →
        h ≤ lcpLen T (sa[rank.getD (N - rem) 0 - 1]'(by
          have := (hsa_rank (N - rem) (by omega)).1; omega)) (N - rem)) →
      let (lcp', cost') := kasaiLoop T sa rank rem h lcp cost
      (∃ hsz' : lcp'.size = N,
        (∀ h0 : 0 < N, lcp'[0]'(by omega) = 0) ∧
        (∀ i (hi : i < N), 0 < rank.getD i 0 →
          lcp'[rank.getD i 0]'(by have := (hsa_rank i hi).1; omega) =
            lcpLen T (sa[rank.getD i 0 - 1]'(by have := (hsa_rank i hi).1; omega)) i)) ∧
      cost' + h ≤ cost + 3 * rem + N := by
    intro rem
    induction rem with
    | zero =>
      intro h lcp cost _ hhN hsz h0 hdone _ _
      rw [kasaiLoop]
      refine ⟨⟨hsz, h0, by simpa using hdone⟩, by omega⟩
    | succ rem ih =>
      intro h lcp cost hrem hhN hsz h0 hdone hzero hinv
      set i := N - (rem + 1)
      have hiN : i < N := by omega
      have hrk := hsa_rank i hiN
      have hrlt : rank.getD i 0 < N := hrk.1
      set r := rank.getD i 0
      unfold kasaiLoop
      dsimp only
      by_cases hrpos : 0 < rank.getD (T.size - (rem + 1)) 0 ∧
          rank.getD (T.size - (rem + 1)) 0 < sa.size
      · simp only [dite_eq_left hrpos]
        have hrpos' : 0 < r ∧ r < sa.size := hrpos
        set j := sa[r - 1]'(by omega)
        have hle_h : h ≤ lcpLen T j i := hinv (by omega) hrpos'.1
        have hke := kasaiExtend_spec T i j (N - h + 1) h (by omega)
          (by rw [lcpLen_symm]; exact hle_h)
        let h' := (kasaiExtend T i j (N - h + 1) h).1
        let steps := (kasaiExtend T i j (N - h + 1) h).2
        have hh'_eq : h' = lcpLen T j i := hke.1.trans (lcpLen_symm T i j)
        have hh'_le : h' ≤ N := hh'_eq ▸ lcpLen_le_size T j i
        set lcp₁ := if hl : r < lcp.size then lcp.set r h' else lcp
        have hlcp₁_sz : lcp₁.size = N := by
          simp only [lcp₁]; split_ifs <;> simp [hsz]
        have hlcp₁_r : lcp₁[r]'(by omega) = h' := by simp [lcp₁, show r < lcp.size by omega]
        have hlcp₁_0 : ∀ h0' : 0 < N, lcp₁[0]'(by omega) = 0 := by
          intro h0'
          have hne0 : r ≠ 0 := by omega
          simp only [lcp₁, show r < lcp.size by omega, ↓reduceDIte]
          rw [Array.getElem_set_ne (by omega) (by omega) hne0]
          exact h0 h0'
        have hdone₁ : ∀ i' (hi' : i' < N - rem), 0 < rank.getD i' 0 →
            lcp₁[rank.getD i' 0]'(by have := (hsa_rank i' (by omega)).1; omega) =
              lcpLen T (sa[rank.getD i' 0 - 1]'(by
                have := (hsa_rank i' (by omega)).1; omega)) i' := by
          intro i' hi' hr'
          by_cases heqi : i' = i
          · subst heqi
            rw [hlcp₁_r, hh'_eq]
          · have hne_r : r ≠ rank.getD i' 0 := fun heqr =>
              heqi (hrank_inj i i' hiN (by omega) heqr).symm
            have hr'lt : rank.getD i' 0 < lcp.size := by
              have := (hsa_rank i' (by omega)).1; omega
            simp only [lcp₁, show r < lcp.size by omega, ↓reduceDIte]
            rw [Array.getElem_set_ne (by omega) hr'lt hne_r]
            exact hdone i' (by omega) hr'
        have hzero₁ : rem > 0 → rank.getD (N - rem) 0 = 0 → h' - 1 = 0 := by
          intro hrem_pos hr1_zero
          by_cases hh'2 : h' ≤ 1
          · omega
          · exfalso
            have hji : suffixLt T j i := by
              have hpw := hpw_sa (r - 1) r (by omega) (by omega) (by omega)
              simp only [Array.getElem_toList, r] at hpw
              rw [hrk.2] at hpw
              exact hpw
            have hsh := kasai_shift hji (by omega)
            obtain ⟨hj1_lt, hi1_lt⟩ := hsh.2.2 (by omega)
            have hi1_eq : i + 1 = N - rem := by omega
            have hrk1 := hsa_rank (i + 1) hi1_lt
            have hrkj1 := hsa_rank (j + 1) hj1_lt
            have hrk1_lt : rank.getD (i + 1) 0 < N := hrk1.1
            have hrkj1_lt : rank.getD (j + 1) 0 < N := hrkj1.1
            have hr1_eq0 : rank.getD (i + 1) 0 = 0 := hi1_eq ▸ hr1_zero
            by_cases hjeq : rank.getD (j + 1) 0 = 0
            · have : j + 1 = i + 1 :=
                hrank_inj (j + 1) (i + 1) hj1_lt hi1_lt (hjeq.trans hr1_eq0.symm)
              exact suffixLt_irrefl T (i + 1) (this ▸ hsh.1)
            · have hpw := hpw_sa (rank.getD (i + 1) 0) (rank.getD (j + 1) 0)
                (by omega) (by omega) (by omega)
              simp only [Array.getElem_toList, hrk1.2, hrkj1.2] at hpw
              exact suffixLt_asymm hsh.1 hpw
        have hinv₁ : ∀ (hrem_pos : rem > 0), 0 < rank.getD (N - rem) 0 →
            h' - 1 ≤ lcpLen T (sa[rank.getD (N - rem) 0 - 1]'(by
              have := (hsa_rank (N - rem) (by omega)).1; omega)) (N - rem) := by
          intro hrem_pos hr1_pos
          by_cases hh'2 : h' ≤ 1
          · omega
          · have hji : suffixLt T j i := by
              have hpw := hpw_sa (r - 1) r (by omega) (by omega) (by omega)
              simp only [Array.getElem_toList, r] at hpw
              rw [hrk.2] at hpw
              exact hpw
            have hsh := kasai_shift hji (by omega)
            obtain ⟨hj1_lt, hi1_lt⟩ := hsh.2.2 (by omega)
            have hi1_eq : i + 1 = N - rem := by omega
            set r1 := rank.getD (i + 1) 0
            have hrk1 := hsa_rank (i + 1) hi1_lt
            have hrkj1 := hsa_rank (j + 1) hj1_lt
            have hrk1_lt : r1 < N := hrk1.1
            have hrkj1_lt : rank.getD (j + 1) 0 < N := hrkj1.1
            have hrk_lt : rank.getD (j + 1) 0 < r1 := by
              by_contra hge
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
              · have : j + 1 = i + 1 := hrank_inj (j + 1) (i + 1) hj1_lt hi1_lt heq.symm
                exact suffixLt_irrefl T (i + 1) (this ▸ hsh.1)
              · have hpw := hpw_sa r1 (rank.getD (j + 1) 0) (by omega) (by omega) hgt
                simp only [Array.getElem_toList, r1, hrk1.2, hrkj1.2] at hpw
                exact suffixLt_asymm hsh.1 hpw
            suffices hgoal : h' - 1 ≤ lcpLen T (sa[r1 - 1]'(by omega)) (i + 1) by
              have hsa_eq : sa[rank.getD (N - rem) 0 - 1]'(by
                  have := (hsa_rank (N - rem) (by omega)).1; omega) =
                  sa[r1 - 1]'(by omega) := by
                simp only [r1, hi1_eq]
              rw [hsa_eq, ← hi1_eq]
              exact hgoal
            by_cases hkeq : rank.getD (j + 1) 0 = r1 - 1
            · have hseq : sa[r1 - 1]'(by omega) = j + 1 := by
                have h3 : sa.getD (r1 - 1) 0 = sa.getD (rank.getD (j + 1) 0) 0 :=
                  congrArg (sa.getD · 0) hkeq.symm
                simp only [Array.getD, show r1 - 1 < sa.size by omega,
                  show rank.getD (j + 1) 0 < sa.size by omega, ↓reduceDIte] at h3
                exact h3.trans hrkj1.2
              rw [hseq]; omega
            · have hlt_jk : suffixLt T (j + 1) (sa[r1 - 1]'(by omega)) := by
                have hpw := hpw_sa (rank.getD (j + 1) 0) (r1 - 1)
                  (by omega) (by omega) (by omega)
                simp only [Array.getElem_toList] at hpw
                rw [hrkj1.2] at hpw
                exact hpw
              have hlt_ki : suffixLt T (sa[r1 - 1]'(by omega)) (i + 1) := by
                have hpw := hpw_sa (r1 - 1) r1 (by omega) (by omega) (by omega)
                simp only [Array.getElem_toList, r1] at hpw
                rw [hrk1.2] at hpw
                exact hpw
              have hmono := (lcpLen_le_of_suffixLt hpos hlt_jk hlt_ki).2
              omega
        have hrec := ih (h' - 1) lcp₁ (cost + steps + 1) (by omega) (by omega) hlcp₁_sz hlcp₁_0
          hdone₁ hzero₁ hinv₁
        have hsteps : steps ≤ h' - h + 1 := hke.2
        have hrec2 : (kasaiLoop T sa rank rem (h' - 1) lcp₁ (cost + steps + 1)).2 + (h' - 1) ≤
            cost + steps + 1 + 3 * rem + N := hrec.2
        refine ⟨hrec.1, ?_⟩
        change (kasaiLoop T sa rank rem (h' - 1) lcp₁ (cost + steps + 1)).2 + h ≤ _
        omega
      · simp only [dite_eq_right hrpos]
        have hrpos' : ¬ (0 < r ∧ r < sa.size) := hrpos
        have hr0 : r = 0 := by omega
        have hh0 : h = 0 := hzero (by omega) hr0
        have hdone₁ : ∀ i' (hi' : i' < N - rem), 0 < rank.getD i' 0 →
            lcp[rank.getD i' 0]'(by have := (hsa_rank i' (by omega)).1; omega) =
              lcpLen T (sa[rank.getD i' 0 - 1]'(by
                have := (hsa_rank i' (by omega)).1; omega)) i' := by
          intro i' hi' hr'
          have hne : i' ≠ i := fun h => by subst h; omega
          exact hdone i' (by omega) hr'
        have hrec := ih 0 lcp (cost + 1) (by omega) (Nat.zero_le N) hsz h0 hdone₁
          (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
        exact ⟨hrec.1, by omega⟩
  have hrun := hloop N 0 (Array.replicate N 0) 0 le_rfl (Nat.zero_le N) (by simp)
    (fun h0 => by simp) (fun i hi => by omega) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
  unfold kasaiLCP
  dsimp only
  rcases hkl : kasaiLoop T sa rank N 0 (Array.replicate N 0) 0 with ⟨lcp, loopCost⟩
  rw [hkl] at hrun
  dsimp only
  rcases hrun with ⟨⟨hlcp_sz, hlcp_0, hlcp_all⟩, hcost⟩
  refine ⟨⟨hlcp_sz, hlcp_0, fun r hr hrpos => ?_⟩, by omega⟩
  set i := sa[r]'(by omega)
  have hiN : i < N := by
    have hm : i ∈ sa.toList := by
      simp only [i, ← Array.getElem_toList]; exact List.getElem_mem _
    exact List.mem_range.mp (hperm.subset hm)
  have hrk : rank.getD i 0 = r := hrank_spec r hr
  have hres := hlcp_all i hiN (by omega)
  simpa [hrk, i] using hres

end Kasai

end Papers.arxiv_2407_17814
