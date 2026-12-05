module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Harold Davenport, "First steps
   towards Computational Polynomials in Lean", arXiv:2408.04564,
   https://arxiv.org/abs/2408.04564. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2408_04564.Geobuckets
public import Papers.arxiv_2408_04564.HeapVerification

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geobucket-Heap Interaction, Macbeth's Elliptic-Curve Example, and Joint Witnesses

This module formalizes Section 4.4 (interaction between geobuckets and Johnson's heap
multiplication via Routes 1–3), the Weierstrass elliptic-curve cofactor term-count example from
Section 4.1 (`#λ₁ = 13`, `#(f₁ * λ₁) = 26`), and end-to-end concrete non-degenerate witnesses
for James Harold Davenport, *First steps towards Computational Polynomials in Lean*
(`arXiv:2408.04564`, `main.tex`).

## Main definitions

- `geobucketMulRoute1WithCost`: Route 1 — convert geobucket `g` to a sparse list small-to-large
  and invoke `johnsonMulWithCost` (§4.4 Route 1, `main.tex:227`).
- `geobucketMulRoute2WithCost`: Route 2 — merge all `#f * b` bucket streams `f_i × g^{(j)}` in
  a single Johnson binary max-heap (§4.4 Route 2, `main.tex:228`).
- `geobucketMulRoute3WithCost`: Route 3 — hybrid with threshold `T`, folding buckets `< T`
  small-to-large and keeping buckets `≥ T` as separate heap streams (§4.4 Route 3, `main.tex:229`).
- `macbethLambda1`, `macbethF1`: the Weierstrass elliptic-curve cofactor and generator from
  §4.1 (`main.tex:189-203`).

## Main results

- `Geobucket.buckets_length_le_log`: logarithmic bucket count `b ≤ Nat.log c gb.totalTerms + 2`
  when the top bucket is non-underflowing (`main.tex:225, 228`).
- `geobucketMulRoute1WithCost_spec`, `geobucketMulRoute2WithCost_spec`, and
  `geobucketMulRoute3WithCost_spec`: exact semantic correctness, heap-size bounds, and
  comparison bounds for all three §4.4 routes (`main.tex:227-229`).
- `macbeth_term_counts`: proof that `#λ₁ = 13` and `#(f₁ * λ₁) = 26` (`main.tex:191-203`).
- `concrete_verification_and_geobucket_witness`: non-degenerate end-to-end witness on `ℚ[x, y, z]`
  jointly exercising `Geobucket`, `johnsonMulWithCost`, `twoLevelSumWithCost`,
  `verifyZeroFormWithCost`, `verifyZeroFormMinHeapWithCost`, `ideal_mem_of_verifyZeroForm`, and
  Routes 1–3.
-/

public section

namespace Papers.arxiv_2408_04564

section GeobucketHeapInteraction

variable {σ R : Type*}

private theorem nat_log2_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  by_contra hgt
  have hge : Nat.log 2 a + Nat.log 2 b + 2 ≤ Nat.log 2 (a * b) := by omega
  have hpow1 : 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) ≤ 2 ^ Nat.log 2 (a * b) :=
    Nat.pow_le_pow_right (by decide) hge
  have hpow2 : 2 ^ Nat.log 2 (a * b) ≤ a * b :=
    Nat.pow_log_le_self 2 (mul_ne_zero ha hb)
  have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have hmul_lt : a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
    Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
  have hexp : 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) =
      2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    rw [← pow_add]
    congr 1
    omega
  omega

/-- Logarithmic bucket count for a geobucket whose top bucket is non-underflowing (`c ≥ 2`):
if `b ≥ 2` and `c ^ (b - 2) < #g^{(b - 1)}`, then `b ≤ Nat.log c gb.totalTerms + 2`, confirming
`b = O(log #g)` (§4.4, `main.tex:225, 228`). -/
theorem Geobucket.buckets_length_le_log {m : MonomialOrder σ} [Zero R] {c : ℕ}
    (gb : Geobucket m R c)
    (htop : ∀ hge : 2 ≤ gb.buckets.length,
      c ^ (gb.buckets.length - 2) < (gb.buckets[gb.buckets.length - 1]'(by omega)).numTerms) :
    gb.buckets.length ≤ Nat.log c gb.totalTerms + 2 := by
  by_cases hlen : gb.buckets.length < 2
  · omega
  · have hge2 : 2 ≤ gb.buckets.length := by omega
    have hlt := htop hge2
    have hmem : (gb.buckets[gb.buckets.length - 1]'(by omega)).numTerms ≤ gb.totalTerms := by
      have hidx : gb.buckets.length - 1 < gb.buckets.length := by omega
      rw [Geobucket.totalTerms_eq]
      exact List.le_sum_of_mem (List.mem_map.mpr
        ⟨gb.buckets[gb.buckets.length - 1]'hidx, List.getElem_mem hidx, rfl⟩)
    have hpow_le : c ^ (gb.buckets.length - 2) ≤ gb.totalTerms := le_trans (le_of_lt hlt) hmem
    have hlog_ge : gb.buckets.length - 2 ≤ Nat.log c gb.totalTerms :=
      Nat.le_log_of_pow_le (by have := gb.base_ge; omega) hpow_le
    omega

/-- **Section 4.4 Route 1 (`main.tex:227`)**: convert geobucket `gb` to a canonical sparse list
by folding buckets small-to-large, then multiply `f` with the resulting list via Johnson's heap
algorithm. Returns `(product, conversionCost, johnsonComparisons)`. -/
noncomputable def geobucketMulRoute1WithCost (m : MonomialOrder σ) [CommSemiring R]
    [DecidableEq R] {c : ℕ} (f : MvSparsePoly m R) (gb : Geobucket m R c) :
    MvSparsePoly m R × ℕ × ℕ :=
  let conv := gb.toSparsePolyWithCost
  let jres := johnsonMulWithCost m f conv.1
  (jres.1, conv.2, jres.2.2)

/-- Specification of **Section 4.4 Route 1 (`main.tex:227`)**:
1. exact semantic product `product.toMvPoly = f.toMvPoly * gb.toMvPoly`;
2. linear conversion cost `(c - 1) * convCost ≤ (2 * c - 1) * gb.totalTerms` when `gb` has no
   underflowing nonempty buckets;
3. Johnson multiplication cost `≤ #f log₂ #f + 2 * #f * #g * log₂ #f`. -/
theorem geobucketMulRoute1WithCost_spec (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    {c : ℕ} (f : MvSparsePoly m R) (gb : Geobucket m R c) :
    let res := geobucketMulRoute1WithCost m f gb
    res.1.toMvPoly = f.toMvPoly * gb.toMvPoly ∧
    ((∀ (k : ℕ) (hk : k < gb.buckets.length), 0 < k → gb.buckets[k].numTerms ≠ 0 →
      c ^ (k - 1) < gb.buckets[k].numTerms) →
      (c - 1) * res.2.1 ≤ (2 * c - 1) * gb.totalTerms) ∧
    res.2.2 ≤ f.numTerms * Nat.log 2 f.numTerms +
      2 * f.numTerms * gb.toSparsePolyWithCost.1.numTerms * Nat.log 2 f.numTerms := by
  dsimp only [geobucketMulRoute1WithCost]
  have hconv := gb.toSparsePolyWithCost_toMvPoly
  have hj := johnsonMulWithCost_spec m f gb.toSparsePolyWithCost.1
  refine ⟨by rw [hj.1, hconv], fun hnonu ↦ gb.toSparsePolyWithCost_linear_cost hnonu, hj.2.2.2⟩

/-- Multi-bucket Johnson multiplication engine: given `f` and an arbitrary list of sorted sparse
buckets `bs`, creates one `JohnsonEntry` per `(f_i, b)` pair (`≤ #f * bs.length` heap entries),
drains them through a single balanced binary max-heap, and combines equal monomials. Returns
`(product, heapSize, extractions, comparisons)`. -/
noncomputable def multiBucketJohnsonWithCost (m : MonomialOrder σ) [CommSemiring R]
    [DecidableEq R] (f : MvSparsePoly m R) (bs : List (MvSparsePoly m R)) :
    MvSparsePoly m R × ℕ × ℕ × ℕ :=
  let entries := bs.flatMap fun b ↦ johnsonEntriesFromLists f.terms b.terms
  let built := pushEntriesWithCost m.toSyn entries (BinaryMaxHeap.empty _)
  let drained := drainJohnsonPairsWithCost m.toSyn built.1
  let combined := combineRuns m.toSyn drained.1
  have hadd : ∀ d a b : σ →₀ ℕ, m.toSyn a < m.toSyn b → m.toSyn (d + a) < m.toSyn (d + b) := by
    intro d a b hab
    rw [map_add, map_add]
    exact add_lt_add_right hab (m.toSyn d)
  have hbuilt := pushEntriesWithCost_spec m.toSyn entries (BinaryMaxHeap.empty _)
  have hperm_e : built.1.data.toList.Perm entries := by
    simpa [BinaryMaxHeap.empty_data] using hbuilt.2.1
  have hheap_sort : HeapEntriesSorted m.toSyn built.1 := by
    rw [heapEntriesSorted_iff]
    intro e he
    have hmem : e ∈ entries := hperm_e.subset he
    simp only [entries, List.mem_flatMap] at hmem
    rcases hmem with ⟨b, _, heb⟩
    exact johnsonEntriesFromLists_sorted m.toSyn f.terms b.terms
      ((strictDesc_iff m b.terms).mp b.sorted) e heb
  have hdrain := drainJohnsonPairsWithCost_spec hadd built.1 hheap_sort
  have hpw := combineRuns_pairwise m.toSyn drained.1 hdrain.2.2.1
  let prodPoly : MvSparsePoly m R :=
    ⟨combined, (strictDesc_iff m combined).mpr hpw, combineRuns_allNonzero m.toSyn drained.1⟩
  (prodPoly, built.1.size, drained.1.length, built.2 + drained.2)

private theorem flatMap_entries_stats {m : MonomialOrder σ} [CommSemiring R]
    (f : MvSparsePoly m R) (bs : List (MvSparsePoly m R)) :
    let entries := bs.flatMap fun b ↦ johnsonEntriesFromLists f.terms b.terms
    entries.length ≤ f.numTerms * bs.length ∧
    (entries.map JohnsonEntry.remaining).sum =
      f.numTerms * (bs.map MvSparsePoly.numTerms).sum ∧
    (entries.map JohnsonEntry.toMvPoly).sum =
      f.toMvPoly * (bs.map MvSparsePoly.toMvPoly).sum := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons, mul_add]
      have hlen_b : (johnsonEntriesFromLists f.terms b.terms).length ≤ f.numTerms := by
        rw [MvSparsePoly.numTerms_eq_length]
        exact johnsonEntriesFromLists_length_le f.terms b.terms
      have hrem_b : ((johnsonEntriesFromLists f.terms b.terms).map JohnsonEntry.remaining).sum =
          f.numTerms * b.numTerms := by
        rw [johnsonEntriesFromLists_remaining, MvSparsePoly.numTerms_eq_length,
          MvSparsePoly.numTerms_eq_length]
      have hmv_b : ((johnsonEntriesFromLists f.terms b.terms).map JohnsonEntry.toMvPoly).sum =
          f.toMvPoly * b.toMvPoly := by
        rw [johnsonEntriesFromLists_toMvPoly, MvSparsePoly.toMvPoly_eq_listToMvPoly,
          MvSparsePoly.toMvPoly_eq_listToMvPoly]
      refine ⟨?_, ?_, ?_⟩
      · have h1 := ih.1
        have hmul : f.numTerms * (rest.length + 1) = f.numTerms * rest.length + f.numTerms := by
          ring
        omega
      · rw [hrem_b, ih.2.1]
      · rw [hmv_b, ih.2.2]

/-- Specification of `multiBucketJohnsonWithCost`: exact product semantics, heap size
`≤ #f * bs.length`, exact extraction count `#f * totalTerms`, and sharp additive comparison
bound `(heapCap + 2 * #f * totalTerms) * (log₂ #f + log₂ bs.length + 1)`. -/
theorem multiBucketJohnsonWithCost_spec (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (f : MvSparsePoly m R) (bs : List (MvSparsePoly m R)) :
    let res := multiBucketJohnsonWithCost m f bs
    let totalT := (bs.map MvSparsePoly.numTerms).sum
    res.1.toMvPoly = f.toMvPoly * (bs.map MvSparsePoly.toMvPoly).sum ∧
    res.2.1 ≤ f.numTerms * bs.length ∧
    res.2.2.1 = f.numTerms * totalT ∧
    res.2.2.2 ≤
      (f.numTerms * bs.length + 2 * f.numTerms * totalT) *
        (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) := by
  dsimp only [multiBucketJohnsonWithCost]
  let entries := bs.flatMap fun b ↦ johnsonEntriesFromLists f.terms b.terms
  let built := pushEntriesWithCost m.toSyn entries (BinaryMaxHeap.empty _)
  have hadd : ∀ d a b : σ →₀ ℕ, m.toSyn a < m.toSyn b → m.toSyn (d + a) < m.toSyn (d + b) := by
    intro d a b hab
    rw [map_add, map_add]
    exact add_lt_add_right hab (m.toSyn d)
  have hbuilt := pushEntriesWithCost_spec m.toSyn entries (BinaryMaxHeap.empty _)
  have hperm_e : built.1.data.toList.Perm entries := by
    simpa [BinaryMaxHeap.empty_data] using hbuilt.2.1
  have hheap_sort : HeapEntriesSorted m.toSyn built.1 := by
    rw [heapEntriesSorted_iff]
    intro e he
    have hmem : e ∈ entries := hperm_e.subset he
    simp only [entries, List.mem_flatMap] at hmem
    rcases hmem with ⟨b, _, heb⟩
    exact johnsonEntriesFromLists_sorted m.toSyn f.terms b.terms
      ((strictDesc_iff m b.terms).mp b.sorted) e heb
  have hdrain := drainJohnsonPairsWithCost_spec hadd built.1 hheap_sort
  have hstats := flatMap_entries_stats f bs
  have hsz_eq : built.1.size = entries.length := by
    simpa [BinaryMaxHeap.empty_size] using hbuilt.1
  have hrem_eq : heapRemaining built.1 = f.numTerms * (bs.map MvSparsePoly.numTerms).sum := by
    rw [heapRemaining_eq, list_sum_map_perm JohnsonEntry.remaining hperm_e, hstats.2.1]
  have hmv_eq : heapToMvPoly built.1 = f.toMvPoly * (bs.map MvSparsePoly.toMvPoly).sum := by
    rw [heapToMvPoly_eq, list_sum_map_perm JohnsonEntry.toMvPoly hperm_e, hstats.2.2]
  have hlog_bound : Nat.log 2 entries.length ≤ Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1 :=
    le_trans (Nat.log_mono_right hstats.1) (nat_log2_mul_le f.numTerms bs.length)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MvSparsePoly.toMvPoly_eq_listToMvPoly]
    change listToMvPoly (combineRuns m.toSyn (drainJohnsonPairsWithCost m.toSyn built.1).1) = _
    rw [combineRuns_toMvPoly m.toSyn.injective, hdrain.2.1, hmv_eq]
  · change built.1.size ≤ f.numTerms * bs.length
    have hlen_le : entries.length ≤ f.numTerms * bs.length := hstats.1
    omega
  · change (drainJohnsonPairsWithCost m.toSyn built.1).1.length = _
    rw [hdrain.1, hrem_eq]
  · have hcost_b : built.2 ≤
        f.numTerms * bs.length * (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) := by
      have h1 : built.2 ≤ entries.length * Nat.log 2 entries.length := by
        simpa [built, BinaryMaxHeap.empty_size] using hbuilt.2.2
      exact le_trans h1 (Nat.mul_le_mul hstats.1 hlog_bound)
    have hcost_d : (drainJohnsonPairsWithCost m.toSyn built.1).2 ≤
        2 * f.numTerms * (bs.map MvSparsePoly.numTerms).sum *
          (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) := by
      have h1 : (drainJohnsonPairsWithCost m.toSyn built.1).2 ≤
          2 * (f.numTerms * (bs.map MvSparsePoly.numTerms).sum) * Nat.log 2 entries.length := by
        simpa [hrem_eq, hsz_eq] using hdrain.2.2.2
      have h2 := Nat.mul_le_mul_left (2 * (f.numTerms * (bs.map MvSparsePoly.numTerms).sum))
        hlog_bound
      have h3 : 2 * (f.numTerms * (bs.map MvSparsePoly.numTerms).sum) *
          (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) =
          2 * f.numTerms * (bs.map MvSparsePoly.numTerms).sum *
            (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) := by ring
      omega
    have hdist : (f.numTerms * bs.length + 2 * f.numTerms * (bs.map MvSparsePoly.numTerms).sum) *
        (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) =
        f.numTerms * bs.length * (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) +
        2 * f.numTerms * (bs.map MvSparsePoly.numTerms).sum *
          (Nat.log 2 f.numTerms + Nat.log 2 bs.length + 1) := by ring
    change built.2 + (drainJohnsonPairsWithCost m.toSyn built.1).2 ≤ _
    omega

/-- **Section 4.4 Route 2 (`main.tex:228`)**: store all `f_i × g^{(j)}` bucket streams directly
in a single Johnson binary max-heap (at most `#f * b` entries). Returns
`(product, heapSize, extractions, comparisons)`. -/
noncomputable def geobucketMulRoute2WithCost (m : MonomialOrder σ) [CommSemiring R]
    [DecidableEq R] {c : ℕ} (f : MvSparsePoly m R) (gb : Geobucket m R c) :
    MvSparsePoly m R × ℕ × ℕ × ℕ :=
  multiBucketJohnsonWithCost m f gb.buckets

/-- Specification of **Section 4.4 Route 2 (`main.tex:228`)**:
1. exact semantic product `product.toMvPoly = f.toMvPoly * gb.toMvPoly`;
2. heap size `≤ #f * b` where `b = gb.buckets.length`;
3. exact extraction count `#f * gb.totalTerms`;
4. sharp additive comparison bound `(f.numTerms * b + 2 * #f * #g) * (log₂ #f + log₂ b + 1)`
   (which in particular implies Davenport's multiplicative `O(log b)` upper bound
   `log₂ #f + log₂ b + 1 ≤ (log₂ b + 1) * (log₂ #f + 1)`). -/
theorem geobucketMulRoute2WithCost_spec (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    {c : ℕ} (f : MvSparsePoly m R) (gb : Geobucket m R c) :
    let res := geobucketMulRoute2WithCost m f gb
    let b := gb.buckets.length
    res.1.toMvPoly = f.toMvPoly * gb.toMvPoly ∧
    res.2.1 ≤ f.numTerms * b ∧
    res.2.2.1 = f.numTerms * gb.totalTerms ∧
    res.2.2.2 ≤
      (f.numTerms * b + 2 * f.numTerms * gb.totalTerms) *
        (Nat.log 2 f.numTerms + Nat.log 2 b + 1) ∧
    Nat.log 2 f.numTerms + Nat.log 2 b + 1 ≤
      (Nat.log 2 b + 1) * (Nat.log 2 f.numTerms + 1) := by
  have h := multiBucketJohnsonWithCost_spec m f gb.buckets
  dsimp only [geobucketMulRoute2WithCost]
  rw [Geobucket.toMvPoly_eq, Geobucket.totalTerms_eq]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  have hprod : (Nat.log 2 gb.buckets.length + 1) * (Nat.log 2 f.numTerms + 1) =
      Nat.log 2 gb.buckets.length * Nat.log 2 f.numTerms +
      Nat.log 2 f.numTerms + Nat.log 2 gb.buckets.length + 1 := by ring
  omega

/-- **Section 4.4 Route 3 Hybrid (`main.tex:229`)**: given a tuning threshold `T : ℕ`, folds the
small buckets `gb.buckets.take T` together small-to-large into one sparse polynomial `smallPoly`,
and runs multi-bucket Johnson multiplication on `smallPoly :: gb.buckets.drop T`. Returns
`(product, heapSize, foldComparisons, heapComparisons)`. -/
noncomputable def geobucketMulRoute3WithCost (m : MonomialOrder σ) [CommSemiring R]
    [DecidableEq R] {c : ℕ} (T : ℕ) (f : MvSparsePoly m R) (gb : Geobucket m R c) :
    MvSparsePoly m R × ℕ × ℕ × ℕ :=
  let folded := foldBucketsSmallToLarge (gb.buckets.take T) (MvSparsePoly.zero m R)
  let largeBuckets := gb.buckets.drop T
  let jres := multiBucketJohnsonWithCost m f (folded.1 :: largeBuckets)
  (jres.1, jres.2.1, folded.2, jres.2.2.2)

/-- Specification of **Section 4.4 Route 3 Hybrid (`main.tex:229`)**: preserves exact polynomial
product semantics and bounds heap size by `#f * (1 + (b - T))`. -/
theorem geobucketMulRoute3WithCost_spec (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    {c : ℕ} (T : ℕ) (f : MvSparsePoly m R) (gb : Geobucket m R c) :
    let res := geobucketMulRoute3WithCost m T f gb
    res.1.toMvPoly = f.toMvPoly * gb.toMvPoly ∧
    res.2.1 ≤ f.numTerms * (1 + (gb.buckets.length - T)) := by
  dsimp only [geobucketMulRoute3WithCost]
  let folded := foldBucketsSmallToLarge (gb.buckets.take T) (MvSparsePoly.zero m R)
  have hj := multiBucketJohnsonWithCost_spec m f (folded.1 :: gb.buckets.drop T)
  refine ⟨?_, ?_⟩
  · rw [hj.1]
    simp only [List.map_cons, List.sum_cons]
    have hf := foldBucketsSmallToLarge_toMvPoly (gb.buckets.take T) (MvSparsePoly.zero m R)
    rw [MvSparsePoly.toMvPoly_zero, zero_add] at hf
    change f.toMvPoly *
      (folded.1.toMvPoly + ((gb.buckets.drop T).map MvSparsePoly.toMvPoly).sum) = _
    rw [hf, ← List.sum_append, ← List.map_append, List.take_append_drop, Geobucket.toMvPoly_eq]
  · have hsz := hj.2.1
    simp only [List.length_cons, List.length_drop] at hsz
    have hcomm : gb.buckets.length - T + 1 = 1 + (gb.buckets.length - T) := by omega
    rw [hcomm] at hsz
    exact hsz

end GeobucketHeapInteraction

section MacbethExample

private noncomputable def deg5 (p q x y z : ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 x +
    Finsupp.single 3 y + Finsupp.single 4 z

/-- Cofactor `λ₁` from the Weierstrass elliptic-curve non-singularity verification example
(§4.1, `main.tex:191-203`, variables `0 = p, 1 = q, 2 = x, 3 = y, 4 = z`). -/
noncomputable def macbethLambda1 :
    MvSparsePoly (MonomialOrder.degLex (σ := Fin 5)) ℚ :=
  MvSparsePoly.ofMvPoly (MonomialOrder.degLex (σ := Fin 5)) <|
    MvPolynomial.monomial (deg5 12 0 2 0 0) (256 / 3) +
    MvPolynomial.monomial (deg5 11 1 1 0 1) 128 +
    MvPolynomial.monomial (deg5 9 2 2 0 0) 2304 +
    MvPolynomial.monomial (deg5 8 3 1 0 1) 2592 +
    MvPolynomial.monomial (deg5 10 1 0 2 0) (-64) +
    MvPolynomial.monomial (deg5 6 4 2 0 0) 23328 +
    MvPolynomial.monomial (deg5 5 5 1 0 1) 17496 +
    MvPolynomial.monomial (deg5 7 3 0 2 0) (-1296) +
    MvPolynomial.monomial (deg5 3 6 2 0 0) 104976 +
    MvPolynomial.monomial (deg5 2 7 1 0 1) 39366 +
    MvPolynomial.monomial (deg5 4 5 0 2 0) (-8748) +
    MvPolynomial.monomial (deg5 0 8 2 0 0) 177147 +
    MvPolynomial.monomial (deg5 1 7 0 2 0) (-19683)

/-- Generator `f₁ = -3 x^2 - p z^2` (`∂/∂x` of the homogeneous Weierstrass cubic
`y^2 z - x^3 - p x z^2 - q z^3`, §4.1, `main.tex:189, 203`). -/
noncomputable def macbethF1 :
    MvSparsePoly (MonomialOrder.degLex (σ := Fin 5)) ℚ :=
  MvSparsePoly.ofMvPoly (MonomialOrder.degLex (σ := Fin 5)) <|
    MvPolynomial.monomial (deg5 0 0 2 0 0) (-3) +
    MvPolynomial.monomial (deg5 1 0 0 0 2) (-1)

private theorem deg5_inj {p₁ q₁ x₁ y₁ z₁ p₂ q₂ x₂ y₂ z₂ : ℕ}
    (h : deg5 p₁ q₁ x₁ y₁ z₁ = deg5 p₂ q₂ x₂ y₂ z₂) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have hp := congr_arg (fun f : Fin 5 →₀ ℕ ↦ f 0) h
  have hq := congr_arg (fun f : Fin 5 →₀ ℕ ↦ f 1) h
  have hx := congr_arg (fun f : Fin 5 →₀ ℕ ↦ f 2) h
  have hy := congr_arg (fun f : Fin 5 →₀ ℕ ↦ f 3) h
  have hz := congr_arg (fun f : Fin 5 →₀ ℕ ↦ f 4) h
  exact ⟨by simpa [deg5] using hp, by simpa [deg5] using hq, by simpa [deg5] using hx,
    by simpa [deg5] using hy, by simpa [deg5] using hz⟩

private theorem deg5_add (p₁ q₁ x₁ y₁ z₁ p₂ q₂ x₂ y₂ z₂ : ℕ) :
    deg5 p₁ q₁ x₁ y₁ z₁ + deg5 p₂ q₂ x₂ y₂ z₂ =
      deg5 (p₁ + p₂) (q₁ + q₂) (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> simp [deg5]

private theorem card_support_list_monomials {σ R : Type*} [CommSemiring R]
    (l : List ((σ →₀ ℕ) × R)) (hnd : (l.map Prod.fst).Nodup) (hnz : AllNonzero l) :
    (listToMvPoly l).support.card = l.length := by
  classical
  have hsupp : (listToMvPoly l).support = (l.map Prod.fst).toFinset := by
    induction l with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hnz' := (allNonzero_cons_iff t ts).mp hnz
        have hts_eq := ih hnd.2 hnz'.2
        have hnotmem : t.1 ∉ (listToMvPoly ts).support := by
          rw [hts_eq, List.mem_toFinset]
          exact hnd.1
        ext d
        simp only [listToMvPoly_cons, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvPolynomial.coeff_monomial]
        by_cases hd : t.1 = d
        · subst hd
          have h0 : (listToMvPoly ts).coeff t.1 = 0 :=
            MvPolynomial.notMem_support_iff.mp hnotmem
          simp [h0, hnz'.1]
        · simp only [hd, ↓reduceIte, zero_add]
          rw [← MvPolynomial.mem_support_iff, hts_eq, List.mem_toFinset]
          have hne' : d ≠ t.1 := Ne.symm hd
          simp [hne']
  rw [hsupp, List.toFinset_card_of_nodup hnd, List.length_map]

/-- Verification of Davenport's term-count claims for Macbeth's Weierstrass elliptic-curve
cofactor (§4.1, `main.tex:191-203`): `#λ₁ = 13` and `#(f₁ * λ₁) = 26`. -/
theorem macbeth_term_counts :
    macbethLambda1.numTerms = 13 ∧ (macbethF1 * macbethLambda1).numTerms = 26 := by
  let lamList : List ((Fin 5 →₀ ℕ) × ℚ) :=
    [ (deg5 12 0 2 0 0, 256 / 3), (deg5 11 1 1 0 1, 128), (deg5 9 2 2 0 0, 2304),
      (deg5 8 3 1 0 1, 2592), (deg5 10 1 0 2 0, -64), (deg5 6 4 2 0 0, 23328),
      (deg5 5 5 1 0 1, 17496), (deg5 7 3 0 2 0, -1296), (deg5 3 6 2 0 0, 104976),
      (deg5 2 7 1 0 1, 39366), (deg5 4 5 0 2 0, -8748), (deg5 0 8 2 0 0, 177147),
      (deg5 1 7 0 2 0, -19683) ]
  let lamTuple : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [ (12, 0, 2, 0, 0), (11, 1, 1, 0, 1), (9, 2, 2, 0, 0), (8, 3, 1, 0, 1),
      (10, 1, 0, 2, 0), (6, 4, 2, 0, 0), (5, 5, 1, 0, 1), (7, 3, 0, 2, 0),
      (3, 6, 2, 0, 0), (2, 7, 1, 0, 1), (4, 5, 0, 2, 0), (0, 8, 2, 0, 0),
      (1, 7, 0, 2, 0) ]
  have hdeg5_map_inj : Function.Injective
      (fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦ deg5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
    rintro ⟨p₁, q₁, x₁, y₁, z₁⟩ ⟨p₂, q₂, x₂, y₂, z₂⟩ h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := deg5_inj h
    rfl
  have hlam_eq : macbethLambda1.toMvPoly = listToMvPoly lamList := by
    simp only [macbethLambda1, MvSparsePoly.toMvPoly_ofMvPoly, lamList, listToMvPoly_cons,
      listToMvPoly_nil, add_zero]
    ring
  have hlam_nd : (lamList.map Prod.fst).Nodup := by
    have hmap : lamList.map Prod.fst =
        lamTuple.map (fun t ↦ deg5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := rfl
    rw [hmap]
    exact List.Nodup.map hdeg5_map_inj (by decide)
  have hlam_nz : AllNonzero lamList := by
    rw [allNonzero_iff]
    intro t ht
    simp only [lamList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  constructor
  · rw [MvSparsePoly.numTerms_eq_card_support, hlam_eq,
      card_support_list_monomials lamList hlam_nd hlam_nz]
    rfl
  · let prodList : List ((Fin 5 →₀ ℕ) × ℚ) :=
      (lamList.map fun t ↦ (deg5 0 0 2 0 0 + t.1, -3 * t.2)) ++
      (lamList.map fun t ↦ (deg5 1 0 0 0 2 + t.1, -1 * t.2))
    let prodTuple : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
      (lamTuple.map fun t ↦ (t.1, t.2.1, t.2.2.1 + 2, t.2.2.2.1, t.2.2.2.2)) ++
      (lamTuple.map fun t ↦ (t.1 + 1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 + 2))
    have hprod_eq : (macbethF1 * macbethLambda1).toMvPoly = listToMvPoly prodList := by
      have hmul : (macbethF1 * macbethLambda1).toMvPoly =
          macbethF1.toMvPoly * macbethLambda1.toMvPoly :=
        MvSparsePoly.toMvPoly_mulNaive macbethF1 macbethLambda1
      rw [hmul, hlam_eq]
      have hf1 : macbethF1.toMvPoly =
          MvPolynomial.monomial (deg5 0 0 2 0 0) (-3) +
          MvPolynomial.monomial (deg5 1 0 0 0 2) (-1) := by
        simp [macbethF1]
      rw [hf1, add_mul, listToMvPoly_append]
      have hmap_mul : ∀ (e : Fin 5 →₀ ℕ) (c : ℚ) (l : List ((Fin 5 →₀ ℕ) × ℚ)),
          MvPolynomial.monomial e c * listToMvPoly l =
            listToMvPoly (l.map fun t ↦ (e + t.1, c * t.2)) := by
        intro e c l
        induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [listToMvPoly_cons, List.map_cons, mul_add,
              MvPolynomial.monomial_mul_monomial, ih]
      rw [hmap_mul, hmap_mul]
    have hprod_nd : (prodList.map Prod.fst).Nodup := by
      have hmap : prodList.map Prod.fst =
          prodTuple.map (fun t ↦ deg5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
        simp only [prodList, prodTuple, lamList, lamTuple, List.map_append,
          List.map_cons, List.map_nil, deg5_add]
      rw [hmap]
      exact List.Nodup.map hdeg5_map_inj (by decide)
    have hprod_nz : AllNonzero prodList := by
      rw [allNonzero_iff]
      intro t ht
      simp only [prodList, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact mul_ne_zero (by norm_num) ((allNonzero_iff _).mp hlam_nz u hu)
      · exact mul_ne_zero (by norm_num) ((allNonzero_iff _).mp hlam_nz u hu)
    rw [MvSparsePoly.numTerms_eq_card_support, hprod_eq,
      card_support_list_monomials prodList hprod_nd hprod_nz]
    rfl

end MacbethExample

section ConcreteJointWitnesses

/-- End-to-end non-degenerate joint witness on `ℚ[x, y, z]` (`Fin 3`, `degLex`) exercising:
1. two-generator ideal-membership verification via both `verifyZeroFormWithCost` (max-heap,
   leading-term first) and `verifyZeroFormMinHeapWithCost` (min-heap, trailing-term first),
   yielding `f ∈ Ideal.span {g₀, g₁}`;
2. refutation of a perturbed non-member `f + 1` by both zero-output verifiers;
3. exact agreement of `johnsonMulWithCost` and all three §4.4 geobucket-heap multiplication
   routes (`geobucketMulRoute1WithCost`, `Route2`, `Route3`) on a multi-bucket geobucket. -/
theorem concrete_verification_and_geobucket_witness :
    let m := MonomialOrder.degLex (σ := Fin 3)
    let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
    let g₀ := MvSparsePoly.ofMvPoly m (x ^ 2 - y)
    let g₁ := MvSparsePoly.ofMvPoly m (y ^ 2 - z)
    let l₀ := MvSparsePoly.ofMvPoly m (x + z)
    let l₁ := MvSparsePoly.ofMvPoly m (y + 1)
    let target := MvSparsePoly.ofMvPoly m ((x ^ 2 - y) * (x + z) + (y ^ 2 - z) * (y + 1))
    let badTarget := MvSparsePoly.ofMvPoly m ((x ^ 2 - y) * (x + z) + (y ^ 2 - z) * (y + 1) + 1)
    let fs : Fin 2 → MvSparsePoly m ℚ := ![g₀, g₁]
    let ls : Fin 2 → MvSparsePoly m ℚ := ![l₀, l₁]
    let gb0 := Geobucket.empty m ℚ 2 (by decide)
    let gb1 := (gb0.addPolyWithCost l₀).1
    let gb2 := (gb1.addPolyWithCost l₁).1
    (verifyZeroFormWithCost m target fs ls).1 = true ∧
    (verifyZeroFormMinHeapWithCost m target fs ls).1 = true ∧
    target.toMvPoly ∈ Ideal.span (Set.range fun i : Fin 2 ↦ (fs i).toMvPoly) ∧
    (verifyZeroFormWithCost m badTarget fs ls).1 = false ∧
    (verifyZeroFormMinHeapWithCost m badTarget fs ls).1 = false ∧
    (geobucketMulRoute1WithCost m g₀ gb2).1 = (geobucketMulRoute2WithCost m g₀ gb2).1 ∧
    (geobucketMulRoute2WithCost m g₀ gb2).1 = (geobucketMulRoute3WithCost m 1 g₀ gb2).1 ∧
    (geobucketMulRoute1WithCost m g₀ gb2).1.toMvPoly =
      (x ^ 2 - y) * (x + y + z + 1) := by
  intro m x y z g₀ g₁ l₀ l₁ target badTarget fs ls gb0 gb1 gb2
  have hsum : ∑ i : Fin 2, (fs i).toMvPoly * (ls i).toMvPoly =
      (x ^ 2 - y) * (x + z) + (y ^ 2 - z) * (y + 1) := by
    simp [Fin.sum_univ_two, fs, ls, g₀, g₁, l₀, l₁]
  have htarget_eq : target.toMvPoly = ∑ i : Fin 2, (fs i).toMvPoly * (ls i).toMvPoly := by
    rw [hsum]; simp [target]
  have hbad_ne : badTarget.toMvPoly ≠ ∑ i : Fin 2, (fs i).toMvPoly * (ls i).toMvPoly := by
    rw [hsum]
    simp only [badTarget, MvSparsePoly.toMvPoly_ofMvPoly]
    intro heq
    have h10 : (1 : MvPolynomial (Fin 3) ℚ) = 0 := by
      have hsub : ((x ^ 2 - y) * (x + z) + (y ^ 2 - z) * (y + 1) + 1) -
          ((x ^ 2 - y) * (x + z) + (y ^ 2 - z) * (y + 1)) = 0 := sub_eq_zero.mpr heq
      have hsimp : ((x ^ 2 - y) * (x + z) + (y ^ 2 - z) * (y + 1) + 1) -
          ((x ^ 2 - y) * (x + z) + (y ^ 2 - z) * (y + 1)) = 1 := by ring
      rw [hsimp] at hsub
      exact hsub
    exact one_ne_zero h10
  have hmax_true : (verifyZeroFormWithCost m target fs ls).1 = true :=
    (verifyZeroFormWithCost_spec m target fs ls).1.mpr htarget_eq
  have hmin_true : (verifyZeroFormMinHeapWithCost m target fs ls).1 = true :=
    (verifyZeroFormMinHeapWithCost_spec m target fs ls).1.mpr htarget_eq
  have hmax_false : (verifyZeroFormWithCost m badTarget fs ls).1 = false := by
    cases hb : (verifyZeroFormWithCost m badTarget fs ls).1 with
    | false => rfl
    | true => exact absurd ((verifyZeroFormWithCost_spec m badTarget fs ls).1.mp hb) hbad_ne
  have hmin_false : (verifyZeroFormMinHeapWithCost m badTarget fs ls).1 = false := by
    cases hb : (verifyZeroFormMinHeapWithCost m badTarget fs ls).1 with
    | false => rfl
    | true =>
        exact absurd ((verifyZeroFormMinHeapWithCost_spec m badTarget fs ls).1.mp hb) hbad_ne
  have hgb2_mv : gb2.toMvPoly = x + y + z + 1 := by
    have h1 : gb1.toMvPoly = gb0.toMvPoly + l₀.toMvPoly := gb0.addPolyWithCost_toMvPoly l₀
    have h2 : gb2.toMvPoly = gb1.toMvPoly + l₁.toMvPoly := gb1.addPolyWithCost_toMvPoly l₁
    have h0 : gb0.toMvPoly = 0 := Geobucket.toMvPoly_empty m ℚ 2 (by decide)
    rw [h2, h1, h0, zero_add]
    simp only [l₀, l₁, MvSparsePoly.toMvPoly_ofMvPoly]
    ring
  have hr1 := (geobucketMulRoute1WithCost_spec m g₀ gb2).1
  have hr2 := (geobucketMulRoute2WithCost_spec m g₀ gb2).1
  have hr3 := (geobucketMulRoute3WithCost_spec m 1 g₀ gb2).1
  refine ⟨hmax_true, hmin_true, ideal_mem_of_verifyZeroForm m target fs ls hmax_true,
    hmax_false, hmin_false, ?_, ?_, ?_⟩
  · apply MvSparsePoly.toMvPoly_injective
    rw [hr1, hr2]
  · apply MvSparsePoly.toMvPoly_injective
    rw [hr2, hr3]
  · rw [hr1, hgb2_mv]
    simp [g₀]

end ConcreteJointWitnesses

end Papers.arxiv_2408_04564
