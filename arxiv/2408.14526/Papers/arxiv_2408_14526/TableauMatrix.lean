module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. C. Dorlas, "A Determinantal Identity",
   arXiv:2408.14526, https://arxiv.org/abs/2408.14526. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2408_14526.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Order.PiLex
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Tableau Sequences, Kostka Transition Matrix, and Section 1 Transition Identities

This module formalizes the ordered-partition product decomposition and the Section 1
Kostka transition-matrix identities from Dorlas's *A Determinantal Identity*:

1. **Subset elementary symmetric polynomials** (`esymmOn`): elementary symmetric sums over
   arbitrary index subsets `S ⊆ Fin n`, identified with evaluations of `MvPolynomial.esymm`.
2. **Ordered-partition product decomposition**
   (`sum_powersetCard_prod_eq_sum_orderedPartitionPoly`):
   expands `∑ K ∈ (I ×ˢ Iᶜ).powersetCard p, ∏ e ∈ K, (a e.1 * a e.2)` over nondecreasing bounded
   sequences `u ∈ boxSeqs k (n - k)` with sum `p` as products of
   `orderedPartitionPoly a I (n - k) u` and `∏ r : Fin k, esymmOn a Iᶜ (u r)`. (This uses the
   complement cardinality bound `n - k` as in the surrounding context of
   `main.tex`.)
3. **Tableau sequences and Young diagrams** (`BoxSeq`, `boxDiagram`, `boxPartition`): packages
   bounded monotone sequences with fixed sum `p`, equips them with Dorlas's reverse-lexicographic
   linear order, links them to Young diagrams and partitions together with their shifted exponents
   `tildeSeq` and `psiSeq` as beta-numbers, and proves that dominance implies lexicographic order.
4. **Kostka transition matrix and Section 1 identities** (`kostkaMatrix` and the three main
   transition formulas): defines `kostkaMatrix k m p` via `TauCeti.kostkaNumber`, proves it is
   upper unitriangular and invertible over `ℤ`, bridges `orderedPartitionPoly`, `schurPoly`, and
   `esymmPart` to generalized Vandermonde minors via Jacobi's bialternant formula, and proves all
   three Section 1 transition identities over any commutative ring `R`.

## Main declarations

* `Papers.arxiv_2408_14526.esymmOn`
* `Papers.arxiv_2408_14526.sum_powersetCard_prod_eq_sum_orderedPartitionPoly`
* `Papers.arxiv_2408_14526.BoxSeq`, `Papers.arxiv_2408_14526.boxDiagram`,
  `Papers.arxiv_2408_14526.boxPartition`, `Papers.arxiv_2408_14526.BoxSeq.partition`
* `Papers.arxiv_2408_14526.boxPartition_dominates_imp_le`,
  `Papers.arxiv_2408_14526.exists_boxSeq_eq_boxPartition`
* `Papers.arxiv_2408_14526.kostkaMatrix`,
  `Papers.arxiv_2408_14526.kostkaMatrix_isUpperTriangular`,
  `Papers.arxiv_2408_14526.kostkaMatrix_diag_eq_one`,
  `Papers.arxiv_2408_14526.det_kostkaMatrix`,
  `Papers.arxiv_2408_14526.kostkaMatrix_inv_isUpperTriangular`
* `Papers.arxiv_2408_14526.prod_esymmOn_mul_subsetVandermonde`,
  `Papers.arxiv_2408_14526.prod_esymmOn_mul_subsetVandermonde_le`
* `Papers.arxiv_2408_14526.sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde`,
  `Papers.arxiv_2408_14526.sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde_le`
* `Papers.arxiv_2408_14526.orderedPartitionPoly_mul_subsetVandermonde`
-/

public section

namespace Papers.arxiv_2408_14526

open Finset

/-! ### 1. Subset elementary symmetric polynomials -/

section SubsetElementary

/-- The degree-`l` elementary symmetric sum over a subset `S ⊆ Fin n`. -/
def esymmOn {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (S : Finset (Fin n)) (l : ℕ) : R :=
  ∑ J ∈ S.powersetCard l, ∏ j ∈ J, a j

/-- Definitional unfolding of `esymmOn`. -/
theorem esymmOn_def {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) (l : ℕ) :
    esymmOn a S l = ∑ J ∈ S.powersetCard l, ∏ j ∈ J, a j := by rfl

@[simp] theorem esymmOn_zero {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) : esymmOn a S 0 = 1 := by
  simp [esymmOn_def]

@[simp] theorem map_esymmOn {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin n → R) (T : Finset (Fin n)) (l : ℕ) :
    f (esymmOn a T l) = esymmOn (fun i ↦ f (a i)) T l := by
  simp [esymmOn_def]

/-- `esymmOn` vanishes when `l` exceeds the cardinality of `S`. -/
theorem esymmOn_eq_zero_of_lt {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) {l : ℕ} (hl : S.card < l) :
    esymmOn a S l = 0 := by
  rw [esymmOn_def, Finset.powersetCard_eq_empty.2 hl, Finset.sum_empty]

/-- On `Finset.univ`, `esymmOn` coincides with `esymmTotal`. -/
theorem esymmOn_univ {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (l : ℕ) :
    esymmOn a Finset.univ l = esymmTotal a l := by
  rw [esymmOn_def, esymmTotal_def]

/-- Complement cardinality `Iᶜ.card = n - k` from `I.card = k`. -/
theorem card_compl_eq_sub {n k : ℕ} {I : Finset (Fin n)} (hI : I.card = k) :
    Iᶜ.card = n - k := by
  have h := Finset.card_add_card_compl I
  rw [Fintype.card_fin, hI] at h
  omega

private theorem map_univ_orderEmbOfFin {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) :
    (Finset.univ : Finset (Fin m)).map (S.orderEmbOfFin hS).toEmbedding = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.orderEmbOfFin_mem S hS j
  · intro hx
    rw [← Finset.image_orderEmbOfFin_univ S hS] at hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx
    exact ⟨j, hj⟩

/-- Expressing `esymmOn a S l` via `esymmTotal` on the sorted embedding `S.orderEmbOfFin hS`. -/
theorem esymmOn_eq_esymmTotal_orderEmbOfFin {n m : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) (hS : S.card = m) (l : ℕ) :
    esymmOn a S l = esymmTotal (fun j : Fin m ↦ a (S.orderEmbOfFin hS j)) l := by
  rw [esymmOn_def, esymmTotal_def]
  conv_lhs => rw [← map_univ_orderEmbOfFin S hS]
  rw [Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp [Finset.prod_map]

/-- Expressing `esymmOn a S l` as evaluation of `MvPolynomial.esymm`. -/
theorem esymmOn_eq_eval_esymm {n m : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) (hS : S.card = m) (l : ℕ) :
    esymmOn a S l =
      MvPolynomial.eval (fun j : Fin m ↦ a (S.orderEmbOfFin hS j))
        (MvPolynomial.esymm (Fin m) R l) := by
  rw [esymmOn_eq_esymmTotal_orderEmbOfFin a S hS l, esymmTotal_eq_eval_esymm]

end SubsetElementary

/-! ### 2. Ordered-partition product decomposition -/

section ProductDecomposition

private def rowFiber {n : ℕ} (I : Finset (Fin n)) (K : Finset (Fin n × Fin n)) (i : I) :
    Finset (Fin n) :=
  Iᶜ.filter fun j ↦ (i.1, j) ∈ K

private theorem mem_rowFiber {n : ℕ} {I : Finset (Fin n)} {K : Finset (Fin n × Fin n)}
    (hK : K ⊆ I ×ˢ Iᶜ) {i : I} {j : Fin n} :
    j ∈ rowFiber I K i ↔ (i.1, j) ∈ K := by
  simp only [rowFiber, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨(Finset.mem_product.1 (hK h)).2, h⟩⟩

private theorem biUnion_rowFiber {n : ℕ} {I : Finset (Fin n)} {K : Finset (Fin n × Fin n)}
    (hK : K ⊆ I ×ˢ Iᶜ) :
    (Finset.univ : Finset I).biUnion (fun i ↦ {i.1} ×ˢ rowFiber I K i) = K := by
  ext ⟨x, y⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_product, Finset.mem_singleton,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, rfl, hy⟩
    exact (mem_rowFiber hK).1 hy
  · intro hxy
    have hx : x ∈ I := (Finset.mem_product.1 (hK hxy)).1
    exact ⟨x, hx, rfl, (mem_rowFiber hK).2 hxy⟩

private theorem card_rowFiber_sum {n : ℕ} {I : Finset (Fin n)} {K : Finset (Fin n × Fin n)}
    (hK : K ⊆ I ×ˢ Iᶜ) :
    ∑ i : I, (rowFiber I K i).card = K.card := by
  conv_rhs => rw [← biUnion_rowFiber hK]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_product, Finset.card_singleton, one_mul]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    have h1' := (Finset.mem_singleton.1 (Finset.mem_product.1 h1).1)
    have h2' := (Finset.mem_singleton.1 (Finset.mem_product.1 h2).1)
    exact hij (Subtype.ext (h1'.symm.trans h2'))

private theorem prod_powersetCard_prod_eq_sum_deg {n k p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (hI : I.card = k) :
    ∑ K ∈ (I ×ˢ Iᶜ).powersetCard p, ∏ e ∈ K, (a e.1 * a e.2) =
      ∑ d ∈ (Fintype.piFinset fun _ : I ↦ Finset.range (n - k + 1)).filter
          (fun d ↦ ∑ i : I, d i = p),
        (∏ i : I, a i.1 ^ d i) * ∏ i : I, esymmOn a Iᶜ (d i) := by
  classical
  have hIc : Iᶜ.card = n - k := card_compl_eq_sub hI
  let D := (Fintype.piFinset fun _ : I ↦ Finset.range (n - k + 1)).filter
    (fun d ↦ ∑ i : I, d i = p)
  have hmaps : ∀ K ∈ (I ×ˢ Iᶜ).powersetCard p, (fun i : I ↦ (rowFiber I K i).card) ∈ D := by
    intro K hK
    have hKsub : K ⊆ I ×ˢ Iᶜ := (Finset.mem_powersetCard.1 hK).1
    have hKcard : K.card = p := (Finset.mem_powersetCard.1 hK).2
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_, ?_⟩
    · have hle : (rowFiber I K i).card ≤ Iᶜ.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    · rw [card_rowFiber_sum hKsub, hKcard]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_sum : ∑ i : I, d i = p := (Finset.mem_filter.1 hd).2
  have hprod_d : ∀ K ∈ ((I ×ˢ Iᶜ).powersetCard p).filter
      (fun K ↦ (fun i : I ↦ (rowFiber I K i).card) = d),
      (∏ e ∈ K, (a e.1 * a e.2)) =
        (∏ i : I, a i.1 ^ d i) * ∏ i : I, ∏ j ∈ rowFiber I K i, a j := by
    intro K hK
    have hKsub : K ⊆ I ×ˢ Iᶜ := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hK).1).1
    have hdeg : ∀ i : I, (rowFiber I K i).card = d i :=
      congrFun (Finset.mem_filter.1 hK).2
    conv_lhs => rw [← biUnion_rowFiber hKsub]
    rw [Finset.prod_biUnion]
    · simp_rw [Finset.prod_product, Finset.prod_singleton, Finset.prod_mul_distrib,
        Finset.prod_const, hdeg]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have h1' := Finset.mem_singleton.1 (Finset.mem_product.1 h1).1
      have h2' := Finset.mem_singleton.1 (Finset.mem_product.1 h2).1
      exact hij (Subtype.ext (h1'.symm.trans h2'))
  rw [Finset.sum_congr rfl hprod_d, ← Finset.mul_sum]
  congr 1
  simp_rw [esymmOn_def, Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun K ↦ rowFiber I K)
      (fun J ↦ (Finset.univ : Finset I).biUnion fun i ↦ {i.1} ×ˢ J i) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    have hdeg : ∀ i : I, (rowFiber I K i).card = d i :=
      congrFun (Finset.mem_filter.1 hK).2
    exact Fintype.mem_piFinset.2 fun i ↦ Finset.mem_powersetCard.2
      ⟨Finset.filter_subset _ _, hdeg i⟩
  · intro J hJ
    have hJ' : ∀ i : I, J i ⊆ Iᶜ ∧ (J i).card = d i := fun i ↦
      Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 hJ i)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset I) (fun i ↦ {i.1} ×ˢ J i) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have h1' := Finset.mem_singleton.1 (Finset.mem_product.1 h1).1
      have h2' := Finset.mem_singleton.1 (Finset.mem_product.1 h2).1
      exact hij (Subtype.ext (h1'.symm.trans h2'))
    have hsub : (Finset.univ : Finset I).biUnion (fun i ↦ {i.1} ×ˢ J i) ⊆ I ×ˢ Iᶜ := by
      intro ⟨x, y⟩ hxy
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 hi
      rw [Finset.mem_singleton] at hx
      exact Finset.mem_product.2 ⟨hx ▸ i.2, (hJ' i).1 hy⟩
    have hcard : ((Finset.univ : Finset I).biUnion fun i ↦ {i.1} ×ˢ J i).card = p := by
      rw [Finset.card_biUnion hdisj]
      calc
        ∑ i : I, ({i.1} ×ˢ J i).card = ∑ i : I, d i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, (hJ' i).2]
        _ = p := hd_sum
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hsub, hcard⟩, funext fun i ↦ ?_⟩
    have hfib : rowFiber I ((Finset.univ : Finset I).biUnion fun i' ↦ {i'.1} ×ˢ J i') i = J i := by
      ext j
      simp only [rowFiber, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_product, Finset.mem_singleton, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, a, ha, haeq, hj⟩
        have hia : (⟨a, ha⟩ : I) = i := Subtype.ext haeq.symm
        rwa [← hia]
      · intro hj
        exact ⟨(hJ' i).1 hj, i.1, i.2, rfl, hj⟩
    rw [hfib, (hJ' i).2]
  · intro K hK
    have hKsub : K ⊆ I ×ˢ Iᶜ := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hK).1).1
    exact biUnion_rowFiber hKsub
  · intro J hJ
    have hJsub : ∀ i : I, J i ⊆ Iᶜ := fun i ↦
      (Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 hJ i)).1
    ext i j
    simp only [rowFiber, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_product, Finset.mem_singleton, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, a, ha, haeq, hj⟩
      have hia : (⟨a, ha⟩ : I) = i := Subtype.ext haeq.symm
      rwa [← hia]
    · intro hj
      exact ⟨hJsub i hj, i.1, i.2, rfl, hj⟩
  · intro _ _; rfl

private theorem list_ofFn_eq_sort_of_monotone {k : ℕ} {u : Fin k → ℕ} (hu : Monotone u) :
    List.ofFn u = ((Finset.univ : Finset (Fin k)).val.map u).sort (· ≤ ·) := by
  symm
  have hmult : (Finset.univ : Finset (Fin k)).val.map u = ↑(List.ofFn u) := by
    have hinj : Multiset.map u (Finset.univ : Finset (Fin k)).val =
        Multiset.map u ↑(List.finRange k) := rfl
    have hlist : List.map u (List.finRange k) = List.ofFn u :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [hinj, Multiset.map_coe, hlist]
  rw [hmult, Multiset.coe_sort]
  refine List.mergeSort_eq_self _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact hu (Fin.mk_le_mk.2 hij.le)

private theorem map_univ_val_eq_iff_card_filter_eq {n k : ℕ} {I : Finset (Fin n)}
    {m : ℕ} {d : I → ℕ} (hd : ∀ i : I, d i ≤ m) {u : Fin k → ℕ} (hu : ∀ r : Fin k, u r ≤ m) :
    (∀ t ≤ m, (Finset.univ.filter fun i : I ↦ d i = t).card =
        (Finset.univ.filter fun r : Fin k ↦ u r = t).card) ↔
      (Finset.univ : Finset I).val.map d = (Finset.univ : Finset (Fin k)).val.map u := by
  constructor
  · intro hcount
    ext t
    rw [Multiset.count_map, Multiset.count_map]
    by_cases ht : t ≤ m
    · have hc := hcount t ht
      simpa [Finset.card, Finset.filter_val, eq_comm] using hc
    · have h1 : (Finset.univ : Finset I).val.filter (fun i ↦ t = d i) = 0 :=
        Multiset.filter_eq_nil.mpr fun i _ h ↦ ht (h ▸ hd i)
      have h2 : (Finset.univ : Finset (Fin k)).val.filter (fun r ↦ t = u r) = 0 :=
        Multiset.filter_eq_nil.mpr fun r _ h ↦ ht (h ▸ hu r)
      rw [h1, h2, Multiset.card_zero, Multiset.card_zero]
  · intro heq t _
    have hc := congrArg (Multiset.count t) heq
    rw [Multiset.count_map, Multiset.count_map] at hc
    simpa [Finset.card, Finset.filter_val, eq_comm] using hc

private theorem existsUnique_boxSeq_of_bound {n k m : ℕ} {I : Finset (Fin n)} (hI : I.card = k)
    {d : I → ℕ} (hd : ∀ i : I, d i ≤ m) :
    ∃! u : Fin k → ℕ, u ∈ boxSeqs k m ∧
      ∀ t ≤ m, (Finset.univ.filter fun i : I ↦ d i = t).card =
        (Finset.univ.filter fun r : Fin k ↦ u r = t).card := by
  let l : List ℕ := ((Finset.univ : Finset I).val.map d).sort (· ≤ ·)
  have hlen : l.length = k := by
    rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_coe, hI]
  let u : Fin k → ℕ := fun r ↦ l[r.1]'(hlen ▸ r.2)
  have hsorted : l.SortedLE := (Multiset.pairwise_sort _ (· ≤ ·)).sortedLE
  have hmon : Monotone u := fun r₁ r₂ hr ↦ hsorted.pairwise.rel_get_of_le (Fin.le_def.1 hr)
  have hubnd : ∀ r : Fin k, u r ≤ m := fun r ↦ by
    have hmem : u r ∈ l := List.getElem_mem _
    rw [Multiset.mem_sort, Multiset.mem_map] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    exact hi ▸ hd i
  have hmult : (Finset.univ : Finset I).val.map d = (Finset.univ : Finset (Fin k)).val.map u := by
    have hl_eq : l = List.ofFn u := List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ by
      simp [u]
    have h1 : (l : Multiset ℕ) = (Finset.univ : Finset I).val.map d :=
      Multiset.sort_eq ((Finset.univ : Finset I).val.map d) (· ≤ ·)
    have h2 := list_ofFn_eq_sort_of_monotone hmon
    have h3 := Multiset.sort_eq ((Finset.univ : Finset (Fin k)).val.map u) (· ≤ ·)
    rw [← h1, hl_eq, h2, h3]
  refine ⟨u, ⟨mem_boxSeqs.2 ⟨hmon, hubnd⟩,
    (map_univ_val_eq_iff_card_filter_eq hd hubnd).2 hmult⟩, ?_⟩
  rintro v ⟨hv, hvcount⟩
  rw [mem_boxSeqs] at hv
  have hmultv := (map_univ_val_eq_iff_card_filter_eq hd hv.2).1 hvcount
  have hofFn : List.ofFn v = List.ofFn u := by
    rw [list_ofFn_eq_sort_of_monotone hv.1, list_ofFn_eq_sort_of_monotone hmon, ← hmultv, hmult]
  exact List.ofFn_injective hofFn

private theorem prod_eq_of_card_filter_eq {n k m : ℕ} {I : Finset (Fin n)} {M : Type*}
    [CommMonoid M] (f : ℕ → M) {d : I → ℕ} (hd : ∀ i : I, d i ≤ m) {u : Fin k → ℕ}
    (hu : ∀ r : Fin k, u r ≤ m)
    (hcount : ∀ t ≤ m, (Finset.univ.filter fun i : I ↦ d i = t).card =
      (Finset.univ.filter fun r : Fin k ↦ u r = t).card) :
    (∏ i : I, f (d i)) = ∏ r : Fin k, f (u r) := by
  have hd_maps : ∀ i ∈ (Finset.univ : Finset I), d i ∈ Finset.range (m + 1) := fun i _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (hd i))
  have hu_maps : ∀ r ∈ (Finset.univ : Finset (Fin k)), u r ∈ Finset.range (m + 1) := fun r _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (hu r))
  rw [← Finset.prod_fiberwise_of_maps_to hd_maps (fun i : I ↦ f (d i)),
    ← Finset.prod_fiberwise_of_maps_to hu_maps (fun r : Fin k ↦ f (u r))]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have ht' : t ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : I ↦ d i = t), f (d i)) =
      f t ^ (Finset.univ.filter fun i : I ↦ d i = t).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ u r = t), f (u r)) =
      f t ^ (Finset.univ.filter fun r : Fin k ↦ u r = t).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]
  rw [h1, h2, hcount t ht']

private theorem sum_eq_of_card_filter_eq {n k m : ℕ} {I : Finset (Fin n)} {d : I → ℕ}
    (hd : ∀ i : I, d i ≤ m) {u : Fin k → ℕ} (hu : ∀ r : Fin k, u r ≤ m)
    (hcount : ∀ t ≤ m, (Finset.univ.filter fun i : I ↦ d i = t).card =
      (Finset.univ.filter fun r : Fin k ↦ u r = t).card) :
    (∑ i : I, d i) = ∑ r : Fin k, u r := by
  have hd_maps : ∀ i ∈ (Finset.univ : Finset I), d i ∈ Finset.range (m + 1) := fun i _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (hd i))
  have hu_maps : ∀ r ∈ (Finset.univ : Finset (Fin k)), u r ∈ Finset.range (m + 1) := fun r _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (hu r))
  rw [← Finset.sum_fiberwise_of_maps_to hd_maps d, ← Finset.sum_fiberwise_of_maps_to hu_maps u]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : I ↦ d i = t), d i) =
      (Finset.univ.filter fun i : I ↦ d i = t).card • t := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.1 hi).2
  have h2 : (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ u r = t), u r) =
      (Finset.univ.filter fun r : Fin k ↦ u r = t).card • t := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.1 hr).2
  rw [h1, h2, hcount t ht']

/-- Ordered-partition decomposition of the product expansion over `I × Iᶜ`. -/
theorem sum_powersetCard_prod_eq_sum_orderedPartitionPoly {n k p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (hI : I.card = k) :
    ∑ K ∈ (I ×ˢ Iᶜ).powersetCard p, ∏ e ∈ K, (a e.1 * a e.2) =
      ∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∑ r : Fin k, u r = p),
        orderedPartitionPoly a I (n - k) u * ∏ r : Fin k, esymmOn a Iᶜ (u r) := by
  classical
  rw [prod_powersetCard_prod_eq_sum_deg a I hI]
  let D := (Fintype.piFinset fun _ : I ↦ Finset.range (n - k + 1)).filter
    (fun d ↦ ∑ i : I, d i = p)
  let U := (boxSeqs k (n - k)).filter (fun u ↦ ∑ r : Fin k, u r = p)
  have hmatch : ∀ d ∈ D, ∃! u ∈ U,
      ∀ t ≤ n - k, (Finset.univ.filter fun i : I ↦ d i = t).card =
        (Finset.univ.filter fun r : Fin k ↦ u r = t).card := by
    intro d hd
    have hd_bnd : ∀ i : I, d i ≤ n - k := fun i ↦
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hd).1 i))
    have hd_sum : ∑ i : I, d i = p := (Finset.mem_filter.1 hd).2
    obtain ⟨u, ⟨hu_box, hu_cnt⟩, hu_uniq⟩ := existsUnique_boxSeq_of_bound hI hd_bnd
    have hu_bnd : ∀ r : Fin k, u r ≤ n - k := (mem_boxSeqs.1 hu_box).2
    have hu_sum : ∑ r : Fin k, u r = p :=
      (sum_eq_of_card_filter_eq hd_bnd hu_bnd hu_cnt).symm.trans hd_sum
    refine ⟨u, ⟨Finset.mem_filter.2 ⟨hu_box, hu_sum⟩, hu_cnt⟩, ?_⟩
    rintro v ⟨hv, hvcnt⟩
    exact hu_uniq v ⟨(Finset.mem_filter.1 hv).1, hvcnt⟩
  have hsplit : ∀ u ∈ U,
      orderedPartitionPoly a I (n - k) u * ∏ r : Fin k, esymmOn a Iᶜ (u r) =
        ∑ d ∈ D with
            (∀ t ≤ n - k, (Finset.univ.filter fun i : I ↦ d i = t).card =
              (Finset.univ.filter fun r : Fin k ↦ u r = t).card),
          (∏ i : I, a i.1 ^ d i) * ∏ i : I, esymmOn a Iᶜ (d i) := by
    intro u hu
    rw [orderedPartitionPoly_def, Finset.sum_mul]
    have hu_bnd : ∀ r : Fin k, u r ≤ n - k := (mem_boxSeqs.1 (Finset.mem_filter.1 hu).1).2
    have hu_sum : ∑ r : Fin k, u r = p := (Finset.mem_filter.1 hu).2
    have hfilt :
        (Fintype.piFinset fun _ : I ↦ Finset.range (n - k + 1)).filter
            (fun d ↦ ∀ t ≤ n - k,
              (Finset.univ.filter fun i : I ↦ d i = t).card =
                (Finset.univ.filter fun r : Fin k ↦ u r = t).card) =
          D.filter (fun d ↦ ∀ t ≤ n - k,
            (Finset.univ.filter fun i : I ↦ d i = t).card =
              (Finset.univ.filter fun r : Fin k ↦ u r = t).card) := by
      ext d
      simp only [D, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun ⟨hbnd, hcnt⟩ ↦ ⟨⟨hbnd, ?_⟩, hcnt⟩, fun ⟨⟨hbnd, _⟩, hcnt⟩ ↦ ⟨hbnd, hcnt⟩⟩
      exact (sum_eq_of_card_filter_eq hbnd hu_bnd hcnt).trans hu_sum
    rw [hfilt]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_bnd : ∀ i : I, d i ≤ n - k := fun i ↦
      Nat.lt_succ_iff.1 (Finset.mem_range.1
        (Fintype.mem_piFinset.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1 i))
    have hcnt := (Finset.mem_filter.1 hd).2
    congr 1
    exact (prod_eq_of_card_filter_eq (fun t ↦ esymmOn a Iᶜ t) hd_bnd hu_bnd hcnt).symm
  rw [Finset.sum_congr rfl hsplit]
  symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨u, -, hdu⟩
      exact (Finset.mem_filter.1 hdu).1
    · intro hd
      obtain ⟨u, ⟨hu, hcnt⟩, _⟩ := hmatch d hd
      exact ⟨u, hu, Finset.mem_filter.2 ⟨hd, hcnt⟩⟩
  · intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro d hdu hdv
    have hd : d ∈ D := (Finset.mem_filter.1 hdu).1
    obtain ⟨w, -, hw_uniq⟩ := hmatch d hd
    have h1 : u = w := hw_uniq u ⟨hu, (Finset.mem_filter.1 hdu).2⟩
    have h2 : v = w := hw_uniq v ⟨hv, (Finset.mem_filter.1 hdv).2⟩
    exact huv (h1.trans h2.symm)

end ProductDecomposition

/-! ### 3. Bounded monotone sequences, lexicographic order, Young diagrams, and partitions -/

section BoxSeqAndPartitions

/-- Bounded nondecreasing sequences `u : Fin k → ℕ` with entries at most `m` and sum `p`. -/
@[ext]
structure BoxSeq (k m p : ℕ) where
  /-- Underlying nondecreasing sequence `Fin k → ℕ`. -/
  val : Fin k → ℕ
  /-- Membership in `boxSeqs k m`. -/
  mem : val ∈ boxSeqs k m
  /-- Prescribed sum of entries `p`. -/
  sum_eq : ∑ r : Fin k, val r = p

namespace BoxSeq

instance (k m p : ℕ) : CoeOut (BoxSeq k m p) (Fin k → ℕ) := ⟨BoxSeq.val⟩

instance (k m p : ℕ) : CoeFun (BoxSeq k m p) (fun _ ↦ Fin k → ℕ) := ⟨BoxSeq.val⟩

@[simp] theorem val_mk {k m p : ℕ} (val : Fin k → ℕ) (mem : val ∈ boxSeqs k m)
    (sum_eq : ∑ r : Fin k, val r = p) : (BoxSeq.mk val mem sum_eq).val = val := rfl

@[simp] theorem coe_mk {k m p : ℕ} (val : Fin k → ℕ) (mem : val ∈ boxSeqs k m)
    (sum_eq : ∑ r : Fin k, val r = p) :
    ((BoxSeq.mk val mem sum_eq : BoxSeq k m p) : Fin k → ℕ) = val := rfl

/-- Monotonicity of a `BoxSeq`. -/
theorem monotone {k m p : ℕ} (u : BoxSeq k m p) : Monotone u.1 :=
  (mem_boxSeqs.1 u.mem).1

/-- Upper bound `u r ≤ m` on entries of a `BoxSeq`. -/
theorem le_bound {k m p : ℕ} (u : BoxSeq k m p) (r : Fin k) : u.1 r ≤ m :=
  (mem_boxSeqs.1 u.mem).2 r

/-- Equivalence with the finite subtype of `(boxSeqs k m).filter (fun u ↦ ∑ r, u r = p)`. -/
def equivSubtype (k m p : ℕ) :
    BoxSeq k m p ≃ {u : Fin k → ℕ // u ∈ (boxSeqs k m).filter (fun u ↦ ∑ r : Fin k, u r = p)} where
  toFun u := ⟨u.1, Finset.mem_filter.2 ⟨u.mem, u.sum_eq⟩⟩
  invFun u := ⟨u.1, (Finset.mem_filter.1 u.2).1, (Finset.mem_filter.1 u.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k m p : ℕ) : Fintype (BoxSeq k m p) :=
  Fintype.ofEquiv _ (equivSubtype k m p).symm

/-- Cardinality of `BoxSeq k m p` matches the filtered `Finset` cardinality. -/
theorem card_eq (k m p : ℕ) :
    Fintype.card (BoxSeq k m p) = ((boxSeqs k m).filter (fun u ↦ ∑ r : Fin k, u r = p)).card := by
  rw [Fintype.card_congr (equivSubtype k m p), Fintype.card_coe]

/-- Dorlas's reverse-lexicographic linear order on `BoxSeq k m p`:
`u < v` iff `u r₀ < v r₀` at the largest index `r₀` where `u` and `v` differ. -/
noncomputable instance (k m p : ℕ) : LinearOrder (BoxSeq k m p) :=
  LinearOrder.lift' (fun u : BoxSeq k m p ↦ toLex (u.1 ∘ Fin.rev))
    (by
      intro u v huv
      ext r
      have h := congrFun (congrArg ofLex huv) r.rev
      simpa using h)

/-- Strict comparison in `BoxSeq k m p`: `u < v` iff `u r₀ < v r₀` at the largest differing
coordinate `r₀`. -/
theorem lt_iff {k m p : ℕ} {u v : BoxSeq k m p} :
    u < v ↔ ∃ r₀ : Fin k, u.1 r₀ < v.1 r₀ ∧ ∀ r : Fin k, r₀ < r → u.1 r = v.1 r := by
  change toLex (u.1 ∘ Fin.rev) < toLex (v.1 ∘ Fin.rev) ↔ _
  change Pi.Lex (· < ·) (· < ·) (u.1 ∘ Fin.rev) (v.1 ∘ Fin.rev) ↔ _
  simp only [Pi.Lex, Function.comp_apply]
  constructor
  · rintro ⟨i₀, hi₀, hlt⟩
    refine ⟨i₀.rev, hlt, fun r hr ↦ ?_⟩
    have hrev : r.rev < i₀ := Fin.rev_lt_iff.2 hr
    simpa using hi₀ r.rev hrev
  · rintro ⟨r₀, hlt, heq⟩
    refine ⟨r₀.rev, fun j hj ↦ ?_, by simpa using hlt⟩
    exact heq j.rev (Fin.lt_rev_iff.1 hj)

/-- Non-strict comparison in `BoxSeq k m p`. -/
theorem le_iff {k m p : ℕ} {u v : BoxSeq k m p} :
    u ≤ v ↔ u = v ∨ ∃ r₀ : Fin k, u.1 r₀ < v.1 r₀ ∧ ∀ r : Fin k, r₀ < r → u.1 r = v.1 r := by
  rw [le_iff_lt_or_eq, lt_iff, or_comm]

end BoxSeq

/-- Young diagram whose rows from top to bottom are the reverse of `u : Fin k → ℕ`. -/
def boxDiagram {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin k ↦ u i.rev)
    (show Antitone (fun i : Fin k ↦ u i.rev) from fun _ _ h ↦ hu (Fin.rev_le_rev.2 h))

/-- Row lengths of `boxDiagram` inside `Fin k`. -/
@[simp] theorem rowLen_boxDiagram {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) (i : Fin k) :
    (boxDiagram u hu).rowLen i = u i.rev := by
  rw [boxDiagram, YoungDiagram.rowLen_ofRowLensFin]

/-- Rows of `boxDiagram` at or beyond `k` are empty. -/
@[simp] theorem rowLen_boxDiagram_eq_zero_of_le {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u)
    {i : ℕ} (hi : k ≤ i) : (boxDiagram u hu).rowLen i = 0 := by
  rw [boxDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]

/-- `boxDiagram u hu` has at most `k` rows. -/
theorem colLen_zero_boxDiagram_le {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) :
    (boxDiagram u hu).colLen 0 ≤ k := by
  rw [boxDiagram]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Number of cells of `boxDiagram u hu`. -/
@[simp] theorem card_boxDiagram {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) :
    (boxDiagram u hu).card = ∑ r : Fin k, u r := by
  rw [boxDiagram, YoungDiagram.card_ofRowLensFin]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- Column lengths of `boxDiagram` match `phiSeq`. -/
theorem colLen_boxDiagram_eq_phiSeq {k m : ℕ} (u : Fin k → ℕ) (hu : Monotone u) (j : Fin m) :
    (boxDiagram u hu).colLen (m - 1 - j.1) = phiSeq k m u j := by
  rw [phiSeq_apply, YoungDiagram.colLen_eq_card]
  have himg :
      ((boxDiagram u hu).col (m - 1 - j.1)).image Prod.fst =
        (Finset.univ.filter fun r : Fin k ↦ m - 1 - j.1 < u r).image (fun r : Fin k ↦ r.rev.1) := by
    ext i
    simp only [Finset.mem_image, YoungDiagram.mem_col_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩
      have ha : a < k := by
        by_contra h
        rw [YoungDiagram.mem_iff_lt_rowLen,
          rowLen_boxDiagram_eq_zero_of_le u hu (Nat.le_of_not_lt h)] at hab
        omega
      let r : Fin k := (⟨a, ha⟩ : Fin k).rev
      refine ⟨r, ?_, by simp [r]⟩
      have hrow : (boxDiagram u hu).rowLen a = u r := rowLen_boxDiagram u hu ⟨a, ha⟩
      rw [YoungDiagram.mem_iff_lt_rowLen, hrow] at hab
      exact hab
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(r.rev.1, m - 1 - j.1), ⟨?_, rfl⟩, rfl⟩
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_boxDiagram, Fin.rev_rev]
      exact hr
  have hinj1 : Set.InjOn Prod.fst (((boxDiagram u hu).col (m - 1 - j.1)) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
    simp only [Finset.mem_coe, YoungDiagram.mem_col_iff] at h₁ h₂
    ext
    · exact ha
    · exact h₁.2.trans h₂.2.symm
  have hinj2 : Function.Injective (fun r : Fin k ↦ r.rev.1) :=
    Fin.val_injective.comp Fin.rev_injective
  rw [← Finset.card_image_of_injOn hinj1, himg, Finset.card_image_of_injective _ hinj2]

/-- Beta-numbers of `boxDiagram u hu` match `tildeSeq u`. -/
theorem betaNumber_boxDiagram {k : ℕ} (u : Fin k → ℕ) (hu : Monotone u) (r : Fin k) :
    (boxDiagram u hu).betaNumber k (Fin.rev r) = tildeSeq u r := by
  rw [YoungDiagram.betaNumber_def, rowLen_boxDiagram, Fin.rev_rev, tildeSeq_apply]
  have hval : (Fin.rev r).1 = k - 1 - r.1 := by rw [Fin.val_rev]; omega
  have hr : r.1 < k := r.2
  omega

/-- Partition of `p` associated to a monotone sequence `u : Fin k → ℕ` summing to `p`. -/
def boxPartition {k p : ℕ} (u : Fin k → ℕ) (hu : Monotone u) (hp : ∑ r : Fin k, u r = p) :
    p.Partition :=
  (boxDiagram u hu).toPartition (by rw [card_boxDiagram, hp])

@[simp] theorem ofPartition_boxPartition {k p : ℕ} (u : Fin k → ℕ) (hu : Monotone u)
    (hp : ∑ r : Fin k, u r = p) :
    YoungDiagram.ofPartition (boxPartition u hu hp) = boxDiagram u hu := by
  rw [boxPartition, YoungDiagram.ofPartition_toPartition]

/-- `boxPartition` is injective on monotone sequences summing to `p`. -/
theorem boxPartition_injective {k p : ℕ} {u₁ u₂ : Fin k → ℕ} (hu₁ : Monotone u₁)
    (hu₂ : Monotone u₂) (hp₁ : ∑ r : Fin k, u₁ r = p) (hp₂ : ∑ r : Fin k, u₂ r = p)
    (h : boxPartition u₁ hu₁ hp₁ = boxPartition u₂ hu₂ hp₂) : u₁ = u₂ := by
  have hdiag : boxDiagram u₁ hu₁ = boxDiagram u₂ hu₂ := by
    rw [← ofPartition_boxPartition u₁ hu₁ hp₁, ← ofPartition_boxPartition u₂ hu₂ hp₂, h]
  ext r
  have hrow := congrArg (fun μ : YoungDiagram ↦ μ.rowLen r.rev.1) hdiag
  rw [rowLen_boxDiagram u₁ hu₁ r.rev, rowLen_boxDiagram u₂ hu₂ r.rev, Fin.rev_rev] at hrow
  exact hrow

/-- `boxPartition u hu hp` has at most `k` parts. -/
theorem card_parts_boxPartition_le {k p : ℕ} (u : Fin k → ℕ) (hu : Monotone u)
    (hp : ∑ r : Fin k, u r = p) : (boxPartition u hu hp).parts.card ≤ k := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_boxPartition]
  exact colLen_zero_boxDiagram_le u hu

/-- First row length of `ofPartition (boxPartition u hu hp)` is bounded by `m` when `u ≤ m`. -/
theorem rowLen_zero_boxPartition_le {k m p : ℕ} (u : Fin k → ℕ) (hu : Monotone u)
    (hp : ∑ r : Fin k, u r = p) (hm : ∀ r : Fin k, u r ≤ m) :
    (YoungDiagram.ofPartition (boxPartition u hu hp)).rowLen 0 ≤ m := by
  rw [ofPartition_boxPartition]
  cases k with
  | zero =>
    rw [rowLen_boxDiagram_eq_zero_of_le _ _ (Nat.zero_le 0)]
    exact Nat.zero_le m
  | succ k' =>
    have h0 : (0 : ℕ) = (⟨0, Nat.zero_lt_succ k'⟩ : Fin (k' + 1)).1 := rfl
    rw [h0, rowLen_boxDiagram]
    exact hm _

/-- The conjugate of `boxPartition u hu hp` has at most `m` parts when `∀ r, u r ≤ m`. -/
theorem card_parts_conjugate_boxPartition_le {k m p : ℕ} (u : Fin k → ℕ) (hu : Monotone u)
    (hp : ∑ r : Fin k, u r = p) (hm : ∀ r : Fin k, u r ≤ m) :
    (boxPartition u hu hp).conjugate.parts.card ≤ m := by
  rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_transpose]
  exact rowLen_zero_boxPartition_le u hu hp hm

/-- Beta-numbers of `boxPartition u hu hp` match `tildeSeq u`. -/
theorem betaNumber_boxPartition {k p : ℕ} (u : Fin k → ℕ) (hu : Monotone u)
    (hp : ∑ r : Fin k, u r = p) (r : Fin k) :
    (YoungDiagram.ofPartition (boxPartition u hu hp)).betaNumber k (Fin.rev r) = tildeSeq u r := by
  rw [ofPartition_boxPartition, betaNumber_boxDiagram]

/-- Beta-numbers of `(boxPartition u hu hp).conjugate` relative to `m` match `psiSeq k m u`. -/
theorem betaNumber_conjugate_boxPartition {k m p : ℕ} (u : Fin k → ℕ) (hu : Monotone u)
    (hp : ∑ r : Fin k, u r = p) (j : Fin m) :
    (YoungDiagram.ofPartition (boxPartition u hu hp).conjugate).betaNumber m (Fin.rev j) =
      psiSeq k m u j := by
  rw [YoungDiagram.betaNumber_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, ofPartition_boxPartition]
  have hval : (Fin.rev j).1 = m - 1 - j.1 := by rw [Fin.val_rev]; omega
  have hj : j.1 < m := j.2
  rw [hval, colLen_boxDiagram_eq_phiSeq, psiSeq_apply]
  omega

/-- Partition associated to `u : BoxSeq k m p`. -/
def BoxSeq.partition {k m p : ℕ} (u : BoxSeq k m p) : p.Partition :=
  boxPartition u.1 u.monotone u.sum_eq

/-- Definitional unfolding of `BoxSeq.partition`. -/
theorem BoxSeq.partition_def {k m p : ℕ} (u : BoxSeq k m p) :
    u.partition = boxPartition u.1 u.monotone u.sum_eq := by rfl

/-- `BoxSeq.partition` is injective. -/
theorem BoxSeq.partition_injective {k m p : ℕ} :
    Function.Injective (BoxSeq.partition (k := k) (m := m) (p := p)) := by
  intro u v huv
  ext r
  exact congrFun (boxPartition_injective u.monotone v.monotone u.sum_eq v.sum_eq huv) r

/-- If `v.partition` dominates `u.partition`, then `u ≤ v` in Dorlas's lexicographic order. -/
theorem boxPartition_dominates_imp_le {k m p : ℕ} {u v : BoxSeq k m p}
    (hdom : v.partition.Dominates u.partition) : u ≤ v := by
  rcases eq_or_ne u v with rfl | hne
  · exact le_rfl
  rw [BoxSeq.le_iff]
  right
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ u.1 i.rev ≠ v.1 i.rev
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext r
    have hr : r.rev ∉ S := by rw [h]; exact Finset.notMem_empty _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not, Fin.rev_rev] at hr
    exact hr
  let i₀ := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hi₀_ne : u.1 i₀.rev ≠ v.1 i₀.rev := (Finset.mem_filter.1 hi₀_mem).2
  have hlt_eq : ∀ j : Fin k, j < i₀ → u.1 j.rev = v.1 j.rev := by
    intro j hj
    by_contra hne'
    have hj_mem : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hne'⟩
    exact (Finset.min'_le S j hj_mem).not_gt hj
  have htake : ∀ w : BoxSeq k m p,
      ((w.partition.parts.sort (· ≥ ·)).take (i₀.1 + 1)).sum =
        ∑ j ∈ Finset.range (i₀.1 + 1), if hj : j < k then w.1 (Fin.mk j hj).rev else 0 := by
    intro w
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, w.partition_def, ofPartition_boxPartition]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := lt_of_lt_of_le (Finset.mem_range.1 hj) i₀.2
    rw [dite_eq_left hjlt]
    exact rowLen_boxDiagram w.1 w.monotone ⟨j, hjlt⟩
  have hdom_sum := Nat.Partition.dominates_iff.1 hdom (i₀.1 + 1)
  rw [htake u, htake v] at hdom_sum
  have hprefix :
      (∑ j ∈ Finset.range i₀.1, if hj : j < k then u.1 (Fin.mk j hj).rev else 0) =
        ∑ j ∈ Finset.range i₀.1, if hj : j < k then v.1 (Fin.mk j hj).rev else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := lt_of_lt_of_le (Finset.mem_range.1 hj) i₀.2.le
    rw [dite_eq_left hjlt, dite_eq_left hjlt]
    exact hlt_eq ⟨j, hjlt⟩ (Finset.mem_range.1 hj)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hprefix, dite_eq_left i₀.2,
    dite_eq_left i₀.2] at hdom_sum
  have hfin : (Fin.mk i₀.1 i₀.2 : Fin k) = i₀ := rfl
  rw [hfin] at hdom_sum
  have hle_i₀ : u.1 i₀.rev ≤ v.1 i₀.rev := by omega
  have hlt_i₀ : u.1 i₀.rev < v.1 i₀.rev := lt_of_le_of_ne hle_i₀ hi₀_ne
  refine ⟨i₀.rev, hlt_i₀, fun r hr ↦ ?_⟩
  have hrev : r.rev < i₀ := Fin.rev_lt_iff.2 hr
  simpa using hlt_eq r.rev hrev

/-- If `μ.Dominates ν`, then `μ` has at most as many parts as `ν`. -/
theorem card_parts_le_of_dominates {p : ℕ} {μ ν : p.Partition} (h : μ.Dominates ν) :
    μ.parts.card ≤ ν.parts.card := by
  by_contra hlt
  rw [not_le] at hlt
  have hsum := Nat.Partition.dominates_iff.1 h ν.parts.card
  have htake_nu : ((ν.parts.sort (· ≥ ·)).take ν.parts.card).sum = p := by
    rw [List.take_of_length_le (Multiset.length_sort _).le, Nat.Partition.sum_sort_parts]
  rw [htake_nu] at hsum
  have hsplit := List.sum_take_add_sum_drop (μ.parts.sort (· ≥ ·)) ν.parts.card
  have hdrop_ne : (μ.parts.sort (· ≥ ·)).drop ν.parts.card ≠ [] := by
    intro hemp
    have hlen := congrArg List.length hemp
    rw [List.length_drop, Multiset.length_sort, List.length_nil] at hlen
    omega
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hx_mem : x ∈ (μ.parts.sort (· ≥ ·)).drop ν.parts.card := by rw [hxs]; simp
  have hx_pos : 0 < x := μ.parts_pos ((Multiset.mem_sort _).1 (List.mem_of_mem_drop hx_mem))
  have hdrop_pos : 0 < ((μ.parts.sort (· ≥ ·)).drop ν.parts.card).sum := by
    rw [hxs, List.sum_cons]; omega
  rw [Nat.Partition.sum_sort_parts] at hsplit
  omega

/-- If `μ.Dominates ν`, the largest part of `ν` is at most the largest part of `μ`. -/
theorem rowLen_zero_le_of_dominates {p : ℕ} {μ ν : p.Partition} (h : μ.Dominates ν) :
    (YoungDiagram.ofPartition ν).rowLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
  have h1 := Nat.Partition.dominates_iff.1 h 1
  simp only [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, Finset.sum_range_one] at h1
  exact h1

/-- Every partition of `p` fitting inside the `k × m` rectangle arises from a unique
`BoxSeq k m p`. -/
theorem exists_boxSeq_eq_boxPartition {k m p : ℕ} {ν : p.Partition}
    (hk : ν.parts.card ≤ k) (hm : (YoungDiagram.ofPartition ν).rowLen 0 ≤ m) :
    ∃! u : BoxSeq k m p, u.partition = ν := by
  let u₀ : Fin k → ℕ := fun r ↦ (YoungDiagram.ofPartition ν).rowLen r.rev.1
  have hu₀_mon : Monotone u₀ := fun r₁ r₂ hr ↦
    (YoungDiagram.ofPartition ν).rowLen_anti _ _ (Fin.rev_le_rev.2 hr)
  have hu₀_bnd : ∀ r : Fin k, u₀ r ≤ m := fun r ↦
    ((YoungDiagram.ofPartition ν).rowLen_anti 0 r.rev.1 (Nat.zero_le _)).trans hm
  have hcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ k := by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  have hu₀_sum : ∑ r : Fin k, u₀ r = p := by
    have hcard := YoungDiagram.card_eq_sum_range_rowLen _ hcol
    rw [YoungDiagram.card_ofPartition, ← Fin.sum_univ_eq_sum_range] at hcard
    exact (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).trans hcard.symm
  let u : BoxSeq k m p := ⟨u₀, mem_boxSeqs.2 ⟨hu₀_mon, hu₀_bnd⟩, hu₀_sum⟩
  have hpart : u.partition = ν := by
    apply YoungDiagram.ofPartition_injective
    apply YoungDiagram.ext
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < k
    · let r : Fin k := ⟨i, hi⟩
      have hc : i = r.1 := rfl
      rw [u.partition_def, ofPartition_boxPartition, hc, rowLen_boxDiagram]
      dsimp only [u, u₀]
      rw [Fin.rev_rev]
    · have hle : k ≤ i := not_lt.1 hi
      rw [u.partition_def, ofPartition_boxPartition, rowLen_boxDiagram_eq_zero_of_le _ _ hle,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans hle)]
  refine ⟨u, hpart, fun v hv ↦ BoxSeq.partition_injective (hv.trans hpart.symm)⟩

end BoxSeqAndPartitions

/-! ### 4. Kostka transition matrix, polynomial bridges, and Section 1 identities -/

section KostkaMatrixAndIdentities

/-- Kostka transition matrix `R_{u, v} = K_{v.partition, u.partition}` over `ℤ`. -/
noncomputable def kostkaMatrix (k m p : ℕ) : Matrix (BoxSeq k m p) (BoxSeq k m p) ℤ :=
  Matrix.of fun u v ↦ (TauCeti.kostkaNumber v.partition u.partition : ℤ)

/-- Definitional unfolding of `kostkaMatrix`. -/
theorem kostkaMatrix_def (k m p : ℕ) :
    kostkaMatrix k m p = Matrix.of fun u v ↦ (TauCeti.kostkaNumber v.partition u.partition : ℤ) :=
  by rfl

@[simp] theorem kostkaMatrix_apply (k m p : ℕ) (u v : BoxSeq k m p) :
    kostkaMatrix k m p u v = (TauCeti.kostkaNumber v.partition u.partition : ℤ) := by rfl

/-- `kostkaMatrix k m p` is upper triangular in the reverse-lexicographic order on `BoxSeq`. -/
theorem kostkaMatrix_isUpperTriangular (k m p : ℕ) :
    (kostkaMatrix k m p).IsUpperTriangular := by
  intro u v hvu
  rw [kostkaMatrix_apply]
  by_contra hne
  have hkne : TauCeti.kostkaNumber v.partition u.partition ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have hle : u ≤ v := boxPartition_dominates_imp_le (TauCeti.dominates_of_kostkaNumber_ne_zero hkne)
  exact hvu.not_ge hle

/-- Diagonal entries of `kostkaMatrix k m p` equal `1`. -/
theorem kostkaMatrix_diag_eq_one (k m p : ℕ) (u : BoxSeq k m p) :
    kostkaMatrix k m p u u = 1 := by
  simp [kostkaMatrix_apply]

@[simp] theorem det_kostkaMatrix (k m p : ℕ) : (kostkaMatrix k m p).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (kostkaMatrix_isUpperTriangular k m p)]
  simp

/-- `kostkaMatrix k m p` has unit determinant over `ℤ`. -/
theorem isUnit_det_kostkaMatrix (k m p : ℕ) : IsUnit (kostkaMatrix k m p).det := by
  rw [det_kostkaMatrix]
  exact isUnit_one

/-- `kostkaMatrix k m p` is right-invertible with inverse `(kostkaMatrix k m p)⁻¹`. -/
theorem kostkaMatrix_mul_inv (k m p : ℕ) :
    kostkaMatrix k m p * (kostkaMatrix k m p)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_kostkaMatrix k m p)

/-- `kostkaMatrix k m p` is left-invertible with inverse `(kostkaMatrix k m p)⁻¹`. -/
theorem inv_mul_kostkaMatrix (k m p : ℕ) :
    (kostkaMatrix k m p)⁻¹ * kostkaMatrix k m p = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_kostkaMatrix k m p)

/-- The inverse of `kostkaMatrix k m p` is also upper triangular. -/
theorem kostkaMatrix_inv_isUpperTriangular (k m p : ℕ) :
    (kostkaMatrix k m p)⁻¹.IsUpperTriangular := by
  have hinv := Matrix.invertibleOfIsUnitDet (kostkaMatrix k m p) (isUnit_det_kostkaMatrix k m p)
  exact Matrix.blockTriangular_inv_of_blockTriangular (kostkaMatrix_isUpperTriangular k m p)

private theorem multiset_eq_of_card_eq_of_filter_pos_eq {s₁ s₂ : Multiset ℕ}
    (hcard : s₁.card = s₂.card) (hpos : s₁.filter (0 < ·) = s₂.filter (0 < ·)) :
    s₁ = s₂ := by
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hc : ∀ s : Multiset ℕ, s.count 0 + (s.filter (0 < ·)).card = s.card := fun s ↦ by
      have hsplit := s.filter_add_not (0 < ·)
      have hnot : s.filter (fun a ↦ ¬ 0 < a) = Multiset.replicate (s.count 0) 0 := by
        ext a
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · rw [Multiset.count_filter, ite_eq_left (by omega), Multiset.count_replicate,
            ite_eq_left rfl]
        · rw [Multiset.count_filter, ite_eq_right (by omega), Multiset.count_replicate,
            ite_eq_right (fun h ↦ ha.ne' h.symm)]
      have hsum := congrArg Multiset.card hsplit
      rw [Multiset.card_add, hnot, Multiset.card_replicate, add_comm] at hsum
      exact hsum
    have h1 := hc s₁
    have h2 := hc s₂
    rw [hpos, hcard] at h1
    omega
  · rw [← Multiset.count_filter_of_pos (p := (0 < ·)) hx, hpos,
      Multiset.count_filter_of_pos (p := (0 < ·)) hx]

private theorem filter_pos_map_finsupp {k : ℕ} (l : Fin k →₀ ℕ) :
    ((Finset.univ : Finset (Fin k)).val.map l).filter (0 < ·) = l.support.val.map l := by
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Multiset.count_filter, ite_eq_right (by omega), eq_comm, Multiset.count_eq_zero,
      Multiset.mem_map]
    rintro ⟨r, hr, hlr⟩
    exact (Finsupp.mem_support_iff.1 hr) hlr
  · rw [Multiset.count_filter_of_pos (p := (0 < ·)) hx, Multiset.count_map, Multiset.count_map]
    congr 1
    rw [← Finset.filter_val, ← Finset.filter_val]
    apply congrArg Finset.val
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
    exact ⟨fun h ↦ ⟨by omega, h⟩, And.right⟩

private theorem multiset_map_univ_filter_pos_eq_parts {k m p : ℕ} (u : BoxSeq k m p) :
    ((Finset.univ : Finset (Fin k)).val.map u.1).filter (0 < ·) = u.partition.parts := by
  rw [u.partition_def, boxPartition, YoungDiagram.toPartition_parts, YoungDiagram.coe_rowLens]
  have hdiag : (boxDiagram u.1 u.monotone).colLen 0 ≤ k := colLen_zero_boxDiagram_le u.1 u.monotone
  have hmap :
      ((Finset.univ : Finset (Fin k)).val.map u.1) =
        (Finset.range k).val.map (boxDiagram u.1 u.monotone).rowLen := by
    have hfin : (Finset.univ : Finset (Fin k)).val.map (fun r : Fin k ↦ u.1 r) =
        (Finset.univ : Finset (Fin k)).val.map
          (fun i : Fin k ↦ (boxDiagram u.1 u.monotone).rowLen i.1) := by
      have h1 : (Finset.univ : Finset (Fin k)).val.map u.1 =
          (Finset.univ : Finset (Fin k)).val.map (u.1 ∘ Fin.revPerm) := by
        calc
          (Finset.univ : Finset (Fin k)).val.map u.1
              = ((Finset.univ : Finset (Fin k)).map Fin.revPerm.toEmbedding).val.map u.1 := by
                rw [Finset.map_univ_equiv]
          _ = (Finset.univ : Finset (Fin k)).val.map (u.1 ∘ Fin.revPerm) := by
                rw [Finset.map_val, Multiset.map_map]; rfl
      rw [h1]
      refine Multiset.map_congr rfl fun i _ ↦ ?_
      simp [rowLen_boxDiagram]
    rw [hfin]
    have hrng : (Finset.range k).val = (Finset.univ : Finset (Fin k)).val.map Fin.val := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.map_val]
      rfl
    rw [hrng, Multiset.map_map]
    rfl
  rw [hmap]
  have hdisj : Disjoint (Finset.range ((boxDiagram u.1 u.monotone).colLen 0))
      (Finset.Ico ((boxDiagram u.1 u.monotone).colLen 0) k) :=
    Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
  have hsplit : (Finset.range k).val =
      (Finset.range ((boxDiagram u.1 u.monotone).colLen 0)).val +
        (Finset.Ico ((boxDiagram u.1 u.monotone).colLen 0) k).val := by
    have hu : Finset.range k =
        (Finset.range ((boxDiagram u.1 u.monotone).colLen 0)).disjUnion
          (Finset.Ico ((boxDiagram u.1 u.monotone).colLen 0) k) hdisj := by
      ext x
      simp only [Finset.mem_range, Finset.mem_disjUnion, Finset.mem_Ico]
      omega
    rw [hu, Finset.disjUnion_val]
  have hzero :
      ((Finset.Ico ((boxDiagram u.1 u.monotone).colLen 0) k).val.map
          (boxDiagram u.1 u.monotone).rowLen).filter (0 < ·) = 0 := by
    refine Multiset.filter_eq_nil.2 fun a ha ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
    have hge : (boxDiagram u.1 u.monotone).colLen 0 ≤ i := (Finset.mem_Ico.1 hi).1
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hge]
    exact lt_irrefl 0
  have hpos_left :
      ((Finset.range ((boxDiagram u.1 u.monotone).colLen 0)).val.map
          (boxDiagram u.1 u.monotone).rowLen).filter (0 < ·) =
        (Finset.range ((boxDiagram u.1 u.monotone).colLen 0)).val.map
          (boxDiagram u.1 u.monotone).rowLen := by
    refine Multiset.filter_eq_self.2 fun a ha ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
    exact YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.1 hi))
  rw [hsplit, Multiset.map_add, Multiset.filter_add, hzero, add_zero, hpos_left]

/-- Evaluation of `MvPolynomial.msymm (Fin k) R u.partition` at `a ∘ I.orderEmbOfFin hI`
equals `orderedPartitionPoly a I m u.1`. -/
theorem orderedPartitionPoly_eq_eval_msymm {n k m p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (hI : I.card = k) (u : BoxSeq k m p) :
    orderedPartitionPoly a I m u.1 =
      MvPolynomial.eval (fun r : Fin k ↦ a (I.orderEmbOfFin hI r))
        (MvPolynomial.msymm (Fin k) R u.partition) := by
  classical
  let e : Fin k ≃ I :=
    { toFun := fun r ↦ ⟨I.orderEmbOfFin hI r, Finset.orderEmbOfFin_mem I hI r⟩
      invFun := fun i ↦ (I.orderIsoOfFin hI).symm i
      left_inv := fun r ↦ (I.orderIsoOfFin hI).symm_apply_apply r
      right_inv := fun i ↦
        Subtype.ext (congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply i)) }
  have hhom : (MvPolynomial.msymm (Fin k) R u.partition).IsHomogeneous p :=
    TauCeti.isHomogeneous_msymm (σ := Fin k) R u.partition
  have heval := hhom.aeval_eq_sum_finsuppAntidiag (R := R) (S := R)
    (fun r : Fin k ↦ a (I.orderEmbOfFin hI r))
  simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self, RingHom.id_apply] at heval
  change MvPolynomial.eval (fun r : Fin k ↦ a (I.orderEmbOfFin hI r))
      (MvPolynomial.msymm (Fin k) R u.partition) = _ at heval
  rw [orderedPartitionPoly_def, heval]
  have hcoeff : ∀ l ∈ (Finset.univ : Finset (Fin k)).finsuppAntidiag p,
      (MvPolynomial.msymm (Fin k) R u.partition).coeff l *
          ∏ r : Fin k, a (I.orderEmbOfFin hI r) ^ l r =
        if (Finset.univ : Finset (Fin k)).val.map l =
            (Finset.univ : Finset (Fin k)).val.map u.1 then
          ∏ r : Fin k, a (I.orderEmbOfFin hI r) ^ l r
        else 0 := by
    intro l hl
    have hdeg : l.degree = p := by
      rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.1 hl).1]
    rw [TauCeti.coeff_msymm R u.partition hdeg]
    have hiff : TauCeti.weightPartition l hdeg = u.partition ↔
        (Finset.univ : Finset (Fin k)).val.map l = (Finset.univ : Finset (Fin k)).val.map u.1 := by
      constructor
      · intro hwp
        apply multiset_eq_of_card_eq_of_filter_pos_eq (by simp)
        rw [filter_pos_map_finsupp l, ← TauCeti.weightPartition_parts l hdeg, hwp,
          multiset_map_univ_filter_pos_eq_parts u]
      · intro hmap
        apply Nat.Partition.ext
        rw [TauCeti.weightPartition_parts, ← filter_pos_map_finsupp l, hmap,
          multiset_map_univ_filter_pos_eq_parts u]
    by_cases hcond : TauCeti.weightPartition l hdeg = u.partition
    · rw [ite_eq_left hcond, ite_eq_left (hiff.1 hcond), one_mul]
    · rw [ite_eq_right hcond, ite_eq_right (fun h ↦ hcond (hiff.2 h)), zero_mul]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d ↦ Finsupp.equivFunOnFinite.symm (d ∘ e))
      (fun l i ↦ l (e.symm i)) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, ?_⟩
    · have hsum : (∑ r : Fin k, d (e r)) = ∑ r : Fin k, u.1 r := by
        have hcomp : ∑ r : Fin k, d (e r) = ∑ i : I, d i := Equiv.sum_comp e d
        rw [hcomp]
        exact sum_eq_of_card_filter_eq (fun i ↦ hd.1 i) (u.le_bound) (hd.2)
      simpa [u.sum_eq] using hsum
    · have hmap : (Finset.univ : Finset (Fin k)).val.map
          (Finsupp.equivFunOnFinite.symm (d ∘ e)) =
          (Finset.univ : Finset I).val.map d := by
        calc
          (Finset.univ : Finset (Fin k)).val.map (Finsupp.equivFunOnFinite.symm (d ∘ e))
              = ((Finset.univ : Finset (Fin k)).val.map e).map d := by
                rw [Multiset.map_map]; rfl
          _ = ((Finset.univ : Finset (Fin k)).map e.toEmbedding).val.map d := by
                rw [Finset.map_val]; rfl
          _ = (Finset.univ : Finset I).val.map d := by rw [Finset.map_univ_equiv]
      rw [hmap]
      exact (map_univ_val_eq_iff_card_filter_eq (fun i ↦ hd.1 i) u.le_bound).1 hd.2
  · intro l hl
    have hmap : (Finset.univ : Finset (Fin k)).val.map l =
        (Finset.univ : Finset (Fin k)).val.map u.1 := (Finset.mem_filter.1 hl).2
    have hmapI : (Finset.univ : Finset I).val.map (fun i : I ↦ l (e.symm i)) =
        (Finset.univ : Finset (Fin k)).val.map l := by
      calc
        (Finset.univ : Finset I).val.map (fun i : I ↦ l (e.symm i))
            = ((Finset.univ : Finset I).val.map e.symm).map l := by rw [Multiset.map_map]; rfl
        _ = ((Finset.univ : Finset I).map e.symm.toEmbedding).val.map l := by
              rw [Finset.map_val]; rfl
        _ = (Finset.univ : Finset (Fin k)).val.map l := by rw [Finset.map_univ_equiv]
    have hle : ∀ i : I, l (e.symm i) ≤ m := fun i ↦ by
      have hmem : l (e.symm i) ∈ (Finset.univ : Finset (Fin k)).val.map l :=
        Multiset.mem_map.2 ⟨e.symm i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      rw [hmap, Multiset.mem_map] at hmem
      obtain ⟨r, -, hr⟩ := hmem
      exact hr ▸ u.le_bound r
    exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2
      (Nat.lt_succ_of_le (hle i)),
      (map_univ_val_eq_iff_card_filter_eq hle u.le_bound).2 (hmapI.trans hmap)⟩
  · intro d _; ext i; simp
  · intro l _; ext r; simp
  · intro d _
    have hprod : (∏ i : I, a i.1 ^ d i) = ∏ r : Fin k, a (e r).1 ^ d (e r) :=
      (Equiv.prod_comp e fun i : I ↦ a i.1 ^ d i).symm
    rw [hprod]
    rfl

private theorem eval_schurPoly_diagram_mul_alternant_cancel {N : ℕ} {R : Type*} [CommRing R]
    (y : Fin N → R) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) (α : Fin N → ℕ)
    (hα : ∀ j : Fin N, μ.betaNumber N (Fin.rev j) = α j) :
    MvPolynomial.eval y (TauCeti.diagramSchurPoly N R μ) *
        MvPolynomial.eval y (TauCeti.alternant (Fin N) R (fun j : Fin N ↦ (j : ℕ))) =
      MvPolynomial.eval y (TauCeti.alternant (Fin N) R α) := by
  have hbi := congrArg (MvPolynomial.eval y)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) N μ hμ)
  rw [map_mul] at hbi
  have hvan : (fun j : Fin N ↦ N - 1 - (j : ℕ)) = (fun j : Fin N ↦ (j : ℕ)) ∘ Fin.revPerm := by
    ext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hbeta : (fun j : Fin N ↦ μ.betaNumber N (j : ℕ)) = α ∘ Fin.revPerm := by
    ext j
    simp only [Function.comp_apply, Fin.revPerm_apply, ← hα j.rev, Fin.rev_rev]
  rw [hvan, hbeta, TauCeti.alternant_comp_perm, TauCeti.alternant_comp_perm] at hbi
  simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast] at hbi
  let s : R := ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : R)
  have hs : s * s = 1 := by
    dsimp only [s]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc
    MvPolynomial.eval y (TauCeti.diagramSchurPoly N R μ) *
        MvPolynomial.eval y (TauCeti.alternant (Fin N) R (fun j : Fin N ↦ (j : ℕ)))
        = (s * s) * (MvPolynomial.eval y (TauCeti.diagramSchurPoly N R μ) *
            MvPolynomial.eval y (TauCeti.alternant (Fin N) R (fun j : Fin N ↦ (j : ℕ)))) := by
          rw [hs, one_mul]
    _ = s * (MvPolynomial.eval y (TauCeti.diagramSchurPoly N R μ) *
          (s * MvPolynomial.eval y (TauCeti.alternant (Fin N) R (fun j : Fin N ↦ (j : ℕ))))) := by
          ring
    _ = s * (s * MvPolynomial.eval y (TauCeti.alternant (Fin N) R α)) := by rw [hbi]
    _ = (s * s) * MvPolynomial.eval y (TauCeti.alternant (Fin N) R α) := by ring
    _ = MvPolynomial.eval y (TauCeti.alternant (Fin N) R α) := by rw [hs, one_mul]

/-- Evaluation of `TauCeti.schurPoly (Fin k) R u.partition` times `subsetVandermonde a I` equals
`subsetVandermondePow a I hI (tildeSeq u.1)`. -/
theorem eval_schurPoly_mul_subsetVandermonde {n k m p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (hI : I.card = k) (u : BoxSeq k m p) :
    MvPolynomial.eval (fun r : Fin k ↦ a (I.orderEmbOfFin hI r))
          (TauCeti.schurPoly (Fin k) R u.partition) *
        subsetVandermonde a I =
      subsetVandermondePow a I hI (tildeSeq u.1) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    subsetVandermonde_eq_subsetVandermondePow a I hI, subsetVandermondePow_eq_eval_alternant,
    subsetVandermondePow_eq_eval_alternant]
  refine eval_schurPoly_diagram_mul_alternant_cancel _
    (YoungDiagram.ofPartition u.partition) ?_ _ ?_
  · rw [YoungDiagram.colLen_zero_ofPartition, u.partition_def]
    exact card_parts_boxPartition_le u.1 u.monotone u.sum_eq
  · intro r
    rw [u.partition_def, betaNumber_boxPartition]

/-- Evaluation of `TauCeti.schurPoly (Fin m) R u.partition.conjugate` times `subsetVandermonde a S`
equals `subsetVandermondePow a S hS (psiSeq k m u.1)`. -/
theorem eval_schurPoly_conjugate_mul_subsetVandermonde {n k m p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) (hS : S.card = m) (u : BoxSeq k m p) :
    MvPolynomial.eval (fun j : Fin m ↦ a (S.orderEmbOfFin hS j))
          (TauCeti.schurPoly (Fin m) R u.partition.conjugate) *
        subsetVandermonde a S =
      subsetVandermondePow a S hS (psiSeq k m u.1) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    subsetVandermonde_eq_subsetVandermondePow a S hS, subsetVandermondePow_eq_eval_alternant,
    subsetVandermondePow_eq_eval_alternant]
  refine eval_schurPoly_diagram_mul_alternant_cancel _
    (YoungDiagram.ofPartition u.partition.conjugate) ?_ _ ?_
  · rw [YoungDiagram.colLen_zero_ofPartition, u.partition_def]
    exact card_parts_conjugate_boxPartition_le u.1 u.monotone u.sum_eq u.le_bound
  · intro j
    rw [u.partition_def, betaNumber_conjugate_boxPartition]

/-- Evaluation of `MvPolynomial.esymmPart (Fin m) R u.partition` at `a ∘ S.orderEmbOfFin hS`
equals `∏ r : Fin k, esymmOn a S (u.1 r)`. -/
theorem eval_esymmPart_eq_prod_esymmOn {n k m p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) (hS : S.card = m) (u : BoxSeq k m p) :
    MvPolynomial.eval (fun j : Fin m ↦ a (S.orderEmbOfFin hS j))
        (MvPolynomial.esymmPart (Fin m) R u.partition) =
      ∏ r : Fin k, esymmOn a S (u.1 r) := by
  have hprod : MvPolynomial.esymmPart (Fin m) R u.partition =
      ∏ r : Fin k, MvPolynomial.esymm (Fin m) R (u.1 r) := by
    rw [MvPolynomial.esymmPart, ← multiset_map_univ_filter_pos_eq_parts u]
    have hsplit := ((Finset.univ : Finset (Fin k)).val.map u.1).filter_add_not (0 < ·)
    have hones :
        ((((Finset.univ : Finset (Fin k)).val.map u.1).filter (fun t ↦ ¬ 0 < t)).map
          (MvPolynomial.esymm (Fin m) R)).prod = 1 := by
      refine Multiset.prod_eq_one fun P hP ↦ ?_
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hP
      have ht0 : t = 0 := by have := (Multiset.mem_filter.1 ht).2; omega
      rw [ht0, MvPolynomial.esymm_zero]
    have hmap :
        ((((Finset.univ : Finset (Fin k)).val.map u.1).filter (0 < ·)).map
            (MvPolynomial.esymm (Fin m) R)).prod =
          (((Finset.univ : Finset (Fin k)).val.map u.1).map
            (MvPolynomial.esymm (Fin m) R)).prod := by
      conv_rhs => rw [← hsplit, Multiset.map_add, Multiset.prod_add, hones, mul_one]
    rw [hmap, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [hprod, map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [esymmOn_eq_eval_esymm a S hS (u.1 r)]

/-- Expanding the product of elementary symmetric polynomials `∏ r, esymmOn a S (u r)` times
`subsetVandermonde a S` as a linear combination of `subsetVandermondePow a S hS (psiSeq k m v)`
weighted by `kostkaMatrix`. -/
theorem prod_esymmOn_mul_subsetVandermonde {n k m p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) (hS : S.card = m) (u : BoxSeq k m p) :
    (∏ r : Fin k, esymmOn a S (u.1 r)) * subsetVandermonde a S =
      ∑ v : BoxSeq k m p,
        (kostkaMatrix k m p u v : R) * subsetVandermondePow a S hS (psiSeq k m v.1) := by
  let y : Fin m → R := fun j ↦ a (S.orderEmbOfFin hS j)
  rw [← eval_esymmPart_eq_prod_esymmOn a S hS u]
  have hdual := congrArg (MvPolynomial.eval y)
    (TauCeti.esymmPart_eq_sum_kostkaNumber_smul_schurPoly (R := R) (Fin m) u.partition)
  rw [map_sum] at hdual
  let conjEquiv : p.Partition ≃ p.Partition :=
    ⟨Nat.Partition.conjugate, Nat.Partition.conjugate,
      Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate⟩
  have hreidx :
      (∑ lam : p.Partition, MvPolynomial.eval y
          ((TauCeti.kostkaNumber lam.conjugate u.partition : R) •
            TauCeti.schurPoly (Fin m) R lam)) =
        ∑ μ : p.Partition, (TauCeti.kostkaNumber μ u.partition : R) *
          MvPolynomial.eval y (TauCeti.schurPoly (Fin m) R μ.conjugate) := by
    refine Fintype.sum_equiv conjEquiv _ _ fun lam ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    dsimp only [conjEquiv, Equiv.coe_fn_mk]
    rw [Nat.Partition.conjugate_conjugate]
  rw [hreidx] at hdual
  have hdual' := congrArg (· * subsetVandermonde a S) hdual
  rw [Finset.sum_mul] at hdual'
  rw [hdual']
  have hkill : ∀ μ : p.Partition,
      (TauCeti.kostkaNumber μ u.partition : R) *
          MvPolynomial.eval y (TauCeti.schurPoly (Fin m) R μ.conjugate) *
          subsetVandermonde a S =
        if μ.parts.card ≤ k ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ m then
          (TauCeti.kostkaNumber μ u.partition : R) *
            (MvPolynomial.eval y (TauCeti.schurPoly (Fin m) R μ.conjugate) *
              subsetVandermonde a S)
        else 0 := by
    intro μ
    split_ifs with hfit
    · ring
    · rw [not_and_or] at hfit
      rcases hfit with h1 | h2
      · have hnot : ¬ μ.Dominates u.partition := fun hdom ↦ h1 <|
          (card_parts_le_of_dominates hdom).trans (by
            rw [u.partition_def]; exact card_parts_boxPartition_le u.1 u.monotone u.sum_eq)
        rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates hnot, Nat.cast_zero, zero_mul, zero_mul]
      · have hm_lt : m < μ.conjugate.parts.card := by
          rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
            YoungDiagram.colLen_transpose]
          exact not_le.1 h2
        rw [TauCeti.schurPoly_eq_zero_of_card_lt (R := R) μ.conjugate (by simpa using hm_lt),
          map_zero, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun μ _ ↦ hkill μ, ← Finset.sum_filter]
  have hinj : ∀ v₁ ∈ (Finset.univ : Finset (BoxSeq k m p)),
      ∀ v₂ ∈ (Finset.univ : Finset (BoxSeq k m p)),
        v₁.partition = v₂.partition → v₁ = v₂ := fun v₁ _ v₂ _ h ↦ BoxSeq.partition_injective h
  refine (Finset.sum_bij (fun v _ ↦ v.partition) (fun v _ ↦ ?_) hinj (fun μ hμ ↦ ?_)
    fun v _ ↦ ?_).symm
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
    · rw [v.partition_def]; exact card_parts_boxPartition_le v.1 v.monotone v.sum_eq
    · rw [v.partition_def]; exact rowLen_zero_boxPartition_le v.1 v.monotone v.sum_eq v.le_bound
  · have hμ' := (Finset.mem_filter.1 hμ).2
    obtain ⟨v, hv, -⟩ := exists_boxSeq_eq_boxPartition (m := m) hμ'.1 hμ'.2
    exact ⟨v, Finset.mem_univ v, hv⟩
  · rw [eval_schurPoly_conjugate_mul_subsetVandermonde a S hS v, kostkaMatrix_apply]
    norm_cast

/-- Upper-triangular form (restricted to `u ≤ v`) of `prod_esymmOn_mul_subsetVandermonde`. -/
theorem prod_esymmOn_mul_subsetVandermonde_le {n k m p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (S : Finset (Fin n)) (hS : S.card = m) (u : BoxSeq k m p) :
    (∏ r : Fin k, esymmOn a S (u.1 r)) * subsetVandermonde a S =
      ∑ v ∈ Finset.univ.filter (u ≤ ·),
        (kostkaMatrix k m p u v : R) * subsetVandermondePow a S hS (psiSeq k m v.1) := by
  rw [prod_esymmOn_mul_subsetVandermonde a S hS u]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
  have hlt : v < u := not_le.1 (by simpa using hv)
  rw [kostkaMatrix_isUpperTriangular k m p hlt, Int.cast_zero, zero_mul]

/-- Expanding `subsetVandermondePow a I hI (tildeSeq v.1)` in terms of
`orderedPartitionPoly a I m u.1 * subsetVandermonde a I` weighted by `kostkaMatrix`. -/
theorem sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde
    {n k m p : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (I : Finset (Fin n))
    (hI : I.card = k) (v : BoxSeq k m p) :
    ∑ u : BoxSeq k m p,
        (kostkaMatrix k m p u v : R) *
          (orderedPartitionPoly a I m u.1 * subsetVandermonde a I) =
      subsetVandermondePow a I hI (tildeSeq v.1) := by
  let y : Fin k → R := fun r ↦ a (I.orderEmbOfFin hI r)
  have hschur := congrArg (MvPolynomial.eval y)
    (TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm (σ := Fin k) R v.partition)
  rw [map_sum] at hschur
  have hkill : ∀ μ : p.Partition,
      MvPolynomial.eval y ((TauCeti.kostkaNumber v.partition μ : R) •
          MvPolynomial.msymm (Fin k) R μ) =
        if μ.parts.card ≤ k ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ m then
          (TauCeti.kostkaNumber v.partition μ : R) *
            MvPolynomial.eval y (MvPolynomial.msymm (Fin k) R μ)
        else 0 := by
    intro μ
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    split_ifs with hfit
    · rfl
    · rw [not_and_or] at hfit
      rcases hfit with h1 | h2
      · rw [TauCeti.msymm_eq_zero_of_card_lt (R := R) μ (by simpa using not_le.1 h1), map_zero,
          mul_zero]
      · have hnot : ¬ v.partition.Dominates μ := fun hdom ↦ h2 <|
          (rowLen_zero_le_of_dominates hdom).trans (by
            rw [v.partition_def]
            exact rowLen_zero_boxPartition_le v.1 v.monotone v.sum_eq v.le_bound)
        rw [TauCeti.kostkaNumber_eq_zero_of_not_dominates hnot, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl fun μ _ ↦ hkill μ, ← Finset.sum_filter] at hschur
  have heval_sum :
      MvPolynomial.eval y (TauCeti.schurPoly (Fin k) R v.partition) =
        ∑ u : BoxSeq k m p, (kostkaMatrix k m p u v : R) * orderedPartitionPoly a I m u.1 := by
    rw [hschur]
    refine (Finset.sum_bij (fun u _ ↦ u.partition) (fun u _ ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ BoxSeq.partition_injective h) (fun μ hμ ↦ ?_) fun u _ ↦ ?_).symm
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
      · rw [u.partition_def]; exact card_parts_boxPartition_le u.1 u.monotone u.sum_eq
      · rw [u.partition_def]; exact rowLen_zero_boxPartition_le u.1 u.monotone u.sum_eq u.le_bound
    · have hμ' := (Finset.mem_filter.1 hμ).2
      obtain ⟨u, hu, -⟩ := exists_boxSeq_eq_boxPartition (m := m) hμ'.1 hμ'.2
      exact ⟨u, Finset.mem_univ u, hu⟩
    · rw [← orderedPartitionPoly_eq_eval_msymm a I hI u, kostkaMatrix_apply]
      norm_cast
  have hfin := congrArg (· * subsetVandermonde a I) heval_sum
  rw [eval_schurPoly_mul_subsetVandermonde a I hI v, Finset.sum_mul] at hfin
  rw [hfin]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Upper-triangular form (restricted to `u ≤ v`) of
`sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde`. -/
theorem sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde_le
    {n k m p : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (I : Finset (Fin n))
    (hI : I.card = k) (v : BoxSeq k m p) :
    ∑ u ∈ Finset.univ.filter (· ≤ v),
        (kostkaMatrix k m p u v : R) *
          (orderedPartitionPoly a I m u.1 * subsetVandermonde a I) =
      subsetVandermondePow a I hI (tildeSeq v.1) := by
  rw [← sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde a I hI v]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ ?_
  have hlt : v < u := not_le.1 (by simpa using hu)
  rw [kostkaMatrix_isUpperTriangular k m p hlt, Int.cast_zero, zero_mul]

/-- Expressing `orderedPartitionPoly a I m w.1 * subsetVandermonde a I` as a full sum over
`BoxSeq k m p` weighted by `(kostkaMatrix k m p)⁻¹`. -/
theorem orderedPartitionPoly_mul_subsetVandermonde_univ
    {n k m p : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (I : Finset (Fin n))
    (hI : I.card = k) (w : BoxSeq k m p) :
    orderedPartitionPoly a I m w.1 * subsetVandermonde a I =
      ∑ v : BoxSeq k m p,
        ((kostkaMatrix k m p)⁻¹ v w : R) * subsetVandermondePow a I hI (tildeSeq v.1) := by
  have hexp :
      (∑ v : BoxSeq k m p,
          ((kostkaMatrix k m p)⁻¹ v w : R) * subsetVandermondePow a I hI (tildeSeq v.1)) =
        ∑ v : BoxSeq k m p, ((kostkaMatrix k m p)⁻¹ v w : R) *
          ∑ u : BoxSeq k m p, (kostkaMatrix k m p u v : R) *
            (orderedPartitionPoly a I m u.1 * subsetVandermonde a I) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde a I hI v]
  rw [hexp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ u : BoxSeq k m p,
      (∑ v : BoxSeq k m p,
          ((kostkaMatrix k m p)⁻¹ v w : R) *
            ((kostkaMatrix k m p u v : R) *
              (orderedPartitionPoly a I m u.1 * subsetVandermonde a I))) =
        if u = w then orderedPartitionPoly a I m u.1 * subsetVandermonde a I else 0 := by
    intro u
    have hmul :
        (∑ v : BoxSeq k m p,
            ((kostkaMatrix k m p)⁻¹ v w : R) *
              ((kostkaMatrix k m p u v : R) *
                (orderedPartitionPoly a I m u.1 * subsetVandermonde a I))) =
          (∑ v : BoxSeq k m p, (kostkaMatrix k m p u v : R) * ((kostkaMatrix k m p)⁻¹ v w : R)) *
            (orderedPartitionPoly a I m u.1 * subsetVandermonde a I) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    have hid :
        (∑ v : BoxSeq k m p, (kostkaMatrix k m p u v : R) * ((kostkaMatrix k m p)⁻¹ v w : R)) =
          ((1 : Matrix (BoxSeq k m p) (BoxSeq k m p) ℤ) u w : R) := by
      have hentry := congrArg (fun M : Matrix (BoxSeq k m p) (BoxSeq k m p) ℤ ↦ (M u w : R))
        (kostkaMatrix_mul_inv k m p)
      rw [Matrix.mul_apply, Int.cast_sum] at hentry
      simpa [Int.cast_mul] using hentry
    rw [hmul, hid]
    by_cases huw : u = w
    · subst huw; simp
    · simp [Matrix.one_apply_ne huw, huw]
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u]
  simp

/-- Expressing `orderedPartitionPoly a I m u.1 * subsetVandermonde a I` as a triangular sum over
`v ≤ u` weighted by `(kostkaMatrix k m p)⁻¹`. -/
theorem orderedPartitionPoly_mul_subsetVandermonde
    {n k m p : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (I : Finset (Fin n))
    (hI : I.card = k) (u : BoxSeq k m p) :
    orderedPartitionPoly a I m u.1 * subsetVandermonde a I =
      ∑ v ∈ Finset.univ.filter (· ≤ u),
        ((kostkaMatrix k m p)⁻¹ v u : R) * subsetVandermondePow a I hI (tildeSeq v.1) := by
  rw [orderedPartitionPoly_mul_subsetVandermonde_univ a I hI u]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
  have hlt : u < v := not_le.1 (by simpa using hv)
  rw [kostkaMatrix_inv_isUpperTriangular k m p hlt, Int.cast_zero, zero_mul]

/-- Benchmark witness on `(k, m, p) = (3, 4, 6)`: `(1, 2, 3) < (0, 2, 4)` in `BoxSeq 3 4 6`,
the lower-triangular entry of `kostkaMatrix 3 4 6` vanishes, and the diagonal entry equals `1`. -/
theorem exists_boxSeq_three_four_six_witness :
    ∃ u v : BoxSeq 3 4 6,
      u < v ∧ kostkaMatrix 3 4 6 v u = 0 ∧ kostkaMatrix 3 4 6 u u = 1 := by
  let uVal : Fin 3 → ℕ := ![1, 2, 3]
  let vVal : Fin 3 → ℕ := ![0, 2, 4]
  have huMem : uVal ∈ boxSeqs 3 4 := by
    rw [mem_boxSeqs]
    refine ⟨Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  have hvMem : vVal ∈ boxSeqs 3 4 := by
    rw [mem_boxSeqs]
    refine ⟨Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  let u : BoxSeq 3 4 6 := ⟨uVal, huMem, by decide⟩
  let v : BoxSeq 3 4 6 := ⟨vVal, hvMem, by decide⟩
  have huv : u < v := by
    rw [BoxSeq.lt_iff]
    refine ⟨2, by simp [u, v, uVal, vVal], fun r hr ↦ ?_⟩
    exfalso; omega
  exact ⟨u, v, huv, kostkaMatrix_isUpperTriangular 3 4 6 huv, kostkaMatrix_diag_eq_one 3 4 6 u⟩

end KostkaMatrixAndIdentities

end Papers.arxiv_2408_14526
