module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Finite Hypergraph Carrier, Bit-Matrix Encoding, and Raw-Row Deduplication

This module defines the canonical finite hypergraph carrier `FinHypergraph` (`Σ n : ℕ,
Finset (Finset (Fin n))`), reverse-lexicographic integer bitmasks `finsetMask`, canonical hyperedge
ordering `sortedHyperedges`, injective bit-matrix encoding `encodeFinHypergraph` for multi-stack
Turing machines (`Turing.FinTM2`), and the polynomial-time deduplicating hypergraph constructor
`finHypergraphOfRawBits`, supporting Arnaud Mary, *Enumeration of minimal transversals of
hypergraphs of bounded VC-dimension* (`arXiv:2407.00694`, 2026-01-30 revision).

## Main declarations

- `Papers.arxiv_2407_00694.instDecidableIsTransversal`,
  `Papers.arxiv_2407_00694.isMinimalTransversal_iff_erase`,
  `Papers.arxiv_2407_00694.instDecidableIsMinimalTransversal`: decidable transversal and
  minimal-transversal predicates.
- `Papers.arxiv_2407_00694.FinHypergraph`, `Papers.arxiv_2407_00694.finsetMask`,
  `Papers.arxiv_2407_00694.finsetMask_lt_two_pow`, `Papers.arxiv_2407_00694.finsetMask_lt_iff`,
  `Papers.arxiv_2407_00694.finsetMask_injective`, `Papers.arxiv_2407_00694.sortedHyperedges`:
  finite hypergraph carrier and canonical reverse-lexicographic edge ordering.
- `Papers.arxiv_2407_00694.encodeFinsetBits`, `Papers.arxiv_2407_00694.decodeFinsetBits`,
  `Papers.arxiv_2407_00694.decodeFinsetBits_encodeFinsetBits`,
  `Papers.arxiv_2407_00694.encodeFinsetBits_decodeFinsetBits_of_length`,
  `Papers.arxiv_2407_00694.computableInPolyTime_card_decodeFinsetBits`: characteristic
  bit-vectors of vertex subsets and their polynomial-time cardinality.
- `Papers.arxiv_2407_00694.encodeFinHypergraph`,
  `Papers.arxiv_2407_00694.length_encodeFinHypergraph`,
  `Papers.arxiv_2407_00694.getD_hyperedgeBits`,
  `Papers.arxiv_2407_00694.encodeFinHypergraph_injective`,
  `Papers.arxiv_2407_00694.computableInPolyTime_numVertices_finHypergraph`,
  `Papers.arxiv_2407_00694.computableInPolyTime_numEdges_finHypergraph`,
  `Papers.arxiv_2407_00694.computableInPolyTime_edgeBits_finHypergraph`: canonical bit-matrix
  encoding and polynomial-time projections.
- `Papers.arxiv_2407_00694.finHypergraphOfRawBits`,
  `Papers.arxiv_2407_00694.finHypergraphOfRawBits_encodeFinHypergraph`,
  `Papers.arxiv_2407_00694.computableInPolyTime_finHypergraphOfRawBits`: polynomial-time
  deduplicating hypergraph constructor from raw candidate bit-rows.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 1 (Introduction, lines 124–138): `FinHypergraph`, `encodeFinHypergraph`,
  `encodeFinHypergraph_injective`.
- Section 3 and Section 4: `finHypergraphOfRawBits`,
  `computableInPolyTime_finHypergraphOfRawBits`, `computableInPolyTime_card_decodeFinsetBits`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open scoped Finset
open Computability

section DecidableTransversal

variable {V : Type*} [DecidableEq V]

/-- Computable decidability of `Finset.IsTransversal` over any vertex type with decidable
equality. -/
scoped instance instDecidableIsTransversal (H : Finset (Finset V)) (T : Finset V) :
    Decidable (H.IsTransversal T) :=
  decidable_of_iff' (∀ E ∈ H, (T ∩ E).Nonempty) Finset.isTransversal_iff

/-- Single-vertex deletion characterization of inclusion-minimal transversals: `T` is an
inclusion-minimal transversal of `H` if and only if `T` is a transversal of `H` and removing any
single vertex `x ∈ T` destroys the transversal property. -/
theorem isMinimalTransversal_iff_erase {H : Finset (Finset V)} {T : Finset V} :
    H.IsMinimalTransversal T ↔ H.IsTransversal T ∧ ∀ x ∈ T, ¬ H.IsTransversal (T.erase x) := by
  rw [Finset.isMinimalTransversal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin x hx ↦ hmin (T.erase x) (Finset.erase_ssubset hx),
    fun herase T' hssub hT' ↦ ?_⟩
  obtain ⟨x, hxT, hxT'⟩ := Finset.exists_of_ssubset hssub
  exact herase x hxT (hT'.mono (Finset.subset_erase.mpr ⟨hssub.subset, hxT'⟩))

/-- Computable decidability of `Finset.IsMinimalTransversal` over any vertex type with decidable
equality. -/
scoped instance instDecidableIsMinimalTransversal (H : Finset (Finset V)) (T : Finset V) :
    Decidable (H.IsMinimalTransversal T) :=
  decidable_of_iff' (H.IsTransversal T ∧ ∀ x ∈ T, ¬ H.IsTransversal (T.erase x))
    isMinimalTransversal_iff_erase

end DecidableTransversal

/-! ### Canonical Finite Hypergraph Carrier & Bit-Matrix Encoding -/

/-- Canonical carrier for finite hypergraphs: a vertex count `n : ℕ` paired with a finite family
`H : Finset (Finset (Fin n))` of hyperedges on `Fin n`. -/
abbrev FinHypergraph : Type := Σ n : ℕ, Finset (Finset (Fin n))

/-- Canonical integer bitmask `∑ i ∈ E, 2 ^ i.1` of a vertex subset `E : Finset (Fin n)`. -/
def finsetMask {n : ℕ} (E : Finset (Fin n)) : ℕ := ∑ i ∈ E, 2 ^ i.1

lemma finsetMask_def {n : ℕ} (E : Finset (Fin n)) : finsetMask E = ∑ i ∈ E, 2 ^ i.1 := rfl

@[simp, grind =] lemma finsetMask_empty {n : ℕ} : finsetMask (∅ : Finset (Fin n)) = 0 := by
  simp [finsetMask_def]

@[simp, grind =] lemma finsetMask_singleton {n : ℕ} (i : Fin n) :
    finsetMask ({i} : Finset (Fin n)) = 2 ^ i.1 := by simp [finsetMask_def]

private lemma sum_two_pow_fin_lt {n : ℕ} (k : ℕ) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, i.1 < k) : (∑ i ∈ S, 2 ^ i.1) < 2 ^ k := by
  have hinj : ∀ a ∈ S, ∀ b ∈ S, Fin.val a = Fin.val b → a = b := fun _ _ _ _ h ↦ Fin.ext h
  have hsub : S.image Fin.val ⊆ Finset.range k := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact Finset.mem_range.mpr (hS i hi)
  have hle : (∑ i ∈ S, 2 ^ i.1) ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
    (Finset.sum_image hinj).symm.trans_le (Finset.sum_le_sum_of_subset hsub)
  have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 ^ j) + 1 = 2 ^ m := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := hgeom k; omega

/-- Every subset `E : Finset (Fin n)` has bitmask strictly less than `2 ^ n`. -/
theorem finsetMask_lt_two_pow {n : ℕ} (E : Finset (Fin n)) : finsetMask E < 2 ^ n :=
  sum_two_pow_fin_lt n E fun i _ ↦ i.2

private lemma finsetMask_lt_of_max_diff {n : ℕ} {A B : Finset (Fin n)} (k : Fin n)
    (hkA : k ∉ A) (hkB : k ∈ B) (hgt : ∀ j : Fin n, k < j → (j ∈ A ↔ j ∈ B)) :
    finsetMask A < finsetMask B := by
  have hsplit : ∀ E : Finset (Fin n), finsetMask E =
      (∑ i ∈ E.filter (· < k), 2 ^ i.1) +
        ((∑ i ∈ E.filter (· = k), 2 ^ i.1) + ∑ i ∈ E.filter (k < ·), 2 ^ i.1) := fun E ↦ by
    rw [finsetMask_def, ← Finset.sum_filter_add_sum_filter_not E (· < k)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (E.filter fun i ↦ ¬ i < k) (· = k),
      Finset.filter_filter, Finset.filter_filter]
    congr 2 <;> refine Finset.filter_congr fun i _ ↦ ?_
    · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ lt_irrefl _, h⟩⟩
    · exact ⟨fun ⟨hnl, hne⟩ ↦ lt_of_le_of_ne (le_of_not_gt hnl) (Ne.symm hne),
        fun hlt ↦ ⟨not_lt_of_gt hlt, ne_of_gt hlt⟩⟩
  have hltA : (∑ i ∈ A.filter (· < k), 2 ^ i.1) < 2 ^ k.1 :=
    sum_two_pow_fin_lt k.1 (A.filter (· < k)) fun i hi ↦ (Finset.mem_filter.mp hi).2
  have heqA : A.filter (· = k) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i hi hik ↦ hkA (hik ▸ hi)
  have heqB : B.filter (· = k) = {k} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hkB, h⟩⟩
  have hhi : A.filter (k < ·) = B.filter (k < ·) := by
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hj, hkj⟩ ↦ ⟨(hgt j hkj).mp hj, hkj⟩, fun ⟨hj, hkj⟩ ↦ ⟨(hgt j hkj).mpr hj, hkj⟩⟩
  rw [hsplit A, hsplit B, heqA, heqB, hhi, Finset.sum_empty, Finset.sum_singleton]; omega

private lemma exists_max_diff_of_ne {n : ℕ} {A B : Finset (Fin n)} (hne : A ≠ B) :
    ∃ k : Fin n, ¬ (k ∈ A ↔ k ∈ B) ∧ ∀ j : Fin n, k < j → (j ∈ A ↔ j ∈ B) := by
  let D : Finset (Fin n) := Finset.univ.filter fun i ↦ decide (i ∈ A) ≠ decide (i ∈ B)
  have hDne : D.Nonempty := by
    by_contra hD; rw [Finset.not_nonempty_iff_eq_empty] at hD
    exact hne (Finset.ext fun i ↦ by
      have hi : i ∉ D := hD ▸ Finset.notMem_empty i; simpa [D] using hi)
  refine ⟨D.max' hDne, by simpa [D] using D.max'_mem hDne, fun j hkj ↦ ?_⟩
  have hjD : j ∉ D := fun hj ↦ not_lt_of_ge (D.le_max' j hj) hkj
  simpa [D] using hjD

/-- Reverse-lexicographic characterization of `finsetMask`: `finsetMask A < finsetMask B` holds if
and only if at the largest coordinate `k : Fin n` where `A` and `B` differ, `k ∉ A` and `k ∈ B`. -/
theorem finsetMask_lt_iff {n : ℕ} {A B : Finset (Fin n)} :
    finsetMask A < finsetMask B ↔
      ∃ k : Fin n, k ∉ A ∧ k ∈ B ∧ ∀ j : Fin n, k < j → (j ∈ A ↔ j ∈ B) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨k, hkA, hkB, hgt⟩ ↦ finsetMask_lt_of_max_diff k hkA hkB hgt⟩
  obtain ⟨k, hk_diff, hgt⟩ := exists_max_diff_of_ne (fun h ↦ Nat.ne_of_lt hlt (congrArg _ h))
  by_cases hkA : k ∈ A
  · have hkB : k ∉ B := fun hB ↦ hk_diff ⟨fun _ ↦ hB, fun _ ↦ hkA⟩
    exact absurd (finsetMask_lt_of_max_diff k hkB hkA fun j hkj ↦ (hgt j hkj).symm)
      (not_lt_of_gt hlt)
  · exact ⟨k, hkA, by by_contra hkB; exact hk_diff ⟨(absurd · hkA), (absurd · hkB)⟩, hgt⟩

/-- The integer bitmask map `finsetMask` is injective on `Finset (Fin n)`. -/
theorem finsetMask_injective {n : ℕ} : Function.Injective (@finsetMask n) := by
  intro A B heq; by_contra hne
  obtain ⟨k, hk_diff, hgt⟩ := exists_max_diff_of_ne hne
  by_cases hkA : k ∈ A
  · have hkB : k ∉ B := fun hB ↦ hk_diff ⟨fun _ ↦ hB, fun _ ↦ hkA⟩
    exact Nat.ne_of_gt (finsetMask_lt_of_max_diff k hkB hkA fun j hkj ↦ (hgt j hkj).symm) heq
  · have hkB : k ∈ B := by by_contra hkB; exact hk_diff ⟨(absurd · hkA), (absurd · hkB)⟩
    exact Nat.ne_of_lt (finsetMask_lt_of_max_diff k hkA hkB hgt) heq

@[simp, grind =] lemma finsetMask_inj {n : ℕ} {A B : Finset (Fin n)} :
    finsetMask A = finsetMask B ↔ A = B := finsetMask_injective.eq_iff

/-- Canonical listing of the hyperedges of `H : Finset (Finset (Fin n))` sorted in increasing
order of `finsetMask`. -/
def sortedHyperedges {n : ℕ} (H : Finset (Finset (Fin n))) : List (Finset (Fin n)) :=
  @Finset.sort (Finset (Fin n)) H (fun E₁ E₂ ↦ finsetMask E₁ ≤ finsetMask E₂) inferInstance
    ⟨fun _ _ _ ↦ Nat.le_trans⟩ ⟨fun _ _ h₁ h₂ ↦ finsetMask_injective (Nat.le_antisymm h₁ h₂)⟩
    ⟨fun a b ↦ Nat.le_total (finsetMask a) (finsetMask b)⟩

lemma sortedHyperedges_def {n : ℕ} (H : Finset (Finset (Fin n))) :
    sortedHyperedges H =
      @Finset.sort (Finset (Fin n)) H (fun E₁ E₂ ↦ finsetMask E₁ ≤ finsetMask E₂) inferInstance
        ⟨fun _ _ _ ↦ Nat.le_trans⟩ ⟨fun _ _ h₁ h₂ ↦ finsetMask_injective (Nat.le_antisymm h₁ h₂)⟩
        ⟨fun a b ↦ Nat.le_total (finsetMask a) (finsetMask b)⟩ := rfl

@[simp, grind =] theorem length_sortedHyperedges {n : ℕ} (H : Finset (Finset (Fin n))) :
    (sortedHyperedges H).length = #H := by simp [sortedHyperedges_def]
@[simp] theorem nodup_sortedHyperedges {n : ℕ} (H : Finset (Finset (Fin n))) :
    (sortedHyperedges H).Nodup := by simp [sortedHyperedges_def]
@[simp, grind =] theorem mem_sortedHyperedges_iff {n : ℕ} {H : Finset (Finset (Fin n))}
    {E : Finset (Fin n)} : E ∈ sortedHyperedges H ↔ E ∈ H := by simp [sortedHyperedges_def]
@[simp, grind =] theorem toFinset_sortedHyperedges {n : ℕ} (H : Finset (Finset (Fin n))) :
    (sortedHyperedges H).toFinset = H := by simp [sortedHyperedges_def]
@[simp] theorem sortedHyperedges_empty {n : ℕ} :
    sortedHyperedges (∅ : Finset (Finset (Fin n))) = [] := by simp [sortedHyperedges_def]
@[simp] theorem sortedHyperedges_singleton {n : ℕ} (E : Finset (Fin n)) :
    sortedHyperedges ({E} : Finset (Finset (Fin n))) = [E] := by simp [sortedHyperedges_def]

/-- `sortedHyperedges H` is pairwise ordered by `finsetMask E₁ ≤ finsetMask E₂`. -/
theorem pairwise_finsetMask_le_sortedHyperedges {n : ℕ} (H : Finset (Finset (Fin n))) :
    (sortedHyperedges H).Pairwise (fun E₁ E₂ ↦ finsetMask E₁ ≤ finsetMask E₂) := by
  simp [sortedHyperedges_def]

private lemma sortedHyperedges_getElem_inj {n : ℕ} {H : Finset (Finset (Fin n))} {i j : ℕ}
    (hi : i < (sortedHyperedges H).length) (hj : j < (sortedHyperedges H).length)
    (h : (sortedHyperedges H)[i] = (sortedHyperedges H)[j]) : i = j :=
  Fin.val_eq_of_eq (List.nodup_iff_injective_getElem.mp (nodup_sortedHyperedges H)
    (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

/-- `sortedHyperedges H` is strictly pairwise ordered by `finsetMask E₁ < finsetMask E₂`. -/
theorem pairwise_finsetMask_lt_sortedHyperedges {n : ℕ} (H : Finset (Finset (Fin n))) :
    (sortedHyperedges H).Pairwise (fun E₁ E₂ ↦ finsetMask E₁ < finsetMask E₂) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  have hle := List.pairwise_iff_getElem.mp (pairwise_finsetMask_le_sortedHyperedges H) i j hi hj hij
  have hne : (sortedHyperedges H)[i] ≠ (sortedHyperedges H)[j] :=
    fun heq ↦ Nat.ne_of_lt hij (sortedHyperedges_getElem_inj hi hj heq)
  exact lt_of_le_of_ne hle (finsetMask_injective.ne hne)

/-- Uniqueness of `sortedHyperedges`: any duplicate-free list `L` with `L.toFinset = H` that is
pairwise ordered by `finsetMask` equals `sortedHyperedges H`. -/
theorem eq_sortedHyperedges_of_pairwise {n : ℕ} {H : Finset (Finset (Fin n))}
    {L : List (Finset (Fin n))} (hnodup : L.Nodup) (hto : L.toFinset = H)
    (hpw : L.Pairwise (fun E₁ E₂ ↦ finsetMask E₁ ≤ finsetMask E₂)) :
    L = sortedHyperedges H := by
  subst hto; rw [sortedHyperedges_def]
  exact (@List.toFinset_sort (Finset (Fin n)) (fun E₁ E₂ ↦ finsetMask E₁ ≤ finsetMask E₂)
    inferInstance ⟨fun _ _ _ ↦ Nat.le_trans⟩
    ⟨fun _ _ h₁ h₂ ↦ finsetMask_injective (Nat.le_antisymm h₁ h₂)⟩
    ⟨fun a b ↦ Nat.le_total (finsetMask a) (finsetMask b)⟩ inferInstance L hnodup).mpr hpw |>.symm

/-- Encodes a vertex subset `E : Finset (Fin n)` as its `n`-bit characteristic `List Bool`. -/
def encodeFinsetBits {n : ℕ} (E : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i ↦ decide (i ∈ E)
lemma encodeFinsetBits_def {n : ℕ} (E : Finset (Fin n)) :
    encodeFinsetBits E = (List.finRange n).map fun i ↦ decide (i ∈ E) := rfl
@[simp, grind =] theorem length_encodeFinsetBits {n : ℕ} (E : Finset (Fin n)) :
    (encodeFinsetBits E).length = n := by simp [encodeFinsetBits_def]
/-- Reading bit `i.1` of `encodeFinsetBits E` returns `decide (i ∈ E)`. -/
@[grind =] theorem getD_encodeFinsetBits {n : ℕ} (E : Finset (Fin n)) (i : Fin n) :
    (encodeFinsetBits E).getD i.1 false = decide (i ∈ E) := by
  rw [List.getD_eq_getElem?_getD, encodeFinsetBits_def,
    List.getElem?_eq_getElem (by simp [i.2])]; simp

/-- Decodes a Boolean list `bs : List Bool` into a subset of `Fin n` by reading bit `i.1` with
default `false`. -/
def decodeFinsetBits (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ bs.getD i.1 false
lemma decodeFinsetBits_def (n : ℕ) (bs : List Bool) :
    decodeFinsetBits n bs = Finset.univ.filter fun i ↦ bs.getD i.1 false := rfl
@[simp, grind =] theorem mem_decodeFinsetBits_iff {n : ℕ} {bs : List Bool} {i : Fin n} :
    i ∈ decodeFinsetBits n bs ↔ bs.getD i.1 false = true := by simp [decodeFinsetBits_def]

/-- Decoding the `n`-bit encoding of `E : Finset (Fin n)` recovers `E`. -/
@[simp, grind =] theorem decodeFinsetBits_encodeFinsetBits {n : ℕ} (E : Finset (Fin n)) :
    decodeFinsetBits n (encodeFinsetBits E) = E := by
  ext i; rw [mem_decodeFinsetBits_iff, getD_encodeFinsetBits, decide_eq_true_iff]

/-- Encoding the decoded `Finset (Fin n)` of any `bs : List Bool` of length `n` recovers `bs`. -/
theorem encodeFinsetBits_decodeFinsetBits_of_length {n : ℕ} {bs : List Bool}
    (h : bs.length = n) : encodeFinsetBits (decodeFinsetBits n bs) = bs := by
  rw [encodeFinsetBits_def]
  refine List.ext_getElem (by simp [h]) fun k _ hk2 ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, mem_decodeFinsetBits_iff]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; simp

/-- `encodeFinsetBits` is injective on `Finset (Fin n)`. -/
theorem encodeFinsetBits_injective {n : ℕ} : Function.Injective (@encodeFinsetBits n) :=
  fun E₁ E₂ h ↦ by
    rw [← decodeFinsetBits_encodeFinsetBits E₁, h, decodeFinsetBits_encodeFinsetBits E₂]

/-- Decoding the empty bit-list yields `∅`. -/
@[simp] theorem decodeFinsetBits_empty (n : ℕ) : decodeFinsetBits n [] = ∅ := by
  ext i; simp

/-- Decoding an all-`false` list yields `∅`. -/
@[simp] theorem decodeFinsetBits_replicate_false (n m : ℕ) :
    decodeFinsetBits n (List.replicate m false) = ∅ := by
  ext i; simp only [mem_decodeFinsetBits_iff, Finset.notMem_empty, iff_false]
  rw [List.getD_eq_getElem?_getD]
  cases h : (List.replicate m false)[i.1]? with
  | none => simp
  | some b =>
    have hb : b = false := by
      have hm := List.mem_of_getElem? h; simp only [List.mem_replicate] at hm; exact hm.2
    simp [hb]

/-- Decoding `List.replicate n true` yields `Finset.univ`. -/
@[simp] theorem decodeFinsetBits_replicate_true (n : ℕ) :
    decodeFinsetBits n (List.replicate n true) = Finset.univ := by
  ext i; simp only [mem_decodeFinsetBits_iff, Finset.mem_univ, iff_true]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.2])]; simp

/-- Subset characterization for `decodeFinsetBits`. -/
theorem decodeFinsetBits_subset_iff {n : ℕ} {bs₁ bs₂ : List Bool} :
    decodeFinsetBits n bs₁ ⊆ decodeFinsetBits n bs₂ ↔
      ∀ i < n, bs₁.getD i false = true → bs₂.getD i false = true := by
  rw [Finset.subset_iff]
  exact ⟨fun h i hi hb ↦
      mem_decodeFinsetBits_iff.mp (h (x := ⟨i, hi⟩) (mem_decodeFinsetBits_iff.mpr hb)),
    fun h i hi ↦ mem_decodeFinsetBits_iff.mpr (h i.1 i.2 (mem_decodeFinsetBits_iff.mp hi))⟩

/-- Extensional equality characterization for `decodeFinsetBits`. -/
theorem decodeFinsetBits_eq_iff {n : ℕ} {bs₁ bs₂ : List Bool} :
    decodeFinsetBits n bs₁ = decodeFinsetBits n bs₂ ↔
      ∀ i < n, bs₁.getD i false = bs₂.getD i false := by
  rw [Finset.ext_iff]
  exact ⟨fun h i hi ↦ Bool.eq_iff_iff.mpr (by simpa [mem_decodeFinsetBits_iff] using h ⟨i, hi⟩),
    fun h i ↦ by simp only [mem_decodeFinsetBits_iff, h i.1 i.2]⟩

/-- Cardinality of `decodeFinsetBits n bs` equals the number of `true` bits among
`0, ..., n - 1`. -/
theorem card_decodeFinsetBits (n : ℕ) (bs : List Bool) :
    #(decodeFinsetBits n bs) = ((List.range n).filter fun i ↦ bs.getD i false).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨x.2, mem_decodeFinsetBits_iff.mp hx⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    exact ⟨⟨i, hi.1⟩, mem_decodeFinsetBits_iff.mpr hi.2, rfl⟩

/-- Computing the cardinality `#(decodeFinsetBits n bs)` in unary is in polynomial time. -/
theorem computableInPolyTime_card_decodeFinsetBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ #(decodeFinsetBits p.1 p.2)) := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  have hbit : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2.getD q.2 false) :=
    (((computableInPolyTime_fst enc unaryUnit).comp
      (computableInPolyTime_snd unaryUnit id)).prodMk
      (computableInPolyTime_snd enc unaryUnit)).comp computableInPolyTime_list_getD
  exact ((computableInPolyTime_fst unaryUnit id).count_lt hbit).of_eq fun ⟨n, bs⟩ ↦
    (card_decodeFinsetBits n bs).symm

/-- Canonical finite-alphabet encoding of `I : FinHypergraph`, pairing unary vertex and hyperedge
counts `(I.1, #I.2)` with the concatenated `I.1`-bit characteristic vectors of
`sortedHyperedges I.2`. -/
def encodeFinHypergraph (I : FinHypergraph) : List ((Unit ⊕ Unit) ⊕ Bool) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
    ((I.1, #I.2), (sortedHyperedges I.2).flatMap encodeFinsetBits)

lemma encodeFinHypergraph_def (I : FinHypergraph) :
    encodeFinHypergraph I =
      encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
        ((I.1, #I.2), (sortedHyperedges I.2).flatMap encodeFinsetBits) := rfl

private lemma length_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) (L : List α) : (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a as ih => rw [List.flatMap_cons, List.length_append, hf a, ih, List.length_cons,
      Nat.add_one_mul]; omega

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

/-- Flattening `encodeFinsetBits` across `sortedHyperedges H` has length `#H * n`. -/
@[grind =] theorem length_hyperedgeBits {n : ℕ} (H : Finset (Finset (Fin n))) :
    ((sortedHyperedges H).flatMap encodeFinsetBits).length = #H * n := by
  rw [length_flatMap_const (fun _ ↦ length_encodeFinsetBits _), length_sortedHyperedges]

/-- The encoding length of `I : FinHypergraph` equals `I.1 + #I.2 + #I.2 * I.1`. -/
@[simp, grind =] theorem length_encodeFinHypergraph (I : FinHypergraph) :
    (encodeFinHypergraph I).length = I.1 + #I.2 + #I.2 * I.1 := by
  simp [encodeFinHypergraph_def]; omega

/-- Entry `j * I.1 + i.1` (`j < #I.2`, `i : Fin I.1`) of the flattened hyperedge bit-matrix of `I`
equals `decide (i ∈ (sortedHyperedges I.2)[j])`. -/
theorem getD_hyperedgeBits (I : FinHypergraph) {j : ℕ} (hj : j < #I.2) (i : Fin I.1) :
    ((sortedHyperedges I.2).flatMap encodeFinsetBits).getD (j * I.1 + i.1) false =
      decide (i ∈ (sortedHyperedges I.2)[j]'(by rw [length_sortedHyperedges]; exact hj)) := by
  have hj' : j < (sortedHyperedges I.2).length := by rw [length_sortedHyperedges]; exact hj
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatMap_const (fun _ ↦ length_encodeFinsetBits _) _ j i.1 i.2,
    List.getElem?_eq_getElem hj', Option.bind_some, ← List.getD_eq_getElem?_getD,
    getD_encodeFinsetBits]

/-- `encodeFinHypergraph` is injective on `FinHypergraph`. -/
theorem encodeFinHypergraph_injective : Function.Injective encodeFinHypergraph := by
  rintro ⟨n₁, H₁⟩ ⟨n₂, H₂⟩ h
  have hn : n₁ = n₂ := by
    have hflt := congrArg (fun L : List ((Unit ⊕ Unit) ⊕ Bool) ↦
      (L.filterMap fun | .inl (.inl u) => some u | _ => none).length) h
    simpa [encodeFinHypergraph_def, encodeProdList_apply, List.map_append, List.filterMap_append,
      List.filterMap_map, Function.comp_def] using hflt
  subst hn
  have hm : #H₁ = #H₂ := by
    have hflt := congrArg (fun L : List ((Unit ⊕ Unit) ⊕ Bool) ↦
      (L.filterMap fun | .inl (.inr u) => some u | _ => none).length) h
    simpa [encodeFinHypergraph_def, encodeProdList_apply, List.map_append, List.filterMap_append,
      List.filterMap_map, Function.comp_def] using hflt
  have hbits : (sortedHyperedges H₁).flatMap encodeFinsetBits =
      (sortedHyperedges H₂).flatMap encodeFinsetBits := by
    have hflt := congrArg (fun L : List ((Unit ⊕ Unit) ⊕ Bool) ↦
      L.filterMap fun | .inr b => some b | _ => none) h
    simpa [encodeFinHypergraph_def, encodeProdList_apply, List.map_append, List.filterMap_append,
      List.filterMap_map, Function.comp_def] using hflt
  have hlist : sortedHyperedges H₁ = sortedHyperedges H₂ := by
    refine List.ext_getElem (by simp [hm]) fun j hj₁ hj₂ ↦ ?_
    ext i
    have hb₁ := getD_hyperedgeBits ⟨n₁, H₁⟩ (by simpa using hj₁) i
    have hb₂ := getD_hyperedgeBits ⟨n₁, H₂⟩ (by simpa using hj₂) i
    dsimp only at hb₁ hb₂; rw [hbits] at hb₁
    exact decide_eq_decide.mp (hb₁.symm.trans hb₂)
  rw [← toFinset_sortedHyperedges H₁, hlist, toFinset_sortedHyperedges H₂]

/-- Extracting the vertex count `I.1` (in unary) from `I : FinHypergraph` is computable in
polynomial time. -/
theorem computableInPolyTime_numVertices_finHypergraph :
    ComputableInPolyTime encodeFinHypergraph unaryUnit (fun I ↦ I.1) :=
  (computableInPolyTime_filterMap
    (fun | (.inl (.inl u) : (Unit ⊕ Unit) ⊕ Bool) => some u | _ => none)).reencode fun I ↦ by
      simp [encodeFinHypergraph_def, encodeProdList_apply, List.map_append, List.filterMap_append,
        List.filterMap_map, Function.comp_def]

/-- Extracting the hyperedge count `#I.2` (in unary) from `I : FinHypergraph` is computable in
polynomial time. -/
theorem computableInPolyTime_numEdges_finHypergraph :
    ComputableInPolyTime encodeFinHypergraph unaryUnit (fun I ↦ #I.2) :=
  (computableInPolyTime_filterMap
    (fun | (.inl (.inr u) : (Unit ⊕ Unit) ⊕ Bool) => some u | _ => none)).reencode fun I ↦ by
      simp [encodeFinHypergraph_def, encodeProdList_apply, List.map_append, List.filterMap_append,
        List.filterMap_map, Function.comp_def]

/-- Extracting the flattened canonical hyperedge bit-matrix from `I : FinHypergraph` is computable
in polynomial time. -/
theorem computableInPolyTime_edgeBits_finHypergraph :
    ComputableInPolyTime encodeFinHypergraph (id : List Bool → List Bool)
      (fun I ↦ (sortedHyperedges I.2).flatMap encodeFinsetBits) :=
  (computableInPolyTime_filterMap
    (fun | (.inr b : (Unit ⊕ Unit) ⊕ Bool) => some b | _ => none)).reencode fun I ↦ by
      simp [encodeFinHypergraph_def, encodeProdList_apply, List.map_append, List.filterMap_append,
        List.filterMap_map, Function.comp_def]

/-! ### Polynomial-Time Canonical Hypergraph Builder from Raw Bit-Rows -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma of_encode_eq {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ} (hf : ComputableInPolyTime ea eb f)
    (heq : ∀ x, ec (g x) = eb (f x)) : ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa only [heq a] using M.outputsFun a }⟩

/-- Constructs a `FinHypergraph` on `n` vertices from `rawM` candidate `n`-bit rows packed in
`rawBits`, where candidate `j < rawM` has bit `i < n` at `rawBits.getD (j * n + i) false`. -/
def finHypergraphOfRawBits (n rawM : ℕ) (rawBits : List Bool) : FinHypergraph :=
  ⟨n, ((List.range rawM).map fun j ↦
    decodeFinsetBits n ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false)).toFinset⟩

lemma finHypergraphOfRawBits_def (n rawM : ℕ) (rawBits : List Bool) :
    finHypergraphOfRawBits n rawM rawBits =
      ⟨n, ((List.range rawM).map fun j ↦
        decodeFinsetBits n
          ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false)).toFinset⟩ := rfl

@[simp, grind =] theorem finHypergraphOfRawBits_fst (n rawM : ℕ) (rawBits : List Bool) :
    (finHypergraphOfRawBits n rawM rawBits).1 = n := rfl

@[simp, grind =] theorem mem_finHypergraphOfRawBits_snd_iff {n rawM : ℕ} {rawBits : List Bool}
    {E : Finset (Fin n)} :
    E ∈ (finHypergraphOfRawBits n rawM rawBits).2 ↔
      ∃ j < rawM,
        decodeFinsetBits n ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false) = E := by
  change E ∈ ((List.range rawM).map fun j ↦
    decodeFinsetBits n ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false)).toFinset ↔ _
  simp only [List.mem_toFinset, List.mem_map, List.mem_range]

/-- Bit-level membership characterization for `(finHypergraphOfRawBits n rawM rawBits).2`. -/
theorem mem_finHypergraphOfRawBits_snd_iff_getD {n rawM : ℕ} {rawBits : List Bool}
    {E : Finset (Fin n)} :
    E ∈ (finHypergraphOfRawBits n rawM rawBits).2 ↔
      ∃ j < rawM, ∀ i : Fin n, (i ∈ E ↔ rawBits.getD (j * n + i.1) false = true) := by
  rw [mem_finHypergraphOfRawBits_snd_iff]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.ext_iff]; refine forall_congr' fun i ↦ ?_
  rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [i.2])]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some]
  exact ⟨fun h ↦ ⟨h.mpr, h.mp⟩, fun h ↦ ⟨h.mpr, h.mp⟩⟩

/-- `(finHypergraphOfRawBits n rawM rawBits).2` has at most `rawM` hyperedges. -/
theorem card_finHypergraphOfRawBits_snd_le (n rawM : ℕ) (rawBits : List Bool) :
    #(finHypergraphOfRawBits n rawM rawBits).2 ≤ rawM := by
  rw [finHypergraphOfRawBits_def]; exact (List.toFinset_card_le _).trans (by simp)

/-- Reconstructing `finHypergraphOfRawBits` from the canonical vertex count, hyperedge count, and
flattened bit-matrix of `I : FinHypergraph` recovers `I`. -/
@[simp] theorem finHypergraphOfRawBits_encodeFinHypergraph (I : FinHypergraph) :
    finHypergraphOfRawBits I.1 (#I.2) ((sortedHyperedges I.2).flatMap encodeFinsetBits) = I := by
  rcases I with ⟨n, H⟩
  have hrow : ∀ (j : ℕ) (hj : j < #H),
      decodeFinsetBits n ((List.range n).map fun i ↦
        ((sortedHyperedges H).flatMap encodeFinsetBits).getD (j * n + i) false) =
        (sortedHyperedges H)[j]'(by rw [length_sortedHyperedges]; exact hj) := fun j hj ↦ by
    ext i
    rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [i.2])]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some]
    rw [getD_hyperedgeBits ⟨n, H⟩ hj i, decide_eq_true_eq]
  dsimp only [finHypergraphOfRawBits_def]; congr 1; ext E
  simp only [List.mem_toFinset, List.mem_map, List.mem_range]
  refine ⟨fun ⟨j, hj, hEq⟩ ↦ hEq ▸ hrow j hj ▸ mem_sortedHyperedges_iff.mp (List.getElem_mem _),
    fun hE ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hE)
  have hjc : j < #H := by rwa [← length_sortedHyperedges]
  exact ⟨j, hjc, hrow j hjc⟩

section RawBitsHelpers

private def rawRow (n : ℕ) (rawBits : List Bool) (j : ℕ) : Finset (Fin n) :=
  decodeFinsetBits n ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false)

private lemma mem_rawRow_iff {n : ℕ} {rawBits : List Bool} {j : ℕ} {i : Fin n} :
    i ∈ rawRow n rawBits j ↔ rawBits.getD (j * n + i.1) false = true := by
  rw [rawRow, mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [i.2])]; simp

private def rawRowEq (n : ℕ) (rawBits : List Bool) (j₁ j₂ : ℕ) : Bool :=
  (List.range n).all fun i ↦ rawBits.getD (j₁ * n + i) false == rawBits.getD (j₂ * n + i) false

private lemma rawRowEq_eq_true_iff {n : ℕ} {rawBits : List Bool} {j₁ j₂ : ℕ} :
    rawRowEq n rawBits j₁ j₂ = true ↔ rawRow n rawBits j₁ = rawRow n rawBits j₂ := by
  simp only [rawRowEq, List.all_eq_true, List.mem_range, beq_iff_eq, Finset.ext_iff, mem_rawRow_iff]
  exact ⟨fun h i ↦ by rw [h i.1 i.2], fun h i hi ↦ Bool.eq_iff_iff.mpr (h ⟨i, hi⟩)⟩

private def rawRowLt (n : ℕ) (rawBits : List Bool) (j₁ j₂ : ℕ) : Bool :=
  (List.range n).any fun i ↦
    ((!rawBits.getD (j₁ * n + i) false) && rawBits.getD (j₂ * n + i) false) &&
      (List.range n).all fun k ↦
        (!decide (i < k)) || (rawBits.getD (j₁ * n + k) false == rawBits.getD (j₂ * n + k) false)

private lemma rawRowLt_eq_true_iff {n : ℕ} {rawBits : List Bool} {j₁ j₂ : ℕ} :
    rawRowLt n rawBits j₁ j₂ = true ↔
      finsetMask (rawRow n rawBits j₁) < finsetMask (rawRow n rawBits j₂) := by
  rw [finsetMask_lt_iff]
  simp only [rawRowLt, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, not_lt, beq_iff_eq, mem_rawRow_iff]
  refine ⟨fun ⟨i, hi, ⟨hi1, hi2⟩, hgt⟩ ↦
      ⟨⟨i, hi⟩, Bool.eq_false_iff.mp hi1, hi2, fun k hki ↦ ?_⟩,
    fun ⟨⟨i, hi⟩, hi1, hi2, hgt⟩ ↦ ⟨i, hi, ⟨Bool.eq_false_iff.mpr hi1, hi2⟩, fun k hk ↦ ?_⟩⟩
  · exact (hgt k.1 k.2).elim (fun hle ↦ absurd hki (not_lt_of_ge hle)) fun heq ↦ by rw [heq]
  · exact if hik : i < k then Or.inr (Bool.eq_iff_iff.mpr (hgt ⟨k, hk⟩ hik))
      else Or.inl (Nat.le_of_not_lt hik)

private def rawIsFirstOcc (n : ℕ) (rawBits : List Bool) (j : ℕ) : Bool :=
  (List.range j).all fun j' ↦ !(rawRowEq n rawBits j' j)

private lemma rawIsFirstOcc_eq_true_iff {n : ℕ} {rawBits : List Bool} {j : ℕ} :
    rawIsFirstOcc n rawBits j = true ↔ ∀ j' < j, rawRow n rawBits j' ≠ rawRow n rawBits j := by
  simp only [rawIsFirstOcc, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    ← Bool.not_eq_true, rawRowEq_eq_true_iff]

private def rawRank (n rawM : ℕ) (rawBits : List Bool) (j : ℕ) : ℕ :=
  ((List.range rawM).filter fun j' ↦
    rawIsFirstOcc n rawBits j' && rawRowLt n rawBits j' j).length

private lemma filter_length_eq_card_range_filter (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = #((Finset.range m).filter fun j ↦ p j = true) := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p)]; congr 1; ext x; simp

private lemma rawFirstOcc_bij (n rawM : ℕ) (rawBits : List Bool) :
    let S := (Finset.range rawM).filter fun j ↦ rawIsFirstOcc n rawBits j = true
    (∀ j ∈ S, rawRow n rawBits j ∈ (finHypergraphOfRawBits n rawM rawBits).2) ∧
      (∀ j₁ ∈ S, ∀ j₂ ∈ S, rawRow n rawBits j₁ = rawRow n rawBits j₂ → j₁ = j₂) ∧
      (∀ E : Finset (Fin n), E ∈ (finHypergraphOfRawBits n rawM rawBits).2 →
        ∃ j ∈ S, rawRow n rawBits j = E) := by
  refine ⟨fun j hj ↦ ?_, fun j₁ hj₁ j₂ hj₂ heq ↦ ?_, fun E hE ↦ ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hj
    exact mem_finHypergraphOfRawBits_snd_iff.mpr ⟨j, hj.1, rfl⟩
  · rw [Finset.mem_filter, rawIsFirstOcc_eq_true_iff] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (hj₂.2 j₁ hlt)
    · rfl
    · exact absurd heq.symm (hj₁.2 j₂ hgt)
  · rw [mem_finHypergraphOfRawBits_snd_iff] at hE; classical
    let j₀ := Nat.find hE; have hj₀ := Nat.find_spec hE
    refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀.1, ?_⟩, hj₀.2⟩
    rw [rawIsFirstOcc_eq_true_iff]; intro j' hj' heq
    exact Nat.find_min hE hj' ⟨lt_trans hj' hj₀.1, heq.trans hj₀.2⟩

private lemma card_finHypergraphOfRawBits_eq_count (n rawM : ℕ) (rawBits : List Bool) :
    ((List.range rawM).filter (rawIsFirstOcc n rawBits)).length =
      #(finHypergraphOfRawBits n rawM rawBits).2 := by
  rw [filter_length_eq_card_range_filter]
  obtain ⟨hmaps, hinj, hsurj⟩ := rawFirstOcc_bij n rawM rawBits
  exact Finset.card_bij (fun j _ ↦ rawRow n rawBits j) hmaps hinj fun E hE ↦
    let ⟨j, hj, heq⟩ := hsurj E hE; ⟨j, hj, heq⟩

private lemma count_sortedHyperedges_lt {n : ℕ} (H : Finset (Finset (Fin n)))
    {r : ℕ} (hr : r < #H) :
    #(H.filter fun F ↦ finsetMask F <
      finsetMask ((sortedHyperedges H)[r]'(by rw [length_sortedHyperedges]; exact hr))) = r := by
  have hr' : r < (sortedHyperedges H).length := by rw [length_sortedHyperedges]; exact hr
  have hpw := List.pairwise_iff_getElem.mp (pairwise_finsetMask_lt_sortedHyperedges H)
  have hbij : #(Finset.range r) =
      #(H.filter fun F ↦ finsetMask F < finsetMask ((sortedHyperedges H)[r]'hr')) := by
    refine Finset.card_bij
      (fun k hk ↦ (sortedHyperedges H)[k]'(lt_trans (Finset.mem_range.mp hk) hr'))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun F hF ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨mem_sortedHyperedges_iff.mp (List.getElem_mem _),
        hpw k r (lt_trans (Finset.mem_range.mp hk) hr') hr' (Finset.mem_range.mp hk)⟩
    · exact sortedHyperedges_getElem_inj (lt_trans (Finset.mem_range.mp hk₁) hr')
        (lt_trans (Finset.mem_range.mp hk₂) hr') heq
    · rw [Finset.mem_filter] at hF
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hF.1)
      refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      rcases lt_trichotomy k r with hlt | rfl | hgt
      · exact hlt
      · exact absurd hF.2 (lt_irrefl _)
      · exact absurd (lt_trans hF.2 (hpw r k hr' hk hgt)) (lt_irrefl _)
  simpa using hbij.symm

private lemma rawRank_eq_iff (n rawM : ℕ) (rawBits : List Bool)
    {j r : ℕ} (hj : j < rawM) (hf : rawIsFirstOcc n rawBits j = true)
    (hr : r < #(finHypergraphOfRawBits n rawM rawBits).2) :
    rawRank n rawM rawBits j = r ↔
      rawRow n rawBits j =
        (sortedHyperedges (finHypergraphOfRawBits n rawM rawBits).2)[r]'(by
          rw [length_sortedHyperedges]; exact hr) := by
  let H : Finset (Finset (Fin n)) := (finHypergraphOfRawBits n rawM rawBits).2
  have hr' : r < (sortedHyperedges H).length := by rw [length_sortedHyperedges]; exact hr
  obtain ⟨hmaps, hinj, hsurj⟩ := rawFirstOcc_bij n rawM rawBits
  have hrank_eq : rawRank n rawM rawBits j =
      #(H.filter fun F ↦ finsetMask F < finsetMask (rawRow n rawBits j)) := by
    rw [rawRank, filter_length_eq_card_range_filter]
    refine Finset.card_bij (fun j' _ ↦ rawRow n rawBits j')
      (fun j' hj' ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun F hF ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, rawRowLt_eq_true_iff] at hj'
      exact Finset.mem_filter.mpr
        ⟨hmaps j' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'.1, hj'.2.1⟩), hj'.2.2⟩
    · rw [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true] at hj₁ hj₂
      exact hinj j₁ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₁.1, hj₁.2.1⟩)
        j₂ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₂.1, hj₂.2.1⟩) heq
    · rw [Finset.mem_filter] at hF
      obtain ⟨j', hj'S, rfl⟩ := hsurj F hF.1
      rw [Finset.mem_filter, Finset.mem_range] at hj'S
      exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'S.1,
        Bool.and_eq_true_iff.mpr ⟨hj'S.2, rawRowLt_eq_true_iff.mpr hF.2⟩⟩, rfl⟩
  have hjH : rawRow n rawBits j ∈ sortedHyperedges H :=
    mem_sortedHyperedges_iff.mpr (hmaps j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hf⟩))
  obtain ⟨r₀, hr₀, hrow_eq⟩ := List.getElem_of_mem hjH
  have hr₀c : r₀ < #H := by rwa [← length_sortedHyperedges]
  have hcnt₀ : rawRank n rawM rawBits j = r₀ := by
    rw [hrank_eq, ← hrow_eq]; exact count_sortedHyperedges_lt H hr₀c
  rw [hcnt₀, ← hrow_eq]
  exact ⟨fun h ↦ by subst h; rfl, fun h ↦ sortedHyperedges_getElem_inj hr₀ hr' h⟩

private lemma outBit_rawBits_eq (n rawM : ℕ) (rawBits : List Bool)
    {idx : ℕ} (hidx : idx < #(finHypergraphOfRawBits n rawM rawBits).2 * n) :
    ((List.range rawM).any fun j ↦
      (rawIsFirstOcc n rawBits j && decide (rawRank n rawM rawBits j = idx / n)) &&
        rawBits.getD (j * n + idx % n) false) =
      (let hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hidx
       let hr := (Nat.div_lt_iff_lt_mul hn).mpr hidx
       decide (⟨idx % n, Nat.mod_lt idx hn⟩ ∈
         (sortedHyperedges (finHypergraphOfRawBits n rawM rawBits).2)[idx / n]'(by
           rw [length_sortedHyperedges]; exact hr))) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hidx
  have hr : idx / n < #(finHypergraphOfRawBits n rawM rawBits).2 :=
    (Nat.div_lt_iff_lt_mul hn).mpr hidx
  have hr' : idx / n < (sortedHyperedges (finHypergraphOfRawBits n rawM rawBits).2).length := by
    rw [length_sortedHyperedges]; exact hr
  obtain ⟨_, _, hsurj⟩ := rawFirstOcc_bij n rawM rawBits
  obtain ⟨j₀, hj₀S, hj₀Eq⟩ := hsurj _ (mem_sortedHyperedges_iff.mp (List.getElem_mem hr'))
  rw [Finset.mem_filter, Finset.mem_range] at hj₀S
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨j, hj, ⟨hf, hrank⟩, hbit⟩ ↦ ?_, fun hiE ↦ ?_⟩
  · rw [← (rawRank_eq_iff n rawM rawBits hj hf hr).mp hrank]; exact mem_rawRow_iff.mpr hbit
  · refine ⟨j₀, hj₀S.1, ⟨hj₀S.2, (rawRank_eq_iff n rawM rawBits hj₀S.1 hj₀S.2 hr).mpr hj₀Eq⟩, ?_⟩
    rw [← hj₀Eq] at hiE; exact mem_rawRow_iff.mp hiE

end RawBitsHelpers

/-- Deduplicating and canonically sorting raw candidate bit-rows via `finHypergraphOfRawBits` is
computable in polynomial time. -/
theorem computableInPolyTime_finHypergraphOfRawBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      encodeFinHypergraph (fun p ↦ finHypergraphOfRawBits p.1.1 p.1.2 p.2) := by
  let encP := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  have hnP : ComputableInPolyTime encP unaryUnit (fun p : (ℕ × ℕ) × List Bool ↦ p.1.1) :=
    pfst.comp pfst
  have hrawMP : ComputableInPolyTime encP unaryUnit (fun p : (ℕ × ℕ) × List Bool ↦ p.1.2) :=
    pfst.comp psnd
  let encJJ := encodeProdList (encodeProdList encP unaryUnit) unaryUnit
  let encJJI := encodeProdList encJJ unaryUnit
  let encJJIK := encodeProdList encJJI unaryUnit
  have hn1 : ComputableInPolyTime encJJI unaryUnit (fun u ↦ u.1.1.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp hnP
  have hb1 : ComputableInPolyTime encJJI id (fun u ↦ u.1.1.1.2) :=
    (pfst.comp (pfst.comp pfst)).comp psnd
  have hj1 : ComputableInPolyTime encJJI unaryUnit (fun u ↦ u.1.1.2) := (pfst.comp pfst).comp psnd
  have hj2 : ComputableInPolyTime encJJI unaryUnit (fun u ↦ u.1.2) := pfst.comp psnd
  have hrowEq : ComputableInPolyTime encJJ encodeBool
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦ rawRowEq q.1.1.1.1 q.1.1.2 q.1.2 q.2) :=
    ((pfst.comp pfst).comp hnP).forall_lt
      ((pgetD hb1 (padd (pmul hj1 hn1) psnd)).beq_bool (pgetD hb1 (padd (pmul hj2 hn1) psnd)))
  have hrowLt : ComputableInPolyTime encJJ encodeBool
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦ rawRowLt q.1.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hik : ComputableInPolyTime encJJIK unaryUnit (fun v ↦ v.1.2) := pfst.comp psnd
    have hinner := hn1.forall_lt ((plt hik psnd).not.or
      ((pgetD (pfst.comp hb1) (padd (pmul (pfst.comp hj1) (pfst.comp hn1)) psnd)).beq_bool
        (pgetD (pfst.comp hb1) (padd (pmul (pfst.comp hj2) (pfst.comp hn1)) psnd))))
    exact ((pfst.comp pfst).comp hnP).exists_lt
      (((pgetD hb1 (padd (pmul hj1 hn1) psnd)).not.and
        (pgetD hb1 (padd (pmul hj2 hn1) psnd))).and hinner)
  let encPJ := encodeProdList encP unaryUnit
  have hfirstOcc : ComputableInPolyTime encPJ encodeBool
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦ rawIsFirstOcc q.1.1.1 q.1.2 q.2) :=
    psnd.forall_lt (((((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)).comp hrowEq).not)
  have hrank : ComputableInPolyTime encPJ unaryUnit
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦ rawRank q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (pfst.comp hrawMP).count_lt ((((pfst.comp pfst).prodMk psnd).comp hfirstOcc).and
      ((((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)).comp hrowLt))
  have hM := hrawMP.count_lt hfirstOcc
  let encPIJ := encodeProdList encPJ unaryUnit
  have hpIJ : ComputableInPolyTime encPIJ encP (fun u ↦ u.1.1) := pfst.comp pfst
  have hnIJ := hpIJ.comp hnP
  have hpjIJ : ComputableInPolyTime encPIJ encPJ (fun u ↦ (u.1.1, u.2)) := hpIJ.prodMk psnd
  have hbitAt := (pfst.comp hrawMP).exists_lt
    (((hpjIJ.comp hfirstOcc).and (peq (hpjIJ.comp hrank) (pdiv (pfst.comp psnd) hnIJ))).and
      (pgetD (hpIJ.comp psnd) (padd (pmul psnd hnIJ) (pmod (pfst.comp psnd) hnIJ))))
  refine of_encode_eq ((hnP.prodMk hM).prodMk ((pmul hM hnP).build_bool_list hbitAt))
    fun ⟨⟨n, rawM⟩, rawBits⟩ ↦ ?_
  let H : Finset (Finset (Fin n)) := ((List.range rawM).map fun j ↦
    decodeFinsetBits n ((List.range n).map fun i ↦ rawBits.getD (j * n + i) false)).toFinset
  have hMeq : ((List.range rawM).filter (rawIsFirstOcc n rawBits)).length = #H :=
    card_finHypergraphOfRawBits_eq_count n rawM rawBits
  change encodeFinHypergraph ⟨n, H⟩ = _; rw [encodeFinHypergraph_def]; congr 1
  refine Prod.ext (Prod.ext rfl hMeq.symm) ?_; dsimp only
  refine List.ext_getElem (by rw [length_hyperedgeBits]; simp [hMeq]) fun idx h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2; rw [hMeq] at h2
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h2
  have hr : idx / n < #H := (Nat.div_lt_iff_lt_mul hn).mpr h2
  let i : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
  have hdecomp : idx / n * n + i.1 = idx := by
    dsimp only [i]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
  have hget1 := getD_hyperedgeBits ⟨n, H⟩ hr i; dsimp only at hget1
  rw [hdecomp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hget1
  rw [hget1]; simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  exact (outBit_rawBits_eq n rawM rawBits h2).symm

end Papers.arxiv_2407_00694
