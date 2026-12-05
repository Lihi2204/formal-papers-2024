module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler, Attila Joó,
   "Circuit-partition of infinite matroids", arXiv:2406.12811, https://arxiv.org/abs/2406.12811v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler and Attila Joó,
"Circuit-partition of infinite matroids", arXiv:2406.12811v2 (2025-09-16),
https://arxiv.org/abs/2406.12811v2. Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2406_12811/README.md.
-/

public import PaperLib.Combinatorics.SignedMatroid.Binary

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Compactness.Compact

/-!
# Farkas Lemma and Balanced Directed Circuit Partitions in Finitary Oriented Matroids

This module formalizes the Farkas lemma for finitary binary oriented matroids, Kaspar's
counterexample showing that the Farkas property fails for non-binary finitary oriented matroids,
and the algebraic and countable-ground-set theory of balanced orientations and directed circuit
partitions:

1. **Kaspar's non-binary counterexample on `ℤ`**: the rank-`2` uniform matroid
   `kasparMatroid = unifOn Set.univ 2` on `ℤ` is finitary and non-binary, with circuits consisting
   of `3`-element subsets of `ℤ` and cocircuits of the form `Set.univ \ {n}`. Signing each ordered
   triple `i < j < k` as `({i, k}, {j})` (and its negation) and each hyperplane complement
   `Set.univ \ {n}` as `({m | m < n}, {m | n < m})` (and its negation) yields an orientation
   `kasparOrientation` possessing neither a positive circuit nor a positive cocircuit.
2. **Farkas lemma for finitary binary oriented matroids**: in any binary oriented matroid `(M, O)`,
   every element `e ∈ M.E` belongs either to a positive circuit or to a positive cocircuit, and
   never to both. The proof combines Tychonoff compactness on `{0, 1}`-valued functions, Zorn's
   lemma for inclusion-minimal subsets orthogonal modulo `ℤ` to all signed circuits, Minty's
   tripartition theorem, and contraction-restriction minor reductions.
3. **Balanced orientations and directed circuit partitions**: an orientation `O` is balanced
   (`IsBalanced`) if `#D.pos = #D.neg` for every `D ∈ O.cocircuits`. In any binary
   oriented matroid, admitting a directed (equivalently positive) circuit partition implies balance;
   conversely, every element of a balanced binary oriented matroid lies in a positive circuit,
   deleting the union of finitely many pairwise disjoint positive circuits preserves balance, and
   every balanced binary oriented matroid on a countable ground set admits a positive (and hence
   directed) circuit partition.

## Main declarations

* `kasparMatroid`, `instFinitaryKasparMatroid`, `kasparMatroid_isCircuit_iff`,
  `kasparMatroid_isCocircuit_iff`, `not_isBinary_kasparMatroid`: Kaspar's rank-`2` uniform matroid
  on `ℤ`.
* `kasparCircuits`, `kasparCocircuits`, `kasparOrientation`,
  `not_exists_isPositive_circuit_kasparOrientation`,
  `not_exists_isPositive_cocircuit_kasparOrientation`,
  `exists_finitary_orientation_no_pos_circuit_no_pos_cocircuit`: Kaspar's orientation with neither
  positive circuits nor positive cocircuits.
* `exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_isBinary`,
  `exists_isPositive_circuit_xor_cocircuit_of_isBinary`: Farkas lemma for finitary binary oriented
  matroids.
* `IsBalanced`, `IsPosCircuitPartition`, `IsDirectedCircuitPartition`,
  `AdmitsPosCircuitPartition`, `AdmitsDirectedCircuitPartition`,
  `admitsDirectedCircuitPartition_iff_admitsPosCircuitPartition`: balanced orientations and
  positive/directed circuit partitions.
* `IsPosCircuitPartition.isBalanced_of_isBinary`,
  `IsDirectedCircuitPartition.isBalanced_of_isBinary`,
  `AdmitsDirectedCircuitPartition.isBalanced_of_isBinary`: necessity of balance for directed circuit
  partitions in binary oriented matroids.
* `exists_isPositive_circuit_mem_of_isBalanced`, `isBalanced_delete_biUnion_of_finite`,
  `admitsPosCircuitPartition_of_countable`, `admitsDirectedCircuitPartition_of_countable`,
  `admitsDirectedCircuitPartition_iff_isBalanced_of_countable`: positive circuit existence,
  finite-deletion balance permanence, and countable directed circuit partitions.

## Source correspondence

* `sec: farkas`, `claim: Farkas fail` (`kasparMatroid`, `kasparCircuits`, `kasparCocircuits`,
  `kasparOrientation`, `not_exists_isPositive_circuit_kasparOrientation`,
  `not_exists_isPositive_cocircuit_kasparOrientation`,
  `exists_finitary_orientation_no_pos_circuit_no_pos_cocircuit`)
* `sec: farkas`, `lem: Farkas property`
  (`exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_isBinary`,
  `exists_isPositive_circuit_xor_cocircuit_of_isBinary`)
* `sec: oriented`, `thm: poscirc partition` (`IsBalanced`, `IsPosCircuitPartition`,
  `IsDirectedCircuitPartition`, `AdmitsPosCircuitPartition`, `AdmitsDirectedCircuitPartition`,
  `admitsDirectedCircuitPartition_iff_admitsPosCircuitPartition`,
  `IsDirectedCircuitPartition.isBalanced_of_isBinary`,
  `AdmitsDirectedCircuitPartition.isBalanced_of_isBinary`,
  `admitsPosCircuitPartition_of_countable`, `admitsDirectedCircuitPartition_of_countable`,
  `admitsDirectedCircuitPartition_iff_isBalanced_of_countable`)
* `sec: oriented`, `obs: balanced e in pos circ`
  (`exists_isPositive_circuit_mem_of_isBalanced`)
* `sec: oriented`, `obs: remains balanced`
  (`isBalanced_delete_biUnion_of_finite`)

## Formalization Notes

None.
-/

public section

open Matroid Set Function
open scoped Cardinal

namespace Papers.arxiv_2406_12811

/-! ### 1. Kaspar's Non-Binary Counterexample on `ℤ` -/

section KasparCounterexample

/-- Kaspar's rank-`2` uniform matroid `unifOn Set.univ 2` on the integers `ℤ`. -/
def kasparMatroid : Matroid ℤ := unifOn univ 2

/-- Unfolding equation for `kasparMatroid`. -/
theorem kasparMatroid_def : kasparMatroid = unifOn (univ : Set ℤ) 2 := by rfl

@[simp]
theorem kasparMatroid_ground : kasparMatroid.E = univ := by rfl

/-- `kasparMatroid` has finite rank `2`, hence is finitary. -/
instance instFinitaryKasparMatroid : kasparMatroid.Finitary := by
  rw [kasparMatroid_def]; infer_instance

/-- The circuits of `kasparMatroid` are precisely the `3`-element subsets of `ℤ`. -/
theorem kasparMatroid_isCircuit_iff {C : Set ℤ} :
    kasparMatroid.IsCircuit C ↔ C.encard = 3 := by
  rw [kasparMatroid_def, unifOn_isCircuit_iff, and_iff_right (subset_univ C)]
  norm_num

private lemma kasparMatroid_compl_singleton_isCocircuit (n : ℤ) :
    kasparMatroid.IsCocircuit (univ \ {n}) := by
  let B : Set ℤ := {n, n + 1}
  have hne : (n : ℤ) ≠ n + 1 := by omega
  have hBcard : B.encard = 2 := encard_pair hne
  have hle : (2 : ℕ∞) ≤ (univ : Set ℤ).encard := hBcard ▸ encard_mono (subset_univ B)
  have hB : kasparMatroid.IsBase B :=
    (unifOn_isBase_iff_of_le hle).mpr ⟨subset_univ B, hBcard⟩
  have hn1 : n + 1 ∈ B := mem_insert_of_mem n (mem_singleton (n + 1))
  have hsdiff : B \ {n + 1} = {n} := by
    ext x; simp only [B, mem_sdiff, mem_insert_iff, mem_singleton_iff]; omega
  have hn_ind : kasparMatroid.Indep {n} := by
    rw [kasparMatroid_def, unifOn_indep_iff]
    exact ⟨subset_univ _, by simp⟩
  have hcl : kasparMatroid.closure {n} = {n} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (kasparMatroid.subset_closure {n} (subset_univ _))
    rw [mem_singleton_iff]
    by_contra hxn
    have hind : kasparMatroid.Indep (insert x {n}) := by
      rw [kasparMatroid_def, unifOn_indep_iff]
      exact ⟨subset_univ _, (encard_pair hxn).le⟩
    exact ((hn_ind.insert_indep_iff_of_notMem (mem_singleton_iff.not.mpr hxn)).mp hind).2 hx
  have hcoc := hB.compl_closure_sdiff_singleton_isCocircuit hn1
  rwa [kasparMatroid_ground, hsdiff, hcl] at hcoc

/-- The cocircuits of `kasparMatroid` are precisely the complements `Set.univ \ {n}` of singletons
in `ℤ`. -/
theorem kasparMatroid_isCocircuit_iff {D : Set ℤ} :
    kasparMatroid.IsCocircuit D ↔ ∃ n : ℤ, D = univ \ {n} := by
  refine ⟨fun hD ↦ ?_, fun ⟨n, hEq⟩ ↦ hEq ▸ kasparMatroid_compl_singleton_isCocircuit n⟩
  have hne_univ : D ≠ univ := fun hEq ↦ by
    have h0 := kasparMatroid_compl_singleton_isCocircuit 0
    have hsub0 : (univ : Set ℤ) \ {0} ⊆ D := (subset_univ _).trans_eq hEq.symm
    have hEq0 := h0.isCircuit.eq_of_subset_isCircuit hD.isCircuit hsub0
    have hmem : (0 : ℤ) ∈ (univ : Set ℤ) \ {0} := hEq0 ▸ hEq ▸ mem_univ 0
    exact hmem.2 rfl
  obtain ⟨n, -, hnD⟩ := nonempty_iff_ne_empty.mpr (sdiff_eq_empty.not.mpr fun h ↦
    hne_univ (Subset.antisymm (subset_univ D) h))
  have hsub : D ⊆ univ \ {n} := fun x hx ↦
    ⟨mem_univ x, fun hxn ↦ hnD (mem_singleton_iff.mp hxn ▸ hx)⟩
  exact ⟨n, hD.isCircuit.eq_of_subset_isCircuit
    (kasparMatroid_compl_singleton_isCocircuit n).isCircuit hsub⟩

/-- `kasparMatroid` is not binary: the `3`-element circuit `{0, 1, 2}` meets the cocircuit
`Set.univ \ {3}` in `3` elements, violating circuit–cocircuit intersection parity. -/
theorem not_isBinary_kasparMatroid : ¬ kasparMatroid.IsBinary := by
  intro hbin
  let C : Set ℤ := {0, 1, 2}
  have hCcard : C.encard = 3 := by
    rw [encard_insert_of_notMem (by simp), encard_pair (by omega)]; norm_num
  have hC : kasparMatroid.IsCircuit C := kasparMatroid_isCircuit_iff.mpr hCcard
  have hD : kasparMatroid.IsCocircuit (univ \ {3}) := kasparMatroid_compl_singleton_isCocircuit 3
  have heven := hbin.even_ncard_inter_of_isCircuit_of_isCocircuit hC hD
  have hinter : C ∩ (univ \ {3}) = C := by
    ext x; simp only [C, mem_inter_iff, mem_univ, mem_sdiff, mem_singleton_iff,
      mem_insert_iff, true_and]
    omega
  rw [hinter, ncard_def, hCcard] at heven
  obtain ⟨k, hk⟩ := heven
  change 3 = k + k at hk
  omega

private def kasparTriple {i j k : ℤ} (hij : i < j) (hjk : j < k) : SignedSet ℤ where
  pos := {i, k}
  neg := {j}
  disjoint := by
    rw [disjoint_singleton_right, mem_insert_iff, mem_singleton_iff]
    omega

private lemma kasparTriple_supp {i j k : ℤ} (hij : i < j) (hjk : j < k) :
    (kasparTriple hij hjk).supp = {i, j, k} := by
  ext x
  simp only [SignedSet.mem_supp_iff, kasparTriple, mem_insert_iff, mem_singleton_iff]
  tauto

private def kasparCut (n : ℤ) : SignedSet ℤ where
  pos := {m : ℤ | m < n}
  neg := {m : ℤ | n < m}
  disjoint := disjoint_left.mpr fun _ (h1 : _ < n) (h2 : n < _) ↦ by omega

private lemma kasparCut_supp (n : ℤ) : (kasparCut n).supp = univ \ {n} := by
  ext x
  simp only [SignedSet.mem_supp_iff, kasparCut, mem_ofPred_eq, mem_sdiff, mem_univ,
    mem_singleton_iff, true_and]
  omega

/-- The signed circuit family of Kaspar's orientation on `ℤ`, consisting of `({i, k}, {j})` and
its negation `({j}, {i, k})` for all integers `i < j < k`. -/
def kasparCircuits : Set (SignedSet ℤ) :=
  {X | ∃ (i j k : ℤ) (hij : i < j) (hjk : j < k),
    X = kasparTriple hij hjk ∨ X = -kasparTriple hij hjk}

/-- Unfolding equation for `kasparCircuits`. -/
theorem kasparCircuits_def :
    kasparCircuits =
      {X | ∃ (i j k : ℤ) (hij : i < j) (hjk : j < k),
        X = ⟨{i, k}, {j}, by rw [disjoint_singleton_right]; simp; omega⟩ ∨
          X = -⟨{i, k}, {j}, by rw [disjoint_singleton_right]; simp; omega⟩} := by rfl

theorem mem_kasparCircuits_iff {X : SignedSet ℤ} :
    X ∈ kasparCircuits ↔
      ∃ (i j k : ℤ) (hij : i < j) (hjk : j < k),
        X = ⟨{i, k}, {j}, by rw [disjoint_singleton_right]; simp; omega⟩ ∨
          X = -⟨{i, k}, {j}, by rw [disjoint_singleton_right]; simp; omega⟩ := by rfl

/-- The signed cocircuit family of Kaspar's orientation on `ℤ`, consisting of
`({m | m < n}, {m | n < m})` and its negation for each `n : ℤ`. -/
def kasparCocircuits : Set (SignedSet ℤ) :=
  {Y | ∃ n : ℤ, Y = kasparCut n ∨ Y = -kasparCut n}

/-- Unfolding equation for `kasparCocircuits`. -/
theorem kasparCocircuits_def :
    kasparCocircuits =
      {Y | ∃ n : ℤ,
        Y = ⟨{m : ℤ | m < n}, {m : ℤ | n < m},
              disjoint_left.mpr fun _ (h1 : _ < n) (h2 : n < _) ↦ by omega⟩ ∨
          Y = -⟨{m : ℤ | m < n}, {m : ℤ | n < m},
              disjoint_left.mpr fun _ (h1 : _ < n) (h2 : n < _) ↦ by omega⟩} := by rfl

theorem mem_kasparCocircuits_iff {Y : SignedSet ℤ} :
    Y ∈ kasparCocircuits ↔
      ∃ n : ℤ,
        Y = ⟨{m : ℤ | m < n}, {m : ℤ | n < m},
              disjoint_left.mpr fun _ (h1 : _ < n) (h2 : n < _) ↦ by omega⟩ ∨
          Y = -⟨{m : ℤ | m < n}, {m : ℤ | n < m},
              disjoint_left.mpr fun _ (h1 : _ < n) (h2 : n < _) ↦ by omega⟩ := by rfl

private lemma exists_strict_triple_of_encard_eq_three {C : Set ℤ} (hC : C.encard = 3) :
    ∃ i j k : ℤ, i < j ∧ j < k ∧ C = {i, j, k} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.mp hC
  rcases lt_or_gt_of_ne hab with hab' | hba <;>
    rcases lt_or_gt_of_ne hac with hac' | hca <;>
    rcases lt_or_gt_of_ne hbc with hbc' | hcb
  · exact ⟨a, b, c, hab', hbc', rfl⟩
  · exact ⟨a, c, b, hac', hcb, by ext x; simp; tauto⟩
  · omega
  · exact ⟨c, a, b, hca, hab', by ext x; simp; tauto⟩
  · exact ⟨b, a, c, hba, hac', by ext x; simp; tauto⟩
  · omega
  · exact ⟨b, c, a, hbc', hca, by ext x; simp; tauto⟩
  · exact ⟨c, b, a, hcb, hba, by ext x; simp; tauto⟩

private lemma strict_triple_eq_of_set_eq {i₁ j₁ k₁ i₂ j₂ k₂ : ℤ}
    (h12 : i₁ < j₁) (h23 : j₁ < k₁) (h12' : i₂ < j₂) (h23' : j₂ < k₂)
    (hEq : ({i₁, j₁, k₁} : Set ℤ) = {i₂, j₂, k₂}) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hi₁ : i₁ ∈ ({i₂, j₂, k₂} : Set ℤ) := hEq ▸ mem_insert i₁ _
  have hi₂ : i₂ ∈ ({i₁, j₁, k₁} : Set ℤ) := hEq.symm ▸ mem_insert i₂ _
  have hk₁ : k₁ ∈ ({i₂, j₂, k₂} : Set ℤ) :=
    hEq ▸ mem_insert_of_mem i₁ (mem_insert_of_mem j₁ (mem_singleton k₁))
  have hk₂ : k₂ ∈ ({i₁, j₁, k₁} : Set ℤ) :=
    hEq.symm ▸ mem_insert_of_mem i₂ (mem_insert_of_mem j₂ (mem_singleton k₂))
  have hj₁ : j₁ ∈ ({i₂, j₂, k₂} : Set ℤ) :=
    hEq ▸ mem_insert_of_mem i₁ (mem_insert j₁ {k₁})
  simp only [mem_insert_iff, mem_singleton_iff] at hi₁ hi₂ hk₁ hk₂ hj₁
  have hi_eq : i₁ = i₂ := by rcases hi₁ with rfl | rfl | rfl <;> rcases hi₂ with h | h | h <;> omega
  have hk_eq : k₁ = k₂ := by rcases hk₁ with rfl | rfl | rfl <;> rcases hk₂ with h | h | h <;> omega
  subst hi_eq hk_eq
  refine ⟨rfl, ?_, rfl⟩
  rcases hj₁ with rfl | rfl | rfl <;> omega

private lemma isSignature_kasparCircuits :
    SignedSet.IsSignature {C | kasparMatroid.IsCircuit C} kasparCircuits := by
  refine ⟨?_, ?_, ?_⟩
  · rintro X ⟨i, j, k, hij, hjk, rfl | rfl⟩
    · refine ⟨kasparMatroid_isCircuit_iff.mpr ?_, i, j, k, hij, hjk, Or.inr rfl⟩
      rw [kasparTriple_supp hij hjk, encard_insert_of_notMem (by simp; omega),
        encard_pair (by omega)]; norm_num
    · refine ⟨kasparMatroid_isCircuit_iff.mpr ?_, i, j, k, hij, hjk, Or.inl (neg_neg _).symm⟩
      rw [SignedSet.supp_neg, kasparTriple_supp hij hjk,
        encard_insert_of_notMem (by simp; omega), encard_pair (by omega)]; norm_num
  · intro C hC
    obtain ⟨i, j, k, hij, hjk, rfl⟩ :=
      exists_strict_triple_of_encard_eq_three (kasparMatroid_isCircuit_iff.mp hC)
    exact ⟨⟨i, mem_insert i _⟩, kasparTriple hij hjk, ⟨i, j, k, hij, hjk, Or.inl rfl⟩,
      kasparTriple_supp hij hjk⟩
  · rintro X ⟨i₁, j₁, k₁, hij₁, hjk₁, rfl | rfl⟩ Y ⟨i₂, j₂, k₂, hij₂, hjk₂, rfl | rfl⟩ hsupp <;>
      simp only [SignedSet.supp_neg, kasparTriple_supp] at hsupp <;>
      obtain ⟨rfl, rfl, rfl⟩ := strict_triple_eq_of_set_eq hij₁ hjk₁ hij₂ hjk₂ hsupp
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr (neg_neg _).symm
    · exact Or.inl rfl

private lemma compl_singleton_int_inj {n₁ n₂ : ℤ}
    (h : (univ : Set ℤ) \ {n₁} = univ \ {n₂}) : n₁ = n₂ := by
  by_contra hne
  have hmem : n₁ ∈ (univ : Set ℤ) \ {n₂} := ⟨mem_univ n₁, hne⟩
  rw [← h] at hmem
  exact hmem.2 rfl

private lemma isSignature_kasparCocircuits :
    SignedSet.IsSignature {K | kasparMatroid.IsCocircuit K} kasparCocircuits := by
  refine ⟨?_, ?_, ?_⟩
  · rintro Y ⟨n, rfl | rfl⟩
    · exact ⟨kasparMatroid_isCocircuit_iff.mpr ⟨n, kasparCut_supp n⟩, n, Or.inr rfl⟩
    · exact ⟨kasparMatroid_isCocircuit_iff.mpr
        ⟨n, (SignedSet.supp_neg (kasparCut n)).trans (kasparCut_supp n)⟩,
        n, Or.inl (neg_neg _).symm⟩
  · intro K hK
    obtain ⟨n, rfl⟩ := kasparMatroid_isCocircuit_iff.mp hK
    exact ⟨⟨n + 1, mem_univ _, by simp⟩, kasparCut n, ⟨n, Or.inl rfl⟩, kasparCut_supp n⟩
  · rintro X ⟨n₁, rfl | rfl⟩ Y ⟨n₂, rfl | rfl⟩ hsupp <;>
      simp only [SignedSet.supp_neg, kasparCut_supp] at hsupp <;>
      obtain rfl := compl_singleton_int_inj hsupp
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr (neg_neg _).symm
    · exact Or.inl rfl

private lemma kasparTriple_orthogonal_kasparCut {i j k : ℤ} (hij : i < j) (hjk : j < k) (n : ℤ) :
    (kasparTriple hij hjk).Orthogonal (kasparCut n) := by
  have hCi : (kasparTriple hij hjk) i = 1 := SignedSet.apply_of_mem_pos (mem_insert i {k})
  have hCj : (kasparTriple hij hjk) j = -1 := SignedSet.apply_of_mem_neg (mem_singleton j)
  have hCk : (kasparTriple hij hjk) k = 1 :=
    SignedSet.apply_of_mem_pos (mem_insert_of_mem i (mem_singleton k))
  have hiC : i ∈ (kasparTriple hij hjk).supp :=
    (kasparTriple hij hjk).pos_subset_supp (mem_insert i {k})
  have hjC : j ∈ (kasparTriple hij hjk).supp :=
    (kasparTriple hij hjk).neg_subset_supp (mem_singleton j)
  have hkC : k ∈ (kasparTriple hij hjk).supp :=
    (kasparTriple hij hjk).pos_subset_supp (mem_insert_of_mem i (mem_singleton k))
  rw [SignedSet.orthogonal_iff_exists_same_and_opp]
  intro _
  rcases le_or_gt n i with hni | hin
  · have hnj : n < j := by omega
    have hnk : n < k := by omega
    have hDj : (kasparCut n) j = -1 := SignedSet.apply_of_mem_neg hnj
    have hDk : (kasparCut n) k = -1 := SignedSet.apply_of_mem_neg hnk
    exact ⟨⟨j, ⟨hjC, (kasparCut n).neg_subset_supp hnj⟩, hCj.trans hDj.symm⟩,
      ⟨k, ⟨hkC, (kasparCut n).neg_subset_supp hnk⟩, by rw [hCk, hDk]; rfl⟩⟩
  · rcases lt_or_ge n k with hnk | hkn
    · have hDi : (kasparCut n) i = 1 := SignedSet.apply_of_mem_pos hin
      have hDk : (kasparCut n) k = -1 := SignedSet.apply_of_mem_neg hnk
      exact ⟨⟨i, ⟨hiC, (kasparCut n).pos_subset_supp hin⟩, hCi.trans hDi.symm⟩,
        ⟨k, ⟨hkC, (kasparCut n).neg_subset_supp hnk⟩, by rw [hCk, hDk]; rfl⟩⟩
    · have hjn : j < n := by omega
      have hDi : (kasparCut n) i = 1 := SignedSet.apply_of_mem_pos hin
      have hDj : (kasparCut n) j = 1 := SignedSet.apply_of_mem_pos hjn
      exact ⟨⟨i, ⟨hiC, (kasparCut n).pos_subset_supp hin⟩, hCi.trans hDi.symm⟩,
        ⟨j, ⟨hjC, (kasparCut n).pos_subset_supp hjn⟩, by rw [hCj, hDj]⟩⟩

/-- Kaspar's orientation of `kasparMatroid = unifOn Set.univ 2` on `ℤ`, constructed from the
pairwise orthogonal signatures `kasparCircuits` and `kasparCocircuits`. -/
def kasparOrientation : kasparMatroid.Orientation :=
  Orientation.ofOrthogonalSignatures isSignature_kasparCircuits isSignature_kasparCocircuits
    (by
      rintro C ⟨i, j, k, hij, hjk, rfl | rfl⟩ D ⟨n, rfl | rfl⟩
      · exact kasparTriple_orthogonal_kasparCut hij hjk n
      · exact (kasparTriple_orthogonal_kasparCut hij hjk n).neg_right
      · exact (kasparTriple_orthogonal_kasparCut hij hjk n).neg_left
      · exact ((kasparTriple_orthogonal_kasparCut hij hjk n).neg_left).neg_right)

@[simp]
theorem kasparOrientation_circuits : kasparOrientation.circuits = kasparCircuits := by rfl

@[simp]
theorem kasparOrientation_cocircuits : kasparOrientation.cocircuits = kasparCocircuits := by
  exact Orientation.ofOrthogonalSignatures_cocircuits _ _ _

/-- `kasparOrientation` has no positive signed circuit. -/
theorem not_exists_isPositive_circuit_kasparOrientation :
    ¬ ∃ C ∈ kasparOrientation.circuits, C.IsPositive := by
  rintro ⟨C, hC, hpos⟩
  rw [kasparOrientation_circuits] at hC
  rw [SignedSet.isPositive_iff] at hpos
  obtain ⟨i, j, k, hij, hjk, rfl | rfl⟩ := hC
  · have hj : j ∈ (kasparTriple hij hjk).neg := mem_singleton j
    rw [hpos] at hj; exact hj
  · have hi : i ∈ (-kasparTriple hij hjk).neg := mem_insert i {k}
    rw [hpos] at hi; exact hi

/-- `kasparOrientation` has no positive signed cocircuit. -/
theorem not_exists_isPositive_cocircuit_kasparOrientation :
    ¬ ∃ D ∈ kasparOrientation.cocircuits, D.IsPositive := by
  rintro ⟨D, hD, hpos⟩
  rw [kasparOrientation_cocircuits] at hD
  rw [SignedSet.isPositive_iff] at hpos
  obtain ⟨n, rfl | rfl⟩ := hD
  · have hn1 : n + 1 ∈ (kasparCut n).neg := by change n < n + 1; omega
    rw [hpos] at hn1; exact hn1
  · have hn1 : n - 1 ∈ (-kasparCut n).neg := by change n - 1 < n; omega
    rw [hpos] at hn1; exact hn1

/-- **Failure of the Farkas Property in Non-Binary Finitary Oriented Matroids**: there exists a
finitary matroid `M` on `ℤ` with nonempty ground set and an orientation `O : M.Orientation` having
neither a positive signed circuit nor a positive signed cocircuit. -/
theorem exists_finitary_orientation_no_pos_circuit_no_pos_cocircuit :
    ∃ (M : Matroid ℤ) (_ : M.Finitary) (O : M.Orientation),
      M.E.Nonempty ∧
        (¬ ∃ C ∈ O.circuits, C.IsPositive) ∧
        (¬ ∃ D ∈ O.cocircuits, D.IsPositive) := by
  exact ⟨kasparMatroid, inferInstance, kasparOrientation, ⟨0, mem_univ 0⟩,
    not_exists_isPositive_circuit_kasparOrientation,
    not_exists_isPositive_cocircuit_kasparOrientation⟩

end KasparCounterexample

/-! ### 2. Farkas Lemma for Finitary Binary Oriented Matroids -/

section FarkasBinary

variable {α : Type*}

private lemma innerSum_eq_sum_right_supp (X : SignedSet α) {C : SignedSet α}
    (hCfin : C.supp.Finite) :
    X.innerSum C = ∑ e ∈ hCfin.toFinset, X e * C e := by
  rw [SignedSet.innerSum_def]
  exact finsum_eq_sum_of_support_subset_of_finite _
    (by rw [SignedSet.support_mul_apply]; exact inter_subset_right) hCfin

private lemma posOf_supp_eq_of_isPositive {X : SignedSet α} (hX : X.IsPositive) :
    SignedSet.posOf X.supp = X := by
  ext e
  · rw [SignedSet.posOf_pos, SignedSet.isPositive_iff_pos_eq_supp.mp hX]
  · rw [SignedSet.posOf_neg_set, SignedSet.isPositive_iff.mp hX]

private lemma posOf_apply_ite (F : Set α) (e : α) [Decidable (e ∈ F)] :
    (SignedSet.posOf F) e = if e ∈ F then 1 else 0 := by
  by_cases he : e ∈ F <;> simp only [he, ↓reduceIte]
  · exact SignedSet.apply_of_mem_pos (by rwa [SignedSet.posOf_pos])
  · exact SignedSet.apply_of_notMem_supp (by rwa [SignedSet.supp_posOf])

private lemma posOf_innerSum_eq_ite_sum (F : Set α) {C : SignedSet α} (hCfin : C.supp.Finite)
    [DecidablePred (· ∈ F)] :
    (SignedSet.posOf F).innerSum C = ∑ e ∈ hCfin.toFinset, if e ∈ F then C e else 0 := by
  rw [innerSum_eq_sum_right_supp (SignedSet.posOf F) hCfin]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [posOf_apply_ite]
  split_ifs <;> ring

private lemma posOf_innerSum_congr_inter {F₁ F₂ : Set α} {C : SignedSet α}
    (hCfin : C.supp.Finite) (hinter : F₁ ∩ C.supp = F₂ ∩ C.supp) :
    (SignedSet.posOf F₁).innerSum C = (SignedSet.posOf F₂).innerSum C := by
  classical
  rw [posOf_innerSum_eq_ite_sum F₁ hCfin, posOf_innerSum_eq_ite_sum F₂ hCfin]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heC : e ∈ C.supp := hCfin.mem_toFinset.mp he
  have hiff : e ∈ F₁ ↔ e ∈ F₂ :=
    ⟨fun h1 ↦ (Set.ext_iff.mp hinter e |>.mp ⟨h1, heC⟩).1,
      fun h2 ↦ (Set.ext_iff.mp hinter e |>.mpr ⟨h2, heC⟩).1⟩
  simp [hiff]

private lemma compact_exists_subset_innerSum_eq_zero {M : Matroid α} [M.Finitary]
    (O : M.Orientation) {S : Set α} {e₀ : α} (he₀S : e₀ ∈ S)
    (hfin_witness : ∀ S' : Set α, S' ⊆ S → S'.Finite → e₀ ∈ S' →
      ∃ F' : Set α, F' ⊆ S' ∧ e₀ ∈ F' ∧
        ∀ C ∈ O.circuits, C.supp ∩ S ⊆ S' → (SignedSet.posOf F').innerSum C = 0) :
    ∃ G : Set α, G ⊆ S ∧ e₀ ∈ G ∧ ∀ C ∈ O.circuits, (SignedSet.posOf G).innerSum C = 0 := by
  classical
  let setOfBool : (S → Bool) → Set α := fun g ↦ Subtype.val '' {x : S | g x = true}
  have hsub_S (g : S → Bool) : setOfBool g ⊆ S := by
    rintro a ⟨x, -, rfl⟩; exact x.2
  have hmem_setOfBool {g : S → Bool} {x : S} : x.1 ∈ setOfBool g ↔ g x = true := by
    simp only [setOfBool, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, hyeq⟩ ↦ Subtype.ext hyeq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let K₀ : Set (S → Bool) := (fun g : S → Bool ↦ g ⟨e₀, he₀S⟩) ⁻¹' {true}
  have hK₀_closed : IsClosed K₀ :=
    (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply (⟨e₀, he₀S⟩ : S))
  have hK₀_compact : IsCompact K₀ := hK₀_closed.isCompact
  let t : O.circuits → Set (S → Bool) := fun c ↦
    {g | (SignedSet.posOf (setOfBool g)).innerSum c.1 = 0}
  have htc (c : O.circuits) : IsClosed (t c) := by
    have hCfin : c.1.supp.Finite := (O.isCircuit_of_mem c.2).finite
    have hIC_fin : {x : S | x.1 ∈ c.1.supp}.Finite :=
      hCfin.preimage Subtype.val_injective.injOn
    let KC : Finset S := hIC_fin.toFinset
    let res : (S → Bool) → (KC → Bool) := fun g y ↦ g y.1
    have hres_cont : Continuous res := continuous_pi fun y ↦ continuous_apply y.1
    let U : Set (KC → Bool) := {h | (∑ y : KC, if h y = true then c.1 y.1.1 else 0) = 0}
    have hU_closed : IsClosed U := isClosed_discrete U
    suffices h_eq : t c = res ⁻¹' U by
      rw [h_eq]; exact hU_closed.preimage hres_cont
    ext g
    simp only [t, U, res, mem_preimage, mem_ofPred_eq]
    have hsum_eq : (SignedSet.posOf (setOfBool g)).innerSum c.1 =
        ∑ y : KC, if g y.1 = true then c.1 y.1.1 else 0 := by
      rw [posOf_innerSum_eq_ite_sum (setOfBool g) hCfin,
        ← Finset.sum_filter_add_sum_filter_not hCfin.toFinset (· ∈ S)]
      have hnotS : ∑ e ∈ hCfin.toFinset.filter (· ∉ S),
          (if e ∈ setOfBool g then c.1 e else 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hnot : e ∉ setOfBool g := fun hmem ↦ (Finset.mem_filter.mp he).2 (hsub_S g hmem)
          simp [hnot]
      rw [hnotS, add_zero]
      exact Finset.sum_bij
        (fun e he ↦ (⟨⟨e, (Finset.mem_filter.mp he).2⟩,
          hIC_fin.mem_toFinset.mpr (hCfin.mem_toFinset.mp (Finset.mem_filter.mp he).1)⟩ : KC))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congr_arg (fun y : KC ↦ y.1.1) h)
        (fun y _ ↦ ⟨y.1.1, Finset.mem_filter.mpr
          ⟨hCfin.mem_toFinset.mpr (hIC_fin.mem_toFinset.mp y.2), y.1.2⟩, rfl⟩)
        (fun e he ↦ by
          have heS : e ∈ S := (Finset.mem_filter.mp he).2
          simp [hmem_setOfBool (x := ⟨e, heS⟩)])
    rw [hsum_eq]
  have hst (u : Finset O.circuits) : (K₀ ∩ ⋂ c ∈ u, t c).Nonempty := by
    let S' : Set α := insert e₀ (⋃ c ∈ u, c.1.supp ∩ S)
    have hS'sub : S' ⊆ S := insert_subset he₀S (iUnion₂_subset fun _ _ ↦ inter_subset_right)
    have hS'fin : S'.Finite :=
      (u.finite_toSet.biUnion fun c _ ↦
        (O.isCircuit_of_mem c.2).finite.subset inter_subset_left).insert e₀
    obtain ⟨F', hF'S', he₀F', hF'sum⟩ := hfin_witness S' hS'sub hS'fin (mem_insert e₀ _)
    have hF'S : F' ⊆ S := hF'S'.trans hS'sub
    let g : S → Bool := fun x ↦ decide (x.1 ∈ F')
    have hg_set : setOfBool g = F' := by
      ext a
      simp only [setOfBool, g, mem_image, mem_ofPred_eq, decide_eq_true_eq]
      exact ⟨fun ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hx, fun ha ↦ ⟨⟨a, hF'S ha⟩, ha, rfl⟩⟩
    refine ⟨g, ?_, mem_iInter₂.mpr fun c hcu ↦ ?_⟩
    · simp [K₀, g, he₀F']
    · simp only [t, mem_ofPred_eq, hg_set]
      exact hF'sum c.1 c.2 fun a ha ↦ mem_insert_of_mem e₀ (mem_biUnion hcu ha)
  obtain ⟨g, hgK₀, hgt⟩ := hK₀_compact.inter_iInter_nonempty t htc hst
  refine ⟨setOfBool g, hsub_S g, hmem_setOfBool.mpr (mem_singleton_iff.mp hgK₀), fun C hC ↦ ?_⟩
  exact mem_iInter.mp hgt ⟨C, hC⟩

private lemma exists_minimal_subset_innerSum_eq_zero {M : Matroid α} (hbin : M.IsBinary)
    (O : M.Orientation) {e : α} (he : e ∈ M.E)
    (hnoC : ¬ ∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) :
    ∃ F : Set α, Minimal
      (fun X ↦ X ⊆ M.E ∧ e ∈ X ∧ ∀ C ∈ O.circuits, (SignedSet.posOf X).innerSum C = 0) F := by
  classical
  have _ : M.Finitary := hbin.finitary
  obtain ⟨F₀, hF₀E, heF₀, hF₀sum⟩ :
      ∃ F₀ : Set α, F₀ ⊆ M.E ∧ e ∈ F₀ ∧
        ∀ C ∈ O.circuits, (SignedSet.posOf F₀).innerSum C = 0 := by
    refine compact_exists_subset_innerSum_eq_zero O he fun E' hE'E hE'fin heE' ↦ ?_
    let N := M ↾ E'
    have _ : N.Finite := ⟨hE'fin⟩
    let O' := O.restrict hE'E
    have hnoC' : ¬ ∃ C ∈ O'.circuits, C.IsPositive ∧ e ∈ C.supp := by
      rintro ⟨C, hC', hCp, heC⟩
      exact hnoC ⟨C, (O.mem_restrict_circuits_iff hE'E).mp hC' |>.1, hCp, heC⟩
    have hD'_ex : ∃ D' ∈ O'.cocircuits, D'.IsPositive ∧ e ∈ D'.supp :=
      by_contra fun hnoD' ↦ hnoC'
        ((O'.exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_finite heE').mpr
          hnoD')
    obtain ⟨D', hD', hD'pos, heD'⟩ := hD'_ex
    refine ⟨D'.supp, (O'.isCocircuit_of_mem hD').subset_ground, heD', fun C hC hCE' ↦ ?_⟩
    have hC_sub_E' : C.supp ⊆ E' := fun x hx ↦
      hCE' ⟨hx, (O.isCircuit_of_mem hC).subset_ground hx⟩
    have hC' : C ∈ O'.circuits := (O.mem_restrict_circuits_iff hE'E).mpr ⟨hC, hC_sub_E'⟩
    rw [posOf_supp_eq_of_isPositive hD'pos, SignedSet.innerSum_comm]
    exact O'.innerSum_eq_zero_of_isBinary (hbin.restrict hE'E) hC' hD'
  let ℱ : Set (Set α) :=
    {F | F ⊆ M.E ∧ e ∈ F ∧ ∀ C ∈ O.circuits, (SignedSet.posOf F).innerSum C = 0}
  obtain ⟨F, -, hFmin⟩ := zorn_superset_nonempty ℱ
    (fun c hc_sub hc_chain ⟨F_init, hF_init⟩ ↦ by
      refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hF_init).trans (hc_sub hF_init).1,
        mem_sInter.mpr fun s hs ↦ (hc_sub hs).2.1, fun C hC ↦ ?_⟩,
        fun s hs ↦ sInter_subset_of_mem hs⟩
      have hCfin : C.supp.Finite := (O.isCircuit_of_mem hC).finite
      have hex : ∃ n : ℕ, ∃ s ∈ c, (s ∩ C.supp).ncard = n := ⟨_, F_init, hF_init, rfl⟩
      obtain ⟨s₀, hs₀c, _⟩ := Nat.find_spec hex
      have hinter : (⋂₀ c) ∩ C.supp = s₀ ∩ C.supp := by
        refine Subset.antisymm (inter_subset_inter_left C.supp (sInter_subset_of_mem hs₀c))
          fun x ⟨hxs₀, hxC⟩ ↦ ⟨mem_sInter.mpr fun s hsc ↦ ?_, hxC⟩
        rcases hc_chain.total hs₀c hsc with hsub | hsub
        · exact hsub hxs₀
        · by_contra hxns
          have hss : s ∩ C.supp ⊂ s₀ ∩ C.supp := ssubset_iff_subset_ne.mpr
            ⟨inter_subset_inter_left C.supp hsub,
              fun hEq ↦ hxns ((Set.ext_iff.mp hEq.symm x |>.mp ⟨hxs₀, hxC⟩).1)⟩
          have hlt := ncard_lt_ncard hss (hCfin.subset inter_subset_right)
          have hmin : Nat.find hex ≤ (s ∩ C.supp).ncard := Nat.find_min' hex ⟨s, hsc, rfl⟩
          omega
      rw [posOf_innerSum_congr_inter hCfin hinter]
      exact (hc_sub hs₀c).2.2 C hC)
    F₀ ⟨hF₀E, heF₀, hF₀sum⟩
  exact ⟨F, hFmin⟩

/-- **Farkas Lemma for Finitary Binary Oriented Matroids** (negation-equivalence form): in any
binary oriented matroid `(M, O)`, an element `e ∈ M.E` lies in a positive signed circuit of `O` if
and only if it does not lie in any positive signed cocircuit of `O`. -/
theorem exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_isBinary
    {M : Matroid α} (hbin : M.IsBinary) (O : M.Orientation) {e : α} (he : e ∈ M.E) :
    (∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) ↔
      ¬ (∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp) := by
  refine ⟨fun hC hD ↦ O.not_exists_isPositive_circuit_and_cocircuit e ⟨hC, hD⟩, fun hnoD ↦ ?_⟩
  by_contra hnoC
  classical
  have _ : M.Finitary := hbin.finitary
  obtain ⟨F, hFmin⟩ := exists_minimal_subset_innerSum_eq_zero hbin O he hnoC
  obtain ⟨hFE, heF, hFsum⟩ := hFmin.prop
  -- Step 3: Minty's tripartition produces `D ∈ O.cocircuits` with `e ∈ D.pos` and `D.supp ⊆ F`.
  have hpart : M.E \ {e} ⊆ (M.E \ F) ∪ (F \ {e}) := fun x ⟨hxE, hxne⟩ ↦
    if hxF : x ∈ F then Or.inr ⟨hxF, hxne⟩ else Or.inl ⟨hxE, hxF⟩
  obtain ⟨D₀, hD₀, heD₀, hD₀sub⟩ : ∃ D₀, M.IsCocircuit D₀ ∧ e ∈ D₀ ∧ D₀ ⊆ F := by
    rcases exists_isCircuit_or_exists_isCocircuit_of_partition he hpart with
      ⟨C₀, hC₀, heC₀, hC₀sub⟩ | ⟨D₀, hD₀, heD₀, hD₀sub⟩
    · exfalso
      obtain ⟨C, hC, hCsupp⟩ := O.exists_mem_circuits hC₀
      have hCfin : C.supp.Finite := (O.isCircuit_of_mem hC).finite
      have hinter : F ∩ C.supp = {e} := by
        refine Subset.antisymm (fun x ⟨hxF, hxC⟩ ↦ ?_)
          (singleton_subset_iff.mpr ⟨heF, hCsupp ▸ heC₀⟩)
        rw [mem_singleton_iff]
        exact (hC₀sub (hCsupp ▸ hxC)).elim id fun h ↦ (h.2 hxF).elim
      have h0 : (SignedSet.posOf ({e} : Set α)).innerSum C = 0 := by
        rw [← posOf_innerSum_congr_inter hCfin
          (by rw [hinter, inter_eq_left.mpr (singleton_subset_iff.mpr (hCsupp ▸ heC₀))])]
        exact hFsum C hC
      rw [posOf_innerSum_eq_ite_sum {e} hCfin] at h0
      simp only [mem_singleton_iff, Finset.sum_ite_eq', hCfin.mem_toFinset.mpr (hCsupp ▸ heC₀),
        ↓reduceIte] at h0
      exact SignedSet.apply_ne_zero_iff.mpr (hCsupp ▸ heC₀) h0
    · exact ⟨D₀, hD₀, heD₀, hD₀sub.trans (by rw [insert_sdiff_self_of_mem heF])⟩
  obtain ⟨D, hD, hDF, heDp⟩ : ∃ D ∈ O.cocircuits, D.supp ⊆ F ∧ e ∈ D.pos := by
    obtain ⟨D₁, hD₁, hD₁supp⟩ := O.isSignature_cocircuits.exists_mem_supp_eq hD₀
    rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp (hD₁supp ▸ heD₀) with hp | hn
    · exact ⟨D₁, hD₁, hD₁supp ▸ hD₀sub, SignedSet.apply_eq_one_iff.mp hp⟩
    · exact ⟨-D₁, O.isSignature_cocircuits.neg_mem hD₁, by simpa [hD₁supp] using hD₀sub,
        SignedSet.apply_eq_one_iff.mp (by simp [hn])⟩
  have hnot_posD : ¬ D.IsPositive := fun hDp ↦ hnoD ⟨D, hD, hDp, D.pos_subset_supp heDp⟩
  obtain ⟨e₁, he₁Dn⟩ := nonempty_iff_ne_empty.mpr (SignedSet.isPositive_iff.not.mp hnot_posD)
  have he₁F : e₁ ∈ F := hDF (D.neg_subset_supp he₁Dn)
  -- Step 4: Construct `f = D + 1_F`, its support `S ⊆ F \ {e₁}`, and apply compactness on `S`.
  let f : α → ℤ := fun x ↦ D x + (SignedSet.posOf F) x
  have hf_nonneg (x : α) : 0 ≤ f x := by
    dsimp only [f]
    by_cases hxF : x ∈ F
    · have h1 : (SignedSet.posOf F) x = 1 := by simp only [posOf_apply_ite, hxF, ↓reduceIte]
      have habs := D.abs_apply_le_one x
      rw [abs_le] at habs
      omega
    · have h0F : (SignedSet.posOf F) x = 0 := by simp only [posOf_apply_ite, hxF, ↓reduceIte]
      have h0D : D x = 0 := SignedSet.apply_of_notMem_supp fun hxD ↦ hxF (hDF hxD)
      omega
  have hfe : f e = 2 := by
    dsimp only [f]
    rw [SignedSet.apply_of_mem_pos heDp, posOf_apply_ite]
    simp [heF]
  have hfe₁ : f e₁ = 0 := by
    dsimp only [f]
    rw [SignedSet.apply_of_mem_neg he₁Dn, posOf_apply_ite]
    simp [he₁F]
  have hf_orth {C : SignedSet α} (hC : C ∈ O.circuits) (hCfin : C.supp.Finite) :
      ∑ x ∈ hCfin.toFinset, f x * C x = 0 := by
    have hsplit : ∑ x ∈ hCfin.toFinset, f x * C x =
        (∑ x ∈ hCfin.toFinset, D x * C x) +
          ∑ x ∈ hCfin.toFinset, (SignedSet.posOf F) x * C x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ add_mul _ _ _
    rw [hsplit, ← innerSum_eq_sum_right_supp D hCfin,
      ← innerSum_eq_sum_right_supp (SignedSet.posOf F) hCfin,
      SignedSet.innerSum_comm D C, O.innerSum_eq_zero_of_isBinary hbin hC hD, hFsum C hC, add_zero]
  let S : Set α := {x ∈ M.E | f x ≠ 0}
  have hSF : S ⊆ F := fun x ⟨_, hfx⟩ ↦ by
    by_contra hxF
    apply hfx
    dsimp only [f]
    rw [SignedSet.apply_of_notMem_supp fun hxD ↦ hxF (hDF hxD), posOf_apply_ite]
    simp [hxF]
  have hSE : S ⊆ M.E := fun x hx ↦ hx.1
  have heS : e ∈ S := ⟨he, by omega⟩
  have he₁_not_S : e₁ ∉ S := fun h ↦ h.2 hfe₁
  obtain ⟨G, hGS, heG, hGsum⟩ :
      ∃ G : Set α, G ⊆ S ∧ e ∈ G ∧ ∀ C ∈ O.circuits, (SignedSet.posOf G).innerSum C = 0 := by
    refine compact_exists_subset_innerSum_eq_zero O heS fun S' hS'S hS'fin heS' ↦ ?_
    let M₁ := M ／ (M.E \ S)
    have hM₁bin : M₁.IsBinary := hbin.contract (M.E \ S)
    have _ : M₁.Finitary := hM₁bin.finitary
    have hM₁E : M₁.E = S := by rw [contract_ground, sdiff_sdiff_cancel_left hSE]
    have hS'M₁ : S' ⊆ M₁.E := hM₁E.symm ▸ hS'S
    let O₁ := O.contract (M.E \ S)
    let M₂ := M₁ ↾ S'
    have _ : M₂.Finite := ⟨hS'fin⟩
    let O₂ := O₁.restrict hS'M₁
    have hnoC₂ : ¬ ∃ C ∈ O₂.circuits, C.IsPositive ∧ e ∈ C.supp := by
      rintro ⟨C, hCO₂, hCpos, heC⟩
      have hCO₁ : C ∈ O₁.circuits := ((O₁.mem_restrict_circuits_iff hS'M₁).mp hCO₂).1
      obtain ⟨_, C', hC'O, hCC'⟩ := (O.mem_contract_circuits_iff (M.E \ S)).mp hCO₁
      have hC'fin : C'.supp.Finite := (O.isCircuit_of_mem hC'O).finite
      have hC'E : C'.supp ⊆ M.E := (O.isCircuit_of_mem hC'O).subset_ground
      have heC' : e ∈ C'.supp := by
        rw [hCC', SignedSet.supp_sdiff] at heC; exact heC.1
      have hCe_one : C' e = 1 := by
        have h1 : C e = 1 := SignedSet.isPositive_iff_forall_mem_supp.mp hCpos e heC
        rwa [hCC', SignedSet.sdiff_apply_of_notMem (fun (h : e ∈ M.E \ S) ↦ h.2 heS)] at h1
      have hterm_nonneg : ∀ x ∈ hC'fin.toFinset, 0 ≤ f x * C' x := fun x hx ↦ by
        have hxC' : x ∈ C'.supp := hC'fin.mem_toFinset.mp hx
        by_cases hxS : x ∈ S
        · have hx_not_compl : x ∉ M.E \ S := fun h ↦ h.2 hxS
          have hxC : x ∈ C.supp := by
            rw [hCC', SignedSet.supp_sdiff]; exact ⟨hxC', hx_not_compl⟩
          have hCx : C' x = 1 := by
            rw [← SignedSet.sdiff_apply_of_notMem (X := C') hx_not_compl, ← hCC']
            exact SignedSet.isPositive_iff_forall_mem_supp.mp hCpos x hxC
          rw [hCx, mul_one]
          exact hf_nonneg x
        · have hfx0 : f x = 0 := by
            by_contra hne0; exact hxS ⟨hC'E hxC', hne0⟩
          rw [hfx0, zero_mul]
      have hle := Finset.single_le_sum hterm_nonneg (hC'fin.mem_toFinset.mpr heC')
      rw [hf_orth hC'O hC'fin, hfe, hCe_one, mul_one] at hle
      omega
    have hD'_ex : ∃ D' ∈ O₂.cocircuits, D'.IsPositive ∧ e ∈ D'.supp :=
      by_contra fun hnoD₂ ↦ hnoC₂
        ((O₂.exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_finite heS').mpr
          hnoD₂)
    obtain ⟨D', hD'O₂, hD'pos, heD'⟩ := hD'_ex
    have hD'S' : D'.supp ⊆ S' := (O₂.isCocircuit_of_mem hD'O₂).subset_ground
    obtain ⟨_, D'', hD''O₁, hD'eq⟩ := (O₁.mem_restrict_cocircuits_iff hS'M₁).mp hD'O₂
    obtain ⟨hD''O, hD''disj⟩ := (O.mem_contract_cocircuits_iff (M.E \ S)).mp hD''O₁
    have hD''S : D''.supp ⊆ S := fun x hx ↦
      by_contra fun hxS ↦ disjoint_left.mp hD''disj hx
        ⟨(O.isCocircuit_of_mem hD''O).subset_ground hx, hxS⟩
    refine ⟨D'.supp, hD'S', heD', fun C hC hCS_sub ↦ ?_⟩
    have hCfin : C.supp.Finite := (O.isCircuit_of_mem hC).finite
    rw [posOf_supp_eq_of_isPositive hD'pos, innerSum_eq_sum_right_supp D' hCfin]
    have hcongr : ∑ x ∈ hCfin.toFinset, D' x * C x = ∑ x ∈ hCfin.toFinset, D'' x * C x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxC : x ∈ C.supp := hCfin.mem_toFinset.mp hx
        by_cases hxS' : x ∈ S'
        · rw [hD'eq, SignedSet.restrict_apply_of_mem hxS']
        · have hx_not_D' : x ∉ D'.supp := fun h ↦ hxS' (hD'S' h)
          have hx_not_S : x ∉ S := fun hxS ↦ hxS' (hCS_sub ⟨hxC, hxS⟩)
          have hx_not_D'' : x ∉ D''.supp := fun h ↦ hx_not_S (hD''S h)
          rw [SignedSet.apply_of_notMem_supp hx_not_D',
            SignedSet.apply_of_notMem_supp hx_not_D'']
    rw [hcongr, ← innerSum_eq_sum_right_supp D'' hCfin, SignedSet.innerSum_comm]
    exact O.innerSum_eq_zero_of_isBinary hbin hC hD''O
  have hGF : G ⊆ F := hGS.trans hSF
  have hFG : F ⊆ G := hFmin.2 ⟨hGF.trans hFE, heG, hGsum⟩ hGF
  exact he₁_not_S (hGS (hFG he₁F))

/-- **Farkas Lemma for Finitary Binary Oriented Matroids** (exclusive-or form): in any binary
oriented matroid `(M, O)`, for every element `e ∈ M.E`, either there exists a positive signed
circuit through `e` (and no positive signed cocircuit through `e`) or there exists a positive signed
cocircuit through `e` (and no positive signed circuit through `e`). -/
theorem exists_isPositive_circuit_xor_cocircuit_of_isBinary
    {M : Matroid α} (hbin : M.IsBinary) (O : M.Orientation) {e : α} (he : e ∈ M.E) :
    ((∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) ∧
        ¬ (∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp)) ∨
      (¬ (∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) ∧
        (∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp)) := by
  have hiff := exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_isBinary hbin O he
  by_cases hD : ∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp
  · exact Or.inr ⟨fun hC ↦ hiff.mp hC hD, hD⟩
  · exact Or.inl ⟨hiff.mpr hD, hD⟩

end FarkasBinary

/-! ### 3. Balanced Orientations, Directed Circuit Partitions, and Countable Sufficiency -/

section BalancedAndPartitions

variable {α : Type*} {M : Matroid α}

/-- An orientation `O` of a matroid `M` is *balanced* if every signed cocircuit `D ∈ O.cocircuits`
is balanced (`#D.pos = #D.neg`). -/
def IsBalanced (O : M.Orientation) : Prop :=
  ∀ D ∈ O.cocircuits, D.IsBalanced

/-- Unfolding equation for `IsBalanced`. -/
theorem isBalanced_def (O : M.Orientation) :
    IsBalanced O ↔ ∀ D ∈ O.cocircuits, D.IsBalanced := by rfl

@[grind =]
theorem isBalanced_iff {O : M.Orientation} :
    IsBalanced O ↔ ∀ D ∈ O.cocircuits, D.IsBalanced := by rfl

/-- A family `𝒜` of signed sets is a *positive circuit partition* of `(M, O)` if every `C ∈ 𝒜` is a
positive signed circuit in `O.circuits`, their supports are pairwise disjoint, and the union of
their supports equals `M.E`. -/
def IsPosCircuitPartition (O : M.Orientation) (𝒜 : Set (SignedSet α)) : Prop :=
  (∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsPositive) ∧
    𝒜.PairwiseDisjoint SignedSet.supp ∧
    ⋃ C ∈ 𝒜, C.supp = M.E

/-- Unfolding equation for `IsPosCircuitPartition`. -/
theorem isPosCircuitPartition_def (O : M.Orientation) (𝒜 : Set (SignedSet α)) :
    IsPosCircuitPartition O 𝒜 ↔
      (∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsPositive) ∧
        𝒜.PairwiseDisjoint SignedSet.supp ∧
        ⋃ C ∈ 𝒜, C.supp = M.E := by rfl

@[grind =]
theorem isPosCircuitPartition_iff {O : M.Orientation} {𝒜 : Set (SignedSet α)} :
    IsPosCircuitPartition O 𝒜 ↔
      (∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsPositive) ∧
        𝒜.PairwiseDisjoint SignedSet.supp ∧
        ⋃ C ∈ 𝒜, C.supp = M.E := by rfl

/-- A family `𝒜` of signed sets is a *directed circuit partition* of `(M, O)` if every `C ∈ 𝒜` is a
directed (positive or negative) signed circuit in `O.circuits`, their supports are pairwise
disjoint, and the union of their supports equals `M.E`. -/
def IsDirectedCircuitPartition (O : M.Orientation) (𝒜 : Set (SignedSet α)) : Prop :=
  (∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsDirected) ∧
    𝒜.PairwiseDisjoint SignedSet.supp ∧
    ⋃ C ∈ 𝒜, C.supp = M.E

/-- Unfolding equation for `IsDirectedCircuitPartition`. -/
theorem isDirectedCircuitPartition_def (O : M.Orientation) (𝒜 : Set (SignedSet α)) :
    IsDirectedCircuitPartition O 𝒜 ↔
      (∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsDirected) ∧
        𝒜.PairwiseDisjoint SignedSet.supp ∧
        ⋃ C ∈ 𝒜, C.supp = M.E := by rfl

@[grind =]
theorem isDirectedCircuitPartition_iff {O : M.Orientation} {𝒜 : Set (SignedSet α)} :
    IsDirectedCircuitPartition O 𝒜 ↔
      (∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsDirected) ∧
        𝒜.PairwiseDisjoint SignedSet.supp ∧
        ⋃ C ∈ 𝒜, C.supp = M.E := by rfl

/-- Every positive circuit partition is a directed circuit partition. -/
theorem IsPosCircuitPartition.isDirectedCircuitPartition {O : M.Orientation}
    {𝒜 : Set (SignedSet α)} (h𝒜 : IsPosCircuitPartition O 𝒜) :
    IsDirectedCircuitPartition O 𝒜 := by
  exact ⟨fun C hC ↦ ⟨(h𝒜.1 C hC).1, (h𝒜.1 C hC).2.isDirected⟩, h𝒜.2.1, h𝒜.2.2⟩

/-- `(M, O)` *admits a positive circuit partition* if there exists `𝒜` satisfying
`IsPosCircuitPartition O 𝒜`. -/
def AdmitsPosCircuitPartition (O : M.Orientation) : Prop :=
  ∃ 𝒜, IsPosCircuitPartition O 𝒜

/-- Unfolding equation for `AdmitsPosCircuitPartition`. -/
theorem admitsPosCircuitPartition_def (O : M.Orientation) :
    AdmitsPosCircuitPartition O ↔ ∃ 𝒜, IsPosCircuitPartition O 𝒜 := by rfl

@[grind =]
theorem admitsPosCircuitPartition_iff {O : M.Orientation} :
    AdmitsPosCircuitPartition O ↔ ∃ 𝒜, IsPosCircuitPartition O 𝒜 := by rfl

/-- `(M, O)` *admits a directed circuit partition* if there exists `𝒜` satisfying
`IsDirectedCircuitPartition O 𝒜`. -/
def AdmitsDirectedCircuitPartition (O : M.Orientation) : Prop :=
  ∃ 𝒜, IsDirectedCircuitPartition O 𝒜

/-- Unfolding equation for `AdmitsDirectedCircuitPartition`. -/
theorem admitsDirectedCircuitPartition_def (O : M.Orientation) :
    AdmitsDirectedCircuitPartition O ↔ ∃ 𝒜, IsDirectedCircuitPartition O 𝒜 := by rfl

@[grind =]
theorem admitsDirectedCircuitPartition_iff {O : M.Orientation} :
    AdmitsDirectedCircuitPartition O ↔ ∃ 𝒜, IsDirectedCircuitPartition O 𝒜 := by rfl

/-- An oriented matroid admits a directed circuit partition if and only if it admits a positive
circuit partition (obtained by negating any negative circuits in the partition). -/
theorem admitsDirectedCircuitPartition_iff_admitsPosCircuitPartition (O : M.Orientation) :
    AdmitsDirectedCircuitPartition O ↔ AdmitsPosCircuitPartition O := by
  refine ⟨?_, fun ⟨𝒜, h𝒜⟩ ↦ ⟨𝒜, h𝒜.isDirectedCircuitPartition⟩⟩
  rintro ⟨𝒜, h𝒜dir, h𝒜disj, h𝒜cov⟩
  classical
  let toPos : SignedSet α → SignedSet α := fun C ↦ if C.IsPositive then C else -C
  have hsupp (C : SignedSet α) : (toPos C).supp = C.supp := by
    dsimp only [toPos]; split_ifs <;> simp
  refine ⟨toPos '' 𝒜, ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨hCO, hCd⟩ := h𝒜dir C hC
    dsimp only [toPos]
    split_ifs with hCp
    · exact ⟨hCO, hCp⟩
    · have hCn : C.IsNegative := (SignedSet.isDirected_iff.mp hCd).resolve_left hCp
      exact ⟨O.neg_mem hCO, SignedSet.isNegative_iff_neg_isPositive.mp hCn⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    have hne12 : C₁ ≠ C₂ := fun h ↦ hne (congr_arg toPos h)
    simpa only [Function.onFun, hsupp] using h𝒜disj hC₁ hC₂ hne12
  · rw [biUnion_image]
    simpa only [hsupp] using h𝒜cov

private lemma finite_card_eq_natCast {S : Set α} (hS : S.Finite) : #S = (S.ncard : Cardinal) := by
  rw [ncard_eq_toFinset_card S hS, ← Cardinal.mk_coe_finset]
  exact Cardinal.mk_congr ⟨fun x ↦ ⟨x.1, hS.mem_toFinset.mpr x.2⟩,
    fun x ↦ ⟨x.1, hS.mem_toFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def sigmaInterEquiv {𝒜 : Set (SignedSet α)}
    (hdisj : 𝒜.PairwiseDisjoint SignedSet.supp) {E S : Set α}
    (hcov : ⋃ C ∈ 𝒜, C.supp = E) (hSE : S ⊆ E) :
    (Σ c : 𝒜, ↥(c.1.supp ∩ S)) ≃ S :=
  Equiv.ofBijective (fun p ↦ ⟨p.2.1, p.2.2.2⟩)
    ⟨fun ⟨c₁, x₁, hx₁C, hx₁S⟩ ⟨c₂, x₂, hx₂C, hx₂S⟩ hEq ↦ by
      have hxval : x₁ = x₂ := congr_arg Subtype.val hEq
      subst hxval
      have hc_eq : c₁ = c₂ := Subtype.ext <| by_contra fun hne ↦
        disjoint_left.mp (hdisj c₁.2 c₂.2 hne) hx₁C hx₂C
      subst hc_eq
      rfl,
     fun ⟨x, hxS⟩ ↦ by
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (hcov.symm ▸ hSE hxS)
      exact ⟨⟨⟨C, hC⟩, ⟨x, hxC, hxS⟩⟩, rfl⟩⟩

/-- If a binary oriented matroid `(M, O)` admits a positive circuit partition `𝒜`, then `O` is
balanced. -/
theorem IsPosCircuitPartition.isBalanced_of_isBinary (hbin : M.IsBinary) {O : M.Orientation}
    {𝒜 : Set (SignedSet α)} (h𝒜 : IsPosCircuitPartition O 𝒜) : IsBalanced O := by
  have _ : M.Finitary := hbin.finitary
  obtain ⟨h𝒜pos, h𝒜disj, h𝒜cov⟩ := h𝒜
  intro D hD
  have hDE : D.supp ⊆ M.E := (O.isCocircuit_of_mem hD).subset_ground
  have hpiece (c : 𝒜) : Nonempty (↥(c.1.supp ∩ D.pos) ≃ ↥(c.1.supp ∩ D.neg)) := by
    obtain ⟨hcO, hcp⟩ := h𝒜pos c.1 c.2
    have hcfin : c.1.supp.Finite := (O.isCircuit_of_mem hcO).finite
    have hncard : (c.1.supp ∩ D.pos).ncard = (c.1.supp ∩ D.neg).ncard :=
      (SignedSet.innerSum_eq_zero_iff_ncard_eq_of_isPositive hcp
        (hcfin.subset inter_subset_left)).mp (O.innerSum_eq_zero_of_isBinary hbin hcO hD)
    refine Cardinal.eq.mp ?_
    rw [finite_card_eq_natCast (hcfin.subset inter_subset_left),
      finite_card_eq_natCast (hcfin.subset inter_subset_left), hncard]
  rw [SignedSet.isBalanced_iff]
  have ePos := sigmaInterEquiv h𝒜disj h𝒜cov (D.pos_subset_supp.trans hDE)
  have eNeg := sigmaInterEquiv h𝒜disj h𝒜cov (D.neg_subset_supp.trans hDE)
  exact Cardinal.mk_congr
    (ePos.symm.trans ((Equiv.sigmaCongrRight fun c ↦ Classical.choice (hpiece c)).trans eNeg))

/-- If a binary oriented matroid `(M, O)` admits a directed circuit partition `𝒜`, then `O` is
balanced. -/
theorem IsDirectedCircuitPartition.isBalanced_of_isBinary (hbin : M.IsBinary) {O : M.Orientation}
    {𝒜 : Set (SignedSet α)} (h𝒜 : IsDirectedCircuitPartition O 𝒜) : IsBalanced O := by
  obtain ⟨𝒜', h𝒜'⟩ :=
    (admitsDirectedCircuitPartition_iff_admitsPosCircuitPartition O).mp ⟨𝒜, h𝒜⟩
  exact h𝒜'.isBalanced_of_isBinary hbin

/-- Necessity of balance for positive circuit partitions in binary oriented matroids. -/
theorem AdmitsPosCircuitPartition.isBalanced_of_isBinary (hbin : M.IsBinary) {O : M.Orientation}
    (hO : AdmitsPosCircuitPartition O) : IsBalanced O := by
  obtain ⟨_, h𝒜⟩ := hO
  exact h𝒜.isBalanced_of_isBinary hbin

/-- Necessity of balance for directed circuit partitions in binary oriented matroids. -/
theorem AdmitsDirectedCircuitPartition.isBalanced_of_isBinary (hbin : M.IsBinary)
    {O : M.Orientation} (hO : AdmitsDirectedCircuitPartition O) : IsBalanced O := by
  obtain ⟨_, h𝒜⟩ := hO
  exact h𝒜.isBalanced_of_isBinary hbin

/-- In any balanced binary oriented matroid `(M, O)`, every element `e ∈ M.E` is contained in a
positive signed circuit of `O`. -/
theorem exists_isPositive_circuit_mem_of_isBalanced (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) {e : α} (he : e ∈ M.E) :
    ∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp := by
  rw [exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_isBinary hbin O he]
  rintro ⟨D, hD, hDpos, heD⟩
  exact SignedSet.not_isBalanced_of_isPositive_of_nonempty hDpos ⟨e, heD⟩ (hbal D hD)

private lemma ncard_biUnion_inter_eq_of_pairwiseDisjoint {𝒜 : Set (SignedSet α)}
    (h𝒜fin : 𝒜.Finite) (h𝒜disj : 𝒜.PairwiseDisjoint SignedSet.supp)
    (hfin_supp : ∀ C ∈ 𝒜, C.supp.Finite) {P Q : Set α}
    (heq : ∀ C ∈ 𝒜, (C.supp ∩ P).ncard = (C.supp ∩ Q).ncard) :
    ((⋃ C ∈ 𝒜, C.supp) ∩ P).ncard = ((⋃ C ∈ 𝒜, C.supp) ∩ Q).ncard := by
  revert h𝒜disj hfin_supp heq
  refine Set.Finite.induction_on 𝒜 h𝒜fin (fun _ _ _ ↦ by simp)
    fun {C₀ s} hC₀s hsfin ih hdisj hfin heq ↦ ?_
  have hsdisj : s.PairwiseDisjoint SignedSet.supp := hdisj.subset (subset_insert C₀ s)
  have hsfin_supp : ∀ C ∈ s, C.supp.Finite := fun C hC ↦ hfin C (mem_insert_of_mem C₀ hC)
  have hseq : ∀ C ∈ s, (C.supp ∩ P).ncard = (C.supp ∩ Q).ncard :=
    fun C hC ↦ heq C (mem_insert_of_mem C₀ hC)
  have hC₀_disj_U : Disjoint C₀.supp (⋃ C ∈ s, C.supp) :=
    disjoint_iUnion₂_right.mpr fun C hC ↦
      hdisj (mem_insert C₀ s) (mem_insert_of_mem C₀ hC) (fun hEq ↦ hC₀s (hEq ▸ hC))
  have hU_fin : (⋃ C ∈ s, C.supp).Finite := hsfin.biUnion hsfin_supp
  have hC₀_fin : C₀.supp.Finite := hfin C₀ (mem_insert C₀ s)
  rw [biUnion_insert, union_inter_distrib_right, union_inter_distrib_right,
    ncard_union_eq (hC₀_disj_U.mono inter_subset_left inter_subset_left)
      (hC₀_fin.subset inter_subset_left) (hU_fin.subset inter_subset_left),
    ncard_union_eq (hC₀_disj_U.mono inter_subset_left inter_subset_left)
      (hC₀_fin.subset inter_subset_left) (hU_fin.subset inter_subset_left),
    heq C₀ (mem_insert C₀ s), ih hsdisj hsfin_supp hseq]

/-- Deleting the union of a finite set `𝒜` of pairwise disjoint positive signed circuits from a
balanced binary oriented matroid `(M, O)` preserves balance. -/
theorem isBalanced_delete_biUnion_of_finite [M.Finitary] (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) {𝒜 : Set (SignedSet α)} (h𝒜fin : 𝒜.Finite)
    (h𝒜pos : ∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsPositive)
    (h𝒜disj : 𝒜.PairwiseDisjoint SignedSet.supp) :
    IsBalanced (O.delete (⋃ C ∈ 𝒜, C.supp)) := by
  let U := ⋃ C ∈ 𝒜, C.supp
  intro D hD
  obtain ⟨_, D', hD', rfl⟩ := (O.mem_delete_cocircuits_iff U).mp hD
  have hfin_supp : ∀ C ∈ 𝒜, C.supp.Finite := fun C hC ↦ (O.isCircuit_of_mem (h𝒜pos C hC).1).finite
  have hUfin : U.Finite := h𝒜fin.biUnion hfin_supp
  have hncard : (U ∩ D'.pos).ncard = (U ∩ D'.neg).ncard :=
    ncard_biUnion_inter_eq_of_pairwiseDisjoint h𝒜fin h𝒜disj hfin_supp fun C hC ↦ by
      obtain ⟨hCO, hCp⟩ := h𝒜pos C hC
      exact (SignedSet.innerSum_eq_zero_iff_ncard_eq_of_isPositive hCp
        ((O.isCircuit_of_mem hCO).finite.subset inter_subset_left)).mp
        (O.innerSum_eq_zero_of_isBinary hbin hCO hD')
  have hKp_card : #(U ∩ D'.pos : Set α) = ((U ∩ D'.pos).ncard : Cardinal) :=
    finite_card_eq_natCast (hUfin.subset inter_subset_left)
  have hKn_card : #(U ∩ D'.neg : Set α) = ((U ∩ D'.pos).ncard : Cardinal) := by
    rw [finite_card_eq_natCast (hUfin.subset inter_subset_left), hncard]
  have hp_split : #(D'.pos : Set α) = #(U ∩ D'.pos : Set α) + #(D'.pos \ U : Set α) := by
    conv_lhs => rw [← inter_union_sdiff D'.pos U, inter_comm]
    exact Cardinal.mk_union_of_disjoint
      (disjoint_sdiff_right.mono_left inter_subset_left)
  have hn_split : #(D'.neg : Set α) = #(U ∩ D'.neg : Set α) + #(D'.neg \ U : Set α) := by
    conv_lhs => rw [← inter_union_sdiff D'.neg U, inter_comm]
    exact Cardinal.mk_union_of_disjoint
      (disjoint_sdiff_right.mono_left inter_subset_left)
  have hD'bal : #(D'.pos : Set α) = #(D'.neg : Set α) :=
    SignedSet.isBalanced_iff.mp (hbal D' hD')
  rw [hp_split, hn_split, hKp_card, hKn_card] at hD'bal
  rw [SignedSet.isBalanced_iff, SignedSet.sdiff_pos, SignedSet.sdiff_neg_set]
  exact Cardinal.eq_of_add_eq_add_left hD'bal Cardinal.natCast_lt_aleph0

/-- Every balanced binary oriented matroid `(M, O)` on a countable ground set (`#M.E ≤ ℵ₀`) admits
a positive circuit partition. -/
theorem admitsPosCircuitPartition_of_countable (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) (hcount : #M.E ≤ Cardinal.aleph0) :
    AdmitsPosCircuitPartition O := by
  classical
  have _ : M.Finitary := hbin.finitary
  rcases M.E.eq_empty_or_nonempty with hE_empty | hE_ne
  · exact ⟨∅, fun _ h ↦ h.elim, pairwiseDisjoint_empty, by simp [hE_empty]⟩
  · obtain ⟨enum, henum⟩ := (Cardinal.le_aleph0_iff_set_countable.mp hcount).exists_eq_range hE_ne
    let good : Set (SignedSet α) → Prop := fun 𝒜 ↦
      𝒜.Finite ∧ (∀ C ∈ 𝒜, C ∈ O.circuits ∧ C.IsPositive) ∧ 𝒜.PairwiseDisjoint SignedSet.supp
    let step : ℕ → Set (SignedSet α) → Set (SignedSet α) := fun n 𝒜 ↦
      @dite _ (good 𝒜 ∧ enum n ∉ ⋃ C ∈ 𝒜, C.supp) (Classical.propDecidable _)
        (fun h ↦
          have hbal_del : IsBalanced (O.delete (⋃ C ∈ 𝒜, C.supp)) :=
            isBalanced_delete_biUnion_of_finite hbin hbal h.1.1 h.1.2.1 h.1.2.2
          have hmem_del : enum n ∈ (M ＼ ⋃ C ∈ 𝒜, C.supp).E := by
            rw [delete_ground]; exact ⟨henum ▸ mem_range_self n, h.2⟩
          let hex := exists_isPositive_circuit_mem_of_isBalanced (hbin.delete _) hbal_del hmem_del
          insert (Classical.choose hex) 𝒜)
        (fun _ ↦ 𝒜)
    let seq : ℕ → Set (SignedSet α) := fun n ↦ Nat.rec ∅ step n
    have hseq_props (n : ℕ) :
        good (seq n) ∧ (∀ m ≤ n, seq m ⊆ seq n) ∧
          ∀ k < n, enum k ∈ ⋃ C ∈ seq n, C.supp := by
      induction n with
      | zero =>
        refine ⟨⟨finite_empty, fun _ h ↦ h.elim, pairwiseDisjoint_empty⟩, ?_, ?_⟩
        · intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; exact Subset.rfl
        · intro _ hk; exact (Nat.not_lt_zero _ hk).elim
      | succ n ih =>
        obtain ⟨hgood, hmono, hcov_n⟩ := ih
        suffices hstep : good (seq (n + 1)) ∧ seq n ⊆ seq (n + 1) ∧
            enum n ∈ ⋃ C ∈ seq (n + 1), C.supp by
          refine ⟨hstep.1, fun m hm ↦ ?_, fun k hk ↦ ?_⟩
          · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
            · exact Subset.rfl
            · exact (hmono m (Nat.le_of_lt_succ hlt)).trans hstep.2.1
          · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
            · exact hstep.2.2
            · obtain ⟨C, hC, hkC⟩ := mem_iUnion₂.mp (hcov_n k hlt)
              exact mem_biUnion (hstep.2.1 hC) hkC
        have hseq_eq : seq (n + 1) = step n (seq n) := rfl
        rw [hseq_eq]
        dsimp only [step]
        cases Classical.propDecidable (good (seq n) ∧ enum n ∉ ⋃ C ∈ seq n, C.supp) with
        | isTrue hcond =>
          let hex := exists_isPositive_circuit_mem_of_isBalanced
            (hbin.delete _)
            (isBalanced_delete_biUnion_of_finite hbin hbal hcond.1.1 hcond.1.2.1 hcond.1.2.2)
            (by rw [delete_ground]; exact ⟨henum ▸ mem_range_self n, hcond.2⟩)
          obtain ⟨hC_del, hC_pos, henum_C⟩ := Classical.choose_spec hex
          obtain ⟨hC_O, hC_disj⟩ := (O.mem_delete_circuits_iff _).mp hC_del
          let C₀ := Classical.choose hex
          refine ⟨⟨hgood.1.insert C₀, ?_, ?_⟩, subset_insert C₀ (seq n),
            mem_biUnion (mem_insert C₀ (seq n)) henum_C⟩
          · rintro C (rfl | hC)
            · exact ⟨hC_O, hC_pos⟩
            · exact hgood.2.1 C hC
          · exact hgood.2.2.insert fun D hD _ ↦
              hC_disj.mono_right (subset_biUnion_of_mem (u := SignedSet.supp) hD)
        | isFalse hcond =>
          exact ⟨hgood, Subset.rfl, by_contra fun hnot ↦ hcond ⟨hgood, hnot⟩⟩
    refine ⟨⋃ n : ℕ, seq n, ⟨?_, ?_, ?_⟩⟩
    · rintro C hC
      obtain ⟨n, hn⟩ := mem_iUnion.mp hC
      exact (hseq_props n).1.2.1 C hn
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hC₁
      obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hC₂
      let N := max n₁ n₂
      exact (hseq_props N).1.2.2
        ((hseq_props N).2.1 n₁ (le_max_left n₁ n₂) hn₁)
        ((hseq_props N).2.1 n₂ (le_max_right n₁ n₂) hn₂) hne
    · refine Subset.antisymm (iUnion₂_subset fun C hC ↦ ?_) (fun x hxE ↦ ?_)
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hC
        exact (O.isCircuit_of_mem ((hseq_props n).1.2.1 C hn).1).subset_ground
      · obtain ⟨n, rfl⟩ := henum ▸ hxE
        obtain ⟨C, hC, hnC⟩ := mem_iUnion₂.mp ((hseq_props (n + 1)).2.2 n (Nat.lt_succ_self n))
        exact mem_biUnion (mem_iUnion.mpr ⟨n + 1, hC⟩) hnC

/-- Every balanced binary oriented matroid `(M, O)` on a countable ground set (`#M.E ≤ ℵ₀`) admits
a directed circuit partition. -/
theorem admitsDirectedCircuitPartition_of_countable (hbin : M.IsBinary) {O : M.Orientation}
    (hbal : IsBalanced O) (hcount : #M.E ≤ Cardinal.aleph0) :
    AdmitsDirectedCircuitPartition O := by
  exact (admitsDirectedCircuitPartition_iff_admitsPosCircuitPartition O).mpr
    (admitsPosCircuitPartition_of_countable hbin hbal hcount)

/-- Characterization of directed circuit partitionability for countable binary oriented matroids:
when `M` is binary and `#M.E ≤ ℵ₀`, `O` admits a directed circuit partition if and only if `O` is
balanced. -/
theorem admitsDirectedCircuitPartition_iff_isBalanced_of_countable (hbin : M.IsBinary)
    (O : M.Orientation) (hcount : #M.E ≤ Cardinal.aleph0) :
    AdmitsDirectedCircuitPartition O ↔ IsBalanced O := by
  exact ⟨fun h ↦ h.isBalanced_of_isBinary hbin,
    fun h ↦ admitsDirectedCircuitPartition_of_countable hbin h hcount⟩

end BalancedAndPartitions

end Papers.arxiv_2406_12811
