module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A Schur-Weyl duality
   analogue based on a commutative bilinear operation", arXiv:2406.02478v1,
   https://arxiv.org/abs/2406.02478v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2406_02478.ComponentMatrices
public import Papers.arxiv_2406_02478.DiagramOrbits
public import Papers.arxiv_2406_02478.Partitions
public import Papers.arxiv_2406_02478.SymmetricTensorCentralizer

import Mathlib.Data.List.Nodup

/-!
# Diagram-Orbit Bijection and Contingency-Table Dimension Formula

This module formalizes the bijection between diagram relabeling orbits and symmetric-group orbit
classes, computable partition enumeration, and the sharp bounded contingency-table dimension formula
from Section 2 of John M. Campbell's preprint *"A Schur--Weyl duality analogue based on a
commutative bilinear operation"* (`arXiv:2406.02478`, `CommutativeTensorV91.tex`, lines 777--938).

## Main declarations

* `Papers.arxiv_2406_02478.upperBoundedPartition`,
  `Papers.arxiv_2406_02478.lowerBoundedPartition`, and
  `Papers.arxiv_2406_02478.diagramOrbitEquivOrbitClass`: explicit bijection between
  `DiagramOrbit k` (`SP(k, k') / \wasylozenge`) and `OrbitClass k n` for `2 * k ≤ n`.
* `Papers.arxiv_2406_02478.diagramOrbitBasis` and
  `Papers.arxiv_2406_02478.finrank_centralizerAlg_eq_card_diagramOrbit`: diagram-orbit-indexed
  basis of `centralizerAlg v k` and proof that
  `Module.finrank ℂ (centralizerAlg v k) = Fintype.card (DiagramOrbit k)` whenever `2 * k ≤ n`.
* `Papers.arxiv_2406_02478.distinctParts`,
  `Papers.arxiv_2406_02478.enumPartitionListsFuel`, `Papers.arxiv_2406_02478.toPartition`, and
  `Papers.arxiv_2406_02478.sum_partition_eq_list`: distinct part sizes of an integer partition
  and computable enumeration of `Nat.Partition k`.
* `Papers.arxiv_2406_02478.BoundedContingencyTable`,
  `Papers.arxiv_2406_02478.blockTypeMultisetEquivContingency`, and
  `Papers.arxiv_2406_02478.finrank_centralizerAlg_eq_sum_contingency`: sharp general dimension
  formula valid for all `k` with `2 * k ≤ n`.
* `Papers.arxiv_2406_02478.finrank_centralizerAlg_k0` through
  `Papers.arxiv_2406_02478.finrank_centralizerAlg_k4` (`1, 2, 9, 31, 109`) and
  `Papers.arxiv_2406_02478.intended_domain_witness_k3_n6`.

## Source correspondence

* `CommutativeTensorV91.tex`, lines 777--865: `upperBoundedPartition`, `lowerBoundedPartition`,
  `diagramOrbitEquivOrbitClass`, `diagramOrbitBasis`, `finrank_centralizerAlg_eq_card_diagramOrbit`.
* `CommutativeTensorV91.tex`, lines 869--875: `distinctParts` and shared partition enumeration
  helpers.
* Corrected general dimension count: `BoundedContingencyTable`,
  `blockTypeMultisetEquivContingency`, `finrank_centralizerAlg_eq_sum_contingency`,
  `card_diagramOrbit_four`, `finrank_centralizerAlg_k0` through `finrank_centralizerAlg_k4`, and
  `intended_domain_witness_k3_n6`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02478

open Finset

/-! ### 1. Bijection between `DiagramOrbit k` and `OrbitClass k n` for `2 * k ≤ n` -/

section DiagramOrbitBijection

/-- View the upper row partition `λ(S)` of `S : SetPartition k` as a `BoundedPartition k n`
whenever `2 * k ≤ n`. -/
def upperBoundedPartition {k n : ℕ} (hn : 2 * k ≤ n) (S : SetPartition k) :
    BoundedPartition k n where
  sum := (upperRowPartition S).1
  partition := (upperRowPartition S).2
  card_parts_eq := card_upperRowPartition_parts S
  conjugate_card_parts_le := by
    rw [conjugate_card_parts_le_iff_forall_le]
    intro p hp; have := mem_upperRowPartition_bounds S hp; omega

/-- View the lower row partition `μ(S)` of `S : SetPartition k` as a `BoundedPartition k n`
whenever `2 * k ≤ n`. -/
def lowerBoundedPartition {k n : ℕ} (hn : 2 * k ≤ n) (S : SetPartition k) :
    BoundedPartition k n where
  sum := (lowerRowPartition S).1
  partition := (lowerRowPartition S).2
  card_parts_eq := card_lowerRowPartition_parts S
  conjugate_card_parts_le := by
    rw [conjugate_card_parts_le_iff_forall_le]
    intro p hp; have := mem_lowerRowPartition_bounds S hp; omega

/-- The multiset of parts of `upperBoundedPartition hn S` coincides with
`(upperRowPartition S).2.parts`. -/
theorem upperBoundedPartition_parts {k n : ℕ} (hn : 2 * k ≤ n) (S : SetPartition k) :
    (upperBoundedPartition hn S).partition.parts = (upperRowPartition S).2.parts :=
  rfl

/-- The multiset of parts of `lowerBoundedPartition hn S` coincides with
`(lowerRowPartition S).2.parts`. -/
theorem lowerBoundedPartition_parts {k n : ℕ} (hn : 2 * k ≤ n) (S : SetPartition k) :
    (lowerBoundedPartition hn S).partition.parts = (lowerRowPartition S).2.parts :=
  rfl

private theorem orbitMultisetPos_eq_filter {k n : ℕ}
    (p : BoundedPartition k n × BoundedPartition k n) :
    orbitMultisetPos p = (orbitMultiset p).filter (· ≠ (0, 0)) := rfl

private theorem blockTypeMultiset_eq_map {k : ℕ} (S : SetPartition k) :
    blockTypeMultiset S = S.parts.val.map fun B => (upperCount B, lowerCount B) := rfl

private theorem componentLabel_eq_succ_iff_mem {k : ℕ} (S : SetPartition k)
    {i : ℕ} (hi : i < (orderedBlocks S).length) (v : Fin k ⊕ Fin k) :
    componentLabel S v = i + 1 ↔ v ∈ (orderedBlocks S)[i] := by
  have hB : (orderedBlocks S)[i] ∈ S.parts := (mem_orderedBlocks_iff S _).1 (List.getElem_mem hi)
  rw [componentLabel_eq_of_orderedBlocks_eq S rfl (S.part_mem.2 (mem_univ v))
    (S.mem_part (mem_univ v))]
  constructor
  · intro heq; have hidx : (orderedBlocks S).idxOf (S.part v) = i := by omega
    have hget := List.getElem_idxOf
      (List.idxOf_lt_length_of_mem ((mem_orderedBlocks_iff S _).2 (S.part_mem.2 (mem_univ v))))
    simp only [hidx] at hget; rw [hget]; exact S.mem_part (mem_univ v)
  · intro hv; rw [S.part_eq_of_mem hB hv, List.Nodup.idxOf_getElem (orderedBlocks_nodup S) i hi]
    omega

private theorem componentLabel_partMultFin_eq {k n : ℕ} (S : SetPartition k)
    (p : BoundedPartition k n) (inj : Fin k → Fin k ⊕ Fin k)
    (hparts : p.partition.parts =
      (Finset.univ : Finset (Fin k)).val.map fun j => componentLabel S (inj j)) (i : Fin n) :
    p.partMultFin i = if hi : i.1 < S.parts.card then
      (Finset.univ.filter fun j : Fin k =>
        inj j ∈ (orderedBlocks S)[i.1]'(by rw [orderedBlocks_length]; exact hi)).card else 0 := by
  change p.partition.parts.count (i.1 + 1) = _
  rw [hparts, Multiset.count_map,
    show (Finset.univ : Finset (Fin k)).val.filter (fun j => i.1 + 1 = componentLabel S (inj j)) =
      ((Finset.univ : Finset (Fin k)).filter fun j => componentLabel S (inj j) = i.1 + 1).val by
      ext j; simp [eq_comm], Finset.card_val]
  by_cases hi : i.1 < S.parts.card
  · rw [dite_eq_left hi]; congr 1; ext j; rw [mem_filter, mem_filter]
    exact and_congr_right fun _ =>
      componentLabel_eq_succ_iff_mem S (by rw [orderedBlocks_length]; exact hi) (inj j)
  · rw [dite_eq_right hi, Finset.filter_eq_empty_iff.2 fun j _ h => by
      have hle := componentLabel_le_parts_card S (inj j); omega, Finset.card_empty]

private theorem upperBoundedPartition_partMultFin {k n : ℕ} (hn : 2 * k ≤ n)
    (S : SetPartition k) (i : Fin n) :
    (upperBoundedPartition hn S).partMultFin i = if hi : i.1 < S.parts.card then
        upperCount ((orderedBlocks S)[i.1]'(by rw [orderedBlocks_length]; exact hi)) else 0 := by
  rw [componentLabel_partMultFin_eq S _ Sum.inl rfl i]
  split_ifs with hi
  · rw [← card_upperSlice]; rfl
  · rfl

private theorem lowerBoundedPartition_partMultFin {k n : ℕ} (hn : 2 * k ≤ n)
    (S : SetPartition k) (i : Fin n) :
    (lowerBoundedPartition hn S).partMultFin i = if hi : i.1 < S.parts.card then
        lowerCount ((orderedBlocks S)[i.1]'(by rw [orderedBlocks_length]; exact hi)) else 0 := by
  rw [componentLabel_partMultFin_eq S _ Sum.inr rfl i]
  split_ifs with hi
  · rw [← card_lowerSlice]; rfl
  · rfl

/-- The nonzero joint multiplicity multiset of `(upperBoundedPartition hn S,
lowerBoundedPartition hn S)` equals `blockTypeMultiset S`. -/
theorem orbitMultisetPos_upper_lower {k n : ℕ} (hn : 2 * k ≤ n) (S : SetPartition k) :
    orbitMultisetPos (upperBoundedPartition hn S, lowerBoundedPartition hn S) =
      blockTypeMultiset S := by
  let f : Fin n → ℕ × ℕ := fun i =>
    ((upperBoundedPartition hn S).partMultFin i, (lowerBoundedPartition hn S).partMultFin i)
  have hom : orbitMultiset (upperBoundedPartition hn S, lowerBoundedPartition hn S) =
      (Finset.univ : Finset (Fin n)).val.map f := by
    rw [orbitMultiset_eq_coe_ofFn, Sym.coe_ofFn, Fin.univ_val_map]
  rw [orbitMultisetPos_eq_filter, hom, Multiset.filter_map]
  have hm : S.parts.card ≤ n := (parts_card_le_two_mul S).trans hn
  have hflt : (Finset.univ : Finset (Fin n)).val.filter ((fun x => x ≠ (0, 0)) ∘ f) =
      ((Finset.univ : Finset (Fin S.parts.card)).map (Fin.castLEEmb hm)).val := by
    change ((Finset.univ : Finset (Fin n)).filter fun i => f i ≠ (0, 0)).val = _
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hne; by_cases hi : i.1 < S.parts.card
      · exact ⟨⟨i.1, hi⟩, rfl⟩
      · exact False.elim (hne (by
          simp [f, upperBoundedPartition_partMultFin, lowerBoundedPartition_partMultFin, hi]))
    · rintro ⟨r, rfl⟩
      simp only [f, Fin.val_castLE, upperBoundedPartition_partMultFin,
        lowerBoundedPartition_partMultFin, dite_eq_left r.2]
      exact blockType_ne_zero_of_mem_parts ((mem_orderedBlocks_iff S _).1
        (List.getElem_mem (by rw [orderedBlocks_length]; exact r.2)))
  rw [hflt, Finset.map_val, Multiset.map_map,
    (Multiset.map_congr rfl fun r _ => by
      simp [f, upperBoundedPartition_partMultFin, lowerBoundedPartition_partMultFin] :
      (Finset.univ : Finset (Fin S.parts.card)).val.map (f ∘ Fin.castLEEmb hm) =
      (Finset.univ : Finset (Fin S.parts.card)).val.map fun r : Fin S.parts.card =>
        (fun B => (upperCount B, lowerCount B))
          ((orderedBlocks S)[r.1]'(by rw [orderedBlocks_length]; exact r.2))),
    show (Finset.univ : Finset (Fin S.parts.card)).val = ↑(List.finRange S.parts.card) by
      simp [Fin.univ_def], Multiset.map_coe,
    (List.ext_getElem (by simp [orderedBlocks_length]) fun i _ _ => by simp :
      ((List.finRange S.parts.card).map fun r : Fin S.parts.card =>
        (fun B => (upperCount B, lowerCount B))
          ((orderedBlocks S)[r.1]'(by rw [orderedBlocks_length]; exact r.2))) =
        (orderedBlocks S).map (fun B => (upperCount B, lowerCount B))),
    ← Multiset.map_coe, show orderedBlocks S = S.parts.sort (blockRel (k := k)) from rfl,
    S.parts.sort_eq, blockTypeMultiset_eq_map]

/-- Canonical map `SP(k, k') / \wasylozenge → OrbitClass k n` for `2 * k ≤ n`, sending
`[S]_{\wasylozenge}` to `[(λ(S), μ(S))]_∼`. -/
def diagramOrbitToOrbitClass {k n : ℕ} (hn : 2 * k ≤ n) : DiagramOrbit k → OrbitClass k n :=
  Quotient.lift
    (fun S => Quotient.mk (pairSimSetoid k n)
      (upperBoundedPartition hn S, lowerBoundedPartition hn S))
    (fun S T (hST : LozengeRel k S T) => by
      apply Quotient.sound; change pairSim k n _ _
      rw [pairSim_iff_orbitMultisetPos_eq, orbitMultisetPos_upper_lower,
        orbitMultisetPos_upper_lower]
      exact (lozengeRel_iff_blockTypeMultiset_eq S T).1 hST)

/-- `diagramOrbitToOrbitClass hn` is a bijection whenever `2 * k ≤ n`. -/
theorem diagramOrbitToOrbitClass_bijective {k n : ℕ} (hn : 2 * k ≤ n) :
    Function.Bijective (diagramOrbitToOrbitClass hn) := by
  constructor
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h S =>
    induction q₂ using Quotient.inductionOn with | h T =>
      have hsim : pairSim k n (upperBoundedPartition hn S, lowerBoundedPartition hn S)
          (upperBoundedPartition hn T, lowerBoundedPartition hn T) := Quotient.exact hq
      rw [pairSim_iff_orbitMultisetPos_eq, orbitMultisetPos_upper_lower,
        orbitMultisetPos_upper_lower] at hsim
      exact Quotient.sound ((lozengeRel_iff_blockTypeMultiset_eq S T).2 hsim)
  · intro c; induction c using Quotient.inductionOn with | h p =>
    let m : BlockTypeMultiset k := ⟨orbitMultisetPos p,
      fun x hx h0 => notMem_orbitMultisetPos_zero p (h0 ▸ hx),
      orbitMultisetPos_fst_sum p, orbitMultisetPos_snd_sum p⟩
    let q : DiagramOrbit k := (diagramOrbitEquivBlockType k).symm m; refine ⟨q, ?_⟩
    have hqm : (diagramOrbitEquivBlockType k q).1 = orbitMultisetPos p :=
      congrArg Subtype.val ((diagramOrbitEquivBlockType k).apply_symm_apply m)
    induction hq : q using Quotient.inductionOn with | h S =>
      rw [hq] at hqm
      apply Quotient.sound; change pairSim k n (upperBoundedPartition hn S, _) p
      rw [pairSim_iff_orbitMultisetPos_eq, orbitMultisetPos_upper_lower]; exact hqm

/-- Explicit equivalence `DiagramOrbit k ≃ OrbitClass k n` for `2 * k ≤ n`. -/
noncomputable def diagramOrbitEquivOrbitClass {k n : ℕ} (hn : 2 * k ≤ n) :
    DiagramOrbit k ≃ OrbitClass k n :=
  Equiv.ofBijective (diagramOrbitToOrbitClass hn) (diagramOrbitToOrbitClass_bijective hn)

/-- Forward evaluation of `diagramOrbitEquivOrbitClass hn` returns `diagramOrbitToOrbitClass hn`.
-/
@[simp]
theorem diagramOrbitEquivOrbitClass_apply {k n : ℕ} (hn : 2 * k ≤ n) (q : DiagramOrbit k) :
    diagramOrbitEquivOrbitClass hn q = diagramOrbitToOrbitClass hn q :=
  rfl

/-- The diagram-orbit-indexed basis of `centralizerAlg v k` for `2 * k ≤ n`. -/
noncomputable def diagramOrbitBasis {V : Type*} [AddCommGroup V] [Module ℂ V] {n k : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hn : 2 * k ≤ n) :
    Module.Basis (DiagramOrbit k) ℂ (centralizerAlg v k) :=
  (orbitBasis v k).reindex (diagramOrbitEquivOrbitClass hn).symm

/-- Evaluation of `diagramOrbitBasis v hn` on a diagram orbit `q`. -/
@[simp]
theorem diagramOrbitBasis_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {n k : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hn : 2 * k ≤ n) (q : DiagramOrbit k) :
    diagramOrbitBasis v hn q = orbitBasis v k (diagramOrbitEquivOrbitClass hn q) := by
  rw [diagramOrbitBasis, Module.Basis.reindex_apply, Equiv.symm_symm]

/-- For `2 * k ≤ n`, the dimension of `End_{S_n}(V^{⊠ k})` equals the number of
`S_k × S_k`-relabeling orbits of set partitions in `SP(k, k')`. -/
theorem finrank_centralizerAlg_eq_card_diagramOrbit {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n k : ℕ} (v : Module.Basis (Fin n) ℂ V) (hn : 2 * k ≤ n) :
    Module.finrank ℂ (centralizerAlg v k) = Fintype.card (DiagramOrbit k) := by
  rw [finrank_centralizerAlg_eq_card_orbitClass v k]
  exact (Fintype.card_congr (diagramOrbitEquivOrbitClass hn)).symm

end DiagramOrbitBijection

/-! ### 2. Distinct parts and computable partition enumeration -/

section DistinctPartsAndPartitions

/-- The finite set of distinct part sizes occurring in an integer partition `lam`. -/
def distinctParts {k : ℕ} (lam : Nat.Partition k) : Finset ℕ := lam.parts.toFinset

/-- Unfolding lemma for `distinctParts` as `lam.parts.toFinset`. -/
theorem distinctParts_def {k : ℕ} (lam : Nat.Partition k) :
    distinctParts lam = lam.parts.toFinset :=
  rfl

/-- Membership in `distinctParts lam` is equivalent to membership in `lam.parts`. -/
@[simp]
theorem mem_distinctParts_iff {k : ℕ} (lam : Nat.Partition k) {a : ℕ} :
    a ∈ distinctParts lam ↔ a ∈ lam.parts := Multiset.mem_toFinset

/-- Every element of `distinctParts lam` is strictly positive. -/
theorem pos_of_mem_distinctParts {k : ℕ} {lam : Nat.Partition k} {a : ℕ}
    (ha : a ∈ distinctParts lam) : 0 < a := lam.parts_pos ((mem_distinctParts_iff lam).1 ha)

/-- Fuel-bounded structurally recursive enumeration of all weakly decreasing lists of positive
integers summing to `rem` with every part at most `maxP`. -/
def enumPartitionListsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | _, _ + 1, 0 => []
  | 0, _ + 1, _ + 1 => []
  | fuel + 1, rem + 1, maxP + 1 =>
    (if maxP + 1 ≤ rem + 1 then
      (enumPartitionListsFuel fuel (rem - maxP) (maxP + 1)).map ((maxP + 1) :: ·)
    else []) ++ enumPartitionListsFuel fuel (rem + 1) maxP

private theorem enumPartitionListsFuel_spec (fuel rem maxP : ℕ) (l : List ℕ)
    (hl : l ∈ enumPartitionListsFuel fuel rem maxP) :
    l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ maxP) ∧ l.sum = rem := by
  induction fuel generalizing rem maxP l with
  | zero => cases rem with
    | zero => simp only [enumPartitionListsFuel, List.mem_singleton] at hl; subst hl; simp
    | succ => cases maxP <;> simp [enumPartitionListsFuel] at hl
  | succ fuel ih => cases rem with
    | zero => simp only [enumPartitionListsFuel, List.mem_singleton] at hl; subst hl; simp
    | succ rem => cases maxP with
      | zero => simp [enumPartitionListsFuel] at hl
      | succ maxP =>
        rw [enumPartitionListsFuel, List.mem_append] at hl; rcases hl with hl | hl
        · split_ifs at hl with hle
          · obtain ⟨xs, hxs, rfl⟩ := List.mem_map.1 hl
            obtain ⟨hpw, hbd, hsum⟩ := ih (rem - maxP) (maxP + 1) xs hxs
            refine ⟨List.pairwise_cons.2 ⟨fun y hy => (hbd y hy).2, hpw⟩,
              fun y hy => ?_, by simp [hsum]; omega⟩
            rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨Nat.succ_pos _, le_rfl⟩
            · exact hbd y hy
          · simp at hl
        · obtain ⟨hpw, hbd, hsum⟩ := ih (rem + 1) maxP l hl
          exact ⟨hpw, fun y hy => ⟨(hbd y hy).1, le_trans (hbd y hy).2 (Nat.le_succ _)⟩, hsum⟩

private theorem enumPartitionListsFuel_nodup (fuel rem maxP : ℕ) :
    (enumPartitionListsFuel fuel rem maxP).Nodup := by
  induction fuel generalizing rem maxP with
  | zero => cases rem <;> [simp [enumPartitionListsFuel];
      (cases maxP <;> simp [enumPartitionListsFuel])]
  | succ fuel ih => cases rem with
    | zero => simp [enumPartitionListsFuel]
    | succ rem => cases maxP with
      | zero => simp [enumPartitionListsFuel]
      | succ maxP =>
        rw [enumPartitionListsFuel, List.nodup_append]; refine ⟨?_, ih (rem + 1) maxP, ?_⟩
        · split_ifs
          · exact (ih (rem - maxP) (maxP + 1)).map fun _ _ h => (List.cons.inj h).2
          · simp
        · intro l hl₁ l' hl₂ heq; subst heq; split_ifs at hl₁
          · obtain ⟨xs, _, rfl⟩ := List.mem_map.1 hl₁
            have hbd := (enumPartitionListsFuel_spec fuel (rem + 1) maxP
              ((maxP + 1) :: xs) hl₂).2.1 (maxP + 1) List.mem_cons_self; omega
          · simp at hl₁

private theorem enumPartitionListsFuel_complete (fuel rem maxP : ℕ)
    (hfuel : rem + maxP ≤ fuel) (l : List ℕ)
    (hpw : l.Pairwise (· ≥ ·)) (hbd : ∀ x ∈ l, 0 < x ∧ x ≤ maxP) (hsum : l.sum = rem) :
    l ∈ enumPartitionListsFuel fuel rem maxP := by
  induction fuel generalizing rem maxP l with
  | zero => cases rem with
    | zero => cases l with
      | nil => simp [enumPartitionListsFuel]
      | cons x _ => have := (hbd x List.mem_cons_self).1; simp at hsum; omega
    | succ => omega
  | succ fuel ih => cases rem with
    | zero => cases l with
      | nil => simp [enumPartitionListsFuel]
      | cons x _ => have := (hbd x List.mem_cons_self).1; simp at hsum; omega
    | succ rem => cases maxP with
      | zero => cases l with
        | nil => simp at hsum | cons x _ => have := hbd x List.mem_cons_self; omega
      | succ maxP => cases l with
        | nil => simp at hsum
        | cons x xs =>
          have hx := hbd x List.mem_cons_self; have hpw' := List.pairwise_cons.1 hpw
          simp only [List.sum_cons] at hsum; rw [enumPartitionListsFuel, List.mem_append]
          by_cases hxeq : x = maxP + 1
          · subst hxeq; left; rw [ite_eq_left (by omega : maxP + 1 ≤ rem + 1)]
            exact List.mem_map.2 ⟨xs, ih (rem - maxP) (maxP + 1) (by omega) xs hpw'.2
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy)) (by omega), rfl⟩
          · right; have hxmax : x ≤ maxP := by omega
            refine ih (rem + 1) maxP (by omega) (x :: xs) hpw (fun y hy => ?_) (by simpa using hsum)
            rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨hx.1, hxmax⟩
            · exact ⟨(hbd y (List.mem_cons_of_mem _ hy)).1, le_trans (hpw'.1 y hy) hxmax⟩

/-- Convert a list of positive integers summing to `k` into `Nat.Partition k` (defaulting to
`Nat.Partition.indiscrete k` when the invariants fail). -/
def toPartition (k : ℕ) (l : List ℕ) : Nat.Partition k :=
  if h : l.sum = k ∧ ∀ x ∈ l, 0 < x then
    ⟨(l : Multiset ℕ), fun hi => h.2 _ (Multiset.mem_coe.1 hi), by simpa using h.1⟩
  else Nat.Partition.indiscrete k

/-- Any list emitted by `enumPartitionListsFuel (2 * k) k k` yields a partition whose multiset
of parts equals `↑l`. -/
theorem toPartition_parts_of_mem {k : ℕ} {l : List ℕ}
    (hl : l ∈ enumPartitionListsFuel (2 * k) k k) :
    (toPartition k l).parts = (l : Multiset ℕ) := by
  have hspec := enumPartitionListsFuel_spec (2 * k) k k l hl
  dsimp [toPartition]; rw [dite_eq_left ⟨hspec.2.2, fun x hx => (hspec.2.1 x hx).1⟩]

/-- Summing any `ℕ`-valued function over `Nat.Partition k` equals summing over
`enumPartitionListsFuel (2 * k) k k` via `toPartition k`. -/
theorem sum_partition_eq_list (k : ℕ) (f : Nat.Partition k → ℕ) :
    (∑ lam : Nat.Partition k, f lam) =
      ((enumPartitionListsFuel (2 * k) k k).map (f ∘ toPartition k)).sum := by
  let ps := (enumPartitionListsFuel (2 * k) k k).map (toPartition k)
  have hnodup : ps.Nodup := List.Nodup.map_on (fun l₁ hl₁ l₂ hl₂ heq => by
    have hm : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ) := by
      rw [← toPartition_parts_of_mem hl₁, ← toPartition_parts_of_mem hl₂, heq]
    exact (Multiset.coe_eq_coe.1 hm).eq_of_pairwise'
      (enumPartitionListsFuel_spec (2 * k) k k l₁ hl₁).1
      (enumPartitionListsFuel_spec (2 * k) k k l₂ hl₂).1) (enumPartitionListsFuel_nodup (2 * k) k k)
  have huniv : ps.toFinset = Finset.univ := by
    ext p; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, ps, List.mem_map]
    let l := p.parts.sort (· ≥ ·); have hcoe : (l : Multiset ℕ) = p.parts := p.parts.sort_eq _
    have hmem : l ∈ enumPartitionListsFuel (2 * k) k k :=
      enumPartitionListsFuel_complete (2 * k) k k (by omega) l (p.parts.pairwise_sort _)
        (fun x hx => have hx' : x ∈ p.parts := hcoe ▸ Multiset.mem_coe.2 hx
          ⟨p.parts_pos hx', Nat.Partition.le_of_mem_parts hx'⟩)
        (by rw [← Multiset.sum_coe, hcoe, p.parts_sum])
    exact ⟨l, hmem, Nat.Partition.ext (by rw [toPartition_parts_of_mem hmem, hcoe])⟩
  rw [← huniv, List.sum_toFinset _ hnodup, List.map_map]

end DistinctPartsAndPartitions

/-! ### 3. Contingency-table dimension formula and evaluations -/

section ContingencyFormula

/-- Nonnegative integer contingency table on `(distinctParts lam) × (distinctParts mu)` with row
sums bounded by `lam.parts.count i` and column sums bounded by `mu.parts.count j`. -/
@[ext]
structure BoundedContingencyTable {k : ℕ} (lam mu : Nat.Partition k) where
  /-- Multiplicity of propagating blocks of type `(i, j)`. -/
  entry : distinctParts lam × distinctParts mu → ℕ
  /-- Row sums are bounded by part multiplicities in `lam`. -/
  row_sum_le : ∀ i : distinctParts lam,
    ∑ j : distinctParts mu, entry (i, j) ≤ lam.parts.count i.1
  /-- Column sums are bounded by part multiplicities in `mu`. -/
  col_sum_le : ∀ j : distinctParts mu,
    ∑ i : distinctParts lam, entry (i, j) ≤ mu.parts.count j.1
deriving DecidableEq

private theorem count_le_partition_sum {k : ℕ} (lam : Nat.Partition k) (x : ℕ) :
    lam.parts.count x ≤ k := by
  have hcard : ∀ (m : Multiset ℕ), (∀ a ∈ m, 0 < a) → m.card ≤ m.sum := fun m hm => by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih =>
      have := hm a (Multiset.mem_cons_self _ _)
      have := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
      simp only [Multiset.card_cons, Multiset.sum_cons]; omega
  exact (Multiset.count_le_card x lam.parts).trans
    ((hcard lam.parts fun _ ha => lam.parts_pos ha).trans_eq lam.parts_sum)

/-- Equivalence embedding `BoundedContingencyTable lam mu` into bounded finite functions. -/
def contingencyTableEquivFin {k : ℕ} (lam mu : Nat.Partition k) :
    BoundedContingencyTable lam mu ≃
      {f : distinctParts lam × distinctParts mu → Fin (k + 1) //
        (∀ i : distinctParts lam, ∑ j : distinctParts mu, (f (i, j)).1 ≤ lam.parts.count i.1) ∧
        (∀ j : distinctParts mu, ∑ i : distinctParts lam, (f (i, j)).1 ≤ mu.parts.count j.1)} where
  toFun T := ⟨fun e => ⟨T.entry e, by
    have h1 : T.entry e ≤ ∑ j : distinctParts mu, T.entry (e.1, j) :=
      Finset.single_le_sum (f := fun j => T.entry (e.1, j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.2)
    have h2 := T.row_sum_le e.1; have h3 := count_le_partition_sum lam e.1.1; omega⟩,
    T.row_sum_le, T.col_sum_le⟩
  invFun f := ⟨fun e => (f.1 e).1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `BoundedContingencyTable lam mu` via bounded finite
functions. -/
instance instFintypeBoundedContingencyTable {k : ℕ} (lam mu : Nat.Partition k) :
    Fintype (BoundedContingencyTable lam mu) :=
  Fintype.ofEquiv _ (contingencyTableEquivFin lam mu).symm

private theorem count_fst_eq_count_zero_add_sum (s : Multiset (ℕ × ℕ)) (a : ℕ)
    (B : Finset ℕ) (hB : ∀ p ∈ s, p.1 = a → p.2 ≠ 0 → p.2 ∈ B) (h0 : 0 ∉ B) :
    (s.map Prod.fst).count a = s.count (a, 0) + ∑ b ∈ B, s.count (a, b) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    have ih' := ih fun q hq => hB q (Multiset.mem_cons_of_mem hq)
    by_cases hp1 : p.1 = a
    · by_cases hp2 : p.2 = 0
      · have hp : p = (a, 0) := Prod.ext hp1 hp2; subst hp
        simp only [Multiset.map_cons, Multiset.count_cons_self, ih']
        have hsum : ∑ b ∈ B, Multiset.count (a, b) ((a, 0) ::ₘ s) =
            ∑ b ∈ B, Multiset.count (a, b) s := Finset.sum_congr rfl fun b hb =>
          Multiset.count_cons_of_ne (fun h => h0 (by
            have hb0 : b = 0 := (Prod.mk.inj h).2; exact hb0 ▸ hb)) s
        rw [hsum]; omega
      · have hp2B : p.2 ∈ B := hB p (Multiset.mem_cons_self _ _) hp1 hp2
        have hp_eq : p = (a, p.2) := Prod.ext hp1 rfl
        have hsum : ∑ b ∈ B, Multiset.count (a, b) (p ::ₘ s) =
            (∑ b ∈ B, Multiset.count (a, b) s) + 1 := by
          have hitem : ∀ b ∈ B, Multiset.count (a, b) (p ::ₘ s) =
              Multiset.count (a, b) s + if b = p.2 then 1 else 0 := fun b _ => by
            by_cases hb : b = p.2
            · subst hb; rw [hp_eq, Multiset.count_cons_self, ite_eq_left rfl]
            · rw [Multiset.count_cons_of_ne (fun h => hb (by rw [← h])), ite_eq_right hb, add_zero]
          rw [Finset.sum_congr rfl hitem, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [hp2B]
        rw [Multiset.map_cons, show Multiset.count a (p.1 ::ₘ Multiset.map Prod.fst s) =
            Multiset.count a (Multiset.map Prod.fst s) + 1 by simp [hp1],
          Multiset.count_cons_of_ne (fun h => hp2 (congrArg Prod.snd h).symm), hsum, ih']; omega
    · rw [Multiset.map_cons, Multiset.count_cons_of_ne (Ne.symm hp1),
        Multiset.count_cons_of_ne (fun h => hp1 (congrArg Prod.fst h).symm),
        Finset.sum_congr rfl (fun b _ =>
          Multiset.count_cons_of_ne (fun h => hp1 (congrArg Prod.fst h).symm) s), ih']

private theorem count_snd_eq_count_zero_add_sum (s : Multiset (ℕ × ℕ)) (b : ℕ)
    (A : Finset ℕ) (hA : ∀ p ∈ s, p.2 = b → p.1 ≠ 0 → p.1 ∈ A) (h0 : 0 ∉ A) :
    (s.map Prod.snd).count b = s.count (0, b) + ∑ a ∈ A, s.count (a, b) := by
  have h := count_fst_eq_count_zero_add_sum (s.map Prod.swap) b A (fun p hp hp1 hp2 => by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Multiset.mem_map.1 hp; exact hA (x, y) hxy hp1 hp2) h0
  have hz : (s.map Prod.swap).count (b, 0) = s.count (0, b) :=
    Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective (0, b)
  have hsum : ∑ a ∈ A, (s.map Prod.swap).count (b, a) = ∑ a ∈ A, s.count (a, b) :=
    Finset.sum_congr rfl fun a _ =>
      Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective (a, b)
  rw [Multiset.map_map, show Prod.fst ∘ Prod.swap = Prod.snd from rfl, hz, hsum] at h; exact h

private theorem multiset_count_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Multiset β) (y : β) : (∑ x ∈ s, f x).count y = ∑ x ∈ s, (f x).count y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private theorem multiset_map_sum {α β γ : Type*} (s : Finset α)
    (f : α → Multiset β) (g : β → γ) : (∑ x ∈ s, f x).map g = ∑ x ∈ s, (f x).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

private theorem multiset_mem_sum_iff {α β : Type*} (s : Finset α)
    (f : α → Multiset β) (y : β) : y ∈ ∑ x ∈ s, f x ↔ ∃ x ∈ s, y ∈ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.mem_add, ih]; simp

private theorem map_fintype_sum_replicate {ι α β : Type*} [Fintype ι] (c : ι → ℕ) (g : ι → α)
    (f : α → β) : (∑ j : ι, Multiset.replicate (c j) (g j)).map f =
      ∑ j : ι, Multiset.replicate (c j) (f (g j)) := by
  rw [multiset_map_sum]; exact Finset.sum_congr rfl fun j _ => by simp

private theorem count_fintype_sum_replicate_eq {ι β : Type*} [Fintype ι] [DecidableEq β]
    (c : ι → ℕ) (g : ι → β) (hg : Function.Injective g) (i : ι) :
    (∑ j : ι, Multiset.replicate (c j) (g j)).count (g i) = c i := by
  rw [multiset_count_sum, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hne => by rw [Multiset.count_replicate, ite_eq_right (hg.ne hne)]
  · exact fun h => False.elim (h (Finset.mem_univ i))

private theorem count_fintype_sum_replicate_eq_zero {ι β : Type*} [Fintype ι] [DecidableEq β]
    (c : ι → ℕ) (g : ι → β) (x : β) (hx : ∀ j : ι, g j ≠ x) :
    (∑ j : ι, Multiset.replicate (c j) (g j)).count x = 0 := by
  rw [multiset_count_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Multiset.count_replicate, ite_eq_right (hx j)]

/-- Convert a `BlockTypeMultiset k` into its row/column partitions and bounded contingency table. -/
noncomputable def blockTypeToContingency {k : ℕ} (m : BlockTypeMultiset k) :
    Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu :=
  let lam := Nat.Partition.ofSums k (m.1.map Prod.fst) m.2.2.1
  let mu := Nat.Partition.ofSums k (m.1.map Prod.snd) m.2.2.2
  have hrow_eq : ∀ i : distinctParts lam, lam.parts.count i.1 =
      m.1.count (i.1, 0) + ∑ j : distinctParts mu, m.1.count (i.1, j.1) := fun i => by
    rw [Nat.Partition.count_ofSums_of_ne_zero m.2.2.1 (pos_of_mem_distinctParts i.2).ne',
      count_fst_eq_count_zero_add_sum m.1 i.1 (distinctParts mu) (fun p hp _ hp2 =>
        (mem_distinctParts_iff mu).2 (Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨p, hp, rfl⟩, hp2⟩))
        (fun h => (pos_of_mem_distinctParts h).ne' rfl)]
    congr 1; exact (Finset.sum_coe_sort (distinctParts mu) fun j => m.1.count (i.1, j)).symm
  have hcol_eq : ∀ j : distinctParts mu, mu.parts.count j.1 =
      m.1.count (0, j.1) + ∑ i : distinctParts lam, m.1.count (i.1, j.1) := fun j => by
    rw [Nat.Partition.count_ofSums_of_ne_zero m.2.2.2 (pos_of_mem_distinctParts j.2).ne',
      count_snd_eq_count_zero_add_sum m.1 j.1 (distinctParts lam)
        (fun p hp _ hp1 => (mem_distinctParts_iff lam).2 (Multiset.mem_filter.2
          ⟨Multiset.mem_map.2 ⟨p, hp, rfl⟩, hp1⟩))
        (fun h => (pos_of_mem_distinctParts h).ne' rfl)]
    congr 1; exact (Finset.sum_coe_sort (distinctParts lam) fun i => m.1.count (i, j.1)).symm
  ⟨lam, mu, ⟨fun e => m.1.count (e.1.1, e.2.1),
    fun i => by have := hrow_eq i; dsimp only; omega,
    fun j => by have := hcol_eq j; dsimp only; omega⟩⟩

/-- Underlying multiset reconstructed from `(lam, mu, T)`. -/
def contingencyToBlockTypeMultiset {k : ℕ}
    (x : Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu) :
    Multiset (ℕ × ℕ) :=
  let lam := x.1; let mu := x.2.1; let T := x.2.2
  (∑ e : distinctParts lam × distinctParts mu, Multiset.replicate (T.entry e) (e.1.1, e.2.1)) +
  (∑ i : distinctParts lam,
    Multiset.replicate (lam.parts.count i.1 - ∑ j : distinctParts mu, T.entry (i, j)) (i.1, 0)) +
  (∑ j : distinctParts mu,
    Multiset.replicate (mu.parts.count j.1 - ∑ i : distinctParts lam, T.entry (i, j)) (0, j.1))

/-- Unfolding lemma for `contingencyToBlockTypeMultiset ⟨lam, mu, T⟩`. -/
theorem contingencyToBlockTypeMultiset_def {k : ℕ}
    (lam mu : Nat.Partition k) (T : BoundedContingencyTable lam mu) :
    contingencyToBlockTypeMultiset ⟨lam, mu, T⟩ =
      (∑ e : distinctParts lam × distinctParts mu, Multiset.replicate (T.entry e) (e.1.1, e.2.1)) +
      (∑ i : distinctParts lam, Multiset.replicate
        (lam.parts.count i.1 - ∑ j : distinctParts mu, T.entry (i, j)) (i.1, 0)) +
      (∑ j : distinctParts mu, Multiset.replicate
        (mu.parts.count j.1 - ∑ i : distinctParts lam, T.entry (i, j)) (0, j.1)) := rfl

/-- Every block-type pair occurring in `contingencyToBlockTypeMultiset x` is nonzero. -/
theorem contingencyToBlockTypeMultiset_ne_zero {k : ℕ}
    (x : Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu) :
    ∀ p ∈ contingencyToBlockTypeMultiset x, p ≠ (0, 0) := by
  intro p hp; dsimp [contingencyToBlockTypeMultiset] at hp
  simp only [Multiset.mem_add, multiset_mem_sum_iff, Finset.mem_univ, true_and,
    Multiset.mem_replicate] at hp
  rcases hp with (⟨e, _, hp⟩ | ⟨i, _, _, hp⟩) | ⟨j, _, _, hp⟩
  · subst hp; intro h; exact (pos_of_mem_distinctParts e.1.2).ne' (congrArg Prod.fst h)
  · subst hp; intro h; exact (pos_of_mem_distinctParts i.2).ne' (congrArg Prod.fst h)
  · subst hp; intro h; exact (pos_of_mem_distinctParts j.2).ne' (congrArg Prod.snd h)

private theorem contingencyToBlockTypeMultiset_filter_fst {k : ℕ}
    (x : Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu) :
    ((contingencyToBlockTypeMultiset x).map Prod.fst).filter (· ≠ 0) = x.1.parts := by
  rcases x with ⟨lam, mu, T⟩; rw [Multiset.ext]; intro a
  by_cases ha0 : a = 0
  · subst ha0; rw [Multiset.count_filter_of_neg (p := (· ≠ 0)) (fun h => h rfl)]
    exact (Multiset.count_eq_zero.2 fun h => (lam.parts_pos h).ne' rfl).symm
  · rw [Multiset.count_filter_of_pos (p := (· ≠ 0)) ha0, contingencyToBlockTypeMultiset_def,
      Multiset.map_add, Multiset.map_add, Multiset.count_add, Multiset.count_add,
      map_fintype_sum_replicate, map_fintype_sum_replicate, map_fintype_sum_replicate,
      count_fintype_sum_replicate_eq_zero _ (fun _ : distinctParts mu => 0) a
        (fun _ => Ne.symm ha0), add_zero]
    by_cases ha : a ∈ distinctParts lam
    · have h1 : (∑ e : distinctParts lam × distinctParts mu,
          Multiset.replicate (T.entry e) e.1.1).count a =
          ∑ j : distinctParts mu, T.entry (⟨a, ha⟩, j) := by
        rw [multiset_count_sum, Fintype.sum_prod_type, Finset.sum_eq_single ⟨a, ha⟩]
        · exact Finset.sum_congr rfl fun j _ => by simp
        · exact fun i _ hne => Finset.sum_eq_zero fun j _ => by
            rw [Multiset.count_replicate, ite_eq_right (Subtype.coe_ne_coe.2 hne)]
        · exact fun hm => False.elim (hm (Finset.mem_univ _))
      have h2 := count_fintype_sum_replicate_eq
        (fun i : distinctParts lam => lam.parts.count i.1 - ∑ j : distinctParts mu, T.entry (i, j))
        (fun i : distinctParts lam => i.1) Subtype.val_injective ⟨a, ha⟩
      have hle : ∑ j : distinctParts mu, T.entry (⟨a, ha⟩, j) ≤ lam.parts.count a :=
        T.row_sum_le ⟨a, ha⟩
      dsimp only at h2
      change (∑ e : distinctParts lam × distinctParts mu,
        Multiset.replicate (T.entry e) e.1.1).count a +
        (∑ i : distinctParts lam, Multiset.replicate
          (lam.parts.count i.1 - ∑ j : distinctParts mu, T.entry (i, j)) i.1).count a =
        lam.parts.count a
      rw [h1, h2]; omega
    · rw [count_fintype_sum_replicate_eq_zero _ (fun e : distinctParts lam × distinctParts mu =>
            e.1.1) a (fun e h => ha (h ▸ e.1.2)), count_fintype_sum_replicate_eq_zero _
            (fun i : distinctParts lam => i.1) a (fun i h => ha (h ▸ i.2)),
          Multiset.count_eq_zero.2 (by rwa [← mem_distinctParts_iff])]

private theorem contingencyToBlockTypeMultiset_filter_snd {k : ℕ}
    (x : Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu) :
    ((contingencyToBlockTypeMultiset x).map Prod.snd).filter (· ≠ 0) = x.2.1.parts := by
  rcases x with ⟨lam, mu, T⟩; rw [Multiset.ext]; intro b
  by_cases hb0 : b = 0
  · subst hb0; rw [Multiset.count_filter_of_neg (p := (· ≠ 0)) (fun h => h rfl)]
    exact (Multiset.count_eq_zero.2 fun h => (mu.parts_pos h).ne' rfl).symm
  · rw [Multiset.count_filter_of_pos (p := (· ≠ 0)) hb0, contingencyToBlockTypeMultiset_def,
      Multiset.map_add, Multiset.map_add, Multiset.count_add, Multiset.count_add,
      map_fintype_sum_replicate, map_fintype_sum_replicate, map_fintype_sum_replicate,
      count_fintype_sum_replicate_eq_zero _ (fun _ : distinctParts lam => 0) b
        (fun _ => Ne.symm hb0), add_zero]
    by_cases hb : b ∈ distinctParts mu
    · have h1 : (∑ e : distinctParts lam × distinctParts mu,
          Multiset.replicate (T.entry e) e.2.1).count b =
          ∑ i : distinctParts lam, T.entry (i, ⟨b, hb⟩) := by
        rw [multiset_count_sum, Fintype.sum_prod_type, Finset.sum_comm,
          Finset.sum_eq_single ⟨b, hb⟩]
        · exact Finset.sum_congr rfl fun i _ => by simp
        · exact fun j _ hne => Finset.sum_eq_zero fun i _ => by
            rw [Multiset.count_replicate, ite_eq_right (Subtype.coe_ne_coe.2 hne)]
        · exact fun hm => False.elim (hm (Finset.mem_univ _))
      have h2 := count_fintype_sum_replicate_eq
        (fun j : distinctParts mu => mu.parts.count j.1 - ∑ i : distinctParts lam, T.entry (i, j))
        (fun j : distinctParts mu => j.1) Subtype.val_injective ⟨b, hb⟩
      have hle : ∑ i : distinctParts lam, T.entry (i, ⟨b, hb⟩) ≤ mu.parts.count b :=
        T.col_sum_le ⟨b, hb⟩
      dsimp only at h2
      change (∑ e : distinctParts lam × distinctParts mu,
        Multiset.replicate (T.entry e) e.2.1).count b +
        (∑ j : distinctParts mu, Multiset.replicate
          (mu.parts.count j.1 - ∑ i : distinctParts lam, T.entry (i, j)) j.1).count b =
        mu.parts.count b
      rw [h1, h2]; omega
    · rw [count_fintype_sum_replicate_eq_zero _ (fun e : distinctParts lam × distinctParts mu =>
            e.2.1) b (fun e h => hb (h ▸ e.2.2)), count_fintype_sum_replicate_eq_zero _
            (fun j : distinctParts mu => j.1) b (fun j h => hb (h ▸ j.2)),
          Multiset.count_eq_zero.2 (by rwa [← mem_distinctParts_iff])]

private theorem sum_filter_ne_zero_eq (s : Multiset ℕ) : (s.filter (· ≠ 0)).sum = s.sum := by
  have h := congrArg Multiset.sum (Multiset.filter_add_not (· = 0) s)
  rw [Multiset.sum_add, Multiset.sum_eq_zero_iff.2 (fun x hx => (Multiset.mem_filter.1 hx).2),
    zero_add, Multiset.filter_congr fun _ _ => Iff.rfl] at h; exact h

/-- Reconstruct a `BlockTypeMultiset k` from partitions `(lam, mu)` and a contingency table. -/
def contingencyToBlockType {k : ℕ}
    (x : Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu) :
    BlockTypeMultiset k :=
  ⟨contingencyToBlockTypeMultiset x, contingencyToBlockTypeMultiset_ne_zero x,
    by rw [← sum_filter_ne_zero_eq, contingencyToBlockTypeMultiset_filter_fst, x.1.parts_sum],
    by rw [← sum_filter_ne_zero_eq, contingencyToBlockTypeMultiset_filter_snd, x.2.1.parts_sum]⟩

private theorem sigma_contingency_ext {k : ℕ}
    {lam₁ lam₂ : Nat.Partition k} {mu₁ mu₂ : Nat.Partition k}
    {T₁ : BoundedContingencyTable lam₁ mu₁} {T₂ : BoundedContingencyTable lam₂ mu₂}
    (hlam : lam₁ = lam₂) (hmu : mu₁ = mu₂)
    (hentry : ∀ (i j : ℕ) (hi₁ : i ∈ distinctParts lam₁) (hj₁ : j ∈ distinctParts mu₁)
      (hi₂ : i ∈ distinctParts lam₂) (hj₂ : j ∈ distinctParts mu₂),
      T₁.entry (⟨i, hi₁⟩, ⟨j, hj₁⟩) = T₂.entry (⟨i, hi₂⟩, ⟨j, hj₂⟩)) :
    (⟨lam₁, ⟨mu₁, T₁⟩⟩ : Σ lam : Nat.Partition k, Σ mu : Nat.Partition k,
      BoundedContingencyTable lam mu) = ⟨lam₂, ⟨mu₂, T₂⟩⟩ := by
  subst hlam; subst hmu; congr 1; congr 1; ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; exact hentry i j hi hj hi hj

/-- Explicit bijection between `BlockTypeMultiset k` and pairs of partitions of `k` equipped with
a `BoundedContingencyTable lam mu`. -/
noncomputable def blockTypeMultisetEquivContingency (k : ℕ) :
    BlockTypeMultiset k ≃
      Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu where
  toFun := blockTypeToContingency
  invFun := contingencyToBlockType
  left_inv m := by
    apply Subtype.ext; rw [Multiset.ext]; rintro ⟨a, b⟩
    change (contingencyToBlockTypeMultiset (blockTypeToContingency m)).count (a, b) =
      m.1.count (a, b)
    let x := blockTypeToContingency m
    rw [show contingencyToBlockTypeMultiset (blockTypeToContingency m) =
        contingencyToBlockTypeMultiset ⟨x.1, x.2.1, x.2.2⟩ from rfl,
      contingencyToBlockTypeMultiset_def, Multiset.count_add, Multiset.count_add]
    let g1 : distinctParts x.1 × distinctParts x.2.1 → ℕ × ℕ := fun e => (e.1.1, e.2.1)
    let g2 : distinctParts x.1 → ℕ × ℕ := fun i => (i.1, 0)
    let g3 : distinctParts x.2.1 → ℕ × ℕ := fun j => (0, j.1)
    by_cases ha0 : a = 0
    · subst ha0
      rw [count_fintype_sum_replicate_eq_zero _ g1 (0, b) (fun e h =>
            (pos_of_mem_distinctParts e.1.2).ne' (congrArg Prod.fst h)),
          count_fintype_sum_replicate_eq_zero _ g2 (0, b) (fun i h =>
            (pos_of_mem_distinctParts i.2).ne' (congrArg Prod.fst h)), zero_add, zero_add]
      by_cases hb0 : b = 0
      · subst hb0; rw [count_fintype_sum_replicate_eq_zero _ g3 (0, 0)
          (fun j h => (pos_of_mem_distinctParts j.2).ne' (congrArg Prod.snd h))]
        exact (Multiset.count_eq_zero.2 fun h => m.2.1 (0, 0) h rfl).symm
      · by_cases hb : b ∈ distinctParts x.2.1
        · rw [count_fintype_sum_replicate_eq _ g3 (fun _ _ h => Subtype.ext (Prod.mk.inj h).2)
              ⟨b, hb⟩]
          dsimp only
          rw [show x.2.1.parts.count b = (m.1.map Prod.snd).count b from
              Nat.Partition.count_ofSums_of_ne_zero m.2.2.2 hb0,
            count_snd_eq_count_zero_add_sum m.1 b (distinctParts x.1) (fun q hq _ hq1 =>
              (mem_distinctParts_iff x.1).2 (Multiset.mem_filter.2
                ⟨Multiset.mem_map.2 ⟨q, hq, rfl⟩, hq1⟩))
              (fun h => (pos_of_mem_distinctParts h).ne' rfl),
            (Finset.sum_coe_sort (distinctParts x.1) fun u => m.1.count (u, b)).symm]
          dsimp only [x, blockTypeToContingency]; omega
        · rw [count_fintype_sum_replicate_eq_zero _ g3 (0, b) (fun j h =>
            hb ((Prod.mk.inj h).2 ▸ j.2))]
          exact (Multiset.count_eq_zero.2 fun hm => hb ((mem_distinctParts_iff x.2.1).2
            (Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨(0, b), hm, rfl⟩, hb0⟩))).symm
    · by_cases hb0 : b = 0
      · subst hb0
        rw [count_fintype_sum_replicate_eq_zero _ g1 (a, 0) (fun e h =>
              (pos_of_mem_distinctParts e.2.2).ne' (congrArg Prod.snd h)),
            count_fintype_sum_replicate_eq_zero _ g3 (a, 0) (fun j h =>
              (pos_of_mem_distinctParts j.2).ne' (congrArg Prod.snd h)), zero_add, add_zero]
        by_cases ha : a ∈ distinctParts x.1
        · rw [count_fintype_sum_replicate_eq _ g2 (fun _ _ h => Subtype.ext (Prod.mk.inj h).1)
              ⟨a, ha⟩]
          dsimp only
          rw [show x.1.parts.count a = (m.1.map Prod.fst).count a from
              Nat.Partition.count_ofSums_of_ne_zero m.2.2.1 ha0,
            count_fst_eq_count_zero_add_sum m.1 a (distinctParts x.2.1) (fun q hq _ hq2 =>
              (mem_distinctParts_iff x.2.1).2 (Multiset.mem_filter.2
                ⟨Multiset.mem_map.2 ⟨q, hq, rfl⟩, hq2⟩))
              (fun h => (pos_of_mem_distinctParts h).ne' rfl),
            (Finset.sum_coe_sort (distinctParts x.2.1) fun v => m.1.count (a, v)).symm]
          dsimp only [x, blockTypeToContingency]; omega
        · rw [count_fintype_sum_replicate_eq_zero _ g2 (a, 0) (fun i h =>
            ha ((Prod.mk.inj h).1 ▸ i.2))]
          exact (Multiset.count_eq_zero.2 fun hm => ha ((mem_distinctParts_iff x.1).2
            (Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨(a, 0), hm, rfl⟩, ha0⟩))).symm
      · rw [count_fintype_sum_replicate_eq_zero _ g2 (a, b) (fun _ h => hb0 (Prod.mk.inj h).2.symm),
            count_fintype_sum_replicate_eq_zero _ g3 (a, b) (fun _ h => ha0 (Prod.mk.inj h).1.symm),
            add_zero, add_zero]
        by_cases hmem : a ∈ distinctParts x.1 ∧ b ∈ distinctParts x.2.1
        · exact count_fintype_sum_replicate_eq _ g1 (fun _ _ h =>
            Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
            (⟨a, hmem.1⟩, ⟨b, hmem.2⟩)
        · rw [count_fintype_sum_replicate_eq_zero _ g1 (a, b) fun e h =>
            hmem ⟨(Prod.mk.inj h).1 ▸ e.1.2, (Prod.mk.inj h).2 ▸ e.2.2⟩]
          exact (Multiset.count_eq_zero.2 fun hm => hmem
            ⟨(mem_distinctParts_iff x.1).2 (Multiset.mem_filter.2
              ⟨Multiset.mem_map.2 ⟨(a, b), hm, rfl⟩, ha0⟩),
             (mem_distinctParts_iff x.2.1).2 (Multiset.mem_filter.2
              ⟨Multiset.mem_map.2 ⟨(a, b), hm, rfl⟩, hb0⟩)⟩).symm
  right_inv x := by
    rcases x with ⟨lam, mu, T⟩
    refine sigma_contingency_ext
      (Nat.Partition.ext (contingencyToBlockTypeMultiset_filter_fst ⟨lam, mu, T⟩))
      (Nat.Partition.ext (contingencyToBlockTypeMultiset_filter_snd ⟨lam, mu, T⟩))
      fun i j _ _ hi₂ hj₂ => ?_
    change (contingencyToBlockTypeMultiset ⟨lam, mu, T⟩).count (i, j) = T.entry (⟨i, hi₂⟩, ⟨j, hj₂⟩)
    rw [contingencyToBlockTypeMultiset_def, Multiset.count_add, Multiset.count_add,
      count_fintype_sum_replicate_eq_zero _ (fun i' : distinctParts lam => (i'.1, 0)) (i, j)
        (fun _ h => (pos_of_mem_distinctParts hj₂).ne' (Prod.mk.inj h).2.symm),
      count_fintype_sum_replicate_eq_zero _ (fun j' : distinctParts mu => (0, j'.1)) (i, j)
        (fun _ h => (pos_of_mem_distinctParts hi₂).ne' (Prod.mk.inj h).1.symm), add_zero, add_zero]
    exact count_fintype_sum_replicate_eq _ (fun e : distinctParts lam × distinctParts mu =>
      (e.1.1, e.2.1)) (fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1)
        (Subtype.ext (Prod.mk.inj h).2)) (⟨i, hi₂⟩, ⟨j, hj₂⟩)

/-- Forward evaluation of `blockTypeMultisetEquivContingency k` returns
`blockTypeToContingency`. -/
@[simp]
theorem blockTypeMultisetEquivContingency_apply {k : ℕ} (m : BlockTypeMultiset k) :
    blockTypeMultisetEquivContingency k m = blockTypeToContingency m :=
  rfl

/-- Inverse evaluation of `blockTypeMultisetEquivContingency k` returns
`contingencyToBlockType`. -/
@[simp]
theorem blockTypeMultisetEquivContingency_symm_apply {k : ℕ}
    (x : Σ lam : Nat.Partition k, Σ mu : Nat.Partition k, BoundedContingencyTable lam mu) :
    (blockTypeMultisetEquivContingency k).symm x = contingencyToBlockType x :=
  rfl

/-- Sharp general dimension formula for all `k : ℕ` with `2 * k ≤ n`: the dimension of
`End_{S_n}(V^{⊠ k})` equals the number of bounded integer contingency tables summed over all
pairs of partitions `(λ, μ)` of `k`. -/
theorem finrank_centralizerAlg_eq_sum_contingency {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n k : ℕ} (v : Module.Basis (Fin n) ℂ V) (hn : 2 * k ≤ n) :
    Module.finrank ℂ (centralizerAlg v k) =
      ∑ lam : Nat.Partition k, ∑ mu : Nat.Partition k,
        Fintype.card (BoundedContingencyTable lam mu) := by
  rw [finrank_centralizerAlg_eq_card_diagramOrbit v hn,
    Fintype.card_congr (diagramOrbitEquivBlockType k),
    Fintype.card_congr (blockTypeMultisetEquivContingency k), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun lam _ => Fintype.card_sigma

/-- All lists of length `cs.length` bounded entrywise by `cs` with sum `≤ r`. -/
def boundedSubvecs : ℕ → List ℕ → List (List ℕ)
  | _, [] => [[]]
  | r, c :: cs =>
    (List.range (min r c + 1)).flatMap fun a => (boundedSubvecs (r - a) cs).map (a :: ·)

private theorem boundedSubvecs_spec (r : ℕ) (cs row : List ℕ) :
    row ∈ boundedSubvecs r cs ↔
      row.length = cs.length ∧ row.sum ≤ r ∧ List.Forall₂ (· ≤ ·) row cs := by
  induction cs generalizing r row with
  | nil => simp only [boundedSubvecs, List.mem_singleton]
           exact ⟨by rintro rfl; simp, fun h => List.length_eq_zero_iff.1 h.1⟩
  | cons c cs ih =>
    simp only [boundedSubvecs, List.mem_flatMap, List.mem_range, List.mem_map]; constructor
    · rintro ⟨a, ha, xs, hxs, rfl⟩; obtain ⟨hl, hs, hle⟩ := (ih (r - a) xs).1 hxs
      exact ⟨by simp [hl], by simp [List.sum_cons]; omega, List.forall₂_cons.2 ⟨by omega, hle⟩⟩
    · rintro ⟨hl, hs, hle⟩; cases row with
      | nil => simp at hl
      | cons a xs =>
        have hfa := List.forall₂_cons.1 hle
        simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hl hs
        exact ⟨a, by omega, xs, (ih (r - a) xs).2 ⟨hl, by omega, hfa.2⟩, rfl⟩

private theorem boundedSubvecs_nodup (r : ℕ) (cs : List ℕ) : (boundedSubvecs r cs).Nodup := by
  induction cs generalizing r with
  | nil => simp [boundedSubvecs]
  | cons c cs ih =>
    rw [boundedSubvecs, List.nodup_flatMap]
    refine ⟨fun a _ => (ih (r - a)).map fun _ _ h => (List.cons.inj h).2, ?_⟩
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx₁; obtain ⟨_, _, heq⟩ := List.mem_map.1 hx₂
    simp only [List.getElem_range] at heq; exact Nat.ne_of_lt hij (List.cons.inj heq).1.symm

private abbrev BoundedSubvec (r : ℕ) (cs : List ℕ) : Type :=
  {row : List ℕ // row.length = cs.length ∧ row.sum ≤ r ∧ List.Forall₂ (· ≤ ·) row cs}

private instance instFintypeBoundedSubvec (r : ℕ) (cs : List ℕ) : Fintype (BoundedSubvec r cs) where
  elems := (⟨Multiset.ofList ((boundedSubvecs r cs).pmap
      (fun row h => (⟨row, (boundedSubvecs_spec r cs row).1 h⟩ : BoundedSubvec r cs))
      (fun _ h => h)),
    Multiset.coe_nodup.2 (List.Nodup.of_map Subtype.val (by
      rw [List.map_pmap]; simp [boundedSubvecs_nodup]))⟩ : Finset (BoundedSubvec r cs))
  complete x := by
    rw [Finset.mem_mk, Multiset.mem_coe, List.mem_pmap]
    exact ⟨x.1, (boundedSubvecs_spec r cs x.1).2 x.2, Subtype.ext rfl⟩

private theorem sum_boundedSubvec (r : ℕ) (cs : List ℕ) (F : List ℕ → ℕ) :
    (∑ g : BoundedSubvec r cs, F g.1) = ((boundedSubvecs r cs).map F).sum := by
  change (Multiset.map (fun g : BoundedSubvec r cs => F g.1)
    (Multiset.ofList ((boundedSubvecs r cs).pmap _ _))).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_pmap]; simp

private def BoundedTable {r c : ℕ} (rs : Fin r → ℕ) (cs : Fin c → ℕ) : Type :=
  {f : Fin r → Fin c → ℕ // (∀ i, ∑ j, f i j ≤ rs i) ∧ (∀ j, ∑ i, f i j ≤ cs j)}

private theorem list_sum_ofFn {m : ℕ} (g : Fin m → ℕ) : (List.ofFn g).sum = ∑ j, g j := by
  rw [← Fin.sum_univ_getElem (List.ofFn g)]
  exact Fintype.sum_equiv (finCongr (List.length_ofFn (f := g))) _ g
    fun i => by simp only [finCongr_apply, List.getElem_ofFn]; rfl

private def subVecGet {r c : ℕ} {cs : Fin c → ℕ} (g : BoundedSubvec r (List.ofFn cs))
    (j : Fin c) : ℕ := g.1[j.1]'(by rw [g.2.1, List.length_ofFn]; exact j.2)

private theorem boundedTable_heq {r c : ℕ} {rs : Fin r → ℕ} {cs₁ cs₂ : Fin c → ℕ}
    (hcs : cs₁ = cs₂) {t₁ : BoundedTable rs cs₁} {t₂ : BoundedTable rs cs₂}
    (ht : t₁.1 = t₂.1) : HEq t₁ t₂ := by subst hcs; exact heq_of_eq (Subtype.ext ht)

private def boundedTableSuccEquiv {r c : ℕ} (rs : Fin (r + 1) → ℕ) (cs : Fin c → ℕ) :
    BoundedTable rs cs ≃ Σ g : BoundedSubvec (rs 0) (List.ofFn cs),
      BoundedTable (fun i : Fin r => rs i.succ) (fun j => cs j - subVecGet g j) where
  toFun f := ⟨⟨List.ofFn (f.1 0), by simp, by rw [list_sum_ofFn]; exact f.2.1 0,
      List.forall₂_iff_get.2 ⟨by simp, fun j _ h2 => by
        have hs : f.1 0 ⟨j, by simpa using h2⟩ ≤
            ∑ i : Fin (r + 1), f.1 i ⟨j, by simpa using h2⟩ :=
          Finset.single_le_sum (f := fun i : Fin (r + 1) => f.1 i ⟨j, by simpa using h2⟩)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        simpa using hs.trans (f.2.2 ⟨j, by simpa using h2⟩)⟩⟩,
    ⟨fun i j => f.1 i.succ j, fun i => f.2.1 i.succ, fun j => by
      have h := f.2.2 j; rw [Fin.sum_univ_succ] at h
      dsimp only; simp only [subVecGet, List.getElem_ofFn, Fin.eta]; omega⟩⟩
  invFun p := ⟨Fin.cases (subVecGet p.1) p.2.1,
    Fin.cases (by
      have hof : List.ofFn (subVecGet p.1) = p.1.1 :=
        List.ext_getElem (by simp [p.1.2.1]) fun i _ _ => by simp [subVecGet]
      have hs := p.1.2.2.1; rw [← hof, list_sum_ofFn] at hs
      simpa only [Fin.cases_zero] using hs) p.2.2.1,
    fun j => by
      have hj : subVecGet p.1 j ≤ cs j := by
        have h := (List.forall₂_iff_get.1 p.1.2.2.2).2 j.1
          (by rw [p.1.2.1, List.length_ofFn]; exact j.2) (by simp)
        simpa [subVecGet] using h
      have ht := p.2.2.2 j; dsimp only at ht
      rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]; omega⟩
  left_inv f := Subtype.ext (funext fun i => by
    induction i using Fin.cases with | zero => ext j; simp [subVecGet] | succ => rfl)
  right_inv p := by
    rcases p with ⟨g, t⟩
    exact Sigma.ext (Subtype.ext (List.ext_getElem (by simp [g.2.1])
        fun i _ _ => by simp [subVecGet]))
      (boundedTable_heq (funext fun j => by simp [subVecGet]) rfl)

/-- Recursive contingency-table counter over row capacities `rs` and column capacities `cs`. -/
def countContingencyRows : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | r :: rs, cs =>
    ((boundedSubvecs r cs).map fun row => countContingencyRows rs (List.zipWith (· - ·) cs row)).sum

private theorem finite_and_natCard_boundedTable : ∀ (r c : ℕ) (rs : Fin r → ℕ) (cs : Fin c → ℕ),
    Finite (BoundedTable rs cs) ∧
      Nat.card (BoundedTable rs cs) = countContingencyRows (List.ofFn rs) (List.ofFn cs)
  | 0, c, rs, cs => by
    let e : BoundedTable rs cs ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩,
       fun f => Subtype.ext (funext fun i => Fin.elim0 i), fun _ => rfl⟩
    exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e]; simp [countContingencyRows]⟩
  | r + 1, c, rs, cs => by
    have ih := finite_and_natCard_boundedTable r c (fun i => rs i.succ)
    let e := boundedTableSuccEquiv rs cs
    have hfib : ∀ g : BoundedSubvec (rs 0) (List.ofFn cs),
        Finite (BoundedTable (fun i : Fin r => rs i.succ) (fun j => cs j - subVecGet g j)) ∧
        Nat.card (BoundedTable (fun i : Fin r => rs i.succ) (fun j => cs j - subVecGet g j)) =
          countContingencyRows (List.ofFn fun i : Fin r => rs i.succ)
            (List.zipWith (· - ·) (List.ofFn cs) g.1) := fun g =>
      ⟨(ih _).1, (List.ext_getElem (by simp [g.2.1]) fun j _ _ => by
        simp [subVecGet] : List.ofFn (fun j => cs j - subVecGet g j) =
          List.zipWith (· - ·) (List.ofFn cs) g.1) ▸ (ih _).2⟩
    have hfin : ∀ g, Finite (BoundedTable (fun i : Fin r => rs i.succ)
        (fun j => cs j - subVecGet g j)) := fun g => (hfib g).1
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, @Nat.card_sigma _ _ _ hfin,
      show List.ofFn rs = rs 0 :: List.ofFn (fun i : Fin r => rs i.succ) from
        List.ext_getElem (by simp) fun i _ _ => by cases i <;> simp,
      countContingencyRows, ← sum_boundedSubvec]
    exact Finset.sum_congr rfl fun g _ => (hfib g).2

private def dedupEquiv {k : ℕ} {l : List ℕ} (hl : l ∈ enumPartitionListsFuel (2 * k) k k) :
    Fin l.dedup.length ≃ distinctParts (toPartition k l) :=
  let hd : distinctParts (toPartition k l) = l.dedup.toFinset := by
    rw [distinctParts, toPartition_parts_of_mem hl]; ext; simp
  ⟨fun i => ⟨l.dedup[i.1], hd.symm ▸ List.mem_toFinset.2 (List.getElem_mem i.2)⟩,
   fun a => ⟨l.dedup.idxOf a.1, List.idxOf_lt_length_of_mem (List.mem_toFinset.1 (hd ▸ a.2))⟩,
   fun i => Fin.ext (List.Nodup.idxOf_getElem (List.nodup_dedup l) i.1 i.2),
   fun a => Subtype.ext (List.getElem_idxOf
     (List.idxOf_lt_length_of_mem (List.mem_toFinset.1 (hd ▸ a.2))))⟩

private theorem card_boundedContingencyTable_eq_rows {k : ℕ} {l₁ l₂ : List ℕ}
    (hl₁ : l₁ ∈ enumPartitionListsFuel (2 * k) k k)
    (hl₂ : l₂ ∈ enumPartitionListsFuel (2 * k) k k) :
    Fintype.card (BoundedContingencyTable (toPartition k l₁) (toPartition k l₂)) =
      countContingencyRows (l₁.dedup.map l₁.count) (l₂.dedup.map l₂.count) := by
  let p₁ := toPartition k l₁; let p₂ := toPartition k l₂
  have hp₁ : p₁.parts = (l₁ : Multiset ℕ) := toPartition_parts_of_mem hl₁
  have hp₂ : p₂.parts = (l₂ : Multiset ℕ) := toPartition_parts_of_mem hl₂
  let e₁ := dedupEquiv hl₁; let e₂ := dedupEquiv hl₂
  let rs : Fin l₁.dedup.length → ℕ := fun i => l₁.count l₁.dedup[i.1]
  let cs : Fin l₂.dedup.length → ℕ := fun j => l₂.count l₂.dedup[j.1]
  let eqv : BoundedContingencyTable p₁ p₂ ≃ BoundedTable rs cs :=
    ⟨fun T => ⟨fun i j => T.entry (e₁ i, e₂ j),
      fun i => by rw [show ∑ j, T.entry (e₁ i, e₂ j) = ∑ b, T.entry (e₁ i, b) from
                    Equiv.sum_comp e₂ fun b => T.entry (e₁ i, b)]
                  simpa [rs, e₁, dedupEquiv, hp₁, Multiset.coe_count] using T.row_sum_le (e₁ i),
      fun j => by rw [show ∑ i, T.entry (e₁ i, e₂ j) = ∑ a, T.entry (a, e₂ j) from
                    Equiv.sum_comp e₁ fun a => T.entry (a, e₂ j)]
                  simpa [cs, e₂, dedupEquiv, hp₂, Multiset.coe_count] using T.col_sum_le (e₂ j)⟩,
     fun T => ⟨fun p => T.1 (e₁.symm p.1) (e₂.symm p.2),
      fun a => by rw [show ∑ j, T.1 (e₁.symm a) (e₂.symm j) = ∑ j, T.1 (e₁.symm a) j from
                    Equiv.sum_comp e₂.symm fun j => T.1 (e₁.symm a) j]
                  simpa [rs, e₁, dedupEquiv, hp₁, Multiset.coe_count] using T.2.1 (e₁.symm a),
      fun b => by rw [show ∑ i, T.1 (e₁.symm i) (e₂.symm b) = ∑ i, T.1 i (e₂.symm b) from
                    Equiv.sum_comp e₁.symm fun i => T.1 i (e₂.symm b)]
                  simpa [cs, e₂, dedupEquiv, hp₂, Multiset.coe_count] using T.2.2 (e₂.symm b)⟩,
     fun _ => by ext ⟨a, b⟩; simp, fun _ => Subtype.ext (funext fun _ => funext fun _ => by simp)⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_congr eqv, (finite_and_natCard_boundedTable _ _ rs cs).2,
    show List.ofFn rs = l₁.dedup.map l₁.count from List.ext_getElem (by simp) fun i _ _ => by
      simp [rs],
    show List.ofFn cs = l₂.dedup.map l₂.count from List.ext_getElem (by simp) fun j _ _ => by
      simp [cs]]

/-- Fast computable evaluation of the contingency-table dimension formula. -/
def contingencyFormulaFast (k : ℕ) : ℕ :=
  let ps := enumPartitionListsFuel (2 * k) k k
  (ps.map fun l₁ => (ps.map fun l₂ =>
    countContingencyRows (l₁.dedup.map l₁.count) (l₂.dedup.map l₂.count)).sum).sum

private theorem sum_contingency_eq_fast (k : ℕ) :
    (∑ lam : Nat.Partition k, ∑ mu : Nat.Partition k,
      Fintype.card (BoundedContingencyTable lam mu)) = contingencyFormulaFast k := by
  rw [sum_partition_eq_list]; dsimp [contingencyFormulaFast]; congr 1
  refine List.map_congr_left fun l₁ hl₁ => ?_; dsimp [Function.comp_def]
  rw [sum_partition_eq_list]; congr 1
  exact List.map_congr_left fun l₂ hl₂ => card_boundedContingencyTable_eq_rows hl₁ hl₂

/-- Orbit count for `k = 4`: `|SP(4, 4') / \wasylozenge| = 109`. -/
theorem card_diagramOrbit_four : Fintype.card (DiagramOrbit 4) = 109 := by
  rw [Fintype.card_congr (diagramOrbitEquivBlockType 4),
    Fintype.card_congr (blockTypeMultisetEquivContingency 4), Fintype.card_sigma,
    Finset.sum_congr rfl (fun lam _ => Fintype.card_sigma), sum_contingency_eq_fast 4]
  decide

/-- Dimension evaluation for `k = 0` (`2 * 0 ≤ n`): `dim End_{S_n}(V^{⊠ 0}) = 1`. -/
theorem finrank_centralizerAlg_k0 {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hn : 2 * 0 ≤ n) : Module.finrank ℂ (centralizerAlg v 0) = 1 :=
  (finrank_centralizerAlg_eq_card_diagramOrbit v hn).trans card_diagramOrbit_zero

/-- Dimension evaluation for `k = 1` (`2 * 1 ≤ n`): `dim End_{S_n}(V^{⊠ 1}) = 2`. -/
theorem finrank_centralizerAlg_k1 {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hn : 2 * 1 ≤ n) : Module.finrank ℂ (centralizerAlg v 1) = 2 :=
  (finrank_centralizerAlg_eq_card_diagramOrbit v hn).trans card_diagramOrbit_one

/-- Dimension evaluation for `k = 2` (`2 * 2 ≤ n`): `dim End_{S_n}(V^{⊠ 2}) = 9`. -/
theorem finrank_centralizerAlg_k2 {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hn : 2 * 2 ≤ n) : Module.finrank ℂ (centralizerAlg v 2) = 9 :=
  (finrank_centralizerAlg_eq_card_diagramOrbit v hn).trans card_diagramOrbit_two

/-- Dimension evaluation for `k = 3` (`2 * 3 ≤ n`): `dim End_{S_n}(V^{⊠ 3}) = 31`. -/
theorem finrank_centralizerAlg_k3 {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hn : 2 * 3 ≤ n) : Module.finrank ℂ (centralizerAlg v 3) = 31 :=
  (finrank_centralizerAlg_eq_card_diagramOrbit v hn).trans card_diagramOrbit_three

/-- Dimension evaluation for `k = 4` (`2 * 4 ≤ n`): `dim End_{S_n}(V^{⊠ 4}) = 109`. -/
theorem finrank_centralizerAlg_k4 {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hn : 2 * 4 ≤ n) :
    Module.finrank ℂ (centralizerAlg v 4) = 109 :=
  (finrank_centralizerAlg_eq_card_diagramOrbit v hn).trans card_diagramOrbit_four

/-- Concrete intended-domain non-vacuity witness at `k = 3, n = 6` (`V = Fin 6 → ℂ`):
the hypotheses `0 < k` and `2 * k ≤ n` are inhabited, `centralizerAlg v 3` contains distinct
nonzero orbit-sum elements, and `Module.finrank ℂ (centralizerAlg v 3) = 31`. -/
theorem intended_domain_witness_k3_n6 :
    let V := Fin 6 → ℂ; let v : Module.Basis (Fin 6) ℂ V := Pi.basisFun ℂ (Fin 6)
    let p111 : BoundedPartition 3 6 := BoundedPartition.ofList [1, 1, 1] (by decide) (by decide)
    let p211 : BoundedPartition 3 6 := BoundedPartition.ofList [2, 1, 1] (by decide) (by decide)
    0 < (3 : ℕ) ∧ 2 * 3 ≤ 6 ∧ orbitSum v 3 p111 p111 ∈ centralizerAlg v 3 ∧
      orbitSum v 3 p211 p111 ∈ centralizerAlg v 3 ∧ orbitSum v 3 p111 p111 ≠ 0 ∧
      orbitSum v 3 p111 p111 ≠ orbitSum v 3 p211 p111 ∧
      Module.finrank ℂ (centralizerAlg v 3) = 31 := by
  intro V v p111 p211
  have hent1 : endMatrix v 3 (orbitSum v 3 p111 p111) p111 p111 = 1 := by
    rw [endMatrix_orbitSum, ite_eq_left ((pairSim_equivalence 3 6).refl (p111, p111))]
  have hnsim : ¬pairSim 3 6 (p211, p111) (p111, p111) := fun hsim => by
    rw [pairSim_iff_orbitMultisetPos_eq] at hsim
    have hcnt := congrArg (fun m : Multiset (ℕ × ℕ) => m.count (3, 3)) hsim
    have hp111 : ∀ i : Fin 6, p111.partMultFin i = ([1, 1, 1] : List ℕ).count (i.1 + 1) :=
      BoundedPartition.ofList_partMultFin [1, 1, 1] (by decide) (by decide)
    have hp211 : ∀ i : Fin 6, p211.partMultFin i = ([2, 1, 1] : List ℕ).count (i.1 + 1) :=
      BoundedPartition.ofList_partMultFin [2, 1, 1] (by decide) (by decide)
    have hL : (orbitMultisetPos (p211, p111)).count (3, 3) = 0 := by
      rw [orbitMultisetPos_eq_filter, Multiset.count_filter_of_pos (p := (· ≠ (0, 0))) (by decide),
        orbitMultiset_eq_coe_ofFn, Sym.coe_ofFn, Multiset.coe_count]; simp only [hp111, hp211]
      decide
    have hR : (orbitMultisetPos (p111, p111)).count (3, 3) = 1 := by
      rw [orbitMultisetPos_eq_filter, Multiset.count_filter_of_pos (p := (· ≠ (0, 0))) (by decide),
        orbitMultiset_eq_coe_ofFn, Sym.coe_ofFn, Multiset.coe_count]; simp only [hp111]; decide
    omega
  exact ⟨by decide, by decide, orbitSum_mem_centralizerAlg v 3 p111 p111,
    orbitSum_mem_centralizerAlg v 3 p211 p111, fun h0 => one_ne_zero (by
      have h0' : endMatrix v 3 (orbitSum v 3 p111 p111) p111 p111 = 0 := by
        rw [h0, endMatrix_apply, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
      rwa [hent1] at h0'),
    fun heq => one_ne_zero (by
      have hent2 : endMatrix v 3 (orbitSum v 3 p211 p111) p111 p111 = 0 := by
        rw [endMatrix_orbitSum, ite_eq_right hnsim]
      rwa [← heq, hent1] at hent2), finrank_centralizerAlg_k3 v (by decide)⟩

end ContingencyFormula

end Papers.arxiv_2406_02478
