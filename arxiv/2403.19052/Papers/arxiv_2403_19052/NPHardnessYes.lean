module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.NPHardnessDefs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2.2: YES-Direction Construction for Theorem 4.9

Constructive proof that every YES-instance `l ∈ Cslib.Complexity.Partition` maps under
`partitionToOrbital` to a well-formed orbital labeling instance admitting a strictly crossing-free
labeling with any prescribed uniform anchor ratio `ρ ∈ [0, 1]` and total leader length at most
`(partitionToOrbital l).budget`.

## Main results

* `Papers.arxiv_2403_19052.partitionToOrbital_yes`: YES-direction soundness of the `Partition`
  reduction for all three COSA anchor modes (`A_≡^free`, `A_≡^locked`, `A_≢^locked`).
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Complexity

/-! ### Helper 1: Extracting a Balanced Index Subset from `Partition` -/

private lemma exists_partition_finset (l : List ℕ) (hpart : l ∈ Partition) :
    ∃ A : Finset (Fin (nonzeroEntries l).length),
      2 * ∑ i ∈ A, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum := by
  have hl'_part : nonzeroEntries l ∈ Partition := (nonzeroEntries_mem_Partition_iff l).mpr hpart
  obtain ⟨sub, hsub_le, hsub_sum⟩ := mem_Partition_iff_sublist.mp hl'_part
  have hsub_fin : ∀ (xs ys : List ℕ), xs.Sublist ys →
      ∃ A : Finset (Fin ys.length), ∑ i ∈ A, ys[i.val] = xs.sum := by
    intro xs ys h
    induction h with
    | slnil => exact ⟨∅, by simp⟩
    | cons _ _ ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨A.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_⟩
      simpa [Finset.sum_map] using hA
    | cons_cons a _ ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨insert 0 (A.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_⟩
      rw [Finset.sum_insert (by simp)]
      simpa [Finset.sum_map, List.sum_cons] using hA
  obtain ⟨A, hA⟩ := hsub_fin sub (nonzeroEntries l) hsub_le
  exact ⟨A, by rw [hA, hsub_sum]⟩

private lemma nonzeroEntries_getElem_pos (l : List ℕ) (i : Fin (nonzeroEntries l).length) :
    1 ≤ (nonzeroEntries l)[i.val] := by
  have hmem : (nonzeroEntries l)[i.val] ∈ (l.filter fun w => !decide (w ≤ 0)) := by
    simpa only [← nonzeroEntries_eq l] using List.getElem_mem i.isLt
  have h1 := (List.mem_filter.mp hmem).2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at h1
  exact h1

/-! ### Helper 2: Feature-Index Shorthands & Cyclic Slot Permutation -/

private def yesIdxU (l : List ℕ) : Fin (partitionToOrbital l).features.length :=
  ⟨0, by rw [partitionToOrbital_features_length]; omega⟩

private def yesIdxD (l : List ℕ) : Fin (partitionToOrbital l).features.length :=
  ⟨1, by rw [partitionToOrbital_features_length]; omega⟩

private def yesIdxIn (l : List ℕ) (i : Fin (nonzeroEntries l).length) :
    Fin (partitionToOrbital l).features.length :=
  ⟨i.val + 2, by rw [partitionToOrbital_features_length]; omega⟩

private lemma yesIdxIn_injective (l : List ℕ) : Function.Injective (yesIdxIn l) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [yesIdxIn] at hv
  exact Fin.ext (by omega)

private lemma yesFeatU (l : List ℕ) :
    (partitionToOrbital l).features[yesIdxU l] =
      OrbitalFeatureInput.mk 0
        ((6 * ((nonzeroEntries l).length + 1) * ((nonzeroEntries l).length + 1) *
          ((nonzeroEntries l).sum + 2) : ℕ) : ℤ) 1 := by
  simp only [yesIdxU, Fin.getElem_fin, partitionToOrbital_features, List.getElem_cons_zero]

private lemma yesFeatD (l : List ℕ) :
    (partitionToOrbital l).features[yesIdxD l] =
      OrbitalFeatureInput.mk 0
        (-((6 * ((nonzeroEntries l).length + 1) * ((nonzeroEntries l).length + 1) *
          ((nonzeroEntries l).sum + 2) + 1 : ℕ) : ℤ)) 1 := by
  simp only [yesIdxD, Fin.getElem_fin, partitionToOrbital_features, List.getElem_cons_succ,
    List.getElem_cons_zero]

private lemma yesFeatIn (l : List ℕ) (i : Fin (nonzeroEntries l).length) :
    (partitionToOrbital l).features[yesIdxIn l i] =
      OrbitalFeatureInput.mk 0 ((i.val + 1 : ℕ) : ℤ) (nonzeroEntries l)[i.val] := by
  simp [yesIdxIn, partitionToOrbital_features, List.getElem_zipIdx]

private lemma yesListA_desc {n : ℕ} (A : Finset (Fin n)) :
    ((A.sort (· ≤ ·)).reverse).Pairwise (· > ·) := by
  have hle := A.pairwise_sort (· ≤ ·)
  have hnd := A.sort_nodup (· ≤ ·)
  have hpw : (A.sort (· ≤ ·)).Pairwise (· < ·) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have hne : (⟨i, hi⟩ : Fin (A.sort (· ≤ ·)).length) ≠ ⟨j, hj⟩ := fun h =>
      Nat.ne_of_lt hij (congrArg Fin.val h)
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
      ((List.nodup_iff_injective_getElem.mp hnd).ne hne)
  exact List.pairwise_reverse.mpr hpw

private lemma yesListB_asc {n : ℕ} (B : Finset (Fin n)) :
    (B.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := B.pairwise_sort (· ≤ ·)
  have hnd := B.sort_nodup (· ≤ ·)
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
  have hne : (⟨i, hi⟩ : Fin (B.sort (· ≤ ·)).length) ≠ ⟨j, hj⟩ := fun h =>
    Nat.ne_of_lt hij (congrArg Fin.val h)
  exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
    ((List.nodup_iff_injective_getElem.mp hnd).ne hne)

private def yesOrdList (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    List (Fin (partitionToOrbital l).features.length) :=
  yesIdxU l :: (((A.sort (· ≤ ·)).reverse).map (yesIdxIn l) ++
    (yesIdxD l :: (Aᶜ.sort (· ≤ ·)).map (yesIdxIn l)))

private lemma yesOrdList_length (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    (yesOrdList l A).length = (partitionToOrbital l).features.length := by
  have hcard : A.card + Aᶜ.card = (nonzeroEntries l).length := by
    simp [Finset.card_add_card_compl]
  simp only [yesOrdList, List.length_cons, List.length_append, List.length_map,
    List.length_reverse, Finset.length_sort, partitionToOrbital_features_length]
  omega

private lemma yesOrdList_nodup (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    (yesOrdList l A).Nodup := by
  have hndA : ((A.sort (· ≤ ·)).reverse).Nodup := List.nodup_reverse.mpr (A.sort_nodup (· ≤ ·))
  have hndB : (Aᶜ.sort (· ≤ ·)).Nodup := Aᶜ.sort_nodup (· ≤ ·)
  have hinj := yesIdxIn_injective l
  simp only [yesOrdList, List.nodup_cons, List.mem_append, List.mem_map, List.mem_cons,
    not_or, not_exists, not_and]
  refine ⟨⟨fun i _ h => by
      have := congrArg Fin.val h; dsimp only [yesIdxU, yesIdxIn] at this; omega,
    fun h => by have := congrArg Fin.val h; dsimp only [yesIdxU, yesIdxD] at this; omega,
    fun i _ h => by
      have := congrArg Fin.val h; dsimp only [yesIdxU, yesIdxIn] at this; omega⟩, ?_⟩
  rw [List.nodup_append]
  refine ⟨hndA.map hinj, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨fun h => ?_, hndB.map hinj⟩
    simp only [List.mem_map] at h
    rcases h with ⟨i, _, hi⟩
    have := congrArg Fin.val hi; dsimp only [yesIdxD, yesIdxIn] at this; omega
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map] at hx
    rcases hx with ⟨i, hiA, rfl⟩
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with h | ⟨j, hjB, hj⟩
    · have := congrArg Fin.val h; dsimp only [yesIdxD, yesIdxIn] at this; omega
    · have hij := hinj hj.symm
      subst hij
      have hA : i ∈ A := by simpa [Finset.mem_sort] using hiA
      have hB : i ∈ Aᶜ := by simpa [Finset.mem_sort] using hjB
      exact (Finset.mem_compl.mp hB) hA

private noncomputable def yesOrder (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    Equiv.Perm (Fin (partitionToOrbital l).features.length) := by
  classical
  let f : Fin (partitionToOrbital l).features.length →
      Fin (partitionToOrbital l).features.length :=
    fun s => (yesOrdList l A)[s.val]'(by rw [yesOrdList_length]; exact s.isLt)
  have hinj : Function.Injective f := by
    intro s₁ s₂ h
    have hnd := List.nodup_iff_injective_getElem.mp (yesOrdList_nodup l A)
    have hfin : (⟨s₁.val, by rw [yesOrdList_length]; exact s₁.isLt⟩ :
        Fin (yesOrdList l A).length) =
        ⟨s₂.val, by rw [yesOrdList_length]; exact s₂.isLt⟩ := hnd h
    exact Fin.ext (congrArg (Fin.val : Fin (yesOrdList l A).length → ℕ) hfin)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma yesOrder_apply (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (s : Fin (partitionToOrbital l).features.length) :
    yesOrder l A s = (yesOrdList l A)[s.val]'(by rw [yesOrdList_length]; exact s.isLt) := by
  unfold yesOrder; rfl

private lemma yesOrder_U (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    yesOrder l A ⟨0, by rw [partitionToOrbital_features_length]; omega⟩ = yesIdxU l := by
  rw [yesOrder_apply]; rfl

private lemma yesOrder_A (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length) :
    yesOrder l A ⟨t + 1, by
      have hlen : ((A.sort (· ≤ ·)).reverse).length = A.card := by simp [Finset.length_sort]
      have hle : A.card ≤ (nonzeroEntries l).length := by
        simpa [Fintype.card_fin] using Finset.card_le_univ A
      rw [partitionToOrbital_features_length]; omega⟩ =
      yesIdxIn l (((A.sort (· ≤ ·)).reverse)[t]) := by
  rw [yesOrder_apply]
  have hlt : t < (((A.sort (· ≤ ·)).reverse).map (yesIdxIn l)).length := by
    rw [List.length_map]; exact ht
  simp only [yesOrdList, List.getElem_cons_succ]
  rw [List.getElem_append_left hlt, List.getElem_map]

private lemma yesOrder_D (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    yesOrder l A ⟨A.card + 1, by
      have hle : A.card ≤ (nonzeroEntries l).length := by
        simpa [Fintype.card_fin] using Finset.card_le_univ A
      rw [partitionToOrbital_features_length]; omega⟩ = yesIdxD l := by
  rw [yesOrder_apply]
  simp only [yesOrdList, List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp [Finset.length_sort])]
  simp [Finset.length_sort]

private lemma yesOrder_B (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length) :
    yesOrder l A ⟨A.card + 2 + t, by
      have hcard : A.card + Aᶜ.card = (nonzeroEntries l).length := by
        simp [Finset.card_add_card_compl]
      have hlen : (Aᶜ.sort (· ≤ ·)).length = Aᶜ.card := by simp [Finset.length_sort]
      rw [partitionToOrbital_features_length]; omega⟩ =
      yesIdxIn l ((Aᶜ.sort (· ≤ ·))[t]) := by
  rw [yesOrder_apply]
  have hge : (((A.sort (· ≤ ·)).reverse).map (yesIdxIn l)).length ≤ A.card + 1 + t := by
    rw [List.length_map, List.length_reverse, Finset.length_sort]; omega
  simp only [yesOrdList, show A.card + 2 + t = (A.card + 1 + t) + 1 by omega,
    List.getElem_cons_succ, List.getElem_append_right hge, List.length_map, List.length_reverse,
    Finset.length_sort, show A.card + 1 + t - A.card = t + 1 by omega, List.getElem_map]

private lemma yes_sum_listA (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    (((A.sort (· ≤ ·)).reverse).map fun i => (nonzeroEntries l)[i.val]).sum =
      ∑ i ∈ A, (nonzeroEntries l)[i.val] := by
  have h1 : (((A.sort (· ≤ ·)).reverse).map fun i => (nonzeroEntries l)[i.val]).sum =
      ((A.sort (· ≤ ·)).map fun i => (nonzeroEntries l)[i.val]).sum := by
    simp
  rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sum_eq_multiset_sum]

private lemma yes_sum_listB (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length)) :
    ((Aᶜ.sort (· ≤ ·)).map fun i => (nonzeroEntries l)[i.val]).sum =
      ∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sum_eq_multiset_sum]

private lemma yesOrder_sum_take_A (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (t : ℕ) (ht : t ≤ ((A.sort (· ≤ ·)).reverse).length) :
    ((Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length => j.val < t + 1).sum
      fun j => (partitionToOrbital l).features[yesOrder l A j].labelWeight) =
    1 + ((((A.sort (· ≤ ·)).reverse).take t).map fun i => (nonzeroEntries l)[i.val]).sum := by
  have hlenA : ((A.sort (· ≤ ·)).reverse).length = A.card := by simp [Finset.length_sort]
  have hleA : A.card ≤ (nonzeroEntries l).length := by
    simpa [Fintype.card_fin] using Finset.card_le_univ A
  have hflen := partitionToOrbital_features_length l
  induction t with
  | zero =>
    have hf : (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length => j.val < 1) =
        {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hf, Finset.sum_singleton]
    have h0 : (partitionToOrbital l).features[yesOrder l A ⟨0, by omega⟩].labelWeight = 1 := by
      simp only [yesOrder_U, yesFeatU]
    rw [h0]; simp
  | succ t ih =>
    have hf :
        (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
          j.val < t + 1 + 1) =
        insert ⟨t + 1, by omega⟩
          (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
            j.val < t + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hf, Finset.sum_insert (by simp), ih (by omega)]
    have hterm : (partitionToOrbital l).features[yesOrder l A ⟨t + 1, by omega⟩].labelWeight =
        (nonzeroEntries l)[((A.sort (· ≤ ·)).reverse)[t].val] := by
      simp only [yesOrder_A l A t (by omega), yesFeatIn]
    rw [hterm, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.map_append, List.sum_append]
    simp; omega

private lemma yesOrder_sum_take_B (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (t : ℕ) (ht : t ≤ (Aᶜ.sort (· ≤ ·)).length) :
    ((Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
        j.val < A.card + 2 + t).sum
      fun j => (partitionToOrbital l).features[yesOrder l A j].labelWeight) =
    2 + (∑ i ∈ A, (nonzeroEntries l)[i.val]) +
      (((Aᶜ.sort (· ≤ ·)).take t).map fun i => (nonzeroEntries l)[i.val]).sum := by
  have hcard : A.card + Aᶜ.card = (nonzeroEntries l).length := by
    simp [Finset.card_add_card_compl]
  have hlenA : ((A.sort (· ≤ ·)).reverse).length = A.card := by simp [Finset.length_sort]
  have hlenB : (Aᶜ.sort (· ≤ ·)).length = Aᶜ.card := by simp [Finset.length_sort]
  have hflen := partitionToOrbital_features_length l
  induction t with
  | zero =>
    have hf : (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
        j.val < A.card + 2 + 0) =
        insert ⟨A.card + 1, by omega⟩
          (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
            j.val < A.card + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hf, Finset.sum_insert (by simp)]
    have hterm : (partitionToOrbital l).features[yesOrder l A ⟨A.card + 1, by omega⟩].labelWeight =
        1 := by
      simp only [yesOrder_D, yesFeatD]
    rw [hterm, yesOrder_sum_take_A l A A.card (by omega),
      ← hlenA, List.take_length, yes_sum_listA]
    simp; omega
  | succ t ih =>
    have hf : (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
        j.val < A.card + 2 + (t + 1)) =
        insert ⟨A.card + 2 + t, by omega⟩
          (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
            j.val < A.card + 2 + t) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hf, Finset.sum_insert (by simp), ih (by omega)]
    have hterm :
        (partitionToOrbital l).features[yesOrder l A ⟨A.card + 2 + t, by omega⟩].labelWeight =
        (nonzeroEntries l)[(Aᶜ.sort (· ≤ ·))[t].val] := by
      simp only [yesOrder_B l A t (by omega), yesFeatIn]
    rw [hterm, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.map_append, List.sum_append]
    simp; omega

/-! ### Helper 3: Canonical YES-Labeling, Port Angles & Crossing-Freeness -/

private noncomputable def yesLabeling (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (anc : AnchorMode (partitionToOrbital l).features.length) :
    RawLabeling ((partitionToOrbital l).toOrbitalInstance (partitionToOrbital_wellFormed l) anc) :=
  let ord := yesOrder l A
  let S := (nonzeroEntries l).sum
  { baseAngle := Real.pi / 2 - ρ * (twoPi / ((S + 2 : ℕ) : ℝ))
    order := ord
    ratios := fun _ => ρ
    ratios_nonneg := fun _ => hρ0
    ratios_le_one := fun _ => hρ1
    dirs := fun j =>
      if j = yesIdxU l then .ccw
      else if j = yesIdxD l then .ccw
      else if (ord.symm j).val ≤ A.card then .ccw
      else .cw }

private noncomputable def yesDeltaA (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (ρ : ℝ) (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length) : ℝ :=
  let listA := (A.sort (· ≤ ·)).reverse
  let wBefore : ℕ := ((listA.take t).map fun i => (nonzeroEntries l)[i.val]).sum
  twoPi * ((1 + (wBefore : ℝ)) + ρ * (((nonzeroEntries l)[listA[t].val] : ℝ) - 1)) /
    (((nonzeroEntries l).sum + 2 : ℕ) : ℝ)

private noncomputable def yesEpsB (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (ρ : ℝ) (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length) : ℝ :=
  let listB := Aᶜ.sort (· ≤ ·)
  let wBefore : ℕ := ((listB.take t).map fun i => (nonzeroEntries l)[i.val]).sum
  twoPi * ((((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) - (wBefore : ℝ) -
    ρ * ((nonzeroEntries l)[listB[t].val] : ℝ)) + ρ) /
    (((nonzeroEntries l).sum + 2 : ℕ) : ℝ)

private lemma yesDeltaA_bounds (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (hA_sum : 2 * ∑ i ∈ A, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length) :
    0 < yesDeltaA l A ρ t ht ∧ yesDeltaA l A ρ t ht < Real.pi := by
  have htwoPi : twoPi = 2 * Real.pi := rfl
  let listA := (A.sort (· ≤ ·)).reverse
  have hS2_pos : (0 : ℝ) < (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by positivity
  have hw1 : (1 : ℝ) ≤ ((nonzeroEntries l)[listA[t].val] : ℝ) := by
    exact_mod_cast nonzeroEntries_getElem_pos l listA[t]
  let wBefore : ℕ := ((listA.take t).map fun i => (nonzeroEntries l)[i.val]).sum
  have hsum_le : wBefore + (nonzeroEntries l)[listA[t].val] ≤
      ∑ i ∈ A, (nonzeroEntries l)[i.val] := by
    have hsub_t : ((listA.take (t + 1)).map fun i => (nonzeroEntries l)[i.val]).Sublist
        (listA.map fun i => (nonzeroEntries l)[i.val]) := (List.take_sublist _ _).map _
    have hle_sum := hsub_t.sum_le_sum fun _ _ => Nat.zero_le _
    rw [yes_sum_listA l A, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle_sum
    exact hle_sum
  have hnum_pos : 0 < (1 + (wBefore : ℝ)) + ρ * (((nonzeroEntries l)[listA[t].val] : ℝ) - 1) := by
    have : 0 ≤ (wBefore : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hnum_lt :
      2 * ((1 + (wBefore : ℝ)) + ρ * (((nonzeroEntries l)[listA[t].val] : ℝ) - 1)) <
        (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
    have h1 : (wBefore : ℝ) + ((nonzeroEntries l)[listA[t].val] : ℝ) ≤
        ((∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) := by exact_mod_cast hsum_le
    have h2 :
        2 * ((∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) = ((nonzeroEntries l).sum : ℝ) := by
      exact_mod_cast hA_sum
    have hS2 : (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) = ((nonzeroEntries l).sum : ℝ) + 2 := by
      push_cast; rfl
    rw [hS2]; nlinarith
  dsimp only [yesDeltaA]
  refine ⟨div_pos (mul_pos twoPi_pos hnum_pos) hS2_pos, ?_⟩
  rw [div_lt_iff₀ hS2_pos, htwoPi]
  nlinarith [Real.pi_pos]

private lemma yesDeltaA_strictMono (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (t₁ t₂ : ℕ) (h1 : t₁ < ((A.sort (· ≤ ·)).reverse).length)
    (h2 : t₂ < ((A.sort (· ≤ ·)).reverse).length) (hlt : t₁ < t₂) :
    yesDeltaA l A ρ t₁ h1 < yesDeltaA l A ρ t₂ h2 := by
  let listA := (A.sort (· ≤ ·)).reverse
  have hS2_pos : (0 : ℝ) < (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by positivity
  dsimp only [yesDeltaA]
  apply div_lt_div_of_pos_right _ hS2_pos
  apply mul_lt_mul_of_pos_left _ twoPi_pos
  let w₁ : ℕ := ((listA.take t₁).map fun i => (nonzeroEntries l)[i.val]).sum
  let w₂ : ℕ := ((listA.take t₂).map fun i => (nonzeroEntries l)[i.val]).sum
  have hsub_step : w₁ + (nonzeroEntries l)[listA[t₁].val] ≤ w₂ := by
    have hsub1 : ((listA.take (t₁ + 1)).map fun i => (nonzeroEntries l)[i.val]).Sublist
        ((listA.take t₂).map fun i => (nonzeroEntries l)[i.val]) :=
      (List.take_sublist_take_left (by omega : t₁ + 1 ≤ t₂)).map _
    have hle := hsub1.sum_le_sum fun _ _ => Nat.zero_le _
    rw [List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle
    exact hle
  have hle_real : (w₁ : ℝ) + ((nonzeroEntries l)[listA[t₁].val] : ℝ) ≤ (w₂ : ℝ) := by
    exact_mod_cast hsub_step
  have hw1 : (1 : ℝ) ≤ ((nonzeroEntries l)[listA[t₁].val] : ℝ) := by
    exact_mod_cast nonzeroEntries_getElem_pos l listA[t₁]
  have hw2 : (1 : ℝ) ≤ ((nonzeroEntries l)[listA[t₂].val] : ℝ) := by
    exact_mod_cast nonzeroEntries_getElem_pos l listA[t₂]
  change 1 + (w₁ : ℝ) + ρ * (((nonzeroEntries l)[listA[t₁].val] : ℝ) - 1) <
    1 + (w₂ : ℝ) + ρ * (((nonzeroEntries l)[listA[t₂].val] : ℝ) - 1)
  nlinarith

private lemma yesEpsB_bounds (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (hB_sum : 2 * ∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length) :
    0 < yesEpsB l A ρ t ht ∧ yesEpsB l A ρ t ht < Real.pi := by
  have htwoPi : twoPi = 2 * Real.pi := rfl
  let listB := Aᶜ.sort (· ≤ ·)
  have hS2_pos : (0 : ℝ) < (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by positivity
  have hw1 : (1 : ℝ) ≤ ((nonzeroEntries l)[listB[t].val] : ℝ) := by
    exact_mod_cast nonzeroEntries_getElem_pos l listB[t]
  let wBefore : ℕ := ((listB.take t).map fun i => (nonzeroEntries l)[i.val]).sum
  have hsum_le : wBefore + (nonzeroEntries l)[listB[t].val] ≤
      ∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] := by
    have hsub_t : ((listB.take (t + 1)).map fun i => (nonzeroEntries l)[i.val]).Sublist
        (listB.map fun i => (nonzeroEntries l)[i.val]) := (List.take_sublist _ _).map _
    have hle_sum := hsub_t.sum_le_sum fun _ _ => Nat.zero_le _
    rw [yes_sum_listB l A, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle_sum
    exact hle_sum
  have hsum_real : (wBefore : ℝ) + ((nonzeroEntries l)[listB[t].val] : ℝ) ≤
      ((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) := by exact_mod_cast hsum_le
  have hnum_pos : 0 < (((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) - (wBefore : ℝ) -
      ρ * ((nonzeroEntries l)[listB[t].val] : ℝ)) + ρ := by
    nlinarith
  have hnum_lt : 2 * ((((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) - (wBefore : ℝ) -
      ρ * ((nonzeroEntries l)[listB[t].val] : ℝ)) + ρ) <
      (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
    have h2 :
        2 * ((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) = ((nonzeroEntries l).sum : ℝ) := by
      exact_mod_cast hB_sum
    have hw0 : (0 : ℝ) ≤ (wBefore : ℝ) := Nat.cast_nonneg _
    have hS2 : (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) = ((nonzeroEntries l).sum : ℝ) + 2 := by
      push_cast; rfl
    rw [hS2]; nlinarith
  dsimp only [yesEpsB]
  refine ⟨div_pos (mul_pos twoPi_pos hnum_pos) hS2_pos, ?_⟩
  rw [div_lt_iff₀ hS2_pos, htwoPi]
  nlinarith [Real.pi_pos]

private lemma yesEpsB_strictAnti (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (t₁ t₂ : ℕ) (h1 : t₁ < (Aᶜ.sort (· ≤ ·)).length)
    (h2 : t₂ < (Aᶜ.sort (· ≤ ·)).length) (hlt : t₁ < t₂) :
    yesEpsB l A ρ t₂ h2 < yesEpsB l A ρ t₁ h1 := by
  let listB := Aᶜ.sort (· ≤ ·)
  have hS2_pos : (0 : ℝ) < (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by positivity
  dsimp only [yesEpsB]
  apply div_lt_div_of_pos_right _ hS2_pos
  apply mul_lt_mul_of_pos_left _ twoPi_pos
  let w₁ : ℕ := ((listB.take t₁).map fun i => (nonzeroEntries l)[i.val]).sum
  let w₂ : ℕ := ((listB.take t₂).map fun i => (nonzeroEntries l)[i.val]).sum
  have hsub_step : w₁ + (nonzeroEntries l)[listB[t₁].val] ≤ w₂ := by
    have hsub1 : ((listB.take (t₁ + 1)).map fun i => (nonzeroEntries l)[i.val]).Sublist
        ((listB.take t₂).map fun i => (nonzeroEntries l)[i.val]) :=
      (List.take_sublist_take_left (by omega : t₁ + 1 ≤ t₂)).map _
    have hle := hsub1.sum_le_sum fun _ _ => Nat.zero_le _
    rw [List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle
    exact hle
  have hle_real : (w₁ : ℝ) + ((nonzeroEntries l)[listB[t₁].val] : ℝ) ≤ (w₂ : ℝ) := by
    exact_mod_cast hsub_step
  have hw1 : (1 : ℝ) ≤ ((nonzeroEntries l)[listB[t₁].val] : ℝ) := by
    exact_mod_cast nonzeroEntries_getElem_pos l listB[t₁]
  have hw2 : (1 : ℝ) ≤ ((nonzeroEntries l)[listB[t₂].val] : ℝ) := by
    exact_mod_cast nonzeroEntries_getElem_pos l listB[t₂]
  change (((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) - (w₂ : ℝ) -
      ρ * ((nonzeroEntries l)[listB[t₂].val] : ℝ)) + ρ <
    (((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) - (w₁ : ℝ) -
      ρ * ((nonzeroEntries l)[listB[t₁].val] : ℝ)) + ρ
  nlinarith

private lemma yes_angles (l : List ℕ) (anc : AnchorMode (partitionToOrbital l).features.length) :
    let inst := (partitionToOrbital l).toOrbitalInstance (partitionToOrbital_wellFormed l) anc
    (inst.features (yesIdxU l)).angle = Real.pi / 2 ∧
    (inst.features (yesIdxD l)).angle = -(Real.pi / 2) ∧
    (∀ i : Fin (nonzeroEntries l).length, (inst.features (yesIdxIn l i)).angle = Real.pi / 2) := by
  intro inst
  refine ⟨?_, ?_, ?_⟩
  · rw [(partitionToOrbital l).toOrbitalInstance_features_angle, yesFeatU]
    simp only [Int.cast_zero, Int.cast_natCast]
    exact arg_of_zero_pos _ (by positivity)
  · rw [(partitionToOrbital l).toOrbitalInstance_features_angle, yesFeatD]
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast]
    have hpos : (0 : ℝ) <
        ((6 * ((nonzeroEntries l).length + 1) * ((nonzeroEntries l).length + 1) *
          ((nonzeroEntries l).sum + 2) + 1 : ℕ) : ℝ) := by positivity
    exact arg_of_zero_neg _ (by linarith)
  · intro i
    rw [(partitionToOrbital l).toOrbitalInstance_features_angle, yesFeatIn]
    simp only [Int.cast_zero, Int.cast_natCast]
    exact arg_of_zero_pos _ (by positivity)

private lemma yes_partition_compl_sum (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (hA_sum : 2 * ∑ i ∈ A, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum) :
    (∑ i ∈ A, (nonzeroEntries l)[i.val] + ∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] =
      (nonzeroEntries l).sum) ∧
    2 * ∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum := by
  have hAB :
      ∑ i ∈ A, (nonzeroEntries l)[i.val] + ∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] =
        (nonzeroEntries l).sum := by
    rw [Finset.sum_add_sum_compl A (fun i : Fin (nonzeroEntries l).length =>
      (nonzeroEntries l)[i.val])]
    exact Fin.sum_univ_getElem (nonzeroEntries l)
  exact ⟨hAB, by omega⟩

private lemma yesLabeling_ports_and_orbs (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (hA_sum : 2 * ∑ i ∈ A, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (anc : AnchorMode (partitionToOrbital l).features.length) :
    let L := yesLabeling l A hρ0 hρ1 anc
    L.portAngle (yesIdxU l) = Real.pi / 2 ∧
    L.portAngle (yesIdxD l) = Real.pi / 2 + Real.pi ∧
    (∀ (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length),
      L.portAngle (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) =
        Real.pi / 2 + yesDeltaA l A ρ t ht) ∧
    (∀ (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length),
      L.portAngle (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) =
        Real.pi / 2 + twoPi - yesEpsB l A ρ t ht) ∧
    (L.leader (yesIdxU l)).orbitalAngle = 0 ∧
    (L.leader (yesIdxD l)).orbitalAngle = 0 ∧
    (∀ (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length),
      L.dirs (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) = .ccw ∧
      (L.leader (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t])).orbitalAngle =
        yesDeltaA l A ρ t ht) ∧
    (∀ (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length),
      L.dirs (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) = .cw ∧
      (L.leader (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t])).orbitalAngle =
        yesEpsB l A ρ t ht) := by
  intro L
  have htwoPi : twoPi = 2 * Real.pi := rfl
  have hflen := partitionToOrbital_features_length l
  have hW_eq := orbital_totalWeight_eq l
  have hS2_pos : (0 : ℝ) < (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by positivity
  obtain ⟨hAB_sum, hB_sum⟩ := yes_partition_compl_sum l A hA_sum
  have hspan_eq : ∀ j : Fin (partitionToOrbital l).features.length,
      ((partitionToOrbital l).toOrbitalInstance
          (partitionToOrbital_wellFormed l) anc).labelAngleSpan j =
        twoPi * ((partitionToOrbital l).features[j].labelWeight : ℝ) /
          (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
    intro j
    rw [OrbitalInstance.labelAngleSpan_eq,
      (partitionToOrbital l).toOrbitalInstance_features_labelLen,
      (partitionToOrbital l).toOrbitalInstance_disk_circumference, hW_eq]
    have hIR : (0 : ℝ) < ((partitionToOrbital l).radius : ℝ) := by
      rw [partitionToOrbital_radius l]; positivity
    field_simp [twoPi_pos.ne', hIR.ne', hS2_pos.ne']
  have hspanU :
      ((partitionToOrbital l).toOrbitalInstance
          (partitionToOrbital_wellFormed l) anc).labelAngleSpan (yesIdxU l) =
        twoPi / (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
    rw [hspan_eq, yesFeatU]; simp
  have hspanD :
      ((partitionToOrbital l).toOrbitalInstance
          (partitionToOrbital_wellFormed l) anc).labelAngleSpan (yesIdxD l) =
        twoPi / (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
    rw [hspan_eq, yesFeatD]; simp
  have hspanIn : ∀ i : Fin (nonzeroEntries l).length,
      ((partitionToOrbital l).toOrbitalInstance
          (partitionToOrbital_wellFormed l) anc).labelAngleSpan (yesIdxIn l i) =
        twoPi * ((nonzeroEntries l)[i.val] : ℝ) / (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
    intro i; rw [hspan_eq, yesFeatIn]
  have hpref_sum : ∀ s : Fin (partitionToOrbital l).features.length,
      ((partitionToOrbital l).toOrbitalInstance (partitionToOrbital_wellFormed l) anc).prefixAngle
          (yesOrder l A) s =
        twoPi * (((Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
          j.val < s.val).sum fun j => (partitionToOrbital l).features[yesOrder l A j].labelWeight :
            ℕ) : ℝ) / (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
    intro s
    rw [OrbitalInstance.prefixAngle_eq]
    trans (∑ j ∈ Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
        j.val < s.val,
        twoPi * ((partitionToOrbital l).features[yesOrder l A j].labelWeight : ℝ) /
          (((nonzeroEntries l).sum + 2 : ℕ) : ℝ))
    · exact Finset.sum_congr rfl fun j _ => hspan_eq (yesOrder l A j)
    · rw [← Finset.sum_div, ← Finset.mul_sum, Nat.cast_sum]
  have hlenA : ((A.sort (· ≤ ·)).reverse).length = A.card := by simp [Finset.length_sort]
  have hcard : A.card + Aᶜ.card = (nonzeroEntries l).length := by
    simp [Finset.card_add_card_compl]
  have hlenB : (Aᶜ.sort (· ≤ ·)).length = Aᶜ.card := by simp [Finset.length_sort]
  have hport_U : L.portAngle (yesIdxU l) = Real.pi / 2 := by
    rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
    have hs : (yesOrder l A).symm (yesIdxU l) = ⟨0, by omega⟩ :=
      (yesOrder l A).injective (by simp [yesOrder_U])
    rw [show L.order = yesOrder l A from rfl, hs, OrbitalInstance.prefixAngle_eq]
    have h0 : (Finset.univ.filter fun j : Fin (partitionToOrbital l).features.length =>
        j.val < 0) = ∅ := by ext j; simp
    rw [h0, Finset.sum_empty, hspanU]
    dsimp only [L, yesLabeling]; ring
  have hport_D : L.portAngle (yesIdxD l) = Real.pi / 2 + Real.pi := by
    rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
    have hs : (yesOrder l A).symm (yesIdxD l) = ⟨A.card + 1, by omega⟩ :=
      (yesOrder l A).injective (by simp [yesOrder_D])
    rw [show L.order = yesOrder l A from rfl, hs, hpref_sum, yesOrder_sum_take_A l A A.card
      (by omega), ← hlenA, List.take_length, yes_sum_listA, hspanD]
    dsimp only [L, yesLabeling]
    have hhalf : ((1 + ∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) * 2 =
        (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show (1 + ∑ i ∈ A, (nonzeroEntries l)[i.val]) * 2 =
        (nonzeroEntries l).sum + 2 by omega)
    have htwo : twoPi * ((1 + ∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) /
        (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) = Real.pi := by
      rw [htwoPi]; field_simp [hS2_pos.ne']; linarith
    rw [htwo]; ring
  have hport_A : ∀ (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length),
      L.portAngle (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) =
        Real.pi / 2 + yesDeltaA l A ρ t ht := by
    intro t ht
    rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
    have hs : (yesOrder l A).symm (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) = ⟨t + 1, by omega⟩ :=
      (yesOrder l A).injective (by rw [Equiv.apply_symm_apply]; exact (yesOrder_A l A t ht).symm)
    rw [show L.order = yesOrder l A from rfl, hs, hpref_sum, yesOrder_sum_take_A l A t (by omega),
      hspanIn]
    dsimp only [L, yesLabeling, yesDeltaA]
    have h1w : ((1 + (((A.sort (· ≤ ·)).reverse.take t).map fun i =>
        (nonzeroEntries l)[i.val]).sum : ℕ) : ℝ) =
        1 + (((((A.sort (· ≤ ·)).reverse.take t).map fun i =>
          (nonzeroEntries l)[i.val]).sum : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [h1w]
    ring
  have hport_B : ∀ (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length),
      L.portAngle (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) =
        Real.pi / 2 + twoPi - yesEpsB l A ρ t ht := by
    intro t ht
    rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
    have hs : (yesOrder l A).symm (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) =
        ⟨A.card + 2 + t, by omega⟩ :=
      (yesOrder l A).injective (by rw [Equiv.apply_symm_apply]; exact (yesOrder_B l A t ht).symm)
    rw [show L.order = yesOrder l A from rfl, hs, hpref_sum, yesOrder_sum_take_B l A t (by omega),
      hspanIn]
    dsimp only [L, yesLabeling, yesEpsB]
    have hAB_real :
        ((∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) +
          ((∑ i ∈ Aᶜ, (nonzeroEntries l)[i.val] : ℕ) : ℝ) = ((nonzeroEntries l).sum : ℝ) := by
      exact_mod_cast hAB_sum
    have h2A : ((2 + ∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) =
        2 + ((∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
    have h2Aw : ((2 + ∑ i ∈ A, (nonzeroEntries l)[i.val] +
        (((Aᶜ.sort (· ≤ ·)).take t).map fun i => (nonzeroEntries l)[i.val]).sum : ℕ) : ℝ) =
        (2 : ℝ) + ((∑ i ∈ A, (nonzeroEntries l)[i.val] : ℕ) : ℝ) +
          (((((Aᶜ.sort (· ≤ ·)).take t).map fun i =>
            (nonzeroEntries l)[i.val]).sum : ℕ) : ℝ) := by
      rw [Nat.cast_add, h2A]
    have hS2 : (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) = ((nonzeroEntries l).sum : ℝ) + 2 := by
      rw [Nat.cast_add, Nat.cast_ofNat]
    rw [h2Aw]
    field_simp [hS2_pos.ne']
    rw [hS2]
    linarith
  obtain ⟨hφU, hφD, hφIn⟩ := yes_angles l anc
  have horb_U : (L.leader (yesIdxU l)).orbitalAngle = 0 := by
    rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
    have hdir : L.dirs (yesIdxU l) = .ccw := by simp [L, yesLabeling]
    rw [hdir, directedAngle_ccw, hφU, hport_U, ccwDist_self]
  have horb_D : (L.leader (yesIdxD l)).orbitalAngle = 0 := by
    rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
    have hne : yesIdxD l ≠ yesIdxU l := fun h => by
      have := congrArg Fin.val h; dsimp only [yesIdxU, yesIdxD] at this; omega
    have hdir : L.dirs (yesIdxD l) = .ccw := by simp [L, yesLabeling, hne]
    rw [hdir, directedAngle_ccw, hφD, hport_D, ccwDist_eq_wrapAngle,
      show Real.pi / 2 + Real.pi - -(Real.pi / 2) = 0 + twoPi by rw [htwoPi]; ring,
      wrapAngle_add_twoPi, wrapAngle_zero]
  have hA_dir_orb : ∀ (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length),
      L.dirs (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) = .ccw ∧
      (L.leader (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t])).orbitalAngle =
        yesDeltaA l A ρ t ht := by
    intro t ht
    have hs : (yesOrder l A).symm (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) = ⟨t + 1, by omega⟩ :=
      (yesOrder l A).injective (by rw [Equiv.apply_symm_apply]; exact (yesOrder_A l A t ht).symm)
    have hneU : yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t] ≠ yesIdxU l := fun h => by
      have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxU] at this; omega
    have hneD : yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t] ≠ yesIdxD l := fun h => by
      have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxD] at this; omega
    have hdir : L.dirs (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) = .ccw := by
      have hle : t + 1 ≤ A.card := by omega
      dsimp only [L, yesLabeling]
      simp only [hneU, hneD, hs, hle, ↓reduceIte]
    refine ⟨hdir, ?_⟩
    rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir, hdir,
      directedAngle_ccw, hφIn, hport_A t ht, ccwDist_eq_wrapAngle,
      show Real.pi / 2 + yesDeltaA l A ρ t ht - Real.pi / 2 = yesDeltaA l A ρ t ht by ring]
    have hb := yesDeltaA_bounds l A hA_sum hρ0 hρ1 t ht
    exact wrapAngle_eq_self hb.1.le (hb.2.trans (by rw [htwoPi]; linarith [Real.pi_pos]))
  have hB_dir_orb : ∀ (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length),
      L.dirs (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) = .cw ∧
      (L.leader (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t])).orbitalAngle =
        yesEpsB l A ρ t ht := by
    intro t ht
    have hs : (yesOrder l A).symm (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) =
        ⟨A.card + 2 + t, by omega⟩ :=
      (yesOrder l A).injective (by rw [Equiv.apply_symm_apply]; exact (yesOrder_B l A t ht).symm)
    have hneU : yesIdxIn l (Aᶜ.sort (· ≤ ·))[t] ≠ yesIdxU l := fun h => by
      have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxU] at this; omega
    have hneD : yesIdxIn l (Aᶜ.sort (· ≤ ·))[t] ≠ yesIdxD l := fun h => by
      have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxD] at this; omega
    have hdir : L.dirs (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) = .cw := by
      have hgt : ¬ A.card + 2 + t ≤ A.card := by omega
      dsimp only [L, yesLabeling]
      simp only [hneU, hneD, hs, hgt, ↓reduceIte]
    refine ⟨hdir, ?_⟩
    rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir, hdir,
      directedAngle_cw, hφIn, hport_B t ht, cwDist_eq_wrapAngle,
      show Real.pi / 2 - (Real.pi / 2 + twoPi - yesEpsB l A ρ t ht) =
        yesEpsB l A ρ t ht - twoPi by ring, wrapAngle_sub_twoPi]
    have hb := yesEpsB_bounds l A hB_sum hρ0 hρ1 t ht
    exact wrapAngle_eq_self hb.1.le (hb.2.trans (by rw [htwoPi]; linarith [Real.pi_pos]))
  exact ⟨hport_U, hport_D, hport_A, hport_B, horb_U, horb_D, hA_dir_orb, hB_dir_orb⟩

private lemma yes_classify (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (j : Fin (partitionToOrbital l).features.length) :
    j = yesIdxU l ∨ j = yesIdxD l ∨
    (∃ (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length),
      j = yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t]) ∨
    (∃ (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length),
      j = yesIdxIn l (Aᶜ.sort (· ≤ ·))[t]) := by
  let ord := yesOrder l A
  let s := ord.symm j
  have hj : j = ord s := (Equiv.apply_symm_apply ord j).symm
  have hflen := partitionToOrbital_features_length l
  have hlenA : ((A.sort (· ≤ ·)).reverse).length = A.card := by simp [Finset.length_sort]
  have hcard : A.card + Aᶜ.card = (nonzeroEntries l).length := by
    simp [Finset.card_add_card_compl]
  have hlenB : (Aᶜ.sort (· ≤ ·)).length = Aᶜ.card := by simp [Finset.length_sort]
  by_cases hs0 : s.val = 0
  · left
    calc j = ord s := hj
      _ = ord ⟨0, by omega⟩ := congrArg ord (Fin.ext hs0)
      _ = yesIdxU l := yesOrder_U l A
  · by_cases hsA : s.val ≤ A.card
    · right; right; left
      refine ⟨s.val - 1, by omega, ?_⟩
      calc j = ord s := hj
        _ = ord ⟨s.val - 1 + 1, by omega⟩ := congrArg ord (Fin.ext (by dsimp only; omega))
        _ = yesIdxIn l ((A.sort (· ≤ ·)).reverse)[s.val - 1] :=
          yesOrder_A l A (s.val - 1) (by omega)
    · by_cases hsD : s.val = A.card + 1
      · right; left
        calc j = ord s := hj
          _ = ord ⟨A.card + 1, by omega⟩ := congrArg ord (Fin.ext hsD)
          _ = yesIdxD l := yesOrder_D l A
      · right; right; right
        have hlt := s.isLt
        refine ⟨s.val - (A.card + 2), by omega, ?_⟩
        calc j = ord s := hj
          _ = ord ⟨A.card + 2 + (s.val - (A.card + 2)), by omega⟩ :=
            congrArg ord (Fin.ext (by dsimp only; omega))
          _ = yesIdxIn l (Aᶜ.sort (· ≤ ·))[s.val - (A.card + 2)] :=
            yesOrder_B l A (s.val - (A.card + 2)) (by omega)

private lemma yes_radii (l : List ℕ) (anc : AnchorMode (partitionToOrbital l).features.length) :
    let inst := (partitionToOrbital l).toOrbitalInstance (partitionToOrbital_wellFormed l) anc
    let l' := nonzeroEntries l
    let rU := 6 * (l'.length + 1) * (l'.length + 1) * (l'.sum + 2)
    (inst.features (yesIdxU l)).radius = (rU : ℝ) ∧
    (inst.features (yesIdxD l)).radius = ((rU + 1 : ℕ) : ℝ) ∧
    (∀ i : Fin l'.length, (inst.features (yesIdxIn l i)).radius = ((i.val + 1 : ℕ) : ℝ)) := by
  intro inst l' rU
  refine ⟨?_, ?_, ?_⟩
  · rw [(partitionToOrbital l).toOrbitalInstance_features_radius, yesFeatU]
    simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
    exact Real.sqrt_sq (Nat.cast_nonneg _)
  · rw [(partitionToOrbital l).toOrbitalInstance_features_radius, yesFeatD]
    simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_neg,
      Int.cast_natCast, neg_sq]
    exact Real.sqrt_sq (Nat.cast_nonneg _)
  · intro i
    rw [(partitionToOrbital l).toOrbitalInstance_features_radius, yesFeatIn]
    simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
    exact Real.sqrt_sq (Nat.cast_nonneg _)

private lemma yesLabeling_isCrossingFree (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (hA_sum : 2 * ∑ i ∈ A, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (anc : AnchorMode (partitionToOrbital l).features.length) :
    (yesLabeling l A hρ0 hρ1 anc).IsCrossingFree := by
  have htwoPi : twoPi = 2 * Real.pi := rfl
  obtain ⟨_, hB_sum⟩ := yes_partition_compl_sum l A hA_sum
  obtain ⟨hport_U, hport_D, hport_A, hport_B, horb_U, horb_D, hA_do, hB_do⟩ :=
    yesLabeling_ports_and_orbs l A hA_sum hρ0 hρ1 anc
  obtain ⟨hrU_eq, hrD_eq, hrIn_eq⟩ := yes_radii l anc
  obtain ⟨hφU, hφD, hφIn⟩ := yes_angles l anc
  set inst := (partitionToOrbital l).toOrbitalInstance (partitionToOrbital_wellFormed l) anc
  set L := yesLabeling l A hρ0 hρ1 anc
  set rU := 6 * ((nonzeroEntries l).length + 1) * ((nonzeroEntries l).length + 1) *
    ((nonzeroEntries l).sum + 2)
  have hU_gt : (nonzeroEntries l).length < rU := by
    set N := (nonzeroEntries l).length + 1
    have hN : 1 ≤ N := by omega
    have hNN : N ≤ N * N := Nat.le_mul_of_pos_right N hN
    have hP : N * N ≤ N * N * ((nonzeroEntries l).sum + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : rU = 6 * (N * N * ((nonzeroEntries l).sum + 2)) := by dsimp only [rU, N]; ring
    omega
  have hrad_inj : ∀ a b : Fin (partitionToOrbital l).features.length, a ≠ b →
      (inst.features a).radius ≠ (inst.features b).radius := by
    intro a b hab
    have hflen := partitionToOrbital_features_length l
    have hrad_val : ∀ j : Fin (partitionToOrbital l).features.length,
        (inst.features j).radius =
          if j.val = 0 then (rU : ℝ)
          else if j.val = 1 then ((rU + 1 : ℕ) : ℝ)
          else ((j.val - 1 : ℕ) : ℝ) := by
      intro j
      by_cases h0 : j.val = 0
      · have hj : j = yesIdxU l := Fin.ext h0
        rw [hj, hrU_eq]; simp [yesIdxU]
      · by_cases h1 : j.val = 1
        · have hj : j = yesIdxD l := Fin.ext h1
          rw [hj, hrD_eq]; simp [yesIdxD]
        · have hj : j = yesIdxIn l ⟨j.val - 2, by have := j.isLt; omega⟩ :=
            Fin.ext (by dsimp only [yesIdxIn]; omega)
          rw [hj, hrIn_eq]
          simp only [yesIdxIn, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
          have hne1 : j.val - 2 + 2 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte]
          congr 1
    rw [hrad_val a, hrad_val b]
    have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ha_lt := a.isLt; have hb_lt := b.isLt
    split_ifs <;> intro heq <;> exact_mod_cast (by
      have hnat : _ = _ := Nat.cast_injective heq
      omega : False)
  have hccw_U : ccwDist (Real.pi / 2) (L.portAngle (yesIdxU l)) = 0 := by rw [hport_U, ccwDist_self]
  have hccw_D : ccwDist (Real.pi / 2) (L.portAngle (yesIdxD l)) = Real.pi := by
    rw [hport_D, ccwDist_eq_wrapAngle, show Real.pi / 2 + Real.pi - Real.pi / 2 = Real.pi by ring,
      wrapAngle_eq_self Real.pi_pos.le (by rw [htwoPi]; linarith [Real.pi_pos])]
  have hccw_A : ∀ (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length),
      ccwDist (Real.pi / 2) (L.portAngle (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t])) =
        yesDeltaA l A ρ t ht := by
    intro t ht
    have hb := yesDeltaA_bounds l A hA_sum hρ0 hρ1 t ht
    rw [hport_A t ht, ccwDist_eq_wrapAngle,
      show Real.pi / 2 + yesDeltaA l A ρ t ht - Real.pi / 2 = yesDeltaA l A ρ t ht by ring,
      wrapAngle_eq_self hb.1.le (hb.2.trans (by rw [htwoPi]; linarith [Real.pi_pos]))]
  have hccw_B : ∀ (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length),
      ccwDist (Real.pi / 2) (L.portAngle (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t])) =
        twoPi - yesEpsB l A ρ t ht := by
    intro t ht
    have hb := yesEpsB_bounds l A hB_sum hρ0 hρ1 t ht
    rw [hport_B t ht, ccwDist_eq_wrapAngle,
      show Real.pi / 2 + twoPi - yesEpsB l A ρ t ht - Real.pi / 2 =
        twoPi - yesEpsB l A ρ t ht by ring,
      wrapAngle_eq_self (by rw [htwoPi]; linarith) (by linarith)]
  have hcw_A : ∀ (t : ℕ) (ht : t < ((A.sort (· ≤ ·)).reverse).length),
      cwDist (Real.pi / 2) (L.portAngle (yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t])) =
        twoPi - yesDeltaA l A ρ t ht := by
    intro t ht
    have hb := yesDeltaA_bounds l A hA_sum hρ0 hρ1 t ht
    rw [hport_A t ht, cwDist_eq_wrapAngle,
      show Real.pi / 2 - (Real.pi / 2 + yesDeltaA l A ρ t ht) =
        (twoPi - yesDeltaA l A ρ t ht) - twoPi by ring,
      wrapAngle_sub_twoPi, wrapAngle_eq_self (by rw [htwoPi]; linarith) (by linarith)]
  have hcw_B : ∀ (t : ℕ) (ht : t < (Aᶜ.sort (· ≤ ·)).length),
      cwDist (Real.pi / 2) (L.portAngle (yesIdxIn l (Aᶜ.sort (· ≤ ·))[t])) =
        yesEpsB l A ρ t ht := by
    intro t ht
    have hb := yesEpsB_bounds l A hB_sum hρ0 hρ1 t ht
    rw [hport_B t ht, cwDist_eq_wrapAngle,
      show Real.pi / 2 - (Real.pi / 2 + twoPi - yesEpsB l A ρ t ht) =
        yesEpsB l A ρ t ht - twoPi by ring,
      wrapAngle_sub_twoPi,
      wrapAngle_eq_self hb.1.le (hb.2.trans (by rw [htwoPi]; linarith [Real.pi_pos]))]
  have hport_ne : ∀ a b : Fin (partitionToOrbital l).features.length, a ≠ b →
      wrapAngle (L.portAngle a) ≠ wrapAngle (L.portAngle b) := by
    intro a b hab hwrap
    have hccw_eq :
        ccwDist (Real.pi / 2) (L.portAngle a) = ccwDist (Real.pi / 2) (L.portAngle b) := by
      rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left, hwrap,
        wrapAngle_sub_wrapAngle_left]
    rcases yes_classify l A a with rfl | rfl | ⟨t1, ht1, rfl⟩ | ⟨t1, ht1, rfl⟩ <;>
      rcases yes_classify l A b with rfl | rfl | ⟨t2, ht2, rfl⟩ | ⟨t2, ht2, rfl⟩
    · exact hab rfl
    · rw [hccw_U, hccw_D] at hccw_eq; linarith [Real.pi_pos]
    · rw [hccw_U, hccw_A t2 ht2] at hccw_eq
      linarith [(yesDeltaA_bounds l A hA_sum hρ0 hρ1 t2 ht2).1]
    · rw [hccw_U, hccw_B t2 ht2, htwoPi] at hccw_eq
      linarith [(yesEpsB_bounds l A hB_sum hρ0 hρ1 t2 ht2).2, Real.pi_pos]
    · rw [hccw_D, hccw_U] at hccw_eq; linarith [Real.pi_pos]
    · exact hab rfl
    · rw [hccw_D, hccw_A t2 ht2] at hccw_eq
      linarith [(yesDeltaA_bounds l A hA_sum hρ0 hρ1 t2 ht2).2]
    · rw [hccw_D, hccw_B t2 ht2, htwoPi] at hccw_eq
      linarith [(yesEpsB_bounds l A hB_sum hρ0 hρ1 t2 ht2).2]
    · rw [hccw_A t1 ht1, hccw_U] at hccw_eq
      linarith [(yesDeltaA_bounds l A hA_sum hρ0 hρ1 t1 ht1).1]
    · rw [hccw_A t1 ht1, hccw_D] at hccw_eq
      linarith [(yesDeltaA_bounds l A hA_sum hρ0 hρ1 t1 ht1).2]
    · rw [hccw_A t1 ht1, hccw_A t2 ht2] at hccw_eq
      rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
      · linarith [yesDeltaA_strictMono l A hρ0 hρ1 t1 t2 ht1 ht2 hlt]
      · exact hab rfl
      · linarith [yesDeltaA_strictMono l A hρ0 hρ1 t2 t1 ht2 ht1 hgt]
    · rw [hccw_A t1 ht1, hccw_B t2 ht2, htwoPi] at hccw_eq
      linarith [(yesDeltaA_bounds l A hA_sum hρ0 hρ1 t1 ht1).2,
        (yesEpsB_bounds l A hB_sum hρ0 hρ1 t2 ht2).2]
    · rw [hccw_B t1 ht1, hccw_U, htwoPi] at hccw_eq
      linarith [(yesEpsB_bounds l A hB_sum hρ0 hρ1 t1 ht1).2, Real.pi_pos]
    · rw [hccw_B t1 ht1, hccw_D, htwoPi] at hccw_eq
      linarith [(yesEpsB_bounds l A hB_sum hρ0 hρ1 t1 ht1).2]
    · rw [hccw_B t1 ht1, hccw_A t2 ht2, htwoPi] at hccw_eq
      linarith [(yesDeltaA_bounds l A hA_sum hρ0 hρ1 t2 ht2).2,
        (yesEpsB_bounds l A hB_sum hρ0 hρ1 t1 ht1).2]
    · rw [hccw_B t1 ht1, hccw_B t2 ht2] at hccw_eq
      rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
      · linarith [yesEpsB_strictAnti l A hρ0 hρ1 t1 t2 ht1 ht2 hlt]
      · exact hab rfl
      · linarith [yesEpsB_strictAnti l A hρ0 hρ1 t2 t1 ht2 ht1 hgt]
  have hnot_on_outer : ∀ x y : Fin (partitionToOrbital l).features.length, x ≠ y →
      (inst.features y).radius < (inst.features x).radius →
      ¬ onArc (L.leader x).dir (inst.features x).angle (L.leader x).orbitalAngle
        (L.leader y).portAngle := by
    intro x y hxy hrad_lt hon
    rw [RawLabeling.leader_portAngle, RawLabeling.leader_dir] at hon
    have hport_xy := hport_ne x y hxy
    rcases yes_classify l A x with rfl | rfl | ⟨t1, ht1, rfl⟩ | ⟨t1, ht1, rfl⟩
    · rw [horb_U, hφU, onArc_iff] at hon
      have hdir : L.dirs (yesIdxU l) = .ccw := by simp [L, yesLabeling]
      rw [hdir, directedAngle_ccw] at hon
      have h0 : ccwDist (Real.pi / 2) (L.portAngle y) = 0 :=
        le_antisymm hon (ccwDist_nonneg _ _)
      exact hport_xy (by rw [hport_U, (ccwDist_eq_zero_iff _ _).mp h0])
    · rw [horb_D, hφD, onArc_iff] at hon
      have hne : yesIdxD l ≠ yesIdxU l := fun h => by
        have := congrArg Fin.val h; dsimp only [yesIdxU, yesIdxD] at this; omega
      have hdir : L.dirs (yesIdxD l) = .ccw := by simp [L, yesLabeling, hne]
      rw [hdir, directedAngle_ccw] at hon
      have h0 : ccwDist (-(Real.pi / 2)) (L.portAngle y) = 0 :=
        le_antisymm hon (ccwDist_nonneg _ _)
      have hD_wrap : wrapAngle (L.portAngle (yesIdxD l)) = wrapAngle (-(Real.pi / 2)) := by
        rw [hport_D, show Real.pi / 2 + Real.pi = -(Real.pi / 2) + twoPi by rw [htwoPi]; ring,
          wrapAngle_add_twoPi]
      exact hport_xy (hD_wrap.trans ((ccwDist_eq_zero_iff _ _).mp h0))
    · rw [(hA_do t1 ht1).2, (hA_do t1 ht1).1, hφIn, onArc_iff, directedAngle_ccw] at hon
      rcases yes_classify l A y with rfl | rfl | ⟨t2, ht2, rfl⟩ | ⟨t2, ht2, rfl⟩
      · rw [hrU_eq, hrIn_eq] at hrad_lt
        have hlt_nat : ((A.sort (· ≤ ·)).reverse)[t1].val + 1 ≤ rU := by
          have := ((A.sort (· ≤ ·)).reverse)[t1].isLt; omega
        have hlt_r : ((((A.sort (· ≤ ·)).reverse)[t1].val + 1 : ℕ) : ℝ) ≤ (rU : ℝ) := by
          exact_mod_cast hlt_nat
        linarith
      · rw [hrD_eq, hrIn_eq] at hrad_lt
        have hlt_nat : ((A.sort (· ≤ ·)).reverse)[t1].val + 1 ≤ rU + 1 := by
          have := ((A.sort (· ≤ ·)).reverse)[t1].isLt; omega
        have hlt_r : ((((A.sort (· ≤ ·)).reverse)[t1].val + 1 : ℕ) : ℝ) ≤ ((rU + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        linarith
      · rw [hccw_A t2 ht2] at hon
        rw [hrIn_eq, hrIn_eq] at hrad_lt
        have hlt_fin : ((A.sort (· ≤ ·)).reverse)[t2] < ((A.sort (· ≤ ·)).reverse)[t1] := by
          have : ((A.sort (· ≤ ·)).reverse)[t2].val + 1 <
              ((A.sort (· ≤ ·)).reverse)[t1].val + 1 := by exact_mod_cast hrad_lt
          change ((A.sort (· ≤ ·)).reverse)[t2].val < ((A.sort (· ≤ ·)).reverse)[t1].val; omega
        have ht12 : t1 < t2 := by
          rcases lt_trichotomy t1 t2 with h | rfl | h
          · exact h
          · exact absurd hlt_fin (lt_irrefl _)
          · have := List.pairwise_iff_getElem.mp (yesListA_desc A) t2 t1 ht2 ht1 h
            exact absurd (lt_trans hlt_fin this) (lt_irrefl _)
        linarith [yesDeltaA_strictMono l A hρ0 hρ1 t1 t2 ht1 ht2 ht12]
      · rw [hccw_B t2 ht2, htwoPi] at hon
        linarith [(yesDeltaA_bounds l A hA_sum hρ0 hρ1 t1 ht1).2,
          (yesEpsB_bounds l A hB_sum hρ0 hρ1 t2 ht2).2]
    · rw [(hB_do t1 ht1).2, (hB_do t1 ht1).1, hφIn, onArc_iff, directedAngle_cw] at hon
      rcases yes_classify l A y with rfl | rfl | ⟨t2, ht2, rfl⟩ | ⟨t2, ht2, rfl⟩
      · rw [hrU_eq, hrIn_eq] at hrad_lt
        have hlt_nat : (Aᶜ.sort (· ≤ ·))[t1].val + 1 ≤ rU := by
          have := (Aᶜ.sort (· ≤ ·))[t1].isLt; omega
        have hlt_r : (((Aᶜ.sort (· ≤ ·))[t1].val + 1 : ℕ) : ℝ) ≤ (rU : ℝ) := by
          exact_mod_cast hlt_nat
        linarith
      · rw [hrD_eq, hrIn_eq] at hrad_lt
        have hlt_nat : (Aᶜ.sort (· ≤ ·))[t1].val + 1 ≤ rU + 1 := by
          have := (Aᶜ.sort (· ≤ ·))[t1].isLt; omega
        have hlt_r : (((Aᶜ.sort (· ≤ ·))[t1].val + 1 : ℕ) : ℝ) ≤ ((rU + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        linarith
      · rw [hcw_A t2 ht2, htwoPi] at hon
        linarith [(yesEpsB_bounds l A hB_sum hρ0 hρ1 t1 ht1).2,
          (yesDeltaA_bounds l A hA_sum hρ0 hρ1 t2 ht2).2]
      · rw [hcw_B t2 ht2] at hon
        rw [hrIn_eq, hrIn_eq] at hrad_lt
        have hlt_fin : (Aᶜ.sort (· ≤ ·))[t2] < (Aᶜ.sort (· ≤ ·))[t1] := by
          have : (Aᶜ.sort (· ≤ ·))[t2].val + 1 < (Aᶜ.sort (· ≤ ·))[t1].val + 1 := by
            exact_mod_cast hrad_lt
          change (Aᶜ.sort (· ≤ ·))[t2].val < (Aᶜ.sort (· ≤ ·))[t1].val; omega
        have ht21 : t2 < t1 := by
          rcases lt_trichotomy t2 t1 with h | rfl | h
          · exact h
          · exact absurd hlt_fin (lt_irrefl _)
          · have := List.pairwise_iff_getElem.mp (yesListB_asc Aᶜ) t1 t2 ht1 ht2 h
            exact absurd (lt_trans hlt_fin this) (lt_irrefl _)
        linarith [yesEpsB_strictAnti l A hρ0 hρ1 t2 t1 ht2 ht1 ht21]
  rw [RawLabeling.isCrossingFree_iff]
  intro a b hab
  rw [disjoint_leaderTrace_iff_of_ne_radius (hrad_inj a b hab)]
  refine ⟨by rw [RawLabeling.leader_portAngle, RawLabeling.leader_portAngle]
             exact hport_ne a b hab,
    fun hlt => hnot_on_outer a b hab hlt, fun hlt => hnot_on_outer b a hab.symm hlt⟩

private lemma yesLabeling_totalLength_le (l : List ℕ) (A : Finset (Fin (nonzeroEntries l).length))
    (hA_sum : 2 * ∑ i ∈ A, (nonzeroEntries l)[i.val] = (nonzeroEntries l).sum)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (anc : AnchorMode (partitionToOrbital l).features.length) :
    (yesLabeling l A hρ0 hρ1 anc).totalLength ≤ ((partitionToOrbital l).budget : ℝ) := by
  obtain ⟨_, hB_sum⟩ := yes_partition_compl_sum l A hA_sum
  obtain ⟨_, _, _, _, horb_U, horb_D, hA_do, hB_do⟩ :=
    yesLabeling_ports_and_orbs l A hA_sum hρ0 hρ1 anc
  obtain ⟨hrU_eq, hrD_eq, hrIn_eq⟩ := yes_radii l anc
  set inst := (partitionToOrbital l).toOrbitalInstance (partitionToOrbital_wellFormed l) anc
  set L := yesLabeling l A hρ0 hρ1 anc
  let n := (nonzeroEntries l).length
  let S := (nonzeroEntries l).sum
  let N := n + 1
  let M := 8 * N * N
  let R := M * (S + 2)
  let rU := 6 * N * N * (S + 2)
  let rD := rU + 1
  have hlen_I : (partitionToOrbital l).features.length = n + 2 :=
    partitionToOrbital_features_length l
  have hsplit : L.totalLength =
      (∑ j : Fin (partitionToOrbital l).features.length,
        (inst.disk.radius - (inst.features j).radius)) +
      (∑ j : Fin (partitionToOrbital l).features.length,
        (inst.features j).radius * (L.leader j).orbitalAngle) := by
    rw [RawLabeling.totalLength_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Leader.length_eq, leaderLengthFn_eq]
  have hsum_rad : ∑ j : Fin (partitionToOrbital l).features.length, (inst.features j).radius =
      ((rU + rD + ((nonzeroEntries l).zipIdx.map fun p => p.2 + 1).sum : ℕ) : ℝ) := by
    rw [sum_zipIdx_succ (nonzeroEntries l)]
    have huniv : (Finset.univ : Finset (Fin (partitionToOrbital l).features.length)) =
        insert (yesIdxU l) (insert (yesIdxD l) (Finset.univ.image (yesIdxIn l))) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases h0 : j.val = 0
      · left; exact Fin.ext h0
      · by_cases h1 : j.val = 1
        · right; left; exact Fin.ext h1
        · right; right
          have hjlt := j.isLt
          exact ⟨⟨j.val - 2, by omega⟩, Fin.ext (by dsimp only [yesIdxIn]; omega)⟩
    rw [huniv, Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
            not_exists]
          exact ⟨fun h => by
              have := congrArg Fin.val h; dsimp only [yesIdxU, yesIdxD] at this; omega,
            fun i h => by
              have := congrArg Fin.val h; dsimp only [yesIdxU, yesIdxIn] at this; omega⟩),
        Finset.sum_insert (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact fun i h => by
            have := congrArg Fin.val h; dsimp only [yesIdxD, yesIdxIn] at this; omega),
        Finset.sum_image (fun a _ b _ h => yesIdxIn_injective l h), hrU_eq, hrD_eq]
    have hin : ∑ i : Fin n, (inst.features (yesIdxIn l i)).radius =
        ((∑ i : Fin n, (i.val + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => hrIn_eq i
    rw [hin]
    have hcast : (rU : ℝ) + (((rU + 1 : ℕ) : ℝ) + ((∑ i : Fin n, (i.val + 1) : ℕ) : ℝ)) =
        ((rU + rD + ∑ i : Fin n, (i.val + 1) : ℕ) : ℝ) := by
      have hrD_cast : (rD : ℝ) = ((rU + 1 : ℕ) : ℝ) := rfl
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hrD_cast, Nat.cast_add]; ring
    exact hcast
  have hrad_part :
      ∑ j : Fin (partitionToOrbital l).features.length,
        (inst.disk.radius - (inst.features j).radius) =
      (((n + 2) * R -
        (rU + rD + ((nonzeroEntries l).zipIdx.map fun p => p.2 + 1).sum) : ℕ) : ℝ) := by
    have hle_sum :
        rU + rD + ((nonzeroEntries l).zipIdx.map fun p => p.2 + 1).sum ≤ (n + 2) * R := by
      rw [sum_zipIdx_succ (nonzeroEntries l)]
      have h1 : ∑ i : Fin (nonzeroEntries l).length, (i.val + 1) ≤ n * n := sum_inner_le_sq n
      have hN : 1 ≤ N := by omega
      have hNN : 1 ≤ N * N := Nat.mul_pos hN hN
      have hP : 2 ≤ N * N * (S + 2) := by
        calc 2 = 1 * 2 := by ring
          _ ≤ (N * N) * (S + 2) := Nat.mul_le_mul hNN (by omega)
      have h2 : rU + rD ≤ 2 * R := by
        have hr1 : rU + rD = 12 * (N * N * (S + 2)) + 1 := by dsimp only [rD, rU]; ring
        have hr2 : 2 * R = 16 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
        omega
      have h3 : n * n ≤ n * R := Nat.mul_le_mul_left n (by
        have ha : n ≤ N := by omega
        have hb : N ≤ N * N := Nat.le_mul_of_pos_right N hN
        have hc : N * N ≤ N * N * (S + 2) := Nat.le_mul_of_pos_right _ (by omega)
        have hd : R = 8 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
        omega)
      have h4 : (n + 2) * R = n * R + 2 * R := by ring
      omega
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_rad, (partitionToOrbital l).toOrbitalInstance_disk_radius,
      show (partitionToOrbital l).radius = R from partitionToOrbital_radius l, hlen_I,
      Nat.cast_sub hle_sum, ← Nat.cast_mul]
  have horb_term_le : ∀ j : Fin (partitionToOrbital l).features.length,
      (inst.features j).radius * (L.leader j).orbitalAngle ≤
        if j = yesIdxU l ∨ j = yesIdxD l then 0 else (n : ℝ) * 4 := by
    intro j
    rcases yes_classify l A j with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [horb_U]; simp
    · rw [horb_D]; simp
    · have hneU : yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t] ≠ yesIdxU l := fun h => by
        have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxU] at this; omega
      have hneD : yesIdxIn l ((A.sort (· ≤ ·)).reverse)[t] ≠ yesIdxD l := fun h => by
        have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxD] at this; omega
      simp only [hneU, hneD, or_self, ↓reduceIte]
      rw [hrIn_eq, (hA_do t ht).2]
      have hr_le : ((((A.sort (· ≤ ·)).reverse)[t].val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((A.sort (· ≤ ·)).reverse)[t].isLt
      have hδ := yesDeltaA_bounds l A hA_sum hρ0 hρ1 t ht
      have hδ_le : yesDeltaA l A ρ t ht ≤ 4 := hδ.2.le.trans Real.pi_lt_four.le
      nlinarith [hδ.1]
    · have hneU : yesIdxIn l (Aᶜ.sort (· ≤ ·))[t] ≠ yesIdxU l := fun h => by
        have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxU] at this; omega
      have hneD : yesIdxIn l (Aᶜ.sort (· ≤ ·))[t] ≠ yesIdxD l := fun h => by
        have := congrArg Fin.val h; dsimp only [yesIdxIn, yesIdxD] at this; omega
      simp only [hneU, hneD, or_self, ↓reduceIte]
      rw [hrIn_eq, (hB_do t ht).2]
      have hr_le : (((Aᶜ.sort (· ≤ ·))[t].val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Aᶜ.sort (· ≤ ·))[t].isLt
      have hε := yesEpsB_bounds l A hB_sum hρ0 hρ1 t ht
      have hε_le : yesEpsB l A ρ t ht ≤ 4 := hε.2.le.trans Real.pi_lt_four.le
      nlinarith [hε.1]
  have horb_sum_le : ∑ j : Fin (partitionToOrbital l).features.length,
      (inst.features j).radius * (L.leader j).orbitalAngle ≤ ((2 * M : ℕ) : ℝ) := by
    calc
      ∑ j : Fin (partitionToOrbital l).features.length,
          (inst.features j).radius * (L.leader j).orbitalAngle
        ≤ ∑ j : Fin (partitionToOrbital l).features.length,
            (if j = yesIdxU l ∨ j = yesIdxD l then (0 : ℝ) else (n : ℝ) * 4) :=
          Finset.sum_le_sum fun j _ => horb_term_le j
      _ ≤ ∑ _ : Fin (partitionToOrbital l).features.length, ((n : ℝ) * 4) :=
          Finset.sum_le_sum fun j _ => by
            split_ifs
            · positivity
            · exact le_rfl
      _ = ((n + 2 : ℕ) : ℝ) * ((n : ℝ) * 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen_I]
      _ ≤ ((2 * M : ℕ) : ℝ) := by
          have hnat : (n + 2) * (n * 4) ≤ 2 * M := by
            change (n + 2) * (n * 4) ≤ 2 * (8 * (n + 1) * (n + 1))
            nlinarith
          exact_mod_cast hnat
  have hbud_eq : ((partitionToOrbital l).budget : ℝ) =
      (((n + 2) * R - (rU + rD + ((nonzeroEntries l).zipIdx.map fun p => p.2 + 1).sum) : ℕ) : ℝ) +
        ((2 * M : ℕ) : ℝ) := by
    rw [show (partitionToOrbital l).budget =
      (n + 2) * R - (rU + rD + ((nonzeroEntries l).zipIdx.map fun p => p.2 + 1).sum) + 2 * M
      from partitionToOrbital_budget l, Nat.cast_add]
  rw [hsplit, hrad_part, hbud_eq]
  linarith

/-! ### Main YES-Direction Theorem -/

/-- Key geometric YES-direction theorem: for any uniform ratio `ρ ∈ [0, 1]`, if `l ∈ Partition`,
then `I := partitionToOrbital l` admits a strictly crossing-free labeling of `I.toOrbitalInstance`
with uniform ratios `fun _ => ρ` and total length `≤ I.budget`. -/
theorem partitionToOrbital_yes (l : List ℕ) (hpart : l ∈ Partition)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (anc : AnchorMode (partitionToOrbital l).features.length)
    (hanc : match anc with
      | .uniformLocked k _ _ => ρ = k
      | .uniformFree => True
      | .nonUniformLocked K _ _ => ∀ j, K j = ρ
      | .nonUniformFree => True) :
    let I := partitionToOrbital l
    let hwf := partitionToOrbital_wellFormed l
    ∃ L : RawLabeling (I.toOrbitalInstance hwf anc),
      IsValidLabeling (I.toOrbitalInstance hwf anc) L ∧
      L.totalLength ≤ (I.budget : ℝ) := by
  intro I hwf
  obtain ⟨A, hA_sum⟩ := exists_partition_finset l hpart
  let L := yesLabeling l A hρ0 hρ1 anc
  have hcosa : L.SatisfiesCOSA := by
    rw [RawLabeling.satisfiesCOSA_iff, I.toOrbitalInstance_candMode,
      I.toOrbitalInstance_orderMode, I.toOrbitalInstance_anchorMode]
    refine ⟨trivial, trivial, ?_⟩
    cases anc with
    | uniformLocked k hk0 hk1 =>
      dsimp only at hanc
      intro _; exact hanc
    | uniformFree => exact ⟨ρ, hρ0, hρ1, fun _ => rfl⟩
    | nonUniformLocked K h0 h1 =>
      dsimp only at hanc
      intro j; exact (hanc j).symm
    | nonUniformFree => trivial
  exact ⟨L, (isValidLabeling_iff _ L).mpr ⟨hcosa,
    yesLabeling_isCrossingFree l A hA_sum hρ0 hρ1 anc⟩,
    yesLabeling_totalLength_le l A hA_sum hρ0 hρ1 anc⟩

end Papers.arxiv_2403_19052
