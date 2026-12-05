module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2405_15963.LowerBoundsTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intervening-Block Lower Bounds and Offline Tree Average (Section 5.1)

This module proves the deterministic intervening-blocks Kendall distance lower bound, the exact
permutation-average gap identity `sum_perm_gap`, the static offline schedules for `treeReqs` on
both cliques and lines, and the exact average offline cost `m (m - 1) / 4` over `TreeInput q`.
-/

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online

/-! ### Deterministic intervening-blocks Kendall distance lower bound -/

/-- Sorting `r` pairwise-disjoint nonempty contiguous blocks in `π` from left to right. -/
theorem exists_sorted_blocks {n r : ℕ} (π : Equiv.Perm (Fin n))
    (U : Fin r → Finset (Fin n)) (hcontig : ∀ i, IsContiguous π (U i))
    (hne : ∀ i, (U i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ∃ ord : Equiv.Perm (Fin r),
      ∀ a b : Fin r, a < b → ∀ x ∈ U (ord a), ∀ y ∈ U (ord b), π x < π y := by
  classical
  -- Map each block `i` to the minimum position of its elements in `π`.
  let key : Fin r → ℕ := fun i ↦ ((U i).image (fun x ↦ (π x).val)).min' ((hne i).image _)
  have hkey_mem : ∀ i, ∃ x ∈ U i, (π x).val = key i := fun i ↦ by
    have hm := Finset.min'_mem ((U i).image (fun x ↦ (π x).val)) ((hne i).image _)
    rw [Finset.mem_image] at hm
    exact hm
  have hkey_inj : Function.Injective key := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨x, hx, hxk⟩ := hkey_mem i
    obtain ⟨y, hy, hyk⟩ := hkey_mem j
    have hxy : x = y := π.injective (Fin.ext (hxk.trans (hij.trans hyk.symm)))
    exact Finset.disjoint_left.mp (hdisj i j hne_ij) hx (hxy ▸ hy)
  let rank : Fin r → Fin r := fun i ↦
    ⟨(Finset.univ.filter fun j : Fin r ↦ key j < key i).card, by
      have hlt : (Finset.univ.filter fun j : Fin r ↦ key j < key i) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ by
          have : i ∈ Finset.univ.filter fun j : Fin r ↦ key j < key i := by
            rw [h]; exact Finset.mem_univ i
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
      exact (Finset.card_lt_card hlt).trans_eq (Fintype.card_fin r)⟩
  have hrank_lt : ∀ i j, rank i < rank j ↔ key i < key j := by
    intro i j
    have hmono : ∀ a b, key a < key b → rank a < rank b := fun a b hab ↦ by
      change (Finset.univ.filter fun k ↦ key k < key a).card <
        (Finset.univ.filter fun k ↦ key k < key b).card
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_trans (Finset.mem_filter.mp hk).2 hab⟩
      · have ha : a ∈ Finset.univ.filter fun k ↦ key k < key b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
        rw [← heq, Finset.mem_filter] at ha
        exact lt_irrefl _ ha.2
    constructor
    · intro h
      by_contra hnot
      rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
      · exact lt_irrefl _ (lt_trans h (hmono j i hgt))
      · rw [hkey_inj heq] at h; exact lt_irrefl _ h
    · exact hmono i j
  have hrank_inj : Function.Injective rank := fun i j hij ↦ by
    by_contra hne_ij
    rcases lt_or_gt_of_ne (fun h ↦ hne_ij (hkey_inj h)) with h | h
    · exact ne_of_lt ((hrank_lt i j).mpr h) hij
    · exact ne_of_gt ((hrank_lt j i).mpr h) hij
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)
  refine ⟨σ.symm, fun a b hab x hx y hy ↦ ?_⟩
  have hlt_key : key (σ.symm a) < key (σ.symm b) := by
    rw [← hrank_lt]
    change σ (σ.symm a) < σ (σ.symm b)
    simpa using hab
  have hne_ab : σ.symm a ≠ σ.symm b := fun h ↦ (ne_of_lt hab) (σ.symm.injective h)
  rcases block_left_or_right (hcontig (σ.symm a)) (hcontig (σ.symm b))
      (hdisj _ _ hne_ab) with hL | hR
  · exact hL x hx y hy
  · exfalso
    obtain ⟨x₀, hx₀, hxk⟩ := hkey_mem (σ.symm a)
    obtain ⟨y₀, hy₀, hyk⟩ := hkey_mem (σ.symm b)
    have h1 : (π y₀).val < (π x₀).val := hR y₀ hy₀ x₀ hx₀
    omega

/-- Deterministic step-cost lower bound: if `r` disjoint blocks of size `s` are contiguous in `π`
in left-to-right order `ord`, and `π'` makes `U (ord p₁) ∪ U (ord p₂)` contiguous (`p₁ < p₂`),
then `kendallDist π π' ≥ (p₂ - p₁ - 1) * s ^ 2`. -/
private theorem kendallDist_ge_intervening_blocks {n r s : ℕ} {π π' : Equiv.Perm (Fin n)}
    {U : Fin r → Finset (Fin n)} {ord : Equiv.Perm (Fin r)}
    (hcard : ∀ i, (U i).card = s)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hord : ∀ a b : Fin r, a < b → ∀ x ∈ U (ord a), ∀ y ∈ U (ord b), π x < π y)
    {p₁ p₂ : Fin r} (hp : p₁ < p₂)
    (hcontig' : IsContiguous π' (U (ord p₁) ∪ U (ord p₂))) :
    (p₂.val - p₁.val - 1) * (s * s) ≤ kendallDist π π' := by
  classical
  set A := U (ord p₁)
  set B := U (ord p₂)
  set idxMid : Finset (Fin r) := Finset.univ.filter fun k : Fin r ↦ p₁ < k ∧ k < p₂
  set Mid : Finset (Fin n) := idxMid.biUnion fun k ↦ U (ord k)
  have hAB_disj : Disjoint A B := hdisj _ _ (fun h ↦ ne_of_lt hp (ord.injective h))
  have hMid_disj_A : Disjoint Mid A := by
    rw [Finset.disjoint_biUnion_left]
    intro k hk
    have hk1 : p₁ < k := (Finset.mem_filter.mp hk).2.1
    exact hdisj _ _ fun h ↦ ne_of_gt hk1 (ord.injective h)
  have hMid_disj_B : Disjoint Mid B := by
    rw [Finset.disjoint_biUnion_left]
    intro k hk
    have hk2 : k < p₂ := (Finset.mem_filter.mp hk).2.2
    exact hdisj _ _ fun h ↦ ne_of_lt hk2 (ord.injective h)
  have hMid_card : Mid.card = (p₂.val - p₁.val - 1) * s := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj _ _ fun h ↦ hab (ord.injective h))]
    simp_rw [hcard, Finset.sum_const, smul_eq_mul]
    congr 1
    have hp_lt : p₁.val < p₂.val := hp
    have hp₂_lt : p₂.val < r := p₂.isLt
    let emb : Fin (p₂.val - p₁.val - 1) → Fin r := fun t ↦ ⟨p₁.val + 1 + t.val, by omega⟩
    have himg : idxMid = (Finset.univ : Finset (Fin (p₂.val - p₁.val - 1))).image emb := by
      ext k
      simp only [idxMid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
        Fin.lt_def]
      constructor
      · rintro ⟨hk1, hk2⟩
        exact ⟨⟨k.val - (p₁.val + 1), by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨t, rfl⟩
        dsimp only; have := t.isLt; omega
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by
      have := congr_arg Fin.val h; dsimp only [emb] at this; exact Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hMid_between : ∀ y ∈ Mid, (∀ x ∈ A, π x < π y) ∧ (∀ z ∈ B, π y < π z) := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨k, hk, hyk⟩ := hy
    obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨fun x hx ↦ hord p₁ k hk1 x hx y hyk, fun z hz ↦ hord k p₂ hk2 y hyk z hz⟩
  let S : Fin n → Finset (Fin n × Fin n) := fun y ↦
    if ∀ x ∈ A, π' y < π' x then A ×ˢ {y} else {y} ×ˢ B
  have hS_sub : ∀ y ∈ Mid, S y ⊆ leftOfSet π \ leftOfSet π' := by
    intro y hy ⟨u, v⟩ huv
    have hyA : y ∉ A := fun h ↦ Finset.disjoint_left.mp hMid_disj_A hy h
    have hyB : y ∉ B := fun h ↦ Finset.disjoint_left.mp hMid_disj_B hy h
    have hy_disj : Disjoint (A ∪ B) {y} :=
      Finset.disjoint_singleton_right.mpr (by simp [hyA, hyB])
    rw [mem_leftOfSet_sdiff]
    by_cases hL : ∀ x ∈ A, π' y < π' x
    · simp only [S, ite_eq_left hL, Finset.mem_product, Finset.mem_singleton] at huv
      obtain ⟨huA, hv_eq⟩ := huv
      rw [hv_eq]
      exact ⟨(hMid_between y hy).1 u huA, hL u huA⟩
    · simp only [S, ite_eq_right hL, Finset.mem_product, Finset.mem_singleton] at huv
      obtain ⟨hu_eq, hvB⟩ := huv
      rw [hu_eq]
      refine ⟨(hMid_between y hy).2 v hvB, ?_⟩
      rcases block_left_or_right hcontig' (isContiguous_singleton π' y) hy_disj with h1 | h2
      · exact h1 v (Finset.mem_union_right A hvB) y (Finset.mem_singleton_self y)
      · exact absurd (fun x hx ↦ h2 y (Finset.mem_singleton_self y) x (Finset.mem_union_left B hx))
          hL
  have hS_card : ∀ y ∈ Mid, (S y).card = s := by
    intro y _
    by_cases hL : ∀ x ∈ A, π' y < π' x
    · simp [S, ite_eq_left hL, A, hcard]
    · simp [S, ite_eq_right hL, B, hcard]
  have hS_disj : (Mid : Set (Fin n)).PairwiseDisjoint S := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    have hy₁A : y₁ ∉ A := fun h ↦ Finset.disjoint_left.mp hMid_disj_A hy₁ h
    have hy₂A : y₂ ∉ A := fun h ↦ Finset.disjoint_left.mp hMid_disj_A hy₂ h
    have hy₁B : y₁ ∉ B := fun h ↦ Finset.disjoint_left.mp hMid_disj_B hy₁ h
    have hy₂B : y₂ ∉ B := fun h ↦ Finset.disjoint_left.mp hMid_disj_B hy₂ h
    by_cases hL1 : ∀ x ∈ A, π' y₁ < π' x <;> by_cases hL2 : ∀ x ∈ A, π' y₂ < π' x
    · simp only [S, ite_eq_left hL1, Finset.mem_product, Finset.mem_singleton] at h1
      simp only [S, ite_eq_left hL2, Finset.mem_product, Finset.mem_singleton] at h2
      exact hne (h1.2.symm.trans h2.2)
    · simp only [S, ite_eq_left hL1, Finset.mem_product, Finset.mem_singleton] at h1
      simp only [S, ite_eq_right hL2, Finset.mem_product, Finset.mem_singleton] at h2
      exact hy₂A (h2.1 ▸ h1.1)
    · simp only [S, ite_eq_right hL1, Finset.mem_product, Finset.mem_singleton] at h1
      simp only [S, ite_eq_left hL2, Finset.mem_product, Finset.mem_singleton] at h2
      exact hy₁A (h1.1 ▸ h2.1)
    · simp only [S, ite_eq_right hL1, Finset.mem_product, Finset.mem_singleton] at h1
      simp only [S, ite_eq_right hL2, Finset.mem_product, Finset.mem_singleton] at h2
      exact hne (h1.1.symm.trans h2.1)
  have hsub : Mid.biUnion S ⊆ leftOfSet π \ leftOfSet π' :=
    Finset.biUnion_subset.mpr hS_sub
  rw [kendallDist_eq_card_sdiff]
  calc (p₂.val - p₁.val - 1) * (s * s) = Mid.card * s := by rw [hMid_card, mul_assoc]
    _ = ∑ y ∈ Mid, (S y).card := by
        rw [Finset.sum_congr rfl hS_card, Finset.sum_const, smul_eq_mul]
    _ = (Mid.biUnion S).card := (Finset.card_biUnion hS_disj).symm
    _ ≤ (leftOfSet π \ leftOfSet π').card := Finset.card_le_card hsub

/-- Symmetric version of `kendallDist_ge_intervening_blocks` for arbitrary distinct `p₁ ≠ p₂`. -/
theorem kendallDist_ge_intervening_blocks_ne {n r s : ℕ} {π π' : Equiv.Perm (Fin n)}
    {U : Fin r → Finset (Fin n)} {ord : Equiv.Perm (Fin r)}
    (hcard : ∀ i, (U i).card = s)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hord : ∀ a b : Fin r, a < b → ∀ x ∈ U (ord a), ∀ y ∈ U (ord b), π x < π y)
    {p₁ p₂ : Fin r} (hne : p₁ ≠ p₂)
    (hcontig' : IsContiguous π' (U (ord p₁) ∪ U (ord p₂))) :
    (Int.natAbs ((p₁.val : ℤ) - (p₂.val : ℤ)) - 1) * (s * s) ≤ kendallDist π π' := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := kendallDist_ge_intervening_blocks hcard hdisj hord hlt hcontig'
    have heq : Int.natAbs ((p₁.val : ℤ) - (p₂.val : ℤ)) = p₂.val - p₁.val := by
      have : p₁.val < p₂.val := hlt; omega
    rwa [heq]
  · rw [Finset.union_comm] at hcontig'
    have h1 := kendallDist_ge_intervening_blocks hcard hdisj hord hgt hcontig'
    have heq : Int.natAbs ((p₁.val : ℤ) - (p₂.val : ℤ)) = p₁.val - p₂.val := by
      have : p₂.val < p₁.val := hgt; omega
    rwa [heq]

/-! ### Exact permutation-average identities -/

/-- Exact sum of `(Int.natAbs (a - b) - 1)` over all ordered distinct pairs in `Fin r`. -/
private theorem sum_ordered_pairs_gap (r : ℕ) :
    3 * ∑ p ∈ (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2),
        (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1) =
      r * (r - 1) * (r - 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    -- Split ordered distinct pairs in `Fin (r + 1)` into: both `< r`, or one equals `r`.
    set S := Finset.univ.filter fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1 ≠ p.2
    set S_old := S.filter fun p ↦ p.1.val < r ∧ p.2.val < r
    set S_new := S.filter fun p ↦ ¬ (p.1.val < r ∧ p.2.val < r)
    have hsplit : ∑ p ∈ S, (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1) =
        ∑ p ∈ S_old, (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1) +
        ∑ p ∈ S_new, (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1) :=
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    have hold : ∑ p ∈ S_old, (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1) =
        ∑ p ∈ (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2),
          (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1) := by
      refine Finset.sum_bij (fun p hp ↦ (⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩,
          ⟨p.2.val, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
        exact fun h ↦ hp1 (Fin.ext h)
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      · intro ⟨a, b⟩ hab
        have hne : a ≠ b := (Finset.mem_filter.mp hab).2
        refine ⟨(Fin.castSucc a, Fin.castSucc b), ?_, by simp⟩
        simp only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨fun h ↦ hne (Fin.castSucc_injective r h), a.isLt, b.isLt⟩
      · intro p _; rfl
    have hnew : ∑ p ∈ S_new, (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1) =
        r * (r - 1) := by
      set S_L := (Finset.univ : Finset (Fin r)).image fun a ↦ (Fin.castSucc a, Fin.last r)
      set S_R := (Finset.univ : Finset (Fin r)).image fun b ↦ (Fin.last r, Fin.castSucc b)
      have hunion : S_new = S_L ∪ S_R := by
        ext ⟨a, b⟩
        simp only [S_new, S, S_L, S_R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hne, hnot⟩
          by_cases ha : a.val < r
          · have hb : b = Fin.last r :=
              Fin.ext (by simp only [Fin.val_last]; have := b.isLt; omega)
            exact Or.inl ⟨⟨a.val, ha⟩, Fin.ext rfl, hb.symm⟩
          · have ha' : a = Fin.last r :=
              Fin.ext (by simp only [Fin.val_last]; have := a.isLt; omega)
            have hb : b.val < r := by
              have hne' : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
              have := a.isLt; have := b.isLt; omega
            exact Or.inr ⟨⟨b.val, hb⟩, ha'.symm, Fin.ext rfl⟩
        · rintro (⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
          · exact ⟨fun h ↦ absurd (congr_arg Fin.val h) (by simp; omega),
              fun h ↦ by simp at h⟩
          · exact ⟨fun h ↦ absurd (congr_arg Fin.val h) (by simp; omega),
              fun h ↦ by simp at h⟩
      have hdisj : Disjoint S_L S_R := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨x, _, hx⟩ := h1; obtain ⟨y, _, hy⟩ := h2
        have : (Fin.castSucc x).val = (Fin.last r).val :=
          congr_arg (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.val) (hx.trans hy.symm)
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      rw [hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h ↦ Fin.castSucc_injective r (Prod.mk.inj h).1),
        Finset.sum_image (fun x _ y _ h ↦ Fin.castSucc_injective r (Prod.mk.inj h).2)]
      have hL_sum :
          ∑ x : Fin r, (Int.natAbs (((Fin.castSucc x).val : ℤ) - ((Fin.last r).val : ℤ)) - 1) =
          ∑ k ∈ Finset.range r, (r - 1 - k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Fin.val_castSucc, Fin.val_last]
        have hx := x.isLt; omega
      have hR_sum :
          ∑ x : Fin r, (Int.natAbs (((Fin.last r).val : ℤ) - ((Fin.castSucc x).val : ℤ)) - 1) =
          ∑ k ∈ Finset.range r, (r - 1 - k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Fin.val_castSucc, Fin.val_last]
        have hx := x.isLt; omega
      rw [hL_sum, hR_sum, ← two_mul]
      have htri : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, (m - 1 - k) = m * (m - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, add_zero]
          have hshift : ∑ k ∈ Finset.range m', (m' - k) =
              (∑ k ∈ Finset.range m', (m' - 1 - k)) + m' := by
            have h1 : ∑ k ∈ Finset.range m', (m' - k) =
                ∑ k ∈ Finset.range m', ((m' - 1 - k) + 1) :=
              Finset.sum_congr rfl fun k hk ↦ by
                have := Finset.mem_range.mp hk; omega
            rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
          rw [hshift, mul_add, ihm]
          cases m' with
          | zero => simp
          | succ m'' => simp only [Nat.add_sub_cancel]; ring
      exact htri r
    rw [hsplit, hold, hnew, mul_add, ih]
    cases r with
    | zero => simp
    | succ r' =>
      cases r' with
      | zero => simp
      | succ r'' =>
        simp only [Nat.add_sub_cancel]
        have h1 : r'' + 1 + 1 - 2 = r'' := by omega
        have h2 : r'' + 1 + 1 + 1 - 2 = r'' + 1 := by omega
        rw [h1, h2]
        ring

/-- For any function `f : Fin r → Fin r → ℕ` and `r ≥ 2`, averaging `f (τ 0) (τ 1)` over all
permutations `τ : Equiv.Perm (Fin r)` equals the average of `f a b` over all `r * (r - 1)`
ordered distinct pairs `(a, b)`. -/
private theorem sum_perm_pair_eq {r : ℕ} (hr : 2 ≤ r) (f : Fin r → Fin r → ℕ) :
    r * (r - 1) * ∑ τ : Equiv.Perm (Fin r), f (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩) =
      Fintype.card (Equiv.Perm (Fin r)) *
        ∑ p ∈ (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2), f p.1 p.2 := by
  classical
  set P := Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2
  have hP_card : P.card = r * (r - 1) := by
    have heq : P = (Finset.univ : Finset (Fin r)).offDiag := by ext ⟨a, b⟩; simp [P]
    rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hmul : r * r - r = r * (r - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    exact hmul
  -- For any two ordered distinct pairs `(a₁, b₁)`, `(a₂, b₂)`, the fibers `{τ | τ 0 = a, τ 1 = b}`
  -- have the same cardinality.
  let fib : Fin r × Fin r → Finset (Equiv.Perm (Fin r)) := fun p ↦
    Finset.univ.filter fun τ : Equiv.Perm (Fin r) ↦
      τ ⟨0, by omega⟩ = p.1 ∧ τ ⟨1, by omega⟩ = p.2
  have hfib_eq : ∀ p ∈ P, (fib p).card = (fib (⟨0, by omega⟩, ⟨1, by omega⟩)).card := by
    intro ⟨a, b⟩ hp
    have hab : a ≠ b := (Finset.mem_filter.mp hp).2
    -- Construct an explicit permutation `g` sending `0 ↦ a` and `1 ↦ b`.
    let g₁ : Equiv.Perm (Fin r) := Equiv.swap ⟨0, by omega⟩ a
    let g₂ : Equiv.Perm (Fin r) := Equiv.swap (g₁ ⟨1, by omega⟩) b
    let g : Equiv.Perm (Fin r) := g₁.trans g₂
    have hg0 : g ⟨0, by omega⟩ = a := by
      dsimp only [g, Equiv.trans_apply]
      have h1 : g₁ ⟨0, by omega⟩ = a := Equiv.swap_apply_left _ _
      rw [h1]
      have hne1 : a ≠ g₁ ⟨1, by omega⟩ := fun h ↦ by
        have := g₁.injective (h1.trans h)
        exact absurd (congr_arg Fin.val this) (by dsimp only; omega)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hab
    have hg1 : g ⟨1, by omega⟩ = b := by
      dsimp only [g, Equiv.trans_apply]
      exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun τ _ ↦ τ.trans g.symm) ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hτ).2
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      exact ⟨by rw [h0, ← hg0, Equiv.symm_apply_apply],
        by rw [h1, ← hg1, Equiv.symm_apply_apply]⟩
    · intro τ₁ _ τ₂ _ h
      apply Equiv.ext; intro x
      have hx := Equiv.congr_fun h x
      simp only [Equiv.trans_apply] at hx
      exact g.symm.injective hx
    · intro σ hσ
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hσ).2
      refine ⟨σ.trans g, ?_, by ext x; simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      exact ⟨by rw [h0, hg0], by rw [h1, hg1]⟩
  have hpart : ∀ g : Equiv.Perm (Fin r) → ℕ,
      ∑ τ : Equiv.Perm (Fin r), g τ = ∑ p ∈ P, ∑ τ ∈ fib p, g τ := fun g ↦ by
    rw [← Finset.sum_biUnion]
    · congr 1; ext τ
      simp only [Finset.mem_univ, Finset.mem_biUnion, P, fib, Finset.mem_filter, true_and,
        true_iff]
      refine ⟨(τ ⟨0, by omega⟩, τ ⟨1, by omega⟩), ?_, rfl, rfl⟩
      intro heq
      exact absurd (congr_arg Fin.val (τ.injective heq)) (by dsimp only; omega)
    · intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro τ h1 h2
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
  have hcard_tot : Fintype.card (Equiv.Perm (Fin r)) =
      r * (r - 1) * (fib (⟨0, by omega⟩, ⟨1, by omega⟩)).card := by
    calc Fintype.card (Equiv.Perm (Fin r)) = ∑ _τ : Equiv.Perm (Fin r), 1 := by simp
      _ = ∑ p ∈ P, ∑ _τ ∈ fib p, 1 := hpart (fun _ ↦ 1)
      _ = ∑ p ∈ P, (fib p).card := by simp
      _ = ∑ _p ∈ P, (fib (⟨0, by omega⟩, ⟨1, by omega⟩)).card := Finset.sum_congr rfl hfib_eq
      _ = r * (r - 1) * (fib (⟨0, by omega⟩, ⟨1, by omega⟩)).card := by
          rw [Finset.sum_const, smul_eq_mul, hP_card]
  have hsum_f : ∑ τ : Equiv.Perm (Fin r), f (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩) =
      (fib (⟨0, by omega⟩, ⟨1, by omega⟩)).card * ∑ p ∈ P, f p.1 p.2 := by
    calc ∑ τ : Equiv.Perm (Fin r), f (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩)
        = ∑ p ∈ P, ∑ τ ∈ fib p, f (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩) := hpart _
      _ = ∑ p ∈ P, (fib p).card * f p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_congr rfl (fun τ hτ ↦ by
            obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hτ).2; rw [h0, h1]),
            Finset.sum_const, smul_eq_mul]
      _ = ∑ p ∈ P, (fib (⟨0, by omega⟩, ⟨1, by omega⟩)).card * f p.1 p.2 :=
          Finset.sum_congr rfl fun p hp ↦ by rw [hfib_eq p hp]
      _ = (fib (⟨0, by omega⟩, ⟨1, by omega⟩)).card * ∑ p ∈ P, f p.1 p.2 :=
          (Finset.mul_sum _ _ _).symm
  rw [hcard_tot, hsum_f]
  ring

/-- Combined permutation average of `Int.natAbs ((ord.symm (τ 0)) - (ord.symm (τ 1))) - 1`. -/
theorem sum_perm_gap {r : ℕ} (hr : 2 ≤ r) (ord : Equiv.Perm (Fin r)) :
    3 * ∑ τ : Equiv.Perm (Fin r),
        (Int.natAbs (((ord.symm (τ ⟨0, by omega⟩)).val : ℤ) -
          ((ord.symm (τ ⟨1, by omega⟩)).val : ℤ)) - 1) =
      Fintype.card (Equiv.Perm (Fin r)) * (r - 2) := by
  have hreidx :
      ∑ τ : Equiv.Perm (Fin r),
        (Int.natAbs (((ord.symm (τ ⟨0, by omega⟩)).val : ℤ) -
          ((ord.symm (τ ⟨1, by omega⟩)).val : ℤ)) - 1) =
      ∑ τ : Equiv.Perm (Fin r),
        (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1) := by
    refine Fintype.sum_equiv (Equiv.mulLeft ord.symm) _ _ fun τ ↦ rfl
  rw [hreidx]
  have h1 := sum_perm_pair_eq hr (fun a b : Fin r ↦ Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) - 1)
  have h2 := sum_ordered_pairs_gap r
  have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have h3 : r * (r - 1) * (3 * ∑ τ : Equiv.Perm (Fin r),
      (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1)) =
      r * (r - 1) * (Fintype.card (Equiv.Perm (Fin r)) * (r - 2)) := by
    calc r * (r - 1) * (3 * ∑ τ : Equiv.Perm (Fin r),
            (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1))
        = 3 * (r * (r - 1) * ∑ τ : Equiv.Perm (Fin r),
            (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1)) := by
          ring
      _ = 3 * (Fintype.card (Equiv.Perm (Fin r)) *
            ∑ p ∈ (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2),
              (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1)) := by rw [h1]
      _ = Fintype.card (Equiv.Perm (Fin r)) *
            (3 * ∑ p ∈ (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2),
              (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1)) := by ring
      _ = Fintype.card (Equiv.Perm (Fin r)) * (r * (r - 1) * (r - 2)) := by rw [h2]
      _ = r * (r - 1) * (Fintype.card (Equiv.Perm (Fin r)) * (r - 2)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos h3


/-! ### Static offline schedule and exact average offline cost -/

/-- Final target permutation `π_final` for `input`: maps `L_final[i]` to position `i` for `i < 2^q`,
and fixes every vertex `v ≥ 2^q`. -/
noncomputable def treeFinalPerm {n q : ℕ} (hm : 2 ^ q ≤ n) (input : TreeInput q) :
    Equiv.Perm (Fin n) := by
  classical
  let L := treeBlocks hm input q le_rfl ⟨0, by simp⟩
  have hlen : L.length = 2 ^ q := treeBlocks_length hm input q le_rfl _
  have hnd := (treeBlocks_nodup_and_disjoint hm input q le_rfl).1 ⟨0, by simp⟩
  have hcov := (treeBlocks_nodup_and_disjoint hm input q le_rfl).2.2
  let f : Fin n → Fin n := fun v ↦
    if hv : v.val < 2 ^ q then
      have hmem : v ∈ L := by
        obtain ⟨i, hi⟩ := (hcov v).mp hv
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
          have h1 : 2 ^ (q - q) = 1 := by simp
          have := i.isLt; dsimp only; omega)
        rwa [hi0] at hi
      ⟨L.idxOf v, lt_of_lt_of_le (hlen ▸ List.idxOf_lt_length_of_mem hmem) hm⟩
    else v
  have hfinj : Function.Injective f := by
    intro u v huv
    by_cases hu : u.val < 2 ^ q <;> by_cases hv : v.val < 2 ^ q
    · simp only [f, dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv),
        Fin.mk.injEq] at huv
      have huL : u ∈ L := by
        obtain ⟨i, hi⟩ := (hcov u).mp hu
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
          have h1 : 2 ^ (q - q) = 1 := by simp
          have := i.isLt; dsimp only; omega)
        rwa [hi0] at hi
      have hvL : v ∈ L := by
        obtain ⟨i, hi⟩ := (hcov v).mp hv
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
          have h1 : 2 ^ (q - q) = 1 := by simp
          have := i.isLt; dsimp only; omega)
        rwa [hi0] at hi
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem huL)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvL)
      exact h1.symm.trans ((by congr 1 : L[L.idxOf u]'(List.idxOf_lt_length_of_mem huL) =
        L[L.idxOf v]'(List.idxOf_lt_length_of_mem hvL)).trans h2)
    · exfalso
      simp only [f, dite_eq_left_of_eq_true (eq_true hu),
        dite_eq_right_of_eq_false (eq_false hv)] at huv
      have huL : u ∈ L := by
        obtain ⟨i, hi⟩ := (hcov u).mp hu
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
          have h1 : 2 ^ (q - q) = 1 := by simp
          have := i.isLt; dsimp only; omega)
        rwa [hi0] at hi
      have hlt : L.idxOf u < 2 ^ q := hlen ▸ List.idxOf_lt_length_of_mem huL
      have := congr_arg Fin.val huv; dsimp only at this; omega
    · exfalso
      simp only [f, dite_eq_right_of_eq_false (eq_false hu),
        dite_eq_left_of_eq_true (eq_true hv)] at huv
      have hvL : v ∈ L := by
        obtain ⟨i, hi⟩ := (hcov v).mp hv
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
          have h1 : 2 ^ (q - q) = 1 := by simp
          have := i.isLt; dsimp only; omega)
        rwa [hi0] at hi
      have hlt : L.idxOf v < 2 ^ q := hlen ▸ List.idxOf_lt_length_of_mem hvL
      have := congr_arg Fin.val huv; dsimp only at this; omega
    · simp only [f, dite_eq_right_of_eq_false (eq_false hu),
        dite_eq_right_of_eq_false (eq_false hv)] at huv
      exact huv
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

/-- `treeFinalPerm` maps the `i`-th vertex of the root block to position `i`. -/
theorem treeFinalPerm_apply_getElem {n q : ℕ} (hm : 2 ^ q ≤ n) (input : TreeInput q)
    (i : ℕ) (hi : i < (treeBlocks hm input q le_rfl ⟨0, by simp⟩).length) :
    (treeFinalPerm hm input ((treeBlocks hm input q le_rfl ⟨0, by simp⟩)[i]'hi)).val = i := by
  classical
  set L := treeBlocks hm input q le_rfl ⟨0, by simp⟩
  have hnd := (treeBlocks_nodup_and_disjoint hm input q le_rfl).1 ⟨0, by simp⟩
  have hcov := (treeBlocks_nodup_and_disjoint hm input q le_rfl).2.2
  have hv : (L[i]'hi).val < 2 ^ q := (hcov _).mpr ⟨⟨0, by simp⟩, List.getElem_mem hi⟩
  unfold treeFinalPerm
  dsimp only [Equiv.ofBijective_apply]
  rw [dite_eq_left_of_eq_true (eq_true hv)]
  exact List.Nodup.idxOf_getElem hnd i hi

/-- `treeFinalPerm` fixes all vertices `v ≥ 2 ^ q`. -/
theorem treeFinalPerm_apply_ge {n q : ℕ} (hm : 2 ^ q ≤ n) (input : TreeInput q)
    {v : Fin n} (hv : 2 ^ q ≤ v.val) : treeFinalPerm hm input v = v := by
  classical
  unfold treeFinalPerm
  dsimp only [Equiv.ofBijective_apply]
  rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr hv))]

/-- `treeFinalPerm` maps `{v | v < 2 ^ q}` into `{v | v < 2 ^ q}`. -/
theorem treeFinalPerm_apply_lt {n q : ℕ} (hm : 2 ^ q ≤ n) (input : TreeInput q)
    {v : Fin n} (hv : v.val < 2 ^ q) : (treeFinalPerm hm input v).val < 2 ^ q := by
  classical
  set L := treeBlocks hm input q le_rfl ⟨0, by simp⟩
  have hlen : L.length = 2 ^ q := treeBlocks_length hm input q le_rfl _
  have hcov := (treeBlocks_nodup_and_disjoint hm input q le_rfl).2.2
  have hvL : v ∈ L := by
    obtain ⟨i, hi⟩ := (hcov v).mp hv
    have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
      have h1 : 2 ^ (q - q) = 1 := by simp
      have := i.isLt; dsimp only; omega)
    rwa [hi0] at hi
  unfold treeFinalPerm
  dsimp only [Equiv.ofBijective_apply]
  rw [dite_eq_left_of_eq_true (eq_true hv)]
  change L.idxOf v < 2 ^ q
  have hlt := List.idxOf_lt_length_of_mem hvL
  omega

/-- `treeFinalPerm` is a MinLA of every line-graph prefix of `treeReqs`. -/
theorem treeFinalPerm_isMinLA_line_prefix {n q : ℕ} (hm : 2 ^ q ≤ n) (input : TreeInput q)
    (reqs₁ : List (Fin n × Fin n)) (hpre : reqs₁ <+: treeReqs hm input) :
    IsMinLA (lineGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁) (treeFinalPerm hm input) := by
  set L := treeBlocks hm input q le_rfl ⟨0, by simp⟩
  have hpref_full : treePrefixLevels hm input q = treeReqs hm input :=
    treePrefixLevels_full hm input
  have hPL := (lineGraphAfter_treePrefix_pathOrders hm input q le_rfl).1 ⟨0, by simp⟩
  have hG_full := lineGraphAfter (⊥ : SimpleGraph (Fin n)) (treeReqs hm input)
  rw [hpref_full] at hPL
  have hmin_full : IsMinLA (lineGraphAfter (⊥ : SimpleGraph (Fin n)) (treeReqs hm input))
      (treeFinalPerm hm input) := by
    have hln : IsLineGraph (lineGraphAfter (⊥ : SimpleGraph (Fin n)) (treeReqs hm input)) := by
      have : ∀ (G : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
          IsLineGraph G → IsLineGraph (lineGraphAfter G rs) := fun G rs ↦ by
        induction rs generalizing G with
        | nil => intro h; rw [lineGraphAfter_nil]; exact h
        | cons r rs ih =>
          intro h; rw [lineGraphAfter_cons]; exact ih _ (isLineGraph_lineMergeStep h r)
      exact this ⊥ _ isLineGraph_bot
    rw [isMinLA_lineGraph_iff hln]
    intro u v huv
    have hcov := (treeBlocks_nodup_and_disjoint hm input q le_rfl).2.2
    have hV := (lineGraphAfter_treePrefix_pathOrders hm input q le_rfl).2.1
    rw [hpref_full] at hV
    have hu_lt : u.val < 2 ^ q := by
      by_contra hge
      have hcomp := hV u (by omega)
      have hv_mem : v ∈ compFinset (lineGraphAfter ⊥ (treeReqs hm input)) u :=
        mem_compFinset.mpr huv.reachable
      rw [hcomp, Finset.mem_singleton] at hv_mem
      exact huv.ne hv_mem.symm
    have hv_lt : v.val < 2 ^ q := by
      by_contra hge
      have hcomp := hV v (by omega)
      have hu_mem : u ∈ compFinset (lineGraphAfter ⊥ (treeReqs hm input)) v :=
        mem_compFinset.mpr huv.symm.reachable
      rw [hcomp, Finset.mem_singleton] at hu_mem
      exact huv.ne hu_mem
    have huL : u ∈ L.toFinset := by
      obtain ⟨i, hi⟩ := (hcov u).mp hu_lt
      have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
        have h1 : 2 ^ (q - q) = 1 := by simp
        have := i.isLt; dsimp only; omega)
      rw [hi0] at hi
      exact List.mem_toFinset.mpr hi
    have hvL : v ∈ L.toFinset := by
      obtain ⟨i, hi⟩ := (hcov v).mp hv_lt
      have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
        have h1 : 2 ^ (q - q) = 1 := by simp
        have := i.isLt; dsimp only; omega)
      rw [hi0] at hi
      exact List.mem_toFinset.mpr hi
    obtain ⟨_, _, _, honly⟩ := isPathOrder_iff.mp hPL
    obtain ⟨i, hi, hpair⟩ := honly u huL v hvL huv
    rw [edgeStretch_eq_one_iff]
    have h1 := treeFinalPerm_apply_getElem hm input i (by omega)
    have h2 := treeFinalPerm_apply_getElem hm input (i + 1) hi
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hln_pre : IsLineGraph (lineGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁) := by
    have : ∀ (G : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
        IsLineGraph G → IsLineGraph (lineGraphAfter G rs) := fun G rs ↦ by
      induction rs generalizing G with
      | nil => intro h; rw [lineGraphAfter_nil]; exact h
      | cons r rs ih =>
        intro h; rw [lineGraphAfter_cons]; exact ih _ (isLineGraph_lineMergeStep h r)
    exact this ⊥ _ isLineGraph_bot
  have hln_full : IsLineGraph (lineGraphAfter (⊥ : SimpleGraph (Fin n)) (treeReqs hm input)) := by
    have : ∀ (G : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
        IsLineGraph G → IsLineGraph (lineGraphAfter G rs) := fun G rs ↦ by
      induction rs generalizing G with
      | nil => intro h; rw [lineGraphAfter_nil]; exact h
      | cons r rs ih =>
        intro h; rw [lineGraphAfter_cons]; exact ih _ (isLineGraph_lineMergeStep h r)
    exact this ⊥ _ isLineGraph_bot
  have hle : lineGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁ ≤
      lineGraphAfter (⊥ : SimpleGraph (Fin n)) (treeReqs hm input) := by
    obtain ⟨rs₂, hrs⟩ := hpre
    rw [← hrs, lineGraphAfter_append]
    have hmono : ∀ (G : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
        G ≤ lineGraphAfter G rs := fun G rs ↦ by
      induction rs generalizing G with
      | nil => rw [lineGraphAfter_nil]
      | cons r rs ih => rw [lineGraphAfter_cons]; exact le_trans (le_lineMergeStep G r) (ih _)
    exact hmono _ rs₂
  exact isMinLA_lineGraph_of_le hln_pre hln_full hle hmin_full

/-- Every connected component of `cliqueGraphAfter ⊥ reqs₁` for any prefix `reqs₁` of
`treeReqs hm input` is contiguous in `treeFinalPerm hm input`, so `treeFinalPerm hm input` is a
MinLA of every prefix clique graph as well! -/
theorem treeFinalPerm_isMinLA_clique_prefix {n q : ℕ} (hm : 2 ^ q ≤ n)
    (input : TreeInput q) (reqs₁ : List (Fin n × Fin n)) (hpre : reqs₁ <+: treeReqs hm input) :
    IsMinLA (cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁) (treeFinalPerm hm input) := by
  -- Notice `lineGraphAfter ⊥ reqs₁` and `cliqueGraphAfter ⊥ reqs₁` have the EXACT same connected
  -- components on `reqs₁ <+: treeReqs hm input` (every merge in `treeReqs` is valid for lines!).
  -- In fact, `IsMinLA` of `lineGraphAfter ⊥ reqs₁` implies EVERY component of `lineGraphAfter` is
  -- contiguous, and `lineGraphAfter ≤ cliqueGraphAfter` while every clique edge is between vertices
  -- already reachable in `lineGraphAfter`!
  have hsame_reach : ∀ (rs : List (Fin n × Fin n)), rs <+: treeReqs hm input →
      ∀ u v : Fin n,
        (cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) rs).Reachable u v ↔
          (lineGraphAfter (⊥ : SimpleGraph (Fin n)) rs).Reachable u v := by
    intro rs hrs
    induction rs using List.reverseRecOn with
    | nil => intro u v; rw [cliqueGraphAfter_nil, lineGraphAfter_nil]
    | append_singleton rs r ih =>
      have hrs_pre : rs <+: treeReqs hm input := (List.prefix_append rs [r]).trans hrs
      have hih := ih hrs_pre
      -- Show `IsValidLineMerge (lineGraphAfter ⊥ rs) r` from prefix `rs ++ [r]` of `treeReqs`:
      have hval : IsValidLineMerge (lineGraphAfter (⊥ : SimpleGraph (Fin n)) rs) r := by
        -- Identify the unique `(ℓ, j)` where `r` sits in `treeReqs`:
        have hlen_lt : rs.length < (treeReqs hm input).length := by
          obtain ⟨t, ht⟩ := hrs
          have := congr_arg List.length ht
          simp only [List.length_append, List.length_singleton] at this
          omega
        have hrs_take : rs = (treeReqs hm input).take rs.length := by
          obtain ⟨t, ht⟩ := hrs
          rw [← ht, List.append_assoc, List.take_left']
          rfl
        have hr_get : r = (treeReqs hm input)[rs.length]'hlen_lt := by
          obtain ⟨t, ht⟩ := hrs
          simp only [← ht, List.append_assoc, List.getElem_append_right (le_refl _),
            Nat.sub_self, List.cons_append, List.nil_append, List.getElem_cons_zero]
        obtain ⟨ℓ, j, htake, hget⟩ := treeReqs_take_and_getElem hm input rs.length hlen_lt
        rw [hrs_take, htake, hr_get, hget]
        exact (treePrefixStep_components hm input ℓ j).2.1
      have hnrC : ¬ (cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) rs).Reachable r.1 r.2 := by
        rw [hih r.1 r.2]; exact (isValidLineMerge_iff.mp hval).1
      intro u v
      rw [cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil,
        lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil,
        reachable_cliqueMergeStep_iff hnrC]
      have hlr : (lineMergeStep (lineGraphAfter ⊥ rs) r).Reachable u v ↔
          (lineGraphAfter ⊥ rs).Reachable u v ∨
          ((lineGraphAfter ⊥ rs).Reachable r.1 u ∧ (lineGraphAfter ⊥ rs).Reachable r.2 v) ∨
          ((lineGraphAfter ⊥ rs).Reachable r.2 u ∧ (lineGraphAfter ⊥ rs).Reachable r.1 v) := by
        constructor
        · rintro ⟨w⟩
          induction w with
          | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
          | @cons a b c hab _ ih' =>
            rw [adj_lineMergeStep_iff hval] at hab
            rcases hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ih' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (hG.reachable.trans h)
              · exact Or.inr (Or.inl ⟨h1.trans hG.symm.reachable, h2⟩)
              · exact Or.inr (Or.inr ⟨h1.trans hG.symm.reachable, h2⟩)
            · rcases ih' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
              · exact Or.inl h2
            · rcases ih' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact Or.inl h2
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · have hle := le_lineMergeStep (lineGraphAfter ⊥ rs) r
          have hadj12 : (lineMergeStep (lineGraphAfter ⊥ rs) r).Adj r.1 r.2 := by
            rw [adj_lineMergeStep_iff hval]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h.mono hle
          · exact ((h1.symm.mono hle).trans hadj12.reachable).trans (h2.mono hle)
          · exact ((h1.symm.mono hle).trans hadj12.symm.reachable).trans (h2.mono hle)
      rw [hlr, hih u v, hih r.1 u, hih r.2 v, hih r.2 u, hih r.1 v]
  have hcl : IsCliqueGraph (cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁) := by
    have : ∀ (G : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
        IsCliqueGraph G → IsCliqueGraph (cliqueGraphAfter G rs) := fun G rs ↦ by
      induction rs generalizing G with
      | nil => intro h; rw [cliqueGraphAfter_nil]; exact h
      | cons r rs ih =>
        intro h; rw [cliqueGraphAfter_cons]; exact ih _ (isCliqueGraph_cliqueMergeStep h r)
    exact this ⊥ _ isCliqueGraph_bot
  have hln : IsLineGraph (lineGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁) := by
    have : ∀ (G : SimpleGraph (Fin n)) (rs : List (Fin n × Fin n)),
        IsLineGraph G → IsLineGraph (lineGraphAfter G rs) := fun G rs ↦ by
      induction rs generalizing G with
      | nil => intro h; rw [lineGraphAfter_nil]; exact h
      | cons r rs ih =>
        intro h; rw [lineGraphAfter_cons]; exact ih _ (isLineGraph_lineMergeStep h r)
    exact this ⊥ _ isLineGraph_bot
  have hmin_ln := treeFinalPerm_isMinLA_line_prefix hm input reqs₁ hpre
  rw [isMinLA_cliqueGraph_iff hcl]
  intro C hC
  obtain ⟨v, rfl⟩ := mem_components_iff.mp hC
  have hceq : compFinset (cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁) v =
      compFinset (lineGraphAfter (⊥ : SimpleGraph (Fin n)) reqs₁) v := by
    ext u; simp only [mem_compFinset]; exact hsame_reach reqs₁ hpre v u
  rw [hceq]
  exact isMinLA_lineGraph_contiguous hln hmin_ln (compFinset_mem_components _ v)

/-- Static offline schedule for `cliqueProblem n` moving to `π` on the first request and staying
at `π` thereafter. -/
noncomputable def staticCliqueOffStates {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) : List (Fin n × Fin n) → List (cliqueProblem n).State
  | [] => []
  | r :: rs => (cliqueMergeStep G r, π) :: staticCliqueOffStates (cliqueMergeStep G r) π rs

/-- Static offline schedule for `lineProblem n` moving to `π` on the first request and staying
at `π` thereafter. -/
noncomputable def staticLineOffStates {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) : List (Fin n × Fin n) → List (lineProblem n).State
  | [] => []
  | r :: rs => (lineMergeStep G r, π) :: staticLineOffStates (lineMergeStep G r) π rs

/-- Static offline schedule validity and cost `kendallDist 1 (treeFinalPerm input)` for cliques. -/
theorem staticCliqueOffStates_valid_and_cost {n q : ℕ} (hm : 2 ^ q ≤ n)
    (input : TreeInput q) (hq : 1 ≤ q) :
    let reqs := treeReqs hm input
    let π := treeFinalPerm hm input
    (cliqueProblem n).ValidSchedule (⊥, 1) reqs (staticCliqueOffStates ⊥ π reqs) ∧
    (cliqueProblem n).scheduleCost (⊥, 1) reqs (staticCliqueOffStates ⊥ π reqs) =
      kendallDist 1 π := by
  set reqs := treeReqs hm input
  set π := treeFinalPerm hm input
  have haux : ∀ (pre suf : List (Fin n × Fin n)), pre ++ suf = reqs →
      ∀ (π₀ : Equiv.Perm (Fin n)),
      (∀ r ∈ suf, ¬ (cliqueGraphAfter ⊥ pre).Reachable r.1 r.2 ∨ π₀ = π) →
      (cliqueProblem n).ValidSchedule (cliqueGraphAfter ⊥ pre, π₀) suf
        (staticCliqueOffStates (cliqueGraphAfter ⊥ pre) π suf) ∧
      (cliqueProblem n).scheduleCost (cliqueGraphAfter ⊥ pre, π₀) suf
        (staticCliqueOffStates (cliqueGraphAfter ⊥ pre) π suf) =
        if suf = [] then 0 else kendallDist π₀ π := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro _ _ _; exact ⟨trivial, rfl⟩
    | cons r rs ih =>
      intro hcat π₀ hfirst
      have hcl : IsCliqueGraph (cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) pre) := by
        have : ∀ (G : SimpleGraph (Fin n)) (l : List (Fin n × Fin n)),
            IsCliqueGraph G → IsCliqueGraph (cliqueGraphAfter G l) := fun G l ↦ by
          induction l generalizing G with
          | nil => intro h; rw [cliqueGraphAfter_nil]; exact h
          | cons a as ih' =>
            intro h; rw [cliqueGraphAfter_cons]; exact ih' _ (isCliqueGraph_cliqueMergeStep h a)
        exact this ⊥ pre isCliqueGraph_bot
      have hpre1 : pre ++ [r] <+: reqs := by
        refine ⟨rs, ?_⟩; simpa [List.append_assoc] using hcat
      have hmin1 : IsMinLA (cliqueMergeStep (cliqueGraphAfter ⊥ pre) r) π := by
        have := treeFinalPerm_isMinLA_clique_prefix hm input (pre ++ [r]) hpre1
        rwa [cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil] at this
      have hstay : (cliqueGraphAfter ⊥ pre).Reachable r.1 r.2 → π = π₀ := fun hr ↦ by
        rcases hfirst r (List.mem_cons_self ..) with hnr | heq
        · exact absurd hr hnr
        · exact heq.symm
      have hstep_valid : (cliqueProblem n).ValidStep (cliqueGraphAfter ⊥ pre, π₀) r
          (cliqueMergeStep (cliqueGraphAfter ⊥ pre) r, π) :=
        ⟨hcl, rfl, fun _ ↦ hmin1, hstay⟩
      have hcat' : (pre ++ [r]) ++ rs = reqs := by simpa [List.append_assoc] using hcat
      obtain ⟨hv_rs, hc_rs⟩ := ih (pre ++ [r]) hcat' π (fun _ _ ↦ Or.inr rfl)
      rw [cliqueGraphAfter_append, cliqueGraphAfter_cons, cliqueGraphAfter_nil] at hv_rs hc_rs
      refine ⟨⟨hstep_valid, hv_rs⟩, ?_⟩
      rw [staticCliqueOffStates, Problem.scheduleCost_cons, hc_rs]
      change kendallDist π₀ π + (if rs = [] then 0 else kendallDist π π) =
        if r :: rs = [] then 0 else kendallDist π₀ π
      rw [kendallDist_self]; simp
  have hne : reqs ≠ [] := by
    intro h
    have hmem : treeReq hm input ⟨0, by omega⟩ ⟨0, by positivity⟩ ∈ reqs :=
      (mem_treeReqs hm input _).mpr ⟨⟨0, by omega⟩, ⟨0, by positivity⟩, rfl⟩
    rw [h] at hmem
    exact List.not_mem_nil hmem
  have h0_nr : ∀ r ∈ reqs,
      ¬ (⊥ : SimpleGraph (Fin n)).Reachable r.1 r.2 ∨ (1 : Equiv.Perm (Fin n)) = π := by
    intro r hr
    left
    obtain ⟨ℓ, j, rfl⟩ := (mem_treeReqs hm input r).mp hr
    intro hreach
    rw [reachable_bot_iff] at hreach
    have hdisj := (treeBlocks_nodup_and_disjoint hm input ℓ.val (Nat.le_of_lt ℓ.isLt)).2.1
    set ua : Fin (2 ^ (q - ℓ.val)) :=
      ⟨2 * j.val, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩
    set ub : Fin (2 ^ (q - ℓ.val)) :=
      ⟨2 * j.val + 1, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩
    have hne_σ : input ℓ ua ≠ input ℓ ub := fun h ↦ by
      have := congr_arg Fin.val ((input ℓ).injective h); simp [ua, ub] at this
    have hmem1 := treeReq_fst_mem hm input ℓ j
    have hmem2 := treeReq_snd_mem hm input ℓ j
    exact hdisj _ _ hne_σ _ hmem1 (hreach ▸ hmem2)
  obtain ⟨hv, hc⟩ := haux [] reqs rfl 1 (by rwa [cliqueGraphAfter_nil])
  rw [cliqueGraphAfter_nil] at hv hc
  rw [ite_eq_right hne] at hc
  exact ⟨hv, hc⟩

/-- Static offline schedule validity and cost `kendallDist 1 (treeFinalPerm input)` for lines. -/
theorem staticLineOffStates_valid_and_cost {n q : ℕ} (hm : 2 ^ q ≤ n)
    (input : TreeInput q) (hq : 1 ≤ q) :
    let reqs := treeReqs hm input
    let π := treeFinalPerm hm input
    (lineProblem n).ValidSchedule (⊥, 1) reqs (staticLineOffStates ⊥ π reqs) ∧
    (lineProblem n).scheduleCost (⊥, 1) reqs (staticLineOffStates ⊥ π reqs) =
      kendallDist 1 π := by
  set reqs := treeReqs hm input
  set π := treeFinalPerm hm input
  have haux : ∀ (pre suf : List (Fin n × Fin n)), pre ++ suf = reqs →
      ∀ (π₀ : Equiv.Perm (Fin n)),
      (∀ r ∈ suf, IsValidLineMerge (lineGraphAfter ⊥ pre) r ∨ π₀ = π) →
      (lineProblem n).ValidSchedule (lineGraphAfter ⊥ pre, π₀) suf
        (staticLineOffStates (lineGraphAfter ⊥ pre) π suf) ∧
      (lineProblem n).scheduleCost (lineGraphAfter ⊥ pre, π₀) suf
        (staticLineOffStates (lineGraphAfter ⊥ pre) π suf) =
        if suf = [] then 0 else kendallDist π₀ π := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro _ _ _; exact ⟨trivial, rfl⟩
    | cons r rs ih =>
      intro hcat π₀ hfirst
      have hln : IsLineGraph (lineGraphAfter (⊥ : SimpleGraph (Fin n)) pre) := by
        have : ∀ (G : SimpleGraph (Fin n)) (l : List (Fin n × Fin n)),
            IsLineGraph G → IsLineGraph (lineGraphAfter G l) := fun G l ↦ by
          induction l generalizing G with
          | nil => intro h; rw [lineGraphAfter_nil]; exact h
          | cons a as ih' =>
            intro h; rw [lineGraphAfter_cons]; exact ih' _ (isLineGraph_lineMergeStep h a)
        exact this ⊥ pre isLineGraph_bot
      have hpre1 : pre ++ [r] <+: reqs := by
        refine ⟨rs, ?_⟩; simpa [List.append_assoc] using hcat
      have hmin1 : IsMinLA (lineMergeStep (lineGraphAfter ⊥ pre) r) π := by
        have := treeFinalPerm_isMinLA_line_prefix hm input (pre ++ [r]) hpre1
        rwa [lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil] at this
      have hstay : ¬ IsValidLineMerge (lineGraphAfter ⊥ pre) r → π = π₀ := fun hnv ↦ by
        rcases hfirst r (List.mem_cons_self ..) with hv | heq
        · exact absurd hv hnv
        · exact heq.symm
      have hstep_valid : (lineProblem n).ValidStep (lineGraphAfter ⊥ pre, π₀) r
          (lineMergeStep (lineGraphAfter ⊥ pre) r, π) :=
        ⟨hln, rfl, fun _ ↦ hmin1, hstay⟩
      have hcat' : (pre ++ [r]) ++ rs = reqs := by simpa [List.append_assoc] using hcat
      obtain ⟨hv_rs, hc_rs⟩ := ih (pre ++ [r]) hcat' π (fun _ _ ↦ Or.inr rfl)
      rw [lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil] at hv_rs hc_rs
      refine ⟨⟨hstep_valid, hv_rs⟩, ?_⟩
      rw [staticLineOffStates, Problem.scheduleCost_cons, hc_rs]
      change kendallDist π₀ π + (if rs = [] then 0 else kendallDist π π) =
        if r :: rs = [] then 0 else kendallDist π₀ π
      rw [kendallDist_self]; simp
  have hne : reqs ≠ [] := by
    intro h
    have hmem : treeReq hm input ⟨0, by omega⟩ ⟨0, by positivity⟩ ∈ reqs :=
      (mem_treeReqs hm input _).mpr ⟨⟨0, by omega⟩, ⟨0, by positivity⟩, rfl⟩
    rw [h] at hmem
    exact List.not_mem_nil hmem
  have h0_val : ∀ r ∈ reqs, IsValidLineMerge (⊥ : SimpleGraph (Fin n)) r ∨
      (1 : Equiv.Perm (Fin n)) = π := by
    intro r hr
    left
    rw [isValidLineMerge_iff]
    refine ⟨?_, by simp, by simp⟩
    obtain ⟨ℓ, j, rfl⟩ := (mem_treeReqs hm input r).mp hr
    intro hreach
    rw [reachable_bot_iff] at hreach
    have hdisj := (treeBlocks_nodup_and_disjoint hm input ℓ.val (Nat.le_of_lt ℓ.isLt)).2.1
    set ua : Fin (2 ^ (q - ℓ.val)) :=
      ⟨2 * j.val, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩
    set ub : Fin (2 ^ (q - ℓ.val)) :=
      ⟨2 * j.val + 1, by have := j.isLt; rw [pow_sub_eq_two_mul ℓ.isLt]; omega⟩
    have hne_σ : input ℓ ua ≠ input ℓ ub := fun h ↦ by
      have := congr_arg Fin.val ((input ℓ).injective h); simp [ua, ub] at this
    have hmem1 := treeReq_fst_mem hm input ℓ j
    have hmem2 := treeReq_snd_mem hm input ℓ j
    exact hdisj _ _ hne_σ _ hmem1 (hreach ▸ hmem2)
  obtain ⟨hv, hc⟩ := haux [] reqs rfl 1 (by rwa [lineGraphAfter_nil])
  rw [lineGraphAfter_nil] at hv hc
  rw [ite_eq_right hne] at hc
  exact ⟨hv, hc⟩

/-- Exact average offline cost over `TreeInput q`: `4 · ∑ input, kendallDist 1 (treeFinalPerm input)
= |TreeInput q| · m · (m - 1)` where `m = 2 ^ q`. -/
theorem sum_offline_cost_treeInput {n q : ℕ} (hm : 2 ^ q ≤ n) (hq : 1 ≤ q) :
    4 * ∑ input : TreeInput q, kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) =
      Fintype.card (TreeInput q) * (2 ^ q * (2 ^ q - 1)) := by
  let m := 2 ^ q
  -- Order-reversing involution on `Fin m` (`Fin (2 ^ (q - 0))`):
  let revM : Equiv.Perm (Fin (2 ^ (q - 0))) :=
    { toFun := fun i ↦ ⟨2 ^ (q - 0) - 1 - i.val, by have := i.isLt; omega⟩
      invFun := fun i ↦ ⟨2 ^ (q - 0) - 1 - i.val, by have := i.isLt; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; have := i.isLt; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; have := i.isLt; omega) }
  let revFin : Fin n → Fin n := fun v ↦
    if hv : v.val < m then ⟨m - 1 - v.val, by omega⟩ else v
  let revInput : TreeInput q ≃ TreeInput q :=
    { toFun := fun input ℓ ↦
        if h0 : ℓ = ⟨0, by omega⟩ then h0 ▸ (input ⟨0, by omega⟩).trans revM else input ℓ
      invFun := fun input ℓ ↦
        if h0 : ℓ = ⟨0, by omega⟩ then h0 ▸ (input ⟨0, by omega⟩).trans revM else input ℓ
      left_inv := fun input ↦ by
        funext ℓ
        by_cases h0 : ℓ = ⟨0, by omega⟩
        · subst h0; simp only [↓reduceDIte]; ext i; simp [revM]; omega
        · simp [h0]
      right_inv := fun input ↦ by
        funext ℓ
        by_cases h0 : ℓ = ⟨0, by omega⟩
        · subst h0; simp only [↓reduceDIte]; ext i; simp [revM]; omega
        · simp [h0] }
  -- Under `revInput`, every block list at level `k ≥ 1` is mapped pointwise by `revFin`!
  have hblocks_rev : ∀ (input : TreeInput q) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ q)
      (i : Fin (2 ^ (q - k))),
      treeBlocks hm (revInput input) k hk i = (treeBlocks hm input k hk i).map revFin := by
    intro input k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro _ hk j
      by_cases hk0 : k = 0
      · subst hk0
        simp only [treeBlocks_succ, treeBlocks_zero, List.map_append]
        have hσ0 : revInput input ⟨0, by omega⟩ = (input ⟨0, by omega⟩).trans revM := by
          simp [revInput]
        rw [hσ0]
        simp only [Equiv.trans_apply, revM, List.map_cons, List.map_nil, revFin]
        have ha : (input ⟨0, by omega⟩ ⟨2 * j.val, by
            have h2 := pow_sub_eq_two_mul (q := q) (k := 0) (by omega)
            have hj := j.isLt; dsimp only; omega⟩).val < m := by
          simp [m]
        have hb : (input ⟨0, by omega⟩ ⟨2 * j.val + 1, by
            have h2 := pow_sub_eq_two_mul (q := q) (k := 0) (by omega)
            have hj := j.isLt; dsimp only; omega⟩).val < m := by
          simp [m]
        simp [ha, hb, m]
      · have hne : (⟨k, by omega⟩ : Fin q) ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congr_arg Fin.val h)
        have hσ : revInput input ⟨k, by omega⟩ = input ⟨k, by omega⟩ := by
          simp [revInput, hne]
        simp only [treeBlocks_succ, hσ, List.map_append, ih (by omega) (by omega)]
  -- Pointwise pair-sum identity: `kendallDist 1 (treeFinalPerm input) +
  -- kendallDist 1 (treeFinalPerm (revInput input)) = m.choose 2`.
  have hpair_sum : ∀ input : TreeInput q,
      2 * (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) +
        kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm (revInput input))) =
      m * (m - 1) := by
    intro input
    set π₁ := treeFinalPerm hm input
    set π₂ := treeFinalPerm hm (revInput input)
    -- `π₂ (revFin x) = π₁ x` for every `x < m`:
    have hπ₂_rev : ∀ x : Fin n, x.val < m → π₂ (revFin x) = π₁ x := by
      intro x hx
      set L := treeBlocks hm input q le_rfl ⟨0, by simp⟩
      have hcov := (treeBlocks_nodup_and_disjoint hm input q le_rfl).2.2
      have hxL : x ∈ L := by
        obtain ⟨i, hi⟩ := (hcov x).mp hx
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by
          have h1 : 2 ^ (q - q) = 1 := by simp
          have := i.isLt; dsimp only; omega)
        rwa [hi0] at hi
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxL
      have hlen_rev :
          (treeBlocks hm (revInput input) q le_rfl ⟨0, by simp⟩).length = L.length := by
        rw [hblocks_rev input q hq le_rfl ⟨0, by simp⟩, List.length_map]
      have hget_rev :
          (treeBlocks hm (revInput input) q le_rfl ⟨0, by simp⟩)[idx]'(hlen_rev ▸ hidx) =
          revFin x := by
        rw [← hget]
        simp only [hblocks_rev input q hq le_rfl ⟨0, by simp⟩, List.getElem_map]; rfl
      have h1 := treeFinalPerm_apply_getElem hm input idx hidx
      have h2 := treeFinalPerm_apply_getElem hm (revInput input) idx (hlen_rev ▸ hidx)
      rw [hget] at h1; rw [hget_rev] at h2
      exact Fin.ext (h2.trans h1.symm)
    -- Every pair in `leftOfSet 1 \ leftOfSet π` has both coords `< m`:
    set S := (Finset.univ : Finset (Fin n)).filter fun x : Fin n ↦ x.val < m
    have hS_card : S.card = m := by
      let emb : Fin m → Fin n := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      have himg : S = (Finset.univ : Finset (Fin m)).image emb := by
        ext x; simp only [S, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
      rw [himg, Finset.card_image_of_injective Finset.univ (f := emb)
        (fun a b h ↦ Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)),
        Finset.card_univ, Fintype.card_fin]
    set P := (S ×ˢ S).filter fun p : Fin n × Fin n ↦ p.1 < p.2
    have hP_card : 2 * P.card = m * (m - 1) := by
      have hdisj : Disjoint P (P.image Prod.swap) := by
        rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
        rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact lt_irrefl _ (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp huv).2)
      have hunion : P ∪ P.image Prod.swap = S.offDiag := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
          Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, Finset.mem_offDiag]
        constructor
        · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨u, v, ⟨⟨hu, hv⟩, hlt⟩, rfl, rfl⟩)
          · exact ⟨ha, hb, ne_of_lt hlt⟩
          · exact ⟨hv, hu, ne_of_gt hlt⟩
        · rintro ⟨ha, hb, hne⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨⟨ha, hb⟩, h⟩
          · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, h⟩, rfl, rfl⟩
      have hc_img : (P.image Prod.swap).card = P.card :=
        Finset.card_image_of_injective P Prod.swap_injective
      calc 2 * P.card = P.card + (P.image Prod.swap).card := by omega
        _ = (P ∪ P.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = S.offDiag.card := by rw [hunion]
        _ = m * (m - 1) := by
            rw [Finset.offDiag_card, hS_card, Nat.mul_sub_left_distrib, mul_one]
    have hsub_P : ∀ inp : TreeInput q,
        leftOfSet (1 : Equiv.Perm (Fin n)) \ leftOfSet (treeFinalPerm hm inp) =
          P.filter fun p ↦ treeFinalPerm hm inp p.2 < treeFinalPerm hm inp p.1 := by
      intro inp
      ext ⟨u, v⟩
      simp only [mem_leftOfSet_sdiff, Equiv.Perm.one_apply, P, S, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huv, hvu⟩
        have hv_lt : v.val < m := by
          by_contra hge
          have h1 : treeFinalPerm hm inp v = v := treeFinalPerm_apply_ge hm inp (by omega)
          rw [h1] at hvu
          by_cases hu : u.val < m
          · have h2 := treeFinalPerm_apply_lt hm inp hu
            have : v.val < (treeFinalPerm hm inp u).val := hvu; omega
          · rw [treeFinalPerm_apply_ge hm inp (by omega)] at hvu
            exact lt_irrefl _ (lt_trans huv hvu)
        have hu_lt : u.val < m := lt_trans huv hv_lt
        exact ⟨⟨⟨hu_lt, hv_lt⟩, huv⟩, hvu⟩
      · rintro ⟨⟨_, huv⟩, hvu⟩; exact ⟨huv, hvu⟩
    -- Bijection between `{p ∈ P | π₂ p.2 < π₂ p.1}` and `{p ∈ P | π₁ p.1 < π₁ p.2}` via
    -- `(u, v) ↦ (revFin v, revFin u)`:
    have hcard_comp : (P.filter fun p ↦ π₂ p.2 < π₂ p.1).card =
        (P.filter fun p ↦ ¬ (π₁ p.2 < π₁ p.1)).card := by
      refine Finset.card_bij (fun p _ ↦ (revFin p.2, revFin p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        obtain ⟨⟨⟨hu, hv⟩, huv⟩, hlt⟩ := by
          simpa only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            using hp
        have hrv : (revFin v).val < m := by simp [revFin, hv]; omega
        have hru : (revFin u).val < m := by simp [revFin, hu]; omega
        have hord : revFin v < revFin u := by
          simp only [Fin.lt_def, revFin, dite_eq_left_of_eq_true (eq_true hv),
            dite_eq_left_of_eq_true (eq_true hu)]
          have : u.val < v.val := huv; omega
        have hrev_inv : ∀ w : Fin n, w.val < m → revFin (revFin w) = w := fun w hw ↦ by
          have hlt : m - 1 - w.val < m := by omega
          apply Fin.ext
          simp only [revFin, dite_eq_left_of_eq_true (eq_true hw),
            dite_eq_left_of_eq_true (eq_true hlt)]
          omega
        have hπ1_v : π₁ (revFin v) = π₂ v := by
          rw [← hπ₂_rev (revFin v) hrv, hrev_inv v hv]
        have hπ1_u : π₁ (revFin u) = π₂ u := by
          rw [← hπ₂_rev (revFin u) hru, hrev_inv u hu]
        simp only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          hπ1_v, hπ1_u]
        exact ⟨⟨⟨hrv, hru⟩, hord⟩, not_lt.mpr (le_of_lt hlt)⟩
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have hu₁ : u₁.val < m := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).2
        have hv₁ : v₁.val < m := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2).2
        have hu₂ : u₂.val < m := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1).2
        have hv₂ : v₂.val < m := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2).2
        obtain ⟨hv_eq, hu_eq⟩ := Prod.mk.inj heq
        dsimp only at hv_eq hu_eq
        have hv_val := congr_arg Fin.val hv_eq
        have hu_val := congr_arg Fin.val hu_eq
        simp only [revFin, dite_eq_left_of_eq_true (eq_true hv₁),
          dite_eq_left_of_eq_true (eq_true hv₂), dite_eq_left_of_eq_true (eq_true hu₁),
          dite_eq_left_of_eq_true (eq_true hu₂)] at hv_val hu_val
        have hu_eq' : u₁ = u₂ := Fin.ext (by omega)
        have hv_eq' : v₁ = v₂ := Fin.ext (by omega)
        exact Prod.ext hu_eq' hv_eq'
      · intro ⟨u, v⟩ hp
        obtain ⟨⟨⟨hu, hv⟩, huv⟩, hnot⟩ := by
          simpa only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            using hp
        have hrv : (revFin v).val < m := by simp [revFin, hv]; omega
        have hru : (revFin u).val < m := by simp [revFin, hu]; omega
        have hrev_inv : ∀ w : Fin n, w.val < m → revFin (revFin w) = w := fun w hw ↦ by
          have hlt : m - 1 - w.val < m := by omega
          apply Fin.ext
          simp only [revFin, dite_eq_left_of_eq_true (eq_true hw),
            dite_eq_left_of_eq_true (eq_true hlt)]
          omega
        have hord : revFin v < revFin u := by
          simp only [Fin.lt_def, revFin, dite_eq_left_of_eq_true (eq_true hv),
            dite_eq_left_of_eq_true (eq_true hu)]
          have : u.val < v.val := huv; omega
        have hlt_π1 : π₁ u < π₁ v := lt_of_le_of_ne (not_lt.mp hnot)
          (fun h ↦ ne_of_lt huv (π₁.injective h))
        refine ⟨(revFin v, revFin u), ?_, Prod.ext (hrev_inv u hu) (hrev_inv v hv)⟩
        simp only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          hπ₂_rev u hu, hπ₂_rev v hv]
        exact ⟨⟨⟨hrv, hru⟩, hord⟩, hlt_π1⟩
    have hsum_card : (P.filter fun p ↦ π₁ p.2 < π₁ p.1).card +
        (P.filter fun p ↦ ¬ (π₁ p.2 < π₁ p.1)).card = P.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left, Classical.em, and_true]
    rw [kendallDist_eq_card_sdiff, kendallDist_eq_card_sdiff, hsub_P input,
      hsub_P (revInput input), hcard_comp, hsum_card, hP_card]
  have hsum_rev :
      ∑ input : TreeInput q,
        kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm (revInput input)) =
      ∑ input : TreeInput q, kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) :=
    Fintype.sum_equiv revInput _ _ fun _ ↦ rfl
  calc 4 * ∑ input : TreeInput q, kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input)
      = 2 * (∑ input : TreeInput q, kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) +
          ∑ input : TreeInput q,
            kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm (revInput input))) := by
        rw [hsum_rev]; ring
    _ = ∑ input : TreeInput q,
          2 * (kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm input) +
            kendallDist (1 : Equiv.Perm (Fin n)) (treeFinalPerm hm (revInput input))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ _input : TreeInput q, m * (m - 1) := Finset.sum_congr rfl fun inp _ ↦ hpair_sum inp
    _ = Fintype.card (TreeInput q) * (m * (m - 1)) := by simp


end Papers.arxiv_2405_15963
