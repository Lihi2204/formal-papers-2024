module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_116.Defs

import CslibFrontier.Foundations.Data.BitString.Hamming
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Harper's Vertex-Isoperimetric Theorem (Theorem 3)

This module formalizes Section 2.2 (Theorem 3, Harper's Theorem) of `lipics-icalp-2024-116`:
* Hamming ball volumes `hammingBallVol` and basic bit-flipping / layer-cardinality lemmas.
* Strict total order properties of the Hales order (`halesLT`, `halesLE`, `halesRank`,
  `halesInitSeg`).
* Closure of Hales initial segments under `closedNbhd` (`isHalesInitSeg_closedNbhd`).
* Coordinate compression proof of **Theorem 3** (`harper_closedNbhd`, `harper_vertexBoundary`).
* Compiling witness `openNbhd_harper_counterexample` showing that Harper's theorem requires the
  closed neighborhood `N[A]` rather than the open neighborhood.
-/

public section

namespace Papers.lipics_icalp_2024_116

open Cslib Cslib.BitString Finset

/-! ### 1. Hamming Ball Volume and Bit-Flip Helpers -/

/-- The volume `V(n, r) = ∑_{i=0}^r C(n, i)` of a Hamming ball of radius `r` in `{0, 1}^n`. -/
@[expose] def hammingBallVol (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), Nat.choose n i

theorem hammingBallVol_eq_sum (n r : ℕ) :
    hammingBallVol n r = ∑ i ∈ Finset.range (r + 1), Nat.choose n i := rfl

theorem hammingBallVol_zero (n : ℕ) : hammingBallVol n 0 = 1 := by
  simp [hammingBallVol]

theorem hammingBallVol_succ (n r : ℕ) :
    hammingBallVol n (r + 1) = hammingBallVol n r + Nat.choose n (r + 1) := by
  simp [hammingBallVol, Finset.sum_range_succ]

theorem hammingBallVol_pos (n r : ℕ) : 0 < hammingBallVol n r := by
  induction r with
  | zero => simp [hammingBallVol]
  | succ r ih => rw [hammingBallVol_succ]; omega

theorem hammingBallVol_mono {n r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hammingBallVol n r₁ ≤ hammingBallVol n r₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [hammingBallVol_succ]; omega

theorem hammingBallVol_eq_two_pow {n r : ℕ} (hr : n ≤ r) :
    hammingBallVol n r = 2 ^ n := by
  have hsplit : ∑ i ∈ Finset.range (n + 1), Nat.choose n i =
      ∑ i ∈ Finset.range (r + 1), Nat.choose n i := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hammingBallVol, ← hsplit, Nat.sum_range_choose]

/-- Bitstring weight equals the cardinality of the set of `true` coordinates. -/
theorem weight_eq_card_filter {m : ℕ} (x : BitString m) :
    BitString.weight x = (Finset.univ.filter fun i : Fin m => x i = true).card := by
  rfl

/-- Flip a single bit at coordinate `k`. -/
@[expose] def flipBit {m : ℕ} (x : BitString m) (k : Fin m) : BitString m :=
  Function.update x k (!x k)

theorem flipBit_eq_update {m : ℕ} (x : BitString m) (k : Fin m) :
    flipBit x k = Function.update x k (!x k) := rfl

theorem flipBit_apply_same {m : ℕ} (x : BitString m) (k : Fin m) :
    flipBit x k k = !x k := by
  simp [flipBit]

theorem flipBit_apply_ne {m : ℕ} (x : BitString m) {k j : Fin m} (h : j ≠ k) :
    flipBit x k j = x j := by
  simp [flipBit, h]

theorem flipBit_flipBit {m : ℕ} (x : BitString m) (k : Fin m) :
    flipBit (flipBit x k) k = x := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [flipBit]
  · simp [flipBit, hj]

theorem hammingDist_flipBit {m : ℕ} (x : BitString m) (k : Fin m) :
    hammingDist x (flipBit x k) = 1 := by
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun i : Fin m => x i ≠ flipBit x k i) = {k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hi : i = k
    · subst hi; simp [flipBit]
    · simp [flipBit, hi]
  rw [hfilt, Finset.card_singleton]

theorem hammingDist_eq_one_iff_exists_flipBit {m : ℕ} {x y : BitString m} :
    hammingDist x y = 1 ↔ ∃ k : Fin m, y = flipBit x k := by
  constructor
  · intro h
    rw [hammingDist, Finset.card_eq_one] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    ext j
    have hmem : j ∈ Finset.univ.filter (fun i : Fin m => x i ≠ y i) ↔ j = k := by
      rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hj : j = k
    · subst hj
      have hne : x j ≠ y j := hmem.mpr rfl
      rw [flipBit_apply_same]
      cases hxj : x j <;> cases hyj : y j <;> simp_all
    · have heq : x j = y j := by_contra fun hne => hj (hmem.mp hne)
      rw [flipBit_apply_ne x hj, heq]
  · rintro ⟨k, rfl⟩
    exact hammingDist_flipBit x k

theorem weight_flipBit_of_true {m : ℕ} {x : BitString m} {k : Fin m} (hk : x k = true) :
    BitString.weight (flipBit x k) + 1 = BitString.weight x := by
  have hsub : (Finset.univ.filter fun i : Fin m => flipBit x k i = true) =
      (Finset.univ.filter fun i : Fin m => x i = true).erase k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hi : i = k
    · subst hi; simp [flipBit, hk]
    · simp [flipBit, hi]
  have hmem : k ∈ Finset.univ.filter fun i : Fin m => x i = true := by simp [hk]
  simp only [weight_eq_card_filter, hsub]
  exact Finset.card_erase_add_one hmem

theorem weight_flipBit_of_false {m : ℕ} {x : BitString m} {k : Fin m} (hk : x k = false) :
    BitString.weight (flipBit x k) = BitString.weight x + 1 := by
  have hk' : flipBit x k k = true := by simp [flipBit, hk]
  have h := weight_flipBit_of_true hk'
  rw [flipBit_flipBit] at h
  omega

theorem weight_le_add_hammingDist {m : ℕ} (x y : BitString m) :
    BitString.weight y ≤ BitString.weight x + hammingDist x y := by
  have hsub : (Finset.univ.filter fun i : Fin m => y i = true) ⊆
      (Finset.univ.filter fun i : Fin m => x i = true) ∪
      (Finset.univ.filter fun i : Fin m => x i ≠ y i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hx : x i = true
    · exact Or.inl hx
    · exact Or.inr (by rw [hi]; exact hx)
  calc BitString.weight y
      ≤ ((Finset.univ.filter fun i : Fin m => x i = true) ∪
          (Finset.univ.filter fun i : Fin m => x i ≠ y i)).card := Finset.card_le_card hsub
    _ ≤ BitString.weight x + hammingDist x y := Finset.card_union_le _ _

theorem card_layer {m r : ℕ} :
    (Finset.univ.filter fun x : BitString m => BitString.weight x = r).card = Nat.choose m r := by
  let f : BitString m → Finset (Fin m) := fun x => Finset.univ.filter fun i => x i = true
  have hbij : Finset.card (Finset.univ.filter fun x : BitString m => BitString.weight x = r) =
      Finset.card ((Finset.univ : Finset (Fin m)).powersetCard r) := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x _ y _ hxy
      ext i
      have hi : i ∈ f x ↔ i ∈ f y := by rw [hxy]
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, weight_eq_card_filter]
        have hfeq : (Finset.univ.filter fun i : Fin m => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [hfeq, hs.2]
      · ext i; simp [f]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_filter_weight_le {m r : ℕ} :
    (Finset.univ.filter fun x : BitString m => BitString.weight x ≤ r).card =
      hammingBallVol m r := by
  induction r with
  | zero =>
    have heq : (Finset.univ.filter fun x : BitString m => BitString.weight x ≤ 0) =
        Finset.univ.filter fun x : BitString m => BitString.weight x = 0 := by
      ext x; simp
    rw [heq, card_layer, hammingBallVol_zero, Nat.choose_zero_right]
  | succ r ih =>
    have hunion : (Finset.univ.filter fun x : BitString m => BitString.weight x ≤ r + 1) =
        (Finset.univ.filter fun x : BitString m => BitString.weight x ≤ r) ∪
        (Finset.univ.filter fun x : BitString m => BitString.weight x = r + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter fun x : BitString m => BitString.weight x ≤ r)
        (Finset.univ.filter fun x : BitString m => BitString.weight x = r + 1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, card_layer, hammingBallVol_succ]

/-! ### 2. Strict Total Order Properties of the Hales Order -/

theorem halesLT_irrefl {m : ℕ} (x : BitString m) : ¬ halesLT x x := by
  rintro (h | ⟨_, i, h1, h2, _⟩)
  · exact lt_irrefl _ h
  · rw [h1] at h2; exact Bool.false_ne_true h2.symm

theorem halesLT_trans {m : ℕ} {x y z : BitString m}
    (hxy : halesLT x y) (hyz : halesLT y z) : halesLT x z := by
  rcases hxy with hwx | ⟨hwx, i, hxi, hyi, hpre1⟩
  · rcases hyz with hwy | ⟨hwy, _⟩
    · exact Or.inl (lt_trans hwx hwy)
    · exact Or.inl (hwy ▸ hwx)
  · rcases hyz with hwy | ⟨hwy, k, hyk, hzk, hpre2⟩
    · exact Or.inl (hwx.symm ▸ hwy)
    · refine Or.inr ⟨hwx.trans hwy, ?_⟩
      rcases lt_trichotomy i k with hik | rfl | hki
      · refine ⟨i, hxi, ?_, fun j hj => (hpre1 j hj).trans (hpre2 j (lt_trans hj hik))⟩
        rw [← hpre2 i hik, hyi]
      · rw [hyi] at hyk; exact absurd hyk Bool.false_ne_true
      · refine ⟨k, ?_, hzk, fun j hj => (hpre1 j (lt_trans hj hki)).trans (hpre2 j hj)⟩
        rw [hpre1 k hki, hyk]

theorem halesLT_trichotomous {m : ℕ} (x y : BitString m) :
    halesLT x y ∨ x = y ∨ halesLT y x := by
  rcases lt_trichotomy (BitString.weight x) (BitString.weight y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    · have hne : (Finset.univ.filter fun i : Fin m => x i ≠ y i).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hxy
        ext i
        by_contra hdi
        have hi : i ∈ Finset.univ.filter fun j : Fin m => x j ≠ y j := by simp [hdi]
        rw [hempty] at hi
        exact Finset.notMem_empty i hi
      let i := (Finset.univ.filter fun j : Fin m => x j ≠ y j).min' hne
      have hi_mem : x i ≠ y i := by
        have := Finset.min'_mem _ hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      have hpre : ∀ j : Fin m, j < i → x j = y j := by
        intro j hj
        by_contra hdj
        have hj_mem : j ∈ Finset.univ.filter fun k : Fin m => x k ≠ y k := by simp [hdj]
        exact not_le_of_gt hj (Finset.min'_le _ j hj_mem)
      cases hxi : x i <;> cases hyi : y i
      · exact absurd (hxi.trans hyi.symm) hi_mem
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, i, hyi, hxi, fun j hj => (hpre j hj).symm⟩))
      · exact Or.inl (Or.inr ⟨heq, i, hxi, hyi, hpre⟩)
      · exact absurd (hxi.trans hyi.symm) hi_mem
  · exact Or.inr (Or.inr (Or.inl hgt))

theorem halesLT_asymm {m : ℕ} {x y : BitString m} (h : halesLT x y) : ¬ halesLT y x :=
  fun h' => halesLT_irrefl x (halesLT_trans h h')

theorem halesRank_lt_iff {m : ℕ} {x y : BitString m} :
    halesRank x < halesRank y ↔ halesLT x y := by
  have hmono : ∀ a b : BitString m, halesLT a b → halesRank a < halesRank b := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [hab], by simp [halesLT_irrefl]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact halesLT_trans hz hab
  constructor
  · intro hlt
    rcases halesLT_trichotomous x y with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (hmono y x h)) (lt_irrefl _)
  · exact hmono x y

theorem halesRank_injective {m : ℕ} : Function.Injective (@halesRank m) := by
  intro x y hxy
  rcases halesLT_trichotomous x y with h | heq | h
  · exact absurd (halesRank_lt_iff.mpr h) (by omega)
  · exact heq
  · exact absurd (halesRank_lt_iff.mpr h) (by omega)

theorem halesRank_lt_two_pow {m : ℕ} (x : BitString m) : halesRank x < 2 ^ m := by
  have hss : (Finset.univ.filter fun y : BitString m => halesLT y x) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨x, Finset.mem_univ x, by simp [halesLT_irrefl]⟩
  calc halesRank x < (Finset.univ : Finset (BitString m)).card := Finset.card_lt_card hss
    _ = 2 ^ m := card_bitString_univ m

theorem halesRank_surj {m : ℕ} {r : ℕ} (hr : r < 2 ^ m) :
    ∃ x : BitString m, halesRank x = r := by
  have himg : (Finset.univ.image (@halesRank m)) = Finset.range (2 ^ m) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨x, rfl⟩ := hk
      exact Finset.mem_range.mpr (halesRank_lt_two_pow x)
    · rw [Finset.card_range, Finset.card_image_of_injective _ halesRank_injective]
      rw [card_bitString_univ]
  have hr_mem : r ∈ Finset.univ.image (@halesRank m) := by
    rw [himg]; exact Finset.mem_range.mpr hr
  simpa using hr_mem

theorem card_halesInitSeg {m a : ℕ} (ha : a ≤ 2 ^ m) :
    (halesInitSeg m a).card = a := by
  have hbij : (halesInitSeg m a).card = (Finset.range a).card := by
    refine Finset.card_bij (fun x _ => halesRank x) ?_ ?_ ?_
    · intro x hx
      rw [mem_halesInitSeg_iff] at hx
      exact Finset.mem_range.mpr hx
    · intro x _ y _ hxy
      exact halesRank_injective hxy
    · intro r hr
      rw [Finset.mem_range] at hr
      obtain ⟨x, hx⟩ := halesRank_surj (lt_of_lt_of_le hr ha)
      refine ⟨x, ?_, hx⟩
      rw [mem_halesInitSeg_iff, hx]; exact hr
  rw [hbij, Finset.card_range]

/-- Predicate expressing that `A` is a Hales initial segment. -/
@[expose] def IsHalesInitSeg {m : ℕ} (A : Finset (BitString m)) : Prop :=
  ∀ x y : BitString m, halesLT x y → y ∈ A → x ∈ A

theorem isHalesInitSeg_halesInitSeg (m a : ℕ) : IsHalesInitSeg (halesInitSeg m a) := by
  intro x y hxy hy
  simp only [mem_halesInitSeg_iff] at hy ⊢
  exact lt_trans (halesRank_lt_iff.mpr hxy) hy

theorem isHalesInitSeg_iff_eq {m : ℕ} {A : Finset (BitString m)} :
    IsHalesInitSeg A ↔ A = halesInitSeg m A.card := by
  constructor
  · intro hA
    have hcard : A.card ≤ 2 ^ m := by
      calc A.card ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_le_univ A
        _ = 2 ^ m := card_bitString_univ m
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_halesInitSeg hcard])
    intro y hy
    rw [mem_halesInitSeg_iff]
    have hss : (Finset.univ.filter fun x : BitString m => halesLT x y) ⊂ A := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨y, hy, by simp [halesLT_irrefl]⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hA x y hx hy
    exact Finset.card_lt_card hss
  · intro h
    rw [h]
    exact isHalesInitSeg_halesInitSeg m A.card

theorem halesInitSeg_weight_le {m r : ℕ} :
    halesInitSeg m (hammingBallVol m r) =
      Finset.univ.filter fun x : BitString m => BitString.weight x ≤ r := by
  have hseg : IsHalesInitSeg
      (Finset.univ.filter fun x : BitString m => BitString.weight x ≤ r) := by
    intro x y hxy hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hxy with hlt | ⟨heq, _⟩ <;> omega
  rw [isHalesInitSeg_iff_eq.mp hseg, card_filter_weight_le]

/-! ### 3. Closed Neighborhood of a Hales Initial Segment -/

/-- Upper-shadow preservation in Hales order on a single weight layer: if `y ≺ z` have the same
weight and `x` is a lower neighbor of `z`, then `y` has a lower neighbor `w ⪯ x`. -/
theorem exists_lower_nbhd_halesLE {m : ℕ} {x y z : BitString m}
    (hw : BitString.weight y = BitString.weight z) (hyz : halesLT y z)
    (hxz : hammingDist x z = 1) (hwx : BitString.weight x + 1 = BitString.weight z) :
    ∃ w : BitString m, hammingDist w y = 1 ∧ halesLE w x := by
  obtain ⟨k, hxk⟩ := hammingDist_eq_one_iff_exists_flipBit.mp (hammingDist_comm x z ▸ hxz)
  have hzk : z k = true := by
    cases h : z k
    · have h' := weight_flipBit_of_false h
      rw [← hxk] at h'
      omega
    · rfl
  rcases hyz with hlt | ⟨_, i, hyi, hzi, hpre⟩
  · omega
  · have hki_ne : k ≠ i := fun h => by rw [h, hzi] at hzk; exact Bool.false_ne_true hzk
    rcases lt_or_gt_of_ne hki_ne with hki | hik
    · have hyk : y k = true := by rw [hpre k hki, hzk]
      refine ⟨flipBit y k, hammingDist_comm y (flipBit y k) ▸ hammingDist_flipBit y k,
        Or.inr (Or.inr ⟨?_, i, ?_, ?_, ?_⟩)⟩
      · have hw1 := weight_flipBit_of_true hyk
        omega
      · rw [flipBit_apply_ne y hki_ne.symm, hyi]
      · rw [hxk, flipBit_apply_ne z hki_ne.symm, hzi]
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [hxk, flipBit, hyk, hzk]
        · rw [flipBit_apply_ne y hjk, hxk, flipBit_apply_ne z hjk, hpre j hj]
    · by_cases hex : ∃ k' : Fin m, i < k' ∧ y k' = true
      · obtain ⟨k', hik', hyk'⟩ := hex
        refine ⟨flipBit y k', hammingDist_comm y (flipBit y k') ▸ hammingDist_flipBit y k',
          Or.inr (Or.inr ⟨?_, i, ?_, ?_, ?_⟩)⟩
        · have hw1 := weight_flipBit_of_true hyk'
          omega
        · rw [flipBit_apply_ne y (ne_of_lt hik'), hyi]
        · rw [hxk, flipBit_apply_ne z (ne_of_lt hik), hzi]
        · intro j hj
          rw [flipBit_apply_ne y (ne_of_lt (lt_trans hj hik')),
            hxk, flipBit_apply_ne z (ne_of_lt (lt_trans hj hik)), hpre j hj]
      · push Not at hex
        have hwx_eq : flipBit y i = x := by
          have hsub : (Finset.univ.filter fun j : Fin m => flipBit y i j = true) ⊆
              (Finset.univ.filter fun j : Fin m => x j = true) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases lt_trichotomy j i with hji | rfl | hij
            · rw [flipBit_apply_ne y (ne_of_lt hji)] at hj
              rw [hxk, flipBit_apply_ne z (ne_of_lt (lt_trans hji hik)), ← hpre j hji, hj]
            · simp [flipBit, hyi] at hj
            · rw [flipBit_apply_ne y (ne_of_gt hij)] at hj
              exact absurd hj (hex j hij)
          have hcard : (Finset.univ.filter fun j : Fin m => flipBit y i j = true).card =
              (Finset.univ.filter fun j : Fin m => x j = true).card := by
            have hw1 := weight_flipBit_of_true hyi
            simp only [← weight_eq_card_filter]
            omega
          have hfeq := Finset.eq_of_subset_of_card_le hsub hcard.ge
          ext j
          have hj : j ∈ Finset.univ.filter (fun l : Fin m => flipBit y i l = true) ↔
              j ∈ Finset.univ.filter (fun l : Fin m => x l = true) := by rw [hfeq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          cases hwj : flipBit y i j <;> cases hxj : x j <;> simp_all
        refine ⟨flipBit y i, hammingDist_comm y (flipBit y i) ▸ hammingDist_flipBit y i,
          Or.inl hwx_eq⟩

/-- The closed neighborhood of any Hales initial segment is again a Hales initial segment. -/
theorem isHalesInitSeg_closedNbhd {m : ℕ} {A : Finset (BitString m)} (hA : IsHalesInitSeg A) :
    IsHalesInitSeg (closedNbhd A) := by
  intro y z hyz hz
  simp only [mem_closedNbhd_iff] at hz ⊢
  obtain ⟨x, hxA, hxz⟩ := hz
  by_cases hwy : BitString.weight y < BitString.weight z
  · by_cases hy0 : BitString.weight y = 0
    · have hyA : y ∈ A := by
        by_cases hyx : y = x
        · exact hyx ▸ hxA
        · refine hA y x ?_ hxA
          rcases halesLT_trichotomous y x with h | h | h
          · exact h
          · exact absurd h hyx
          · rcases h with hlt | ⟨heq, i, hxi, hyi, _⟩
            · omega
            · have hy_false : ∀ j, y j = false := by
                intro j
                by_contra hjt
                have hpos : 0 < BitString.weight y :=
                  Finset.card_pos.mpr ⟨j, by simp [Bool.eq_true_of_not_eq_false hjt]⟩
                omega
              have hx_false : ∀ j, x j = false := by
                intro j
                by_contra hxt
                have hpos : 0 < BitString.weight x :=
                  Finset.card_pos.mpr ⟨j, by simp [Bool.eq_true_of_not_eq_false hxt]⟩
                omega
              rw [hx_false i] at hxi
              exact absurd hxi Bool.false_ne_true
      exact ⟨y, hyA, by simp⟩
    · have hpos : 0 < BitString.weight y := Nat.pos_of_ne_zero hy0
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      let w := flipBit y k
      have hww : BitString.weight w + 1 = BitString.weight y := weight_flipBit_of_true hk
      have hwx_lt : BitString.weight w < BitString.weight x := by
        have hzx := weight_le_add_hammingDist x z
        omega
      have hwA : w ∈ A := hA w x (Or.inl hwx_lt) hxA
      exact ⟨w, hwA, (hammingDist_comm y w ▸ hammingDist_flipBit y k).le⟩
  · have hweq : BitString.weight y = BitString.weight z := by
      rcases hyz with hlt | ⟨heq, _⟩ <;> omega
    by_cases hwx_lt : BitString.weight x < BitString.weight z
    · have hxz_eq : hammingDist x z = 1 := by
        have hzx := weight_le_add_hammingDist x z
        omega
      have hwx_eq : BitString.weight x + 1 = BitString.weight z := by
        have hzx := weight_le_add_hammingDist x z
        omega
      obtain ⟨w, hwy_d, hwx_le⟩ := exists_lower_nbhd_halesLE hweq hyz hxz_eq hwx_eq
      have hwA : w ∈ A := by
        rcases hwx_le with rfl | hlt
        · exact hxA
        · exact hA w x hlt hxA
      exact ⟨w, hwA, hwy_d.le⟩
    · have hyx : halesLT y x := by
        by_cases hwx_gt : BitString.weight z < BitString.weight x
        · exact Or.inl (by omega)
        · have hwx_eq : BitString.weight x = BitString.weight z := by omega
          have hxz_eq : x = z := by
            by_contra hne
            have hd1 : hammingDist x z = 1 := by
              have hpos := hammingDist_pos.mpr hne
              omega
            obtain ⟨k, hzk⟩ := hammingDist_eq_one_iff_exists_flipBit.mp hd1
            cases hxk : x k
            · have := weight_flipBit_of_false hxk; rw [← hzk] at this; omega
            · have := weight_flipBit_of_true hxk; rw [← hzk] at this; omega
          exact hxz_eq ▸ hyz
      exact ⟨y, hA y x hyx hxA, by simp⟩

/-! ### 4. Coordinate Compression and Harper's Theorem (Theorem 3) -/

/-- Insert a bit `b` at coordinate `i` of a bitstring of length `m`. -/
@[expose] def insertBit {m : ℕ} (i : Fin (m + 1)) (b : Bool) (u : BitString m) :
    BitString (m + 1) :=
  i.insertNth (α := fun _ => Bool) b u

/-- Remove coordinate `i` from a bitstring of length `m + 1`. -/
@[expose] def removeBit {m : ℕ} (i : Fin (m + 1)) (x : BitString (m + 1)) : BitString m :=
  fun k => x (i.succAbove k)

@[simp]
theorem insertBit_apply_same {m : ℕ} (i : Fin (m + 1)) (b : Bool) (u : BitString m) :
    insertBit i b u i = b :=
  Fin.insertNth_apply_same (α := fun _ => Bool) i b u

@[simp]
theorem insertBit_apply_succAbove {m : ℕ} (i : Fin (m + 1)) (b : Bool) (u : BitString m)
    (k : Fin m) : insertBit i b u (i.succAbove k) = u k :=
  Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b u k

theorem insertBit_injective {m : ℕ} (i : Fin (m + 1)) (b : Bool) :
    Function.Injective (insertBit i b) := by
  intro u v h
  ext k
  have hk := congrFun h (i.succAbove k)
  simpa using hk

theorem exists_succAbove_of_ne {m : ℕ} {i j : Fin (m + 1)} (h : j ≠ i) :
    ∃ k : Fin m, i.succAbove k = j := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine ⟨⟨j.1, by omega⟩, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact hlt
  · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
    rw [Fin.succAbove_of_le_castSucc]
    · ext; dsimp; omega
    · exact Nat.le_sub_one_of_lt hgt

theorem insertBit_removeBit {m : ℕ} (i : Fin (m + 1)) (x : BitString (m + 1)) :
    insertBit i (x i) (removeBit i x) = x := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · obtain ⟨k, rfl⟩ := exists_succAbove_of_ne hji
    simp [removeBit]

theorem weight_insertBit {m : ℕ} (i : Fin (m + 1)) (b : Bool) (x : BitString m) :
    BitString.weight (insertBit i b x) =
      BitString.weight x + if b = true then 1 else 0 := by
  have hbij_ne : (Finset.univ.filter fun k : Fin m => x k = true).card =
      ((Finset.univ.filter fun j : Fin (m + 1) => insertBit i b x j = true).erase i).card := by
    refine Finset.card_bij (fun k _ => i.succAbove k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
      exact ⟨Fin.succAbove_ne i k, by simpa using hk⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.succAbove_right_injective heq
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨k, rfl⟩ := exists_succAbove_of_ne hj.1
      exact ⟨k, by simpa using hj.2, rfl⟩
  simp only [weight_eq_card_filter]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hni : i ∉ Finset.univ.filter fun j : Fin (m + 1) => insertBit i false x j = true := by
      simp
    rw [hbij_ne, Finset.erase_eq_of_notMem hni]
  · simp only [↓reduceIte]
    have hi : i ∈ Finset.univ.filter fun j : Fin (m + 1) => insertBit i true x j = true := by
      simp
    rw [hbij_ne, Finset.card_erase_add_one hi]

theorem halesLT_insertBit_iff {m : ℕ} (i : Fin (m + 1)) (b : Bool) {u v : BitString m} :
    halesLT (insertBit i b u) (insertBit i b v) ↔ halesLT u v := by
  constructor
  · rintro (hlt | ⟨heq, j, huj, hvj, hpre⟩)
    · rw [weight_insertBit, weight_insertBit] at hlt
      exact Or.inl (by omega)
    · rw [weight_insertBit, weight_insertBit] at heq
      have hji : j ≠ i := fun h => by
        subst h
        simp only [insertBit_apply_same] at huj hvj
        rw [huj] at hvj
        exact Bool.false_ne_true hvj.symm
      obtain ⟨k, rfl⟩ := exists_succAbove_of_ne hji
      refine Or.inr ⟨by omega, k, by simpa using huj, by simpa using hvj, ?_⟩
      intro l hl
      have hlt_k : i.succAbove l < i.succAbove k := Fin.succAbove_lt_succAbove_iff.mpr hl
      simpa using hpre (i.succAbove l) hlt_k
  · rintro (hlt | ⟨heq, k, huk, hvk, hpre⟩)
    · left
      rw [weight_insertBit, weight_insertBit]
      omega
    · refine Or.inr ⟨by rw [weight_insertBit, weight_insertBit, heq], i.succAbove k,
        by simpa using huk, by simpa using hvk, ?_⟩
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨l, rfl⟩ := exists_succAbove_of_ne hji
        have hlk : l < k := Fin.succAbove_lt_succAbove_iff.mp hj
        simpa using hpre l hlk

theorem hammingDist_insertBit_same {m : ℕ} (i : Fin (m + 1)) (b : Bool) (u v : BitString m) :
    hammingDist (insertBit i b u) (insertBit i b v) = hammingDist u v := by
  simp only [hammingDist]
  symm
  refine Finset.card_bij (fun k _ => i.succAbove k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa using hk
  · intro k₁ _ k₂ _ heq
    exact Fin.succAbove_right_injective heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hji : j ≠ i := fun h => by subst h; simp at hj
    obtain ⟨k, rfl⟩ := exists_succAbove_of_ne hji
    exact ⟨k, by simpa using hj, rfl⟩

theorem hammingDist_insertBit_diff {m : ℕ} (i : Fin (m + 1)) (b : Bool) (u v : BitString m) :
    hammingDist (insertBit i b u) (insertBit i (!b) v) = hammingDist u v + 1 := by
  have hi_mem : i ∈ Finset.univ.filter
      (fun j : Fin (m + 1) => insertBit i b u j ≠ insertBit i (!b) v j) := by
    simp
  rw [hammingDist, ← Finset.card_erase_add_one hi_mem]
  congr 1
  rw [hammingDist]
  symm
  refine Finset.card_bij (fun k _ => i.succAbove k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
    exact ⟨Fin.succAbove_ne i k, by simpa using hk⟩
  · intro k₁ _ k₂ _ heq
    exact Fin.succAbove_right_injective heq
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨k, rfl⟩ := exists_succAbove_of_ne hj.1
    exact ⟨k, by simpa using hj.2, rfl⟩

/-- The `b`-slice of `A ⊆ {0, 1}^{m+1}` along coordinate `i`. -/
@[expose] def coordSlice {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (A : Finset (BitString (m + 1))) : Finset (BitString m) :=
  Finset.univ.filter fun u => insertBit i b u ∈ A

/-- Coordinate `i`-compression replacing both `i`-slices by Hales initial segments of the same
cardinalities. -/
@[expose] def coordCompress {m : ℕ} (i : Fin (m + 1))
    (A : Finset (BitString (m + 1))) : Finset (BitString (m + 1)) :=
  (halesInitSeg m (coordSlice i false A).card).image (insertBit i false) ∪
    (halesInitSeg m (coordSlice i true A).card).image (insertBit i true)

theorem card_eq_coordSlice_add {m : ℕ} (i : Fin (m + 1)) (A : Finset (BitString (m + 1))) :
    A.card = (coordSlice i false A).card + (coordSlice i true A).card := by
  have hpart : A = (coordSlice i false A).image (insertBit i false) ∪
      (coordSlice i true A).image (insertBit i true) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, coordSlice, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hx
      cases hxi : x i
      · left; exact ⟨removeBit i x, by rw [← hxi, insertBit_removeBit]; exact hx,
          by rw [← hxi, insertBit_removeBit]⟩
      · right; exact ⟨removeBit i x, by rw [← hxi, insertBit_removeBit]; exact hx,
          by rw [← hxi, insertBit_removeBit]⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu
  have hdisj : Disjoint ((coordSlice i false A).image (insertBit i false))
      ((coordSlice i true A).image (insertBit i true)) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [Finset.mem_image] at hx0 hx1
    obtain ⟨u, _, rfl⟩ := hx0
    obtain ⟨v, _, hv⟩ := hx1
    have hi := congrFun hv i
    simp at hi
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (insertBit_injective i false),
    Finset.card_image_of_injective _ (insertBit_injective i true)]

theorem coordSlice_coordCompress {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (A : Finset (BitString (m + 1))) :
    coordSlice i b (coordCompress i A) = halesInitSeg m (coordSlice i b A).card := by
  ext u
  simp only [coordSlice, coordCompress, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  cases b
  · constructor
    · rintro (⟨v, hv, hveq⟩ | ⟨v, _, hveq⟩)
      · exact insertBit_injective i false hveq ▸ hv
      · have hi := congrFun hveq i; simp at hi
    · intro hu; exact Or.inl ⟨u, hu, rfl⟩
  · constructor
    · rintro (⟨v, _, hveq⟩ | ⟨v, hv, hveq⟩)
      · have hi := congrFun hveq i; simp at hi
      · exact insertBit_injective i true hveq ▸ hv
    · intro hu; exact Or.inr ⟨u, hu, rfl⟩

theorem card_coordCompress {m : ℕ} (i : Fin (m + 1)) (A : Finset (BitString (m + 1))) :
    (coordCompress i A).card = A.card := by
  rw [card_eq_coordSlice_add i (coordCompress i A), coordSlice_coordCompress,
    coordSlice_coordCompress, card_eq_coordSlice_add i A]
  have h0 : (coordSlice i false A).card ≤ 2 ^ m := by
    calc (coordSlice i false A).card ≤ (Finset.univ : Finset (BitString m)).card :=
          Finset.card_le_univ _
      _ = 2 ^ m := card_bitString_univ m
  have h1 : (coordSlice i true A).card ≤ 2 ^ m := by
    calc (coordSlice i true A).card ≤ (Finset.univ : Finset (BitString m)).card :=
          Finset.card_le_univ _
      _ = 2 ^ m := card_bitString_univ m
  rw [card_halesInitSeg h0, card_halesInitSeg h1]

theorem coordSlice_closedNbhd {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (A : Finset (BitString (m + 1))) :
    coordSlice i b (closedNbhd A) = closedNbhd (coordSlice i b A) ∪ coordSlice i (!b) A := by
  ext u
  simp only [coordSlice, mem_closedNbhd_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨x, hxA, hdist⟩
    by_cases hxi : x i = b
    · left
      refine ⟨removeBit i x, ?_, ?_⟩
      · rwa [← hxi, insertBit_removeBit]
      · have h := hammingDist_insertBit_same i (x i) (removeBit i x) u
        rw [insertBit_removeBit, hxi] at h
        omega
    · right
      have hxi' : x i = !b := by cases h1 : x i <;> cases b <;> simp_all
      have h := hammingDist_insertBit_diff i (!b) (removeBit i x) u
      rw [Bool.not_not, ← hxi', insertBit_removeBit] at h
      have hd0 : hammingDist (removeBit i x) u = 0 := by omega
      have hu : removeBit i x = u := hammingDist_eq_zero.mp hd0
      rw [← hu, ← hxi', insertBit_removeBit]
      exact hxA
  · rintro (⟨v, hv, hdist⟩ | hu)
    · exact ⟨insertBit i b v, hv, by rwa [hammingDist_insertBit_same]⟩
    · refine ⟨insertBit i (!b) u, hu, ?_⟩
      have h := hammingDist_insertBit_diff i (!b) u u
      rw [Bool.not_not, hammingDist_self] at h
      omega

/-- Sum of Hales ranks, strictly decreased by any nontrivial coordinate compression. -/
@[expose] def halesPotential {m : ℕ} (A : Finset (BitString m)) : ℕ :=
  ∑ x ∈ A, halesRank x

theorem sum_lt_of_not_isHalesInitSeg {m : ℕ} {S : Finset (BitString m)}
    (f : BitString m → ℕ) (hf : ∀ u v, halesLT u v → f u < f v)
    (hnot : ¬ IsHalesInitSeg S) :
    ∑ u ∈ halesInitSeg m S.card, f u < ∑ u ∈ S, f u := by
  set I := halesInitSeg m S.card
  have hS_le : S.card ≤ 2 ^ m := by
    calc S.card ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_le_univ S
      _ = 2 ^ m := card_bitString_univ m
  have hIcard : I.card = S.card := card_halesInitSeg hS_le
  have hne : I ≠ S := fun h => hnot (isHalesInitSeg_iff_eq.mpr h.symm)
  have hdiff_eq : (I \ S).card = (S \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I S
    have h2 := Finset.card_sdiff_add_card_inter S I
    rw [Finset.inter_comm] at h2
    omega
  have hdiff_pos : 0 < (I \ S).card := by
    by_contra h0
    have hIS : I \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hSI : S \ I = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hne
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hIS)
      (Finset.sdiff_eq_empty_iff_subset.mp hSI)
  have hlt_all : ∀ u ∈ I \ S, ∀ v ∈ S \ I, f u < f v := by
    intro u hu v hv
    simp only [Finset.mem_sdiff, I, mem_halesInitSeg_iff] at hu hv
    exact hf u v (halesRank_lt_iff.mp (lt_of_lt_of_le hu.1 (not_lt.mp hv.2)))
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hdiff_pos
  have hsum_lt : ∑ u ∈ I \ S, f u < ∑ v ∈ S \ I, f v := by
    have hmax : ∃ M : ℕ, (∀ u ∈ I \ S, f u ≤ M) ∧ (∀ v ∈ S \ I, M < f v) := by
      refine ⟨(I \ S).sup' ⟨u₀, hu₀⟩ f, fun u hu => Finset.le_sup' f hu, fun v hv => ?_⟩
      obtain ⟨u₁, hu₁, hMu₁⟩ := Finset.exists_mem_eq_sup' ⟨u₀, hu₀⟩ f
      rw [hMu₁]
      exact hlt_all u₁ hu₁ v hv
    obtain ⟨M, hleM, hgtM⟩ := hmax
    calc ∑ u ∈ I \ S, f u ≤ ∑ _u ∈ I \ S, M := Finset.sum_le_sum hleM
      _ = (I \ S).card * M := by simp
      _ = (S \ I).card * M := by rw [hdiff_eq]
      _ < ∑ v ∈ S \ I, f v := by
        have hlt_sum : ∑ _v ∈ S \ I, M < ∑ v ∈ S \ I, f v :=
          Finset.sum_lt_sum (fun v hv => le_of_lt (hgtM v hv))
            (by obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (hdiff_eq ▸ hdiff_pos);
                exact ⟨v₀, hv₀, hgtM v₀ hv₀⟩)
        simpa using hlt_sum
  have hsplit : ∀ A B : Finset (BitString m),
      ∑ u ∈ A, f u = ∑ u ∈ A \ B, f u + ∑ u ∈ A ∩ B, f u := by
    intro A B
    have hu : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
    have hd : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
    conv_lhs => rw [hu]
    exact Finset.sum_union hd
  have h1 := hsplit I S
  have h2 := hsplit S I
  rw [Finset.inter_comm] at h2
  omega

theorem halesPotential_coordCompress_lt {m : ℕ} (i : Fin (m + 1))
    {A : Finset (BitString (m + 1))}
    (hnot : ¬ IsHalesInitSeg (coordSlice i false A) ∨ ¬ IsHalesInitSeg (coordSlice i true A)) :
    halesPotential (coordCompress i A) < halesPotential A := by
  have hsplit : ∀ B : Finset (BitString (m + 1)),
      halesPotential B =
        (∑ u ∈ coordSlice i false B, halesRank (insertBit i false u)) +
        (∑ u ∈ coordSlice i true B, halesRank (insertBit i true u)) := by
    intro B
    have hpart : B = (coordSlice i false B).image (insertBit i false) ∪
        (coordSlice i true B).image (insertBit i true) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, coordSlice, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        cases hxi : x i
        · left; exact ⟨removeBit i x, by rw [← hxi, insertBit_removeBit]; exact hx,
            by rw [← hxi, insertBit_removeBit]⟩
        · right; exact ⟨removeBit i x, by rw [← hxi, insertBit_removeBit]; exact hx,
            by rw [← hxi, insertBit_removeBit]⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu
    have hdisj : Disjoint ((coordSlice i false B).image (insertBit i false))
        ((coordSlice i true B).image (insertBit i true)) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [Finset.mem_image] at hx0 hx1
      obtain ⟨u, _, rfl⟩ := hx0
      obtain ⟨v, _, hv⟩ := hx1
      have hi := congrFun hv i
      simp at hi
    rw [halesPotential]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => insertBit_injective i false h),
      Finset.sum_image (fun _ _ _ _ h => insertBit_injective i true h)]
  have hmono : ∀ b : Bool, ∀ u v : BitString m, halesLT u v →
      halesRank (insertBit i b u) < halesRank (insertBit i b v) :=
    fun b _ _ huv => halesRank_lt_iff.mpr ((halesLT_insertBit_iff i b).mpr huv)
  have hle : ∀ b : Bool,
      ∑ u ∈ halesInitSeg m (coordSlice i b A).card, halesRank (insertBit i b u) ≤
      ∑ u ∈ coordSlice i b A, halesRank (insertBit i b u) := by
    intro b
    by_cases hb : IsHalesInitSeg (coordSlice i b A)
    · rw [← isHalesInitSeg_iff_eq.mp hb]
    · exact le_of_lt (sum_lt_of_not_isHalesInitSeg _ (hmono b) hb)
  rw [hsplit (coordCompress i A), hsplit A, coordSlice_coordCompress, coordSlice_coordCompress]
  rcases hnot with h0 | h1
  · have hlt := sum_lt_of_not_isHalesInitSeg _ (hmono false) h0
    have := hle true
    omega
  · have hlt := sum_lt_of_not_isHalesInitSeg _ (hmono true) h1
    have := hle false
    omega

/-- Bitwise complement of a bitstring. -/
@[expose] def complBit {m : ℕ} (x : BitString m) : BitString m := fun i => !x i

theorem weight_complBit {m : ℕ} (x : BitString m) :
    BitString.weight x + BitString.weight (complBit x) = m := by
  have hcompl : (Finset.univ.filter fun i : Fin m => complBit x i = true) =
      (Finset.univ.filter fun i : Fin m => ¬ (x i = true)) := by
    ext i; simp [complBit]
  simp only [weight_eq_card_filter, hcompl]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Key base-case lemma for Harper's theorem: if `A ⊆ {0, 1}^{m + 1}` (`1 ≤ m`, so dimension
`m + 1 ≥ 2`) is compressed in every coordinate, then
`closedNbhd (halesInitSeg (m + 1) A.card) ⊆ closedNbhd A`. -/
theorem closedNbhd_halesInitSeg_subset_of_all_compressed {m : ℕ} (hm : 1 ≤ m)
    {A : Finset (BitString (m + 1))}
    (hcomp : ∀ (i : Fin (m + 1)) (b : Bool), IsHalesInitSeg (coordSlice i b A)) :
    closedNbhd (halesInitSeg (m + 1) A.card) ⊆ closedNbhd A := by
  have hsame : ∀ x y : BitString (m + 1), halesLT x y → y ∈ A →
      (∃ i : Fin (m + 1), x i = y i) → x ∈ A := by
    intro x y hxy hyA ⟨i, hxi⟩
    have huv : halesLT (removeBit i x) (removeBit i y) :=
      (halesLT_insertBit_iff i (x i)).mp
        (by rw [insertBit_removeBit, hxi, insertBit_removeBit]; exact hxy)
    have hy_sl : removeBit i y ∈ coordSlice i (x i) A := by
      simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hxi, insertBit_removeBit]
    have hx_sl := hcomp i (x i) (removeBit i x) (removeBit i y) huv hy_sl
    simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and,
      insertBit_removeBit] at hx_sl
    exact hx_sl
  by_cases hA : IsHalesInitSeg A
  · rw [← isHalesInitSeg_iff_eq.mp hA]
  · unfold IsHalesInitSeg at hA
    push Not at hA
    obtain ⟨x, y, hxy, hyA, hxA⟩ := hA
    have hinv_compl : ∀ u v : BitString (m + 1),
        halesLT u v → u ∉ A → v ∈ A → v = complBit u := by
      intro u v huv huA hvA
      ext i
      by_contra hne
      have heq : u i = v i := by cases hu : u i <;> cases hv : v i <;> simp_all [complBit]
      exact huA (hsame u v huv hvA ⟨i, heq⟩)
    have hy_eq : y = complBit x := hinv_compl x y hxy hxA hyA
    have hbelow : ∀ z : BitString (m + 1), halesLT z x → z ∈ A := by
      intro z hzx
      by_contra hzA
      have hy1 : y = complBit z := hinv_compl z y (halesLT_trans hzx hxy) hzA hyA
      have hzx_eq : z = x := by
        ext i
        have hi := congrFun (hy1.symm.trans hy_eq) i
        cases hz : z i <;> cases hx : x i <;> simp_all [complBit]
      exact halesLT_irrefl x (hzx_eq ▸ hzx)
    have habove : ∀ z : BitString (m + 1), halesLT y z → z ∉ A := by
      intro z hyz hzA
      have hz1 : z = complBit x := hinv_compl x z (halesLT_trans hxy hyz) hxA hzA
      exact halesLT_irrefl y (hz1.trans hy_eq.symm ▸ hyz)
    have hconsec : ∀ z : BitString (m + 1), ¬ (halesLT x z ∧ halesLT z y) := by
      rintro z ⟨hxz, hzy⟩
      by_cases hzA : z ∈ A
      · have hz1 : z = complBit x := hinv_compl x z hxz hxA hzA
        exact halesLT_irrefl y (hz1.trans hy_eq.symm ▸ hzy)
      · have hy1 : y = complBit z := hinv_compl z y hzy hzA hyA
        have hzx_eq : z = x := by
          ext i
          have hi := congrFun (hy1.symm.trans hy_eq) i
          cases hz : z i <;> cases hx : x i <;> simp_all [complBit]
        exact halesLT_irrefl x (hzx_eq ▸ hxz)
    have hI_sub : halesInitSeg (m + 1) A.card ⊆ insert x A := by
      have hI_eq : halesInitSeg (m + 1) A.card = insert x (A.erase y) := by
        have hseg : IsHalesInitSeg (insert x (A.erase y)) := by
          intro u v huv hv
          simp only [Finset.mem_insert, Finset.mem_erase] at hv ⊢
          rcases hv with rfl | ⟨hvy, hvA⟩
          · right
            refine ⟨fun h => halesLT_asymm hxy (h ▸ huv), hbelow u huv⟩
          · rcases halesLT_trichotomous u x with hux | rfl | hxu
            · right; exact ⟨fun h => halesLT_asymm hxy (h ▸ hux), hbelow u hux⟩
            · left; rfl
            · rcases halesLT_trichotomous v y with hvy' | rfl | hyv
              · exact absurd ⟨hxu, halesLT_trans huv hvy'⟩ (hconsec u)
              · exact absurd rfl hvy
              · exact absurd hvA (habove v hyv)
        have hcard_eq : (insert x (A.erase y)).card = A.card := by
          rw [Finset.card_insert_of_notMem (by simp [hxA]), Finset.card_erase_add_one hyA]
        rw [← hcard_eq]
        exact (isHalesInitSeg_iff_eq.mp hseg).symm
      rw [hI_eq]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
      rcases hz with rfl | ⟨_, hzA⟩
      · exact Or.inl rfl
      · exact Or.inr hzA
    intro z hz
    simp only [mem_closedNbhd_iff] at hz ⊢
    obtain ⟨w, hwI, hwz⟩ := hz
    have hw_ins := hI_sub hwI
    simp only [Finset.mem_insert] at hw_ins
    rcases hw_ins with hwx_eq | hwA
    · rw [hwx_eq] at hwz
      have hwx_le : BitString.weight x ≤ BitString.weight y := by
        rcases hxy with hlt | ⟨heq, _⟩ <;> omega
      have hsum_w : BitString.weight x + BitString.weight y = m + 1 := by
        rw [hy_eq]; exact weight_complBit x
      have hwx_pos : 0 < BitString.weight x := by
        by_contra h0
        have hwx0 : BitString.weight x = 0 := by omega
        have hwy_m : BitString.weight y = m + 1 := by omega
        let e0 : BitString (m + 1) := fun i => decide (i = 0)
        have hwe0 : BitString.weight e0 = 1 := by
          simp only [weight_eq_card_filter, e0]
          have hfilt : (Finset.univ.filter fun i : Fin (m + 1) => decide (i = 0) = true) =
              {0} := by ext i; simp
          rw [hfilt, Finset.card_singleton]
        exact hconsec e0 ⟨Or.inl (by omega), Or.inl (by omega)⟩
      by_cases hzx : z = x
      · subst hzx
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hwx_pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        let u := flipBit z k
        have hwu : BitString.weight u < BitString.weight z := by
          have := weight_flipBit_of_true hk
          dsimp only [u]
          omega
        exact ⟨u, hbelow u (Or.inl hwu), (hammingDist_comm z u ▸ hammingDist_flipBit z k).le⟩
      · have hd1 : hammingDist x z = 1 := by
          have hpos := hammingDist_pos.mpr (Ne.symm hzx)
          omega
        obtain ⟨j, rfl⟩ := hammingDist_eq_one_iff_exists_flipBit.mp hd1
        cases hxj : x j
        · by_cases hm1 : m = 1
          · refine ⟨y, hyA, ?_⟩
            have hwy1 : BitString.weight y = 1 := by omega
            have hwx1 : BitString.weight x = 1 := by omega
            have hfz_all : ∀ l : Fin (m + 1), flipBit x j l = true := by
              have hwf : BitString.weight (flipBit x j) = m + 1 := by
                have := weight_flipBit_of_false hxj; omega
              intro l
              by_contra hlf
              have hss : (Finset.univ.filter fun q : Fin (m + 1) => flipBit x j q = true) ⊂
                  Finset.univ := by
                rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
                exact ⟨l, Finset.mem_univ l, by simp [hlf]⟩
              have hlt := Finset.card_lt_card hss
              simp only [Finset.card_univ, Fintype.card_fin] at hlt
              rw [← weight_eq_card_filter] at hlt
              omega
            have hdist_y : hammingDist y (flipBit x j) = 1 := by
              have hfilt : (Finset.univ.filter fun l : Fin (m + 1) => y l ≠ flipBit x j l) =
                  (Finset.univ.filter fun l : Fin (m + 1) => y l = false) := by
                ext l; simp [hfz_all l]
              have hcomp_w : (Finset.univ.filter fun l : Fin (m + 1) => y l = false).card =
                  m + 1 - BitString.weight y := by
                have hnot : (Finset.univ.filter fun l : Fin (m + 1) => y l = false) =
                    (Finset.univ.filter fun l : Fin (m + 1) => ¬ (y l = true)) := by ext l; simp
                rw [hnot, weight_eq_card_filter]
                have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                  (p := fun l : Fin (m + 1) => y l = true)
                simp only [Finset.card_univ, Fintype.card_fin] at hadd
                omega
              rw [hammingDist, hfilt, hcomp_w]; omega
            exact hdist_y.le
          · by_cases hexp : ∃ p : Fin (m + 1), j < p ∧ x p = true
            · obtain ⟨p, hjp, hxp⟩ := hexp
              let u := flipBit (flipBit x j) p
              have hwu : BitString.weight u = BitString.weight x := by
                have h1 := weight_flipBit_of_false hxj
                have hfp : flipBit x j p = true := by rw [flipBit_apply_ne x (ne_of_gt hjp), hxp]
                have h2 := weight_flipBit_of_true hfp
                dsimp only [u]
                omega
              have hux : halesLT u x := by
                refine Or.inr ⟨hwu, j, ?_, hxj, ?_⟩
                · dsimp only [u]
                  rw [flipBit_apply_ne _ (ne_of_lt hjp), flipBit_apply_same, hxj]
                  rfl
                · intro l hlj
                  dsimp only [u]
                  rw [flipBit_apply_ne _ (ne_of_lt (lt_trans hlj hjp)),
                    flipBit_apply_ne _ (ne_of_lt hlj)]
              exact ⟨u, hbelow u hux, (hammingDist_comm _ u ▸ hammingDist_flipBit _ p).le⟩
            · push Not at hexp
              by_cases hlt_w : BitString.weight x < BitString.weight y
              · have hwy_eq : BitString.weight y = BitString.weight x + 1 := by
                  by_contra hne
                  have hwf := weight_flipBit_of_false hxj
                  exact hconsec (flipBit x j) ⟨Or.inl (by omega), Or.inl (by omega)⟩
                by_cases hfy : flipBit x j = y
                · exact ⟨y, hyA, by rw [hfy, hammingDist_self]; omega⟩
                · obtain ⟨p, hp⟩ := Finset.card_pos.mp hwx_pos
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  have hpj : p ≠ j := fun h => by rw [h, hxj] at hp; exact Bool.false_ne_true hp
                  let u := flipBit (flipBit x j) p
                  have hwu : BitString.weight u = BitString.weight x := by
                    have h1 := weight_flipBit_of_false hxj
                    have hfp : flipBit x j p = true := by rw [flipBit_apply_ne x hpj, hp]
                    have h2 := weight_flipBit_of_true hfp
                    dsimp only [u]
                    omega
                  have hux_ne : u ≠ x := by
                    intro heq
                    have hj := congrFun heq j
                    simp only [u, flipBit_apply_ne _ hpj.symm, flipBit_apply_same, hxj] at hj
                    exact Bool.false_ne_true hj.symm
                  have hux : halesLT u x := by
                    rcases halesLT_trichotomous u x with h | h | h
                    · exact h
                    · exact absurd h hux_ne
                    · exact absurd ⟨h, Or.inl (by omega)⟩ (hconsec u)
                  exact ⟨u, hbelow u hux, (hammingDist_comm _ u ▸ hammingDist_flipBit _ p).le⟩
              · have hweq : BitString.weight x = BitString.weight y := by omega
                have hwx_ge2 : 2 ≤ BitString.weight x := by omega
                have hx0 : x 0 = true := by
                  rcases hxy with hlt | ⟨_, i, hxi, hyi, hpre⟩
                  · omega
                  · by_cases hi0 : i = 0
                    · exact hi0 ▸ hxi
                    · have h0lt : (0 : Fin (m + 1)) < i :=
                        lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi0)
                      have h0eq := hpre 0 h0lt
                      rw [hy_eq] at h0eq
                      simp only [complBit] at h0eq
                      cases hx0' : x 0 <;> simp [hx0'] at h0eq
                have hxm : x (Fin.last m) = false := by
                  by_cases hjm : j = Fin.last m
                  · exact hjm ▸ hxj
                  · have hlt_m : j < Fin.last m :=
                      lt_of_le_of_ne (Fin.le_last j) hjm
                    exact Bool.eq_false_iff.mpr (hexp (Fin.last m) hlt_m)
                have hexq : ∃ q : Fin (m + 1), q ≠ 0 ∧ x q = true := by
                  have hlt1 : 1 < (Finset.univ.filter fun l : Fin (m + 1) => x l = true).card := by
                    rw [← weight_eq_card_filter]; omega
                  obtain ⟨q, hq, hqne⟩ := Finset.exists_mem_ne hlt1 0
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  exact ⟨q, hqne, hq⟩
                obtain ⟨q, hq0, hxq⟩ := hexq
                have hqm : q < Fin.last m := by
                  have hne_m : q ≠ Fin.last m := fun h => by
                    rw [h, hxm] at hxq; exact Bool.false_ne_true hxq
                  exact lt_of_le_of_ne (Fin.le_last q) hne_m
                let z' := flipBit (flipBit x q) (Fin.last m)
                have hwz' : BitString.weight z' = BitString.weight x := by
                  have h1 := weight_flipBit_of_true hxq
                  have hfm : flipBit x q (Fin.last m) = false := by
                    rw [flipBit_apply_ne x (ne_of_gt hqm), hxm]
                  have h2 := weight_flipBit_of_false hfm
                  dsimp only [z']
                  omega
                have hxz' : halesLT x z' := by
                  refine Or.inr ⟨hwz'.symm, q, hxq, ?_, ?_⟩
                  · dsimp only [z']
                    rw [flipBit_apply_ne _ (ne_of_lt hqm), flipBit_apply_same, hxq]; rfl
                  · intro l hlq
                    dsimp only [z']
                    rw [flipBit_apply_ne _ (ne_of_lt (lt_trans hlq hqm)),
                      flipBit_apply_ne _ (ne_of_lt hlq)]
                have hz'y : halesLT z' y := by
                  refine Or.inr ⟨hwz'.trans hweq, 0, ?_, ?_, fun l hl =>
                    absurd hl (not_lt_of_ge (Fin.zero_le l))⟩
                  · have h0m : (0 : Fin (m + 1)) ≠ Fin.last m := by
                      intro h; have := congrArg Fin.val h; simp at this; omega
                    dsimp only [z']
                    rw [flipBit_apply_ne _ h0m, flipBit_apply_ne _ hq0.symm, hx0]
                  · rw [hy_eq]; simp [complBit, hx0]
                exact absurd ⟨hxz', hz'y⟩ (hconsec z')
        · have hwf : BitString.weight (flipBit x j) < BitString.weight x := by
            have := weight_flipBit_of_true hxj; omega
          exact ⟨flipBit x j, hbelow (flipBit x j) (Or.inl hwf), by simp⟩
    · exact ⟨w, hwA, hwz⟩

/-- **Theorem 3 (Harper's Vertex-Isoperimetric Theorem, closed neighborhood form)**:
among all subsets `A ⊆ {0, 1}^m` of a given cardinality, the Hales initial segment `I_{|A|}^m`
minimizes the size of the closed neighborhood `N[A]`. -/
theorem harper_closedNbhd {m : ℕ} (A : Finset (BitString m)) :
    (closedNbhd (halesInitSeg m A.card)).card ≤ (closedNbhd A).card := by
  induction m with
  | zero =>
    have hAeq : A = halesInitSeg 0 A.card := by
      refine isHalesInitSeg_iff_eq.mp fun x y hxy _ => ?_
      exact absurd (Subsingleton.elim x y ▸ hxy) (halesLT_irrefl y)
    rw [← hAeq]
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hA0 : A.card = 0
      · rw [Finset.card_eq_zero.mp hA0]
        have hI0 : halesInitSeg 1 0 = ∅ := by ext x; simp [mem_halesInitSeg_iff]
        simp [hI0]
      · have hne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
        obtain ⟨x, hx⟩ := hne
        have huniv : closedNbhd A = Finset.univ := by
          ext y
          simp only [mem_closedNbhd_iff, Finset.mem_univ, iff_true]
          refine ⟨x, hx, ?_⟩
          calc hammingDist x y ≤ Fintype.card (Fin 1) := by
                simpa [hammingDist] using Finset.card_le_univ
                  (Finset.univ.filter fun i : Fin 1 => x i ≠ y i)
            _ = 1 := by simp
        rw [huniv]
        exact Finset.card_le_univ _
    · suffices hmain : ∀ P : ℕ, ∀ B : Finset (BitString (m + 1)),
          halesPotential B ≤ P →
          (closedNbhd (halesInitSeg (m + 1) B.card)).card ≤ (closedNbhd B).card from
        hmain (halesPotential A) A le_rfl
      intro P
      induction P with
      | zero =>
        intro B hP0
        have hB : IsHalesInitSeg B := by
          intro x y hxy hyB
          have hy0 : halesRank y = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hyB).trans hP0)
          have hlt := halesRank_lt_iff.mpr hxy
          omega
        rw [← isHalesInitSeg_iff_eq.mp hB]
      | succ P ihP =>
        intro B hPB
        by_cases hall : ∀ (i : Fin (m + 1)) (b : Bool), IsHalesInitSeg (coordSlice i b B)
        · exact Finset.card_le_card
            (closedNbhd_halesInitSeg_subset_of_all_compressed (by omega) hall)
        · push Not at hall
          obtain ⟨i, b, hnot⟩ := hall
          have hnot' : ¬ IsHalesInitSeg (coordSlice i false B) ∨
              ¬ IsHalesInitSeg (coordSlice i true B) := by
            cases b
            · exact Or.inl hnot
            · exact Or.inr hnot
          have hpot : halesPotential (coordCompress i B) ≤ P :=
            Nat.lt_succ_iff.mp ((halesPotential_coordCompress_lt i hnot').trans_le hPB)
          have hcard_eq : (coordCompress i B).card = B.card := card_coordCompress i B
          have hih_comp := ihP (coordCompress i B) hpot
          rw [hcard_eq] at hih_comp
          have hstep : (closedNbhd (coordCompress i B)).card ≤ (closedNbhd B).card := by
            rw [card_eq_coordSlice_add i (closedNbhd (coordCompress i B)),
              card_eq_coordSlice_add i (closedNbhd B)]
            have hslice_le : ∀ c : Bool,
                (coordSlice i c (closedNbhd (coordCompress i B))).card ≤
                (coordSlice i c (closedNbhd B)).card := by
              intro c
              rw [coordSlice_closedNbhd, coordSlice_closedNbhd,
                coordSlice_coordCompress, coordSlice_coordCompress]
              set S₁ := closedNbhd (halesInitSeg m (coordSlice i c B).card)
              set S₂ := halesInitSeg m (coordSlice i (!c) B).card
              have hS₁ : IsHalesInitSeg S₁ :=
                isHalesInitSeg_closedNbhd (isHalesInitSeg_halesInitSeg m _)
              have hS₂ : IsHalesInitSeg S₂ := isHalesInitSeg_halesInitSeg m _
              have hsub : S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
                rw [isHalesInitSeg_iff_eq.mp hS₁, isHalesInitSeg_iff_eq.mp hS₂]
                rcases le_total S₁.card S₂.card with hle | hle
                · left
                  intro x hx
                  simp only [mem_halesInitSeg_iff] at hx ⊢
                  exact lt_of_lt_of_le hx hle
                · right
                  intro x hx
                  simp only [mem_halesInitSeg_iff] at hx ⊢
                  exact lt_of_lt_of_le hx hle
              rcases hsub with h12 | h21
              · rw [Finset.union_eq_right.mpr h12]
                have hc_le : (coordSlice i (!c) B).card ≤ 2 ^ m := by
                  calc (coordSlice i (!c) B).card ≤ (Finset.univ : Finset (BitString m)).card :=
                        Finset.card_le_univ _
                    _ = 2 ^ m := card_bitString_univ m
                rw [card_halesInitSeg hc_le]
                exact Finset.card_le_card Finset.subset_union_right
              · rw [Finset.union_eq_left.mpr h21]
                exact (ih (coordSlice i c B)).trans (Finset.card_le_card Finset.subset_union_left)
            exact Nat.add_le_add (hslice_le false) (hslice_le true)
          exact hih_comp.trans hstep

/-- **Theorem 3 (Vertex boundary form)**: among all `A ⊆ {0, 1}^m` of a given cardinality,
`I_{|A|}^m` minimizes `|Γ' A|`. -/
theorem harper_vertexBoundary {m : ℕ} (A : Finset (BitString m)) :
    (vertexBoundary (halesInitSeg m A.card)).card ≤ (vertexBoundary A).card := by
  have hcard : A.card ≤ 2 ^ m := by
    calc A.card ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_le_univ A
      _ = 2 ^ m := card_bitString_univ m
  have h1 := card_vertexBoundary_add_card (halesInitSeg m A.card)
  have h2 := card_vertexBoundary_add_card A
  rw [card_halesInitSeg hcard] at h1
  have h3 := harper_closedNbhd A
  omega

/-- Compiling witness showing that Harper's Theorem (Theorem 3) requires the *closed* neighborhood
`N[A]` rather than the *open* neighborhood `{y | ∃ x ∈ A, dist(x, y) = 1}`: in `Q_3`, the
even-weight set `A = {000, 110, 101, 011}` has `|A| = 4` and
`|openNbhd A| = 4 < 7 = |openNbhd I_4^3|`. -/
theorem openNbhd_harper_counterexample :
    ∃ A : Finset (BitString 3),
      A.card = 4 ∧ (openNbhd A).card < (openNbhd (halesInitSeg 3 A.card)).card := by
  let A : Finset (BitString 3) :=
    Finset.univ.filter fun x : BitString 3 => BitString.weight x % 2 = 0
  refine ⟨A, ?_, ?_⟩ <;> decide

end Papers.lipics_icalp_2024_116
