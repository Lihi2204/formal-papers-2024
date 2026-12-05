module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Hongliang Lu, "A Stability
   Result for Almost Perfect Matchings", arXiv:2404.09720, https://arxiv.org/abs/2404.09720,
   DOI: https://doi.org/10.1002/jgt.70007. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09720/README.md.
-/

public import Papers.arxiv_2404_09720.Defs
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pure-Shift Counterexample to Literal Lemma 2.4 (*arXiv:2404.09720*)

This module constructs an explicit counterexample (`non_trivial_shift_pure_counterexample`)
showing that literal Lemma 2.4 of `arXiv:2404.09720` fails without interleaving vertex
permutations (`IsCoordShiftReachable` instead of `IsShiftPermReachable`).
-/

public section

open Finset

namespace Papers.arxiv_2404_09720

private lemma exists_mem_movable_of_coordShift_ne {α : Type*} [DecidableEq α] {x y : α}
    {ℱ : Finset (Finset α)} (hne : coordShift x y ℱ ≠ ℱ) :
    ∃ A ∈ ℱ, x ∉ A ∧ y ∈ A ∧ insert x (A.erase y) ∉ ℱ := by
  by_contra hall
  push Not at hall
  apply hne
  ext B
  rw [mem_coordShift]
  refine ⟨?_, fun hB ↦ Or.inl ⟨hB, hall B hB⟩⟩
  rintro (⟨hB, _⟩ | ⟨hBnot, hxB, hyB, hins⟩)
  · exact hB
  · have hxy : x ≠ y := fun h ↦ hyB (h ▸ hxB)
    have hxA : x ∉ insert y (B.erase x) := fun hm ↦
      (mem_insert.mp hm).elim hxy (notMem_erase x B)
    have hback := hall (insert y (B.erase x)) hins hxA (mem_insert_self y (B.erase x))
    rw [erase_insert (mt mem_of_mem_erase hyB), insert_erase hxB] at hback
    exact (hBnot hback).elim

/-! ### 1. Pure-shift counterexample to literal Lemma 2.4 (`README.md#formalization-notes`) -/

section PureShiftCounterexample

private lemma coordShift_eq_of_forall_movable {α : Type*} [DecidableEq α] {x y : α}
    {ℱ : Finset (Finset α)} (h : ∀ A ∈ ℱ, x ∉ A → y ∈ A → insert x (A.erase y) ∈ ℱ) :
    coordShift x y ℱ = ℱ := by
  by_contra hne
  obtain ⟨A, hA, hx, hy, hnot⟩ := exists_mem_movable_of_coordShift_ne hne
  exact hnot (h A hA hx hy)

private lemma coordShift_eq_movable_union {α : Type*} [DecidableEq α] (i j : α)
    (ℱ : Finset (Finset α)) :
    let M : Finset (Finset α) := {A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}
    let K : Finset (Finset α) := {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)}
    coordShift i j ℱ = M.image (fun A ↦ insert i (A.erase j)) ∪ K ∧
      Disjoint (M.image (fun A ↦ insert i (A.erase j))) K ∧
      Set.InjOn (fun A : Finset α ↦ insert i (A.erase j)) (M : Set (Finset α)) ∧
      M ∪ K = ℱ ∧ Disjoint M K := by
  intro M K
  have hdisj_MK : Disjoint M K := disjoint_filter_filter_not _ _ _
  have hunion_MK : M ∪ K = ℱ := filter_union_filter_not_eq _ _
  have hinj : Set.InjOn (fun A : Finset α ↦ insert i (A.erase j)) (M : Set (Finset α)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    obtain ⟨_, hi₁, hj₁, _⟩ := mem_filter.mp hA₁
    obtain ⟨_, hi₂, hj₂, _⟩ := mem_filter.mp hA₂
    have hinv₁ : insert j ((insert i (A₁.erase j)).erase i) = A₁ := by
      rw [erase_insert (mt mem_of_mem_erase hi₁), insert_erase hj₁]
    have hinv₂ : insert j ((insert i (A₂.erase j)).erase i) = A₂ := by
      rw [erase_insert (mt mem_of_mem_erase hi₂), insert_erase hj₂]
    dsimp only at heq
    rw [← hinv₁, ← hinv₂, heq]
  have hdisj_img : Disjoint (M.image (fun A ↦ insert i (A.erase j))) K := by
    rw [disjoint_left]
    intro B hBm hBK
    obtain ⟨A, hAM, rfl⟩ := mem_image.mp hBm
    exact (mem_filter.mp hAM).2.2.2 (mem_filter.mp hBK).1
  have heq : coordShift i j ℱ = M.image (fun A ↦ insert i (A.erase j)) ∪ K := by
    ext B
    simp only [mem_coordShift, mem_union, mem_image, mem_filter, M, K]
    constructor
    · rintro (⟨hBℱ, hfix⟩ | ⟨hBnot, hiB, hjB, hins⟩)
      · refine Or.inr ⟨hBℱ, fun h ↦ h.2.2 (hfix h.1 h.2.1)⟩
      · have hij : i ≠ j := fun h ↦ hjB (h ▸ hiB)
        have hinv : insert i ((insert j (B.erase i)).erase j) = B := by
          rw [erase_insert (mt mem_of_mem_erase hjB), insert_erase hiB]
        refine Or.inl ⟨insert j (B.erase i),
          ⟨hins, by simp [hij], mem_insert_self _ _, hinv.symm ▸ hBnot⟩, hinv⟩
    · rintro (⟨A, ⟨hAℱ, hiA, hjA, hnot⟩, rfl⟩ | ⟨hBℱ, hnot⟩)
      · have hij : i ≠ j := fun h ↦ hiA (h ▸ hjA)
        have hinv : insert j ((insert i (A.erase j)).erase i) = A := by
          rw [erase_insert (mt mem_of_mem_erase hiA), insert_erase hjA]
        exact Or.inr ⟨hnot, mem_insert_self _ _, by simp [hij.symm], hinv.symm ▸ hAℱ⟩
      · exact Or.inl ⟨hBℱ, fun hi hj ↦ by_contra fun hnot' ↦ hnot ⟨hi, hj, hnot'⟩⟩
  exact ⟨heq, hdisj_img, hinj, hunion_MK, hdisj_MK⟩

private lemma sum_inter_upper_coordShift_le {n b : ℕ} {i j : Fin n} (hij : i < j)
    (ℱ : Finset (Finset (Fin n))) :
    let H : Finset (Fin n) := univ \ finInitialSegment n b
    ∑ A ∈ coordShift i j ℱ, #(A ∩ H) ≤ ∑ A ∈ ℱ, #(A ∩ H) := by
  intro H
  obtain ⟨heq, hdisj_img, hinj, hunion_MK, hdisj_MK⟩ := coordShift_eq_movable_union i j ℱ
  let M : Finset (Finset (Fin n)) := {A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}
  let K : Finset (Finset (Fin n)) := {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)}
  rw [heq, sum_union hdisj_img, sum_image (by exact fun A hA B hB h ↦ hinj hA hB h)]
  conv_rhs => rw [← hunion_MK, sum_union hdisj_MK]
  refine Nat.add_le_add_right (sum_le_sum fun A hA ↦ ?_) _
  obtain ⟨_, hiA, hjA, _⟩ := mem_filter.mp hA
  by_cases hiH : i ∈ H
  · have hjH : j ∈ H := by
      have hi_ge : b ≤ i.val := by simpa [H, mem_finInitialSegment] using hiH
      exact mem_sdiff.mpr ⟨mem_univ j, by rw [mem_finInitialSegment]; omega⟩
    have hcard : #((insert i (A.erase j)) ∩ H) = #(A ∩ H) := by
      rw [insert_inter_of_mem hiH, erase_inter, card_insert_of_notMem (fun h ↦
        hiA (mem_inter.mp (mem_of_mem_erase h)).1), card_erase_add_one (mem_inter.mpr ⟨hjA, hjH⟩)]
    exact hcard.le
  · refine card_le_card fun x hx ↦ ?_
    obtain ⟨hx_ins, hxH⟩ := mem_inter.mp hx
    have hxi : x ≠ i := fun h ↦ hiH (h ▸ hxH)
    exact mem_inter.mpr ⟨mem_of_mem_erase ((mem_insert.mp hx_ins).resolve_left hxi), hxH⟩

private lemma sum_inter_upper_coordShift_lt {n b : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hiB : i ∈ finInitialSegment n b)
    (hjH : j ∈ univ \ finInitialSegment n b) (hne : coordShift i j ℱ ≠ ℱ) :
    let H : Finset (Fin n) := univ \ finInitialSegment n b
    ∑ A ∈ coordShift i j ℱ, #(A ∩ H) < ∑ A ∈ ℱ, #(A ∩ H) := by
  intro H
  obtain ⟨heq, hdisj_img, hinj, hunion_MK, hdisj_MK⟩ := coordShift_eq_movable_union i j ℱ
  let M : Finset (Finset (Fin n)) := {A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}
  have hM_ne : M.Nonempty := by
    obtain ⟨A, hAℱ, hiA, hjA, hnot⟩ := exists_mem_movable_of_coordShift_ne hne
    exact ⟨A, mem_filter.mpr ⟨hAℱ, hiA, hjA, hnot⟩⟩
  have hiH : i ∉ H := fun h ↦ (mem_sdiff.mp h).2 hiB
  rw [heq, sum_union hdisj_img, sum_image (by exact fun A hA B hB h ↦ hinj hA hB h)]
  conv_rhs => rw [← hunion_MK, sum_union hdisj_MK]
  refine Nat.add_lt_add_right (sum_lt_sum_of_nonempty hM_ne fun A hA ↦ ?_) _
  obtain ⟨_, hiA, hjA, _⟩ := mem_filter.mp hA
  have hsub : (insert i (A.erase j)) ∩ H ⊂ A ∩ H := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ by
      obtain ⟨hx_ins, hxH⟩ := mem_inter.mp hx
      have hxi : x ≠ i := fun h ↦ hiH (h ▸ hxH)
      exact mem_inter.mpr ⟨mem_of_mem_erase ((mem_insert.mp hx_ins).resolve_left hxi), hxH⟩,
      fun heq' ↦ by
        have hj_in : j ∈ (insert i (A.erase j)) ∩ H := by
          rw [heq']; exact mem_inter.mpr ⟨hjA, hjH⟩
        exact (mem_insert.mp (mem_inter.mp hj_in).1).elim hij.ne' (notMem_erase j A)⟩
  exact card_lt_card hsub

private def pureCounterInv {n : ℕ} (k b : ℕ) (ℱ₀ ℱ' : Finset (Finset (Fin n))) : Prop :=
  let B : Finset (Fin n) := finInitialSegment n b
  let H : Finset (Fin n) := univ \ B
  (ℱ' : Set (Finset (Fin n))).Sized k ∧
    ∑ A ∈ ℱ', #(A ∩ H) ≤ k - 1 ∧
    (ℱ' = ℱ₀ ∨ ∑ A ∈ ℱ', #(A ∩ H) < k - 1 ∨
      ∃ v ∈ B, induceSubfamily ℱ' B = (B.erase v).powersetCard k ∧ ∀ A ∈ ℱ', v ∉ A)

private lemma induceSubfamily_coordShift_erase_eq {n k : ℕ} {B : Finset (Fin n)} {v j : Fin n}
    (hjB : j ∈ B) (hvj : v ≠ j) {ℱ' : Finset (Finset (Fin n))}
    (hsz : (ℱ' : Set (Finset (Fin n))).Sized k)
    (hind : induceSubfamily ℱ' B = (B.erase v).powersetCard k)
    (hmissB : ∀ C ∈ ℱ', C ⊆ B → v ∉ C)
    (hmiss' : ∀ A ∈ coordShift v j ℱ', j ∉ A) :
    induceSubfamily (coordShift v j ℱ') B = (B.erase j).powersetCard k := by
  ext C
  simp only [mem_induceSubfamily, mem_powersetCard]
  constructor
  · rintro ⟨hC, hCB⟩
    exact ⟨fun w hw ↦ mem_erase.mpr ⟨fun h ↦ hmiss' C hC (h ▸ hw), hCB hw⟩, hsz.coordShift hC⟩
  · rintro ⟨hCBj, hCk⟩
    have hCB : C ⊆ B := hCBj.trans (erase_subset _ _)
    refine ⟨?_, hCB⟩
    by_cases hvC : v ∈ C
    · let A : Finset (Fin n) := insert j (C.erase v)
      have hABv : A ⊆ B.erase v := fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hw'
        · exact mem_erase.mpr ⟨hvj.symm, hjB⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp hw').1, hCB (mem_of_mem_erase hw')⟩
      have hjCer : j ∉ C.erase v := fun h ↦
        (mem_erase.mp (hCBj (mem_of_mem_erase h))).1 rfl
      have hAk : #A = k := by
        have := card_erase_add_one hvC
        rw [card_insert_of_notMem hjCer]
        omega
      have hAℱ' : A ∈ ℱ' := by
        have hmem : A ∈ (B.erase v).powersetCard k := mem_powersetCard.mpr ⟨hABv, hAk⟩
        rw [← hind] at hmem
        exact (mem_induceSubfamily.mp hmem).1
      have hCnot : C ∉ ℱ' := fun h ↦ hmissB C h hCB hvC
      exact mem_coordShift.mpr (Or.inr ⟨hCnot, hvC, fun h ↦ (mem_erase.mp (hCBj h)).1 rfl, hAℱ'⟩)
    · have hCmem : C ∈ (B.erase v).powersetCard k :=
        mem_powersetCard.mpr ⟨fun w hw ↦ mem_erase.mpr ⟨fun h ↦ hvC (h ▸ hw), hCB hw⟩, hCk⟩
      rw [← hind] at hCmem
      have hCℱ' := (mem_induceSubfamily.mp hCmem).1
      have hjC : j ∉ C := fun h ↦ (mem_erase.mp (hCBj h)).1 rfl
      exact mem_coordShift.mpr (Or.inl ⟨hCℱ', fun _ hj ↦ (hjC hj).elim⟩)

private lemma coordShift_erase_powersetCard_eq {n k : ℕ} {B : Finset (Fin n)} {v j : Fin n}
    (hjB : j ∈ B) (hvj : v ≠ j) {ℱ' : Finset (Finset (Fin n))}
    (hsz : (ℱ' : Set (Finset (Fin n))).Sized k)
    (hind : induceSubfamily ℱ' B = (B.erase v).powersetCard k)
    (hmiss : ∀ A ∈ ℱ', v ∉ A) :
    induceSubfamily (coordShift v j ℱ') B = (B.erase j).powersetCard k ∧
      ∀ A ∈ coordShift v j ℱ', j ∉ A := by
  have hmiss' : ∀ A ∈ coordShift v j ℱ', j ∉ A := by
    intro A hA hjA
    rcases mem_coordShift.mp hA with ⟨hAℱ', himp⟩ | ⟨_, _, hjA', _⟩
    · exact hmiss _ (himp (hmiss A hAℱ') hjA) (mem_insert_self _ _)
    · exact hjA' hjA
  exact ⟨induceSubfamily_coordShift_erase_eq hjB hvj hsz hind (fun C hC _ ↦ hmiss C hC) hmiss',
    hmiss'⟩

private lemma pureCounterInv_step {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    let b := n - k + 1
    let B : Finset (Fin n) := finInitialSegment n b
    let H : Finset (Fin n) := univ \ B
    let v₀ : Fin n := ⟨0, by omega⟩
    let E₀ : Finset (Fin n) := insert v₀ H
    let ℱ₀ : Finset (Finset (Fin n)) := (B.erase v₀).powersetCard k ∪ {E₀}
    ∀ ⦃ℱ' : Finset (Finset (Fin n))⦄, pureCounterInv k b ℱ₀ ℱ' →
      ∀ i j : Fin n, i < j → pureCounterInv k b ℱ₀ (coordShift i j ℱ') := by
  intro b B H v₀ E₀ ℱ₀ ℱ' ⟨hsz, hsum, hdisj⟩ i j hij
  have hv₀B : v₀ ∈ B := by rw [mem_finInitialSegment]; dsimp only [v₀, b]; omega
  have hv₀H : v₀ ∉ H := fun h ↦ (mem_sdiff.mp h).2 hv₀B
  have hH_card : #H = k - 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_finInitialSegment_of_le (by dsimp only [b]; omega)]
    omega
  have hsz' : (coordShift i j ℱ' : Set (Finset (Fin n))).Sized k := hsz.coordShift
  have hsum' : ∑ A ∈ coordShift i j ℱ', #(A ∩ H) ≤ k - 1 :=
    (sum_inter_upper_coordShift_le hij ℱ').trans hsum
  refine ⟨hsz', hsum', ?_⟩
  rcases hdisj with rfl | hlt | ⟨v, hvB, hind, hmiss⟩
  · by_cases hjB : j ∈ B
    · have hiB : i ∈ B :=
        mem_finInitialSegment.mpr ((Fin.lt_def.mp hij).trans (mem_finInitialSegment.mp hjB))
      have hjv₀ : j ≠ v₀ := fun h ↦ by
        have : j.val = 0 := congrArg Fin.val h
        have : i.val < j.val := hij
        omega
      by_cases hiv₀ : i = v₀
      · subst hiv₀
        have hmiss' : ∀ A ∈ coordShift v₀ j ℱ₀, j ∉ A := by
          intro A hA hjA
          rcases mem_coordShift.mp hA with ⟨hAℱ', himp⟩ | ⟨_, _, hjA', _⟩
          · rcases mem_union.mp hAℱ' with hA_pow | hE
            · have hv₀A : v₀ ∉ A := fun h ↦
                (mem_erase.mp ((mem_powersetCard.mp hA_pow).1 h)).1 rfl
              rcases mem_union.mp (himp hv₀A hjA) with hpow | heq
              · exact (mem_erase.mp ((mem_powersetCard.mp hpow).1 (mem_insert_self _ _))).1 rfl
              · have hAer : A.erase j = H := by
                  have := congrArg (fun S ↦ S.erase v₀) (mem_singleton.mp heq)
                  rwa [erase_insert (mt mem_of_mem_erase hv₀A), erase_insert hv₀H] at this
                obtain ⟨h, hhH⟩ := card_pos.mp (by omega : 0 < #H)
                have hhA : h ∈ A := mem_of_mem_erase (hAer.symm ▸ hhH)
                exact (mem_sdiff.mp hhH).2
                  (erase_subset _ _ ((mem_powersetCard.mp hA_pow).1 hhA))
            · rw [mem_singleton.mp hE] at hjA
              rcases mem_insert.mp hjA with rfl | hjH
              · exact hjv₀ rfl
              · exact (mem_sdiff.mp hjH).2 hjB
          · exact hjA' hjA
        have hH_ne : H.Nonempty := card_pos.mp (by omega : 0 < #H)
        have hmissB : ∀ C ∈ ℱ₀, C ⊆ B → v₀ ∉ C := by
          intro C hC hCB hv₀C
          rcases mem_union.mp hC with hpow | hE
          · exact (mem_erase.mp ((mem_powersetCard.mp hpow).1 hv₀C)).1 rfl
          · rw [mem_singleton.mp hE] at hCB
            obtain ⟨h, hhH⟩ := hH_ne
            exact (mem_sdiff.mp hhH).2 (hCB (mem_insert_of_mem hhH))
        have hind₀ : induceSubfamily ℱ₀ B = (B.erase v₀).powersetCard k := by
          ext C
          simp only [mem_induceSubfamily, ℱ₀, mem_union, mem_powersetCard, mem_singleton]
          refine ⟨fun ⟨hC, hCB⟩ ↦ ?_, fun ⟨hC, hCk⟩ ↦
            ⟨Or.inl ⟨hC, hCk⟩, hC.trans (erase_subset _ _)⟩⟩
          rcases hC with hpow | rfl
          · exact hpow
          · obtain ⟨h, hhH⟩ := hH_ne
            exact ((mem_sdiff.mp hhH).2 (hCB (mem_insert_of_mem hhH))).elim
        right; right
        exact ⟨j, hjB,
          induceSubfamily_coordShift_erase_eq hjB hjv₀.symm hsz hind₀ hmissB hmiss', hmiss'⟩
      · left
        refine coordShift_eq_of_forall_movable fun A hA hiA hjA ↦ ?_
        rcases mem_union.mp hA with hpow | hE
        · refine mem_union_left _ (mem_powersetCard.mpr ⟨fun w hw ↦ ?_, ?_⟩)
          · rcases mem_insert.mp hw with rfl | hw'
            · exact mem_erase.mpr ⟨hiv₀, hiB⟩
            · exact (mem_powersetCard.mp hpow).1 (mem_of_mem_erase hw')
          · rw [card_insert_of_notMem (mt mem_of_mem_erase hiA),
              card_erase_of_mem hjA, (mem_powersetCard.mp hpow).2]
            omega
        · exfalso
          rw [mem_singleton.mp hE] at hjA
          rcases mem_insert.mp hjA with rfl | hjH
          · exact hjv₀ rfl
          · exact (mem_sdiff.mp hjH).2 hjB
    · have hjH : j ∈ H := mem_sdiff.mpr ⟨mem_univ j, hjB⟩
      by_cases hiB : i ∈ B
      · by_cases hiv₀ : i = v₀
        · subst hiv₀
          left
          refine coordShift_eq_of_forall_movable fun A hA hv₀A hjA ↦ ?_
          rcases mem_union.mp hA with hpow | hE
          · exact (hjB (erase_subset _ _ ((mem_powersetCard.mp hpow).1 hjA))).elim
          · rw [mem_singleton.mp hE] at hv₀A
            exact (hv₀A (mem_insert_self _ _)).elim
        · have hne : coordShift i j ℱ₀ ≠ ℱ₀ := by
            intro heq
            have hE₀ : E₀ ∈ coordShift i j ℱ₀ :=
              heq.symm ▸ mem_union_right _ (mem_singleton_self _)
            rcases mem_coordShift.mp hE₀ with ⟨_, himp⟩ | ⟨hnot, _⟩
            · have hiE₀ : i ∉ E₀ := fun h ↦ (mem_insert.mp h).elim hiv₀ fun hh ↦
                (mem_sdiff.mp hh).2 hiB
              have hjE₀ : j ∈ E₀ := mem_insert_of_mem hjH
              rcases mem_union.mp (himp hiE₀ hjE₀) with hpow | heq'
              · have hH2 : (H.erase j).Nonempty := by
                  rw [← card_pos, card_erase_of_mem hjH, hH_card]; omega
                obtain ⟨h, hh⟩ := hH2
                have hh_ins : h ∈ insert i (E₀.erase j) :=
                  mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hh).1,
                    mem_insert_of_mem (mem_of_mem_erase hh)⟩)
                exact (mem_sdiff.mp (mem_of_mem_erase hh)).2
                  (erase_subset _ _ ((mem_powersetCard.mp hpow).1 hh_ins))
              · have hj_in : j ∈ insert i (E₀.erase j) := by
                  rw [mem_singleton.mp heq']; exact hjE₀
                exact (mem_insert.mp hj_in).elim hij.ne' (notMem_erase j E₀)
            · exact hnot (mem_union_right _ (mem_singleton_self _))
          right; left
          exact (sum_inter_upper_coordShift_lt hij hiB hjH hne).trans_le hsum
      · have hiH : i ∈ H := mem_sdiff.mpr ⟨mem_univ i, hiB⟩
        left
        refine coordShift_eq_of_forall_movable fun A hA hiA hjA ↦ ?_
        rcases mem_union.mp hA with hpow | hE
        · exact (hjB (erase_subset _ _ ((mem_powersetCard.mp hpow).1 hjA))).elim
        · rw [mem_singleton.mp hE] at hiA
          exact (hiA (mem_insert_of_mem hiH)).elim
  · right; left
    exact (sum_inter_upper_coordShift_le hij ℱ').trans_lt hlt
  · by_cases hiv : i = v
    · subst hiv
      by_cases hjB : j ∈ B
      · right; right
        obtain ⟨hind', hmiss'⟩ :=
          coordShift_erase_powersetCard_eq hjB hij.ne hsz hind hmiss
        exact ⟨j, hjB, hind', hmiss'⟩
      · have hjH : j ∈ H := mem_sdiff.mpr ⟨mem_univ j, hjB⟩
        by_cases hne : coordShift i j ℱ' = ℱ'
        · right; right; rw [hne]; exact ⟨i, hvB, hind, hmiss⟩
        · right; left; exact (sum_inter_upper_coordShift_lt hij hvB hjH hne).trans_le hsum
    · have hmiss' : ∀ A ∈ coordShift i j ℱ', v ∉ A := by
        intro A hA hvA
        rcases mem_coordShift.mp hA with ⟨hAℱ', _⟩ | ⟨_, _, hjA, hins⟩
        · exact hmiss A hAℱ' hvA
        · have hv_not_ins : v ∉ insert j (A.erase i) := hmiss _ hins
          by_cases hvj : v = j
          · subst hvj
            exact hmiss _ hins (mem_insert_self _ _)
          · exact hv_not_ins (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hiv, hvA⟩))
      right; right; refine ⟨v, hvB, ?_, hmiss'⟩
      ext C
      simp only [mem_induceSubfamily, mem_powersetCard]
      constructor
      · rintro ⟨hC, hCB⟩
        exact ⟨fun w hw ↦ mem_erase.mpr ⟨fun h ↦ hmiss' C hC (h ▸ hw), hCB hw⟩, hsz' hC⟩
      · rintro ⟨hCBv, hCk⟩
        have hCB : C ⊆ B := hCBv.trans (erase_subset _ _)
        refine ⟨?_, hCB⟩
        have hCℱ' : C ∈ ℱ' := by
          have hmem : C ∈ (B.erase v).powersetCard k := mem_powersetCard.mpr ⟨hCBv, hCk⟩
          rw [← hind] at hmem
          exact (mem_induceSubfamily.mp hmem).1
        refine mem_coordShift.mpr (Or.inl ⟨hCℱ', fun hiC hjC ↦ ?_⟩)
        have hjB : j ∈ B := hCB hjC
        have hiB : i ∈ B :=
          mem_finInitialSegment.mpr ((Fin.lt_def.mp hij).trans (mem_finInitialSegment.mp hjB))
        have hABv : insert i (C.erase j) ⊆ B.erase v := fun w hw ↦ by
          rcases mem_insert.mp hw with rfl | hw'
          · exact mem_erase.mpr ⟨hiv, hiB⟩
          · exact hCBv (mem_of_mem_erase hw')
        have hAk : #(insert i (C.erase j)) = k := by
          rw [card_insert_of_notMem (mt mem_of_mem_erase hiC), card_erase_of_mem hjC, hCk]
          omega
        have hmem : insert i (C.erase j) ∈ (B.erase v).powersetCard k :=
          mem_powersetCard.mpr ⟨hABv, hAk⟩
        rw [← hind] at hmem
        exact (mem_induceSubfamily.mp hmem).1

/-- **Counterexample to literal Lemma 2.4 (`README.md#formalization-notes`)**: without vertex
permutations
(`IsCoordShiftReachable` instead of `IsShiftPermReachable`), Lemma 2.4 fails for every `k ≥ 3`,
`0 < β ≤ 1 / (9 * k)`, and `s₀`. -/
theorem non_trivial_shift_pure_counterexample {k : ℕ} {β : ℝ} (hk : 3 ≤ k)
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1 / (9 * (k : ℝ))) (s₀ : ℕ) :
    ∃ (n s : ℕ), s₀ < s ∧ k * s + k ≤ n ∧ (n : ℝ) ≤ (1 + β) * (k * s : ℝ) + k - 2 ∧
      ∃ (ℱ : Finset (Finset (Fin n))),
        (ℱ : Set (Finset (Fin n))).Sized k ∧ HasNoIsolatedVertex ℱ ∧
          (k * s + k - 2).choose k ≤ #ℱ ∧
          ∀ ℱ' : Finset (Finset (Fin n)), IsCoordShiftReachable ℱ ℱ' →
            ¬ (HasNoIsolatedVertex ℱ' ∧
              IsShiftedOn (finInitialSegment n (n - Nat.ceil (3 * β * (k * s : ℝ)))) ℱ') := by
  let s : ℕ := max (s₀ + 1) (Nat.ceil ((k : ℝ) / β))
  have hs_gt : s₀ < s := lt_of_lt_of_le (Nat.lt_succ_self s₀) (le_max_left _ _)
  have hβs_ge : (k : ℝ) ≤ β * (s : ℝ) := by
    have h1 : (k : ℝ) / β ≤ (s : ℝ) := by
      have hc : Nat.ceil ((k : ℝ) / β) ≤ s := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have h2 := (div_le_iff₀ hβ_pos).mp h1
    linarith only [h2]
  have hs1 : 1 ≤ s := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h1 : (9 : ℝ) * (k : ℝ) ^ 2 ≤ (s : ℝ) := by
      have hdiv : (k : ℝ) / (1 / (9 * (k : ℝ))) ≤ (k : ℝ) / β :=
        div_le_div_of_nonneg_left hk_pos.le hβ_pos hβ_le
      have hsq : (9 : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) / (1 / (9 * (k : ℝ))) := by
        field_simp
      have hs_ge : (k : ℝ) / β ≤ (s : ℝ) := (div_le_iff₀ hβ_pos).mpr (by linarith only [hβs_ge])
      linarith only [hdiv, hsq, hs_ge]
    have : (1 : ℝ) ≤ (s : ℝ) := by
      have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith only [h1, hk_real]
    exact_mod_cast this
  have hβks_ge : (k : ℝ) ≤ β * ((k : ℝ) * (s : ℝ)) := by
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith only [hβs_ge, hk_real, hβ_pos]
  let n : ℕ := Nat.floor ((1 + β) * ((k : ℝ) * (s : ℝ))) + k - 2
  have hfl_ge : k * s + k ≤ Nat.floor ((1 + β) * ((k : ℝ) * (s : ℝ))) := by
    refine Nat.le_floor ?_
    push_cast
    linarith only [hβks_ge]
  have hn_ge : k * s + k ≤ n := by dsimp only [n]; omega
  have hn_2k : 2 * k ≤ n := by
    have : 2 * k ≤ k * s + k := by nlinarith only [hk, hs1]
    omega
  have hn_ub : (n : ℝ) ≤ (1 + β) * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 2 := by
    have hfl_le : (Nat.floor ((1 + β) * ((k : ℝ) * (s : ℝ))) : ℝ) ≤
        (1 + β) * ((k : ℝ) * (s : ℝ)) := Nat.floor_le (by positivity)
    have hk2 : 2 ≤ Nat.floor ((1 + β) * ((k : ℝ) * (s : ℝ))) + k := by omega
    have hcast : (n : ℝ) =
        (Nat.floor ((1 + β) * ((k : ℝ) * (s : ℝ))) : ℝ) + (k : ℝ) - 2 := by
      dsimp only [n]
      rw [Nat.cast_sub hk2, Nat.cast_add]
      push_cast; ring
    linarith only [hfl_le, hcast]
  let b : ℕ := n - k + 1
  let B : Finset (Fin n) := finInitialSegment n b
  let H : Finset (Fin n) := univ \ B
  let v₀ : Fin n := ⟨0, by omega⟩
  let E₀ : Finset (Fin n) := insert v₀ H
  let ℱ : Finset (Finset (Fin n)) := (B.erase v₀).powersetCard k ∪ {E₀}
  have hv₀B : v₀ ∈ B := by rw [mem_finInitialSegment]; dsimp only [v₀, b]; omega
  have hv₀H : v₀ ∉ H := fun h ↦ (mem_sdiff.mp h).2 hv₀B
  have hB_card : #B = n - k + 1 := card_finInitialSegment_of_le (by dsimp only [b]; omega)
  have hH_card : #H = k - 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hB_card]; omega
  have hE₀_k : #E₀ = k := by rw [card_insert_of_notMem hv₀H, hH_card]; omega
  have hsz : (ℱ : Set (Finset (Fin n))).Sized k := fun A hA ↦ by
    rcases mem_union.mp (mem_coe.mp hA) with hpow | hE
    · exact (mem_powersetCard.mp hpow).2
    · rw [mem_singleton.mp hE]; exact hE₀_k
  have hnon : HasNoIsolatedVertex ℱ := by
    rw [hasNoIsolatedVertex_iff]; intro x
    by_cases hxB : x ∈ B
    · by_cases hxv₀ : x = v₀
      · subst hxv₀; exact ⟨E₀, mem_union_right _ (mem_singleton_self _), mem_insert_self _ _⟩
      · have hBer : #((B.erase v₀).erase x) = n - k - 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxv₀, hxB⟩), card_erase_of_mem hv₀B, hB_card]
          omega
        have hk1_le : k - 1 ≤ #((B.erase v₀).erase x) := by omega
        obtain ⟨T, hTsub, hTk⟩ := exists_subset_card_eq hk1_le
        refine ⟨insert x T, mem_union_left _ (mem_powersetCard.mpr ⟨fun w hw ↦ ?_, ?_⟩),
          mem_insert_self _ _⟩
        · rcases mem_insert.mp hw with rfl | hwT
          · exact mem_erase.mpr ⟨hxv₀, hxB⟩
          · exact erase_subset _ _ (hTsub hwT)
        · have hxT : x ∉ T := fun h ↦ notMem_erase x (B.erase v₀) (hTsub h)
          rw [card_insert_of_notMem hxT, hTk]; omega
    · exact ⟨E₀, mem_union_right _ (mem_singleton_self _),
        mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ x, hxB⟩)⟩
  have hcard : (k * s + k - 2).choose k ≤ #ℱ := by
    have hsub_card : (n - k).choose k ≤ #ℱ := by
      calc (n - k).choose k
          = #((B.erase v₀).powersetCard k) := by
              rw [card_powersetCard, card_erase_of_mem hv₀B, hB_card]; simp
        _ ≤ #ℱ := card_le_card subset_union_left
    have hnk_ge : k * s + k - 2 ≤ n - k := by dsimp only [n] at *; omega
    exact (Nat.choose_le_choose k hnk_ge).trans hsub_card
  refine ⟨n, s, hs_gt, hn_ge, hn_ub, ℱ, hsz, hnon, hcard, fun ℱ' hreach ⟨hnon', hsh'⟩ ↦ ?_⟩
  have hinv₀ : pureCounterInv k b ℱ ℱ := by
    refine ⟨hsz, ?_, Or.inl rfl⟩
    have hE₀_not : E₀ ∉ (B.erase v₀).powersetCard k := fun h ↦ by
      exact (mem_erase.mp ((mem_powersetCard.mp h).1 (mem_insert_self _ _))).1 rfl
    rw [sum_union (disjoint_singleton_right.mpr hE₀_not), sum_singleton]
    have hpow_sum : ∑ A ∈ (B.erase v₀).powersetCard k, #(A ∩ H) = 0 := by
      refine sum_eq_zero fun A hA ↦
        card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_)
      obtain ⟨hwA, hwH⟩ := mem_inter.mp hw
      exact (mem_sdiff.mp hwH).2 (erase_subset _ _ ((mem_powersetCard.mp hA).1 hwA))
    have hE₀H : E₀ ∩ H = H := by
      ext w; simp only [mem_inter, mem_insert, E₀]
      exact ⟨fun ⟨_, hwH⟩ ↦ hwH, fun hwH ↦ ⟨Or.inr hwH, hwH⟩⟩
    rw [hpow_sum, zero_add, hE₀H, hH_card]
  have hinv' : pureCounterInv k b ℱ ℱ' :=
    hreach.preserve hinv₀ (pureCounterInv_step hk hn_2k)
  rcases hinv' with ⟨_, _, hℱ' | hsum_lt | ⟨v, _, _, hmiss⟩⟩
  · subst hℱ'
    let m : ℕ := n - Nat.ceil (3 * β * ((k : ℝ) * (s : ℝ)))
    have hceil_le : Nat.ceil (3 * β * ((k : ℝ) * (s : ℝ))) ≤ s := by
      refine Nat.ceil_le.mpr ?_
      have hs_real : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have h1 : 3 * β * ((k : ℝ) * (s : ℝ)) ≤ 3 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) := by
        gcongr
      have h2 : 3 * (1 / (9 * (k : ℝ))) * ((k : ℝ) * (s : ℝ)) = (s : ℝ) / 3 := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp; norm_num
      linarith only [h1, h2, hs_real]
    have hm_ge : 2 ≤ m := by
      have : 2 + s ≤ k * s + k := by nlinarith only [hk, hs1]
      dsimp only [m]
      omega
    let v₁ : Fin n := ⟨1, by omega⟩
    have hv₀_m : v₀ ∈ finInitialSegment n m := by
      rw [mem_finInitialSegment]; dsimp only [v₀]; omega
    have hv₁_m : v₁ ∈ finInitialSegment n m := by
      rw [mem_finInitialSegment]; dsimp only [v₁]; omega
    have hv₀₁ : v₀ < v₁ := by change (0 : ℕ) < 1; omega
    let A₀ : Finset (Fin n) := (finInitialSegment n (k + 1)).erase v₀
    have hA₀_sub : A₀ ⊆ B.erase v₀ := fun w hw ↦ by
      obtain ⟨hwne, hw_seg⟩ := mem_erase.mp hw
      rw [mem_finInitialSegment] at hw_seg
      exact mem_erase.mpr ⟨hwne, mem_finInitialSegment.mpr (by dsimp only [b]; omega)⟩
    have hA₀_card : #A₀ = k := by
      rw [card_erase_of_mem (mem_finInitialSegment.mpr (by dsimp only [v₀]; omega)),
        card_finInitialSegment_of_le (by omega)]
      omega
    have hA₀_mem : A₀ ∈ ℱ := mem_union_left _ (mem_powersetCard.mpr ⟨hA₀_sub, hA₀_card⟩)
    have hv₀A₀ : v₀ ∉ A₀ := notMem_erase _ _
    have hv₁A₀ : v₁ ∈ A₀ := mem_erase.mpr ⟨fun h ↦ by
      have := congrArg Fin.val h; simp [v₀, v₁] at this,
      mem_finInitialSegment.mpr (by dsimp only [v₁]; omega)⟩
    have hins_mem := IsShiftedOn.insert_erase_mem hsh' hv₀_m hv₁_m hv₀₁ hA₀_mem hv₁A₀ hv₀A₀
    rcases mem_union.mp hins_mem with hpow | heq
    · exact (mem_erase.mp ((mem_powersetCard.mp hpow).1 (mem_insert_self _ _))).1 rfl
    · let v₂ : Fin n := ⟨2, by omega⟩
      have hv₂_in : v₂ ∈ insert v₀ (A₀.erase v₁) := by
        refine mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; simp [v₁, v₂] at this,
          mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; simp [v₀, v₂] at this,
            mem_finInitialSegment.mpr (by dsimp only [v₂]; omega)⟩⟩)
      rw [mem_singleton.mp heq] at hv₂_in
      rcases mem_insert.mp hv₂_in with h20 | h2H
      · have := congrArg Fin.val h20; simp [v₀, v₂] at this
      · exact (mem_sdiff.mp h2H).2 (mem_finInitialSegment.mpr (by dsimp only [b, v₂]; omega))
  · have hsum_lb : #H ≤ ∑ A ∈ ℱ', #(A ∩ H) := by
      have h1 : ∑ _x ∈ H, 1 ≤ ∑ x ∈ H, #{A ∈ ℱ' | x ∈ A} := by
        refine sum_le_sum fun x _ ↦ card_pos.mpr ?_
        obtain ⟨A, hAℱ', hxA⟩ := hasNoIsolatedVertex_iff.mp hnon' x
        exact ⟨A, mem_filter.mpr ⟨hAℱ', hxA⟩⟩
      have h2 : ∑ x ∈ H, #{A ∈ ℱ' | x ∈ A} = ∑ A ∈ ℱ', #(A ∩ H) := by
        calc ∑ x ∈ H, #{A ∈ ℱ' | x ∈ A}
            = ∑ x ∈ H, ∑ A ∈ ℱ', (if x ∈ A then 1 else 0) := by simp only [card_filter]
          _ = ∑ A ∈ ℱ', ∑ x ∈ H, (if x ∈ A then 1 else 0) := Finset.sum_comm
          _ = ∑ A ∈ ℱ', #(H.filter fun x ↦ x ∈ A) := by simp only [card_filter]
          _ = ∑ A ∈ ℱ', #(A ∩ H) := sum_congr rfl fun A _ ↦ congrArg card (by
                ext x; simp only [mem_filter, mem_inter, and_comm])
      simp only [sum_const, smul_eq_mul, mul_one] at h1
      omega
    rw [hH_card] at hsum_lb
    change ∑ A ∈ ℱ', #(A ∩ H) < k - 1 at hsum_lt
    omega
  · obtain ⟨A, hA, hvA⟩ := hasNoIsolatedVertex_iff.mp hnon' v
    exact hmiss A hA hvA

end PureShiftCounterexample

end Papers.arxiv_2404_09720
