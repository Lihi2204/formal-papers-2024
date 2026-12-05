module

/- Source paper attribution (adapted work):
   Authors: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton.
   Title: "Metered Parking Functions", arXiv:2406.12941 (arXiv:2406.12941v1),
   https://arxiv.org/abs/2406.12941.
   Copyright (c) 2024 Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode;
   see Section 5 for the disclaimer of warranties, provided without warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12941.ValidFirstEntries

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enumeration of `(m, n)`-Parking Shuffles and Prescribed First Entries

This module formalizes the closed-form cardinality of `Sh_m(k - 1, n - k)`, the summation formulas
counting rectangular `(m, n)`-parking functions with prescribed first entry `a_1 = j`,
counterexamples to the misprinted `(n - m - 1)` factor, and worked Section 4 shuffle examples from
`arXiv:2406.12941v1`, proved under standard Lean axioms.

## Main declarations

* `card_parkingShuffles`, `card_parkingShuffles_rat`.
* `card_rectParkingFunctions_filter_first_eq_sum`,
  `card_rectParkingFunctions_filter_first_rat_of_lt`,
  `card_rectParkingFunctions_filter_first_rat_of_le`,
  `card_rectParkingFunctions_start_three_four_ne_misprinted`,
  `card_rectParkingFunctions_start_two_two_ne_misprinted`.
* `exampleShuffle78`, `mem_parkingShuffles_exampleShuffle78`,
  `classicalOutcome_exampleShuffle78`, `validFirstEntries_exampleShuffle78`,
  `card_rectParkingFunctions_three_four_start_three`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 4:
  `\label{ex:shuff72172}`, and the `(3, 4)` first-entry example.

## Formalization Notes

* Statement discrepancy in `\label{cor:enum_start}` (`main.tex` lines 1409–1411): when substituting
  `\label{lem:shuff_size}` into `∑_{i=j}^n |Sh_m(i - 1, n - i)|`, both displayed summations print
  `(n - m - 1)` in place of `(n - m + 1)`. We prove the `(n - m + 1)` formulas and verify on
  `(m, n, j) = (3, 4, 3)` and `(2, 2, 1)` that the literal `(n - m - 1)` expressions equal `0`
  whereas the actual counts are `12` and `2`.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

private lemma card_succ_preimage {r : ℕ} (S : Finset (Fin (r + 1))) :
    S.card = (if (0 : Fin (r + 1)) ∈ S then 1 else 0) +
      (Finset.univ.filter fun j : Fin r ↦ j.succ ∈ S).card := by
  have hsub : S = (if (0 : Fin (r + 1)) ∈ S then {0} else ∅) ∪
      (Finset.univ.filter fun j : Fin r ↦ j.succ ∈ S).image Fin.succ := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> (by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0])
  have hdisj : Disjoint (if (0 : Fin (r + 1)) ∈ S then ({0} : Finset (Fin (r + 1))) else ∅)
      ((Finset.univ.filter fun j : Fin r ↦ j.succ ∈ S).image Fin.succ) := by
    by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0]
  conv_lhs => rw [hsub]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.succ_injective r)]
  by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0]

/-! ### Exact enumeration of `(m, n)`-parking function shuffles -/

section ShuffleEnumeration

private lemma card_filter_lt_lt_of_mem {r d : ℕ} {T : Finset (Fin r)} (hT : T.card = d)
    {i : Fin r} (hi : i ∈ T) : (T.filter (· < i)).card < d := by
  have hle := Finset.card_le_card (show T.filter (· < i) ⊆ T.erase i from fun j hj ↦
    Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj).1⟩)
  have her := Finset.card_erase_add_one hi; omega

private lemma card_compl_eq {r d₁ d₂ : ℕ} (hr : d₁ + d₂ = r) {T : Finset (Fin r)}
    (hT : T.card = d₂) : Tᶜ.card = d₁ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega

private def interleaveTuple {r d₁ d₂ n k : ℕ} (hr : d₁ + d₂ = r) (hkn : k ≤ n)
    (T : Finset (Fin r)) (hT : T.card = d₂)
    (α : Fin d₁ → Fin (k - 1)) (β : Fin d₂ → Fin (n - k)) : Fin r → Fin n :=
  fun i ↦ if hi : i ∈ T then
    ⟨(β ⟨(T.filter (· < i)).card, card_filter_lt_lt_of_mem hT hi⟩).1 + k, by omega⟩
  else
    ⟨(α ⟨(Tᶜ.filter (· < i)).card,
      card_filter_lt_lt_of_mem (card_compl_eq hr hT) (Finset.mem_compl.mpr hi)⟩).1, by omega⟩

private lemma interleaveTuple_lt_of_notMem {r d₁ d₂ n k : ℕ} (hr : d₁ + d₂ = r) (hkn : k ≤ n)
    (T : Finset (Fin r)) (hT : T.card = d₂)
    (α : Fin d₁ → Fin (k - 1)) (β : Fin d₂ → Fin (n - k)) {i : Fin r} (hi : i ∉ T) :
    (interleaveTuple hr hkn T hT α β i).1 < k - 1 := by
  simp only [interleaveTuple, hi, ↓reduceDIte]
  exact (α ⟨(Tᶜ.filter (· < i)).card,
    card_filter_lt_lt_of_mem (card_compl_eq hr hT) (Finset.mem_compl.mpr hi)⟩).2

private lemma interleaveTuple_ge_of_mem {r d₁ d₂ n k : ℕ} (hr : d₁ + d₂ = r) (hkn : k ≤ n)
    (T : Finset (Fin r)) (hT : T.card = d₂)
    (α : Fin d₁ → Fin (k - 1)) (β : Fin d₂ → Fin (n - k)) {i : Fin r} (hi : i ∈ T) :
    k ≤ (interleaveTuple hr hkn T hT α β i).1 := by
  simp only [interleaveTuple, hi, ↓reduceDIte]; omega

private lemma card_filter_lt_succ_eq {r : ℕ} (S : Finset (Fin (r + 1))) (j : Fin r) :
    (S.filter (· < j.succ)).card =
      (if (0 : Fin (r + 1)) ∈ S then 1 else 0) +
        ((Finset.univ.filter fun a : Fin r ↦ a.succ ∈ S).filter (· < j)).card := by
  have h := card_succ_preimage (S.filter (· < j.succ))
  have hfilt : (Finset.univ.filter fun a : Fin r ↦ a.succ ∈ S.filter (· < j.succ)) =
      (Finset.univ.filter fun a : Fin r ↦ a.succ ∈ S).filter (· < j) := by ext a; simp
  rw [hfilt] at h
  simp only [Finset.mem_filter, Fin.succ_pos j, and_true] at h
  exact h

private lemma subseq_interleaveTuple {r d₁ d₂ n k : ℕ} (hr : d₁ + d₂ = r) (hkn : k ≤ n)
    (T : Finset (Fin r)) (hT : T.card = d₂)
    (α : Fin d₁ → Fin (k - 1)) (β : Fin d₂ → Fin (n - k)) :
    belowSubseq k (interleaveTuple hr hkn T hT α β) = List.ofFn α ∧
      aboveSubseq k (interleaveTuple hr hkn T hT α β) = List.ofFn β := by
  induction r generalizing d₁ d₂ with
  | zero =>
    obtain ⟨rfl, rfl⟩ : d₁ = 0 ∧ d₂ = 0 := ⟨by omega, by omega⟩
    simp [belowSubseq_def, aboveSubseq_def]
  | succ r ih =>
    let w := interleaveTuple hr hkn T hT α β
    let T' : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ j.succ ∈ T
    have hT_card := card_succ_preimage T
    have hTc_eq : (Finset.univ.filter fun j : Fin r ↦ j.succ ∈ Tᶜ) = T'ᶜ := by ext j; simp [T']
    by_cases h0 : (0 : Fin (r + 1)) ∈ T
    · simp only [h0, ↓reduceIte] at hT_card
      rcases d₂ with _ | d₂'
      · omega
      have hT' : T'.card = d₂' := by dsimp only [T']; omega
      have hr' : d₁ + d₂' = r := by omega
      have htail : (fun j : Fin r ↦ w j.succ) =
          interleaveTuple hr' hkn T' hT' α (fun t ↦ β t.succ) := funext fun j ↦ by
        have hmem_iff : j.succ ∈ T ↔ j ∈ T' := by simp [T']
        by_cases hj : j ∈ T'
        · simp only [w, interleaveTuple, hmem_iff.mpr hj, hj, ↓reduceDIte]
          refine Fin.ext (congrArg (fun t : Fin (d₂' + 1) ↦ (β t).1 + k) (Fin.ext ?_))
          have hlt_eq := card_filter_lt_succ_eq T j
          simp only [h0, ↓reduceIte] at hlt_eq; dsimp [T']; omega
        · have hjs : j.succ ∉ T := fun h ↦ hj (hmem_iff.mp h)
          simp only [w, interleaveTuple, hjs, hj, ↓reduceDIte]
          refine Fin.ext (congrArg (fun t : Fin d₁ ↦ (α t).1) (Fin.ext ?_))
          have hlt_eq := card_filter_lt_succ_eq Tᶜ j
          have h0c : (0 : Fin (r + 1)) ∉ Tᶜ := by simp [h0]
          simp only [h0c, ↓reduceIte, zero_add, hTc_eq] at hlt_eq; exact hlt_eq
      have hw0 : w 0 = ⟨(β 0).1 + k, by omega⟩ := by
        simp only [w, interleaveTuple, h0, ↓reduceDIte]
        exact Fin.ext (congrArg (fun t : Fin (d₂' + 1) ↦ (β t).1 + k)
          (Fin.ext (Finset.card_eq_zero.mpr (by ext x; simp))))
      obtain ⟨ih_b, ih_a⟩ := ih hr' T' hT' α (fun t ↦ β t.succ)
      rw [← htail] at ih_b ih_a
      have hnl0 : ¬ (w 0).1 < k - 1 := by rw [hw0]; dsimp; omega
      have hge0 : k ≤ (w 0).1 := by rw [hw0]; dsimp; omega
      refine ⟨?_, ?_⟩
      · change belowSubseq k w = List.ofFn α; rw [belowSubseq_succ]
        simp only [hnl0, ↓reduceDIte, ih_b]
      · change aboveSubseq k w = List.ofFn β; rw [aboveSubseq_succ, List.ofFn_succ]
        simp only [hge0, ↓reduceDIte, ih_a, List.cons.injEq, and_true]
        refine Fin.ext ?_; dsimp only; have hv := congrArg Fin.val hw0; dsimp only at hv; omega
    · simp only [h0, ↓reduceIte, zero_add] at hT_card
      have hT' : T'.card = d₂ := hT_card.symm.trans hT
      rcases d₁ with _ | d₁'
      · exfalso; have := card_compl_eq hr hT
        exact absurd (Finset.card_pos.mpr ⟨0, Finset.mem_compl.mpr h0⟩) (by omega)
      have hr' : d₁' + d₂ = r := by omega
      have htail : (fun j : Fin r ↦ w j.succ) =
          interleaveTuple hr' hkn T' hT' (fun t ↦ α t.succ) β := funext fun j ↦ by
        have hmem_iff : j.succ ∈ T ↔ j ∈ T' := by simp [T']
        by_cases hj : j ∈ T'
        · simp only [w, interleaveTuple, hmem_iff.mpr hj, hj, ↓reduceDIte]
          refine Fin.ext (congrArg (fun t : Fin d₂ ↦ (β t).1 + k) (Fin.ext ?_))
          have hlt_eq := card_filter_lt_succ_eq T j
          simp only [h0, ↓reduceIte, zero_add] at hlt_eq; exact hlt_eq
        · have hjs : j.succ ∉ T := fun h ↦ hj (hmem_iff.mp h)
          simp only [w, interleaveTuple, hjs, hj, ↓reduceDIte]
          refine Fin.ext (congrArg (fun t : Fin (d₁' + 1) ↦ (α t).1) (Fin.ext ?_))
          have hlt_eq := card_filter_lt_succ_eq Tᶜ j
          simp only [Finset.mem_compl.mpr h0, ↓reduceIte, hTc_eq] at hlt_eq; dsimp; omega
      have hw0 : w 0 = ⟨(α 0).1, by omega⟩ := by
        simp only [w, interleaveTuple, h0, ↓reduceDIte]
        exact Fin.ext (congrArg (fun t : Fin (d₁' + 1) ↦ (α t).1)
          (Fin.ext (Finset.card_eq_zero.mpr (by ext x; simp))))
      obtain ⟨ih_b, ih_a⟩ := ih hr' T' hT' (fun t ↦ α t.succ) β
      rw [← htail] at ih_b ih_a
      have hlt0 : (w 0).1 < k - 1 := by rw [hw0]; exact (α 0).2
      have hnot_ge0 : ¬ k ≤ (w 0).1 := by omega
      refine ⟨?_, ?_⟩
      · change belowSubseq k w = List.ofFn α; rw [belowSubseq_succ, List.ofFn_succ]
        simp only [hlt0, ↓reduceDIte, ih_b, List.cons.injEq, and_true]
        refine Fin.ext ?_; dsimp only; exact congrArg Fin.val hw0
      · change aboveSubseq k w = List.ofFn β; rw [aboveSubseq_succ]
        simp only [hnot_ge0, ↓reduceDIte, ih_a]

private lemma eq_of_subseq_eq {r n k : ℕ} (hk1 : 1 ≤ k) {w₁ w₂ : Fin r → Fin n}
    (hne₁ : ∀ i : Fin r, (w₁ i).1 ≠ k - 1) (hne₂ : ∀ i : Fin r, (w₂ i).1 ≠ k - 1)
    (hT : (Finset.univ.filter fun i : Fin r ↦ k ≤ (w₁ i).1) =
      Finset.univ.filter fun i : Fin r ↦ k ≤ (w₂ i).1)
    (hb : belowSubseq k w₁ = belowSubseq k w₂) (ha : aboveSubseq k w₁ = aboveSubseq k w₂) :
    w₁ = w₂ := by
  induction r with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ r ih =>
    have h0_iff : k ≤ (w₁ 0).1 ↔ k ≤ (w₂ 0).1 := by simpa using Finset.ext_iff.mp hT 0
    have hT' : (Finset.univ.filter fun j : Fin r ↦ k ≤ (w₁ j.succ).1) =
        Finset.univ.filter fun j : Fin r ↦ k ≤ (w₂ j.succ).1 := by
      ext j; simpa using Finset.ext_iff.mp hT j.succ
    by_cases h0₁ : k ≤ (w₁ 0).1
    · have h0₂ : k ≤ (w₂ 0).1 := h0_iff.mp h0₁
      have hnl₁ : ¬ (w₁ 0).1 < k - 1 := by omega
      have hnl₂ : ¬ (w₂ 0).1 < k - 1 := by omega
      rw [belowSubseq_succ, belowSubseq_succ] at hb; simp only [hnl₁, hnl₂, ↓reduceDIte] at hb
      rw [aboveSubseq_succ, aboveSubseq_succ] at ha
      simp only [h0₁, h0₂, ↓reduceDIte, List.cons.injEq] at ha
      have hw0 : w₁ 0 = w₂ 0 := by
        have hv := congrArg Fin.val ha.1; dsimp only at hv; exact Fin.ext (by omega)
      exact funext (Fin.cases hw0
        (congrFun (ih (fun j ↦ hne₁ j.succ) (fun j ↦ hne₂ j.succ) hT' hb ha.2)))
    · have h0₂ : ¬ k ≤ (w₂ 0).1 := fun h ↦ h0₁ (h0_iff.mpr h)
      have hl₁ : (w₁ 0).1 < k - 1 := by have := hne₁ 0; omega
      have hl₂ : (w₂ 0).1 < k - 1 := by have := hne₂ 0; omega
      rw [aboveSubseq_succ, aboveSubseq_succ] at ha; simp only [h0₁, h0₂, ↓reduceDIte] at ha
      rw [belowSubseq_succ, belowSubseq_succ] at hb
      simp only [hl₁, hl₂, ↓reduceDIte, List.cons.injEq] at hb
      have hw0 : w₁ 0 = w₂ 0 := Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) hb.1)
      exact funext (Fin.cases hw0
        (congrFun (ih (fun j ↦ hne₁ j.succ) (fun j ↦ hne₂ j.succ) hT' hb.2 ha)))

private lemma card_parkingShuffles_of_le_add {m n k : ℕ} (hm : 1 ≤ m)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hsum : n + 1 ≤ m + k) :
    (parkingShuffles m n k).card =
      (m - 1).choose (n - k) *
        (rectParkingFunctions (m + k - 1 - n) (k - 1)).card *
        (parkingFunctions (n - k)).card := by
  classical
  let r := m - 1; let d₁ := m + k - 1 - n; let d₂ := n - k
  have hr : d₁ + d₂ = r := by omega
  let P := ((Finset.univ : Finset (Fin r)).powersetCard d₂) ×ˢ
    (rectParkingFunctions d₁ (k - 1) ×ˢ parkingFunctions d₂)
  have hbij : (parkingShuffles m n k).card = P.card := by
    refine Finset.card_bij
      (fun w hw ↦
        (Finset.univ.filter fun i : Fin r ↦ k ≤ (w i).1,
          belowTuple k w (length_belowSubseq_of_mem_parkingShuffles hw),
          aboveTuple k w (length_aboveSubseq_of_mem_parkingShuffles hw)))
      (fun w hw ↦ Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          card_filter_ge_of_mem_parkingShuffles hw⟩,
          Finset.mem_product.mpr ⟨belowTuple_mem_rectParkingFunctions hw,
            aboveTuple_mem_parkingFunctions hw⟩⟩)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
      (fun p hp ↦ ?_)
    · obtain ⟨hT, hpair⟩ := Prod.mk.inj heq
      obtain ⟨hbt, hat⟩ := Prod.mk.inj hpair
      have hb_eq : belowSubseq k w₁ = belowSubseq k w₂ := by
        rw [← ofFn_belowTuple k w₁ (length_belowSubseq_of_mem_parkingShuffles hw₁),
          ← ofFn_belowTuple k w₂ (length_belowSubseq_of_mem_parkingShuffles hw₂), hbt]
      have ha_eq : aboveSubseq k w₁ = aboveSubseq k w₂ := by
        rw [← ofFn_aboveTuple k w₁ (length_aboveSubseq_of_mem_parkingShuffles hw₁),
          ← ofFn_aboveTuple k w₂ (length_aboveSubseq_of_mem_parkingShuffles hw₂), hat]
      exact eq_of_subseq_eq hk1 (val_ne_of_mem_parkingShuffles hw₁)
        (val_ne_of_mem_parkingShuffles hw₂) hT hb_eq ha_eq
    · rcases p with ⟨T, α, β⟩
      obtain ⟨hTp, hp'⟩ := Finset.mem_product.mp hp
      obtain ⟨hα, hβ⟩ := Finset.mem_product.mp hp'
      have hT : T.card = d₂ := (Finset.mem_powersetCard.mp hTp).2
      let w := interleaveTuple hr hkn T hT α β
      obtain ⟨hb_w, ha_w⟩ := subseq_interleaveTuple hr hkn T hT α β
      have hne_w : ∀ i : Fin r, (w i).1 ≠ k - 1 := fun i ↦ by
        by_cases hi : i ∈ T
        · have hge := interleaveTuple_ge_of_mem hr hkn T hT α β hi; dsimp only [w]; omega
        · have hlt := interleaveTuple_lt_of_notMem hr hkn T hT α β hi; dsimp only [w]; omega
      have hT_eq : (Finset.univ.filter fun i : Fin r ↦ k ≤ (w i).1) = T := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hge ↦ by_contra fun hi ↦
          not_le_of_gt (lt_of_lt_of_le (interleaveTuple_lt_of_notMem hr hkn T hT α β hi) (by omega))
            hge,
          interleaveTuple_ge_of_mem hr hkn T hT α β⟩
      have hc_lt : (Finset.univ.filter fun i : Fin r ↦ (w i).1 < k - 1).card = d₁ := by
        rw [← length_belowSubseq, hb_w, List.length_ofFn]
      have hw_mem : w ∈ parkingShuffles m n k :=
        mem_parkingShuffles_iff_subseq.mpr
          ⟨hm, hk1, hkn, hsum, hne_w, hc_lt, ⟨α, hα, hb_w⟩, ⟨β, hβ, ha_w⟩⟩
      refine ⟨w, hw_mem, Prod.ext hT_eq (Prod.ext ?_ ?_)⟩
      · exact List.ofFn_injective
          ((ofFn_belowTuple k w (length_belowSubseq_of_mem_parkingShuffles hw_mem)).trans hb_w)
      · exact List.ofFn_injective
          ((ofFn_aboveTuple k w (length_aboveSubseq_of_mem_parkingShuffles hw_mem)).trans ha_w)
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Exact combinatorial `ℕ` formula for the cardinality of `parkingShuffles m n k` when
`1 ≤ m ≤ n` and `1 ≤ k ≤ n`. -/
theorem card_parkingShuffles {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (parkingShuffles m n k).card =
      if n - m + 1 < k then
        (m - 1).choose (n - k) * (rectParkingFunctions (m + k - 1 - n) (k - 1)).card *
          (parkingFunctions (n - k)).card
      else if k = n - m + 1 then (parkingFunctions (m - 1)).card else 0 := by
  split_ifs with hgt heq
  · exact card_parkingShuffles_of_le_add hm hk1 hkn (by omega)
  · rw [card_parkingShuffles_of_le_add hm hk1 hkn (by omega),
      show m + k - 1 - n = 0 by omega, show n - k = m - 1 by omega,
      Nat.choose_self, card_rectParkingFunctions_zero, one_mul, one_mul]
  · rw [show parkingShuffles m n k = ∅ from by
      ext w; simp only [mem_parkingShuffles, isParkingShuffle_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, _, hsum, _⟩; omega, Finset.card_empty]

private lemma cast_succ_pow_pred_eq_zpow (d : ℕ) :
    (((d + 1 : ℕ) : ℚ) ^ (d - 1)) = ((d + 1 : ℕ) : ℚ) ^ ((d : ℤ) - 1) := by
  rcases d with _ | d'
  · norm_num
  · rw [Nat.add_sub_cancel, ← zpow_natCast]; congr 1; omega

/-- Exact closed-form `ℚ` formula for the cardinality of `parkingShuffles m n k` when
`1 ≤ m ≤ n` and `1 ≤ k ≤ n`, using integer `zpow` exponents so boundary cases such as `k = n` and
`m = 1` evaluate without natural-number exponent truncation. -/
theorem card_parkingShuffles_rat {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((parkingShuffles m n k).card : ℚ) =
      if n - m + 1 < k then
        ((m - 1).choose (n - k) : ℚ) * ((n - m + 1 : ℕ) : ℚ) *
          (k : ℚ) ^ ((m : ℤ) - n + k - 2) *
          ((n - k + 1 : ℕ) : ℚ) ^ ((n : ℤ) - k - 1)
      else if k = n - m + 1 then (m : ℚ) ^ ((m : ℤ) - 2) else 0 := by
  rw [card_parkingShuffles hm hmn hk1 hkn]
  split_ifs with hgt heq
  · rw [card_rectParkingFunctions_of_pos (by omega) (by omega), card_parkingFunctions,
      show k - 1 - (m + k - 1 - n) + 1 = n - m + 1 by omega, Nat.sub_add_cancel hk1]
    simp only [Nat.cast_mul, Nat.cast_pow]
    have hk_pow : (k : ℚ) ^ (m + k - 1 - n - 1) = (k : ℚ) ^ ((m : ℤ) - n + k - 2) := by
      rw [← zpow_natCast]; congr 1; omega
    have hβ_pow : ((n - k + 1 : ℕ) : ℚ) ^ (n - k - 1) =
        ((n - k + 1 : ℕ) : ℚ) ^ ((n : ℤ) - k - 1) := by
      rw [cast_succ_pow_pred_eq_zpow (n - k)]; congr 1; omega
    rw [hk_pow, hβ_pow]; ring
  · rw [card_parkingFunctions, Nat.cast_pow, cast_succ_pow_pred_eq_zpow (m - 1),
      Nat.sub_add_cancel hm]; congr 1; omega
  · exact Nat.cast_zero

end ShuffleEnumeration

/-! ### Enumeration of `(m, n)`-parking functions with prescribed first entry and errata checks -/

section FirstEntryEnumeration

/-- For `1 ≤ m ≤ n` and `j₀ : Fin n`, the number of `(m, n)`-parking functions whose first entry
equals `j₀` equals the sum of `(parkingShuffles m n i).card` over `i ∈ Finset.Icc (j₀.1 + 1) n`. -/
theorem card_rectParkingFunctions_filter_first_eq_sum {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (j₀ : Fin n) :
    ((rectParkingFunctions m n).filter fun α ↦ α ⟨0, hm⟩ = j₀).card =
      ∑ i ∈ Finset.Icc (j₀.1 + 1) n, (parkingShuffles m n i).card := by
  classical
  let S : Finset (Fin (m - 1) → Fin n) := Finset.univ.filter fun w ↦ j₀ ∈ validFirstEntries hm w
  have hcard_S : ((rectParkingFunctions m n).filter fun α ↦ α ⟨0, hm⟩ = j₀).card = S.card := by
    refine Finset.card_bij (fun α _ i ↦ α ⟨i.1 + 1, by omega⟩) (fun α hα ↦ ?_)
      (fun α₁ hα₁ α₂ hα₂ heq ↦ ?_)
      (fun w hw ↦ ⟨prependFirst hm j₀ w, ?_, funext fun i ↦ prependFirst_succ hm j₀ w i⟩)
    · obtain ⟨hpf, h0⟩ := Finset.mem_filter.mp hα
      have hprep : prependFirst hm j₀ (fun i : Fin (m - 1) ↦ α ⟨i.1 + 1, by omega⟩) = α :=
        funext fun k ↦ by
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
          · rw [show k = ⟨0, hm⟩ from Fin.ext hk0, prependFirst_zero, h0]
          · simp only [prependFirst_def, Nat.ne_of_gt hkpos, ↓reduceDIte]
            exact congrArg α (Fin.ext (by dsimp; omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_validFirstEntries.mpr (hprep.symm ▸ mem_rectParkingFunctions.mp hpf)⟩
    · have h0₁ := (Finset.mem_filter.mp hα₁).2; have h0₂ := (Finset.mem_filter.mp hα₂).2
      refine funext fun k ↦ ?_
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · rw [show k = ⟨0, hm⟩ from Fin.ext hk0, h0₁, h0₂]
      · have hi := congrFun heq ⟨k.1 - 1, by omega⟩; dsimp only at hi
        rwa [show (⟨k.1 - 1 + 1, by omega⟩ : Fin m) = k from Fin.ext (by dsimp; omega)] at hi
    · have hjw := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr
        ⟨mem_rectParkingFunctions.mpr (mem_validFirstEntries.mp hjw), prependFirst_zero hm j₀ w⟩
  have hS_biUnion : S = (Finset.Icc (j₀.1 + 1) n).biUnion fun i ↦ parkingShuffles m n i := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun hjw ↦ ?_, fun ⟨i, ⟨hji, hin⟩, hwi⟩ ↦ ?_⟩
    · obtain ⟨k₀, hk₀_eq, _⟩ := existsUnique_validFirstEntries_eq_Iic hm hmn
        ((validFirstEntries_nonempty_iff_of_le hm hmn w).mp ⟨j₀, hjw⟩)
      exact ⟨k₀.1 + 1,
        ⟨Nat.add_le_add_right (Fin.le_def.mp (Finset.mem_Iic.mp (hk₀_eq ▸ hjw))) 1, k₀.2⟩,
        (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₀).mp hk₀_eq⟩
    · let k₀ : Fin n := ⟨i - 1, by omega⟩
      have hA := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₀).mpr
        ((show k₀.1 + 1 = i by dsimp [k₀]; omega) ▸ hwi)
      rw [hA, Finset.mem_Iic, Fin.le_def]; dsimp [k₀]; omega
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc (j₀.1 + 1) n : Set ℕ) (fun i ↦ parkingShuffles m n i) := by
    intro i₁ hi₁ i₂ hi₂ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    have h₁ := Finset.mem_Icc.mp hi₁; have h₂ := Finset.mem_Icc.mp hi₂
    let k₁ : Fin n := ⟨i₁ - 1, by omega⟩; let k₂ : Fin n := ⟨i₂ - 1, by omega⟩
    have hA₁ := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₁).mpr
      ((show k₁.1 + 1 = i₁ by dsimp [k₁]; omega) ▸ hw₁)
    have hA₂ := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w k₂).mpr
      ((show k₂.1 + 1 = i₂ by dsimp [k₂]; omega) ▸ hw₂)
    have heq_Iic : Finset.Iic k₁ = Finset.Iic k₂ := hA₁.symm.trans hA₂
    have hk_eq := congrArg Fin.val (le_antisymm
      (Finset.mem_Iic.mp (heq_Iic ▸ Finset.mem_Iic.mpr le_rfl))
      (Finset.mem_Iic.mp (heq_Iic.symm ▸ Finset.mem_Iic.mpr le_rfl)))
    dsimp [k₁, k₂] at hk_eq; omega
  rw [hcard_S, hS_biUnion, Finset.card_biUnion hdisj]

/-- Closed-form `ℚ` summation for the number of rectangular `(m, n)`-parking functions starting
with `j₀` when `n - m + 1 < j₀.1 + 1` (with the repaired `(n - m + 1)` factor). -/
theorem card_rectParkingFunctions_filter_first_rat_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (j₀ : Fin n) (hj : n - m + 1 < j₀.1 + 1) :
    (((rectParkingFunctions m n).filter fun α ↦ α ⟨0, hm⟩ = j₀).card : ℚ) =
      ∑ i ∈ Finset.Icc (j₀.1 + 1) n,
        ((m - 1).choose (n - i) : ℚ) * ((n - m + 1 : ℕ) : ℚ) *
          (i : ℚ) ^ ((i : ℤ) + m - n - 2) *
          ((n - i + 1 : ℕ) : ℚ) ^ ((n : ℤ) - i - 1) := by
  rw [card_rectParkingFunctions_filter_first_eq_sum hm hmn j₀, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hji, hin⟩ := Finset.mem_Icc.mp hi
  rw [card_parkingShuffles_rat hm hmn (by omega) hin]
  simp only [lt_of_lt_of_le hj hji, ↓reduceIte,
    show (m : ℤ) - n + i - 2 = (i : ℤ) + m - n - 2 by ring]

/-- Closed-form `ℚ` summation for the number of rectangular `(m, n)`-parking functions starting
with `j₀` when `j₀.1 + 1 ≤ n - m + 1` (with the repaired `(n - m + 1)` factor). -/
theorem card_rectParkingFunctions_filter_first_rat_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (j₀ : Fin n) (hj : j₀.1 + 1 ≤ n - m + 1) :
    (((rectParkingFunctions m n).filter fun α ↦ α ⟨0, hm⟩ = j₀).card : ℚ) =
      (m : ℚ) ^ ((m : ℤ) - 2) +
        ∑ i ∈ Finset.Icc (n - m + 2) n,
          ((m - 1).choose (n - i) : ℚ) * ((n - m + 1 : ℕ) : ℚ) *
            (i : ℚ) ^ ((i : ℤ) + m - n - 2) *
            ((n - i + 1 : ℕ) : ℚ) ^ ((n : ℤ) - i - 1) := by
  rw [card_rectParkingFunctions_filter_first_eq_sum hm hmn j₀, Nat.cast_sum]
  let c := n - m + 1
  have hsplit : Finset.Icc (j₀.1 + 1) n =
      Finset.Ico (j₀.1 + 1) c ∪ insert c (Finset.Icc (n - m + 2) n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, c]; omega
  have hdisj : Disjoint (Finset.Ico (j₀.1 + 1) c) (insert c (Finset.Icc (n - m + 2) n)) :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc, c] at hi₁ hi₂; omega
  have hnotmem : c ∉ Finset.Icc (n - m + 2) n := by simp only [Finset.mem_Icc, c]; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnotmem]
  have hzero : ∑ i ∈ Finset.Ico (j₀.1 + 1) c, ((parkingShuffles m n i).card : ℚ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      obtain ⟨_, hic⟩ := Finset.mem_Ico.mp hi
      rw [card_parkingShuffles_rat hm hmn (by omega) (by omega)]
      have hnlt : ¬ c < i := not_lt_of_ge (le_of_lt hic)
      have hneq : i ≠ c := ne_of_lt hic
      simp only [c] at hnlt hneq; simp [hnlt, hneq]
  have hc_term : ((parkingShuffles m n c).card : ℚ) = (m : ℚ) ^ ((m : ℤ) - 2) := by
    rw [card_parkingShuffles_rat hm hmn (by omega) (by omega)]; simp [c]
  rw [hzero, zero_add, hc_term]
  refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
  obtain ⟨hci, hin⟩ := Finset.mem_Icc.mp hi
  rw [card_parkingShuffles_rat hm hmn (by omega) hin]
  simp only [show n - m + 1 < i by omega, ↓reduceIte,
    show (m : ℤ) - n + i - 2 = (i : ℤ) + m - n - 2 by ring]

/-- Concrete count of `(3, 4)`-parking functions whose first entry is `2 : Fin 4` (one-indexed
spot `3`): there are exactly `12` such preference vectors. -/
theorem card_rectParkingFunctions_three_four_start_three :
    ((rectParkingFunctions 3 4).filter fun α ↦ α ⟨0, by decide⟩ = (2 : Fin 4)).card = 12 := by
  have hrat := card_rectParkingFunctions_filter_first_rat_of_lt
    (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) (2 : Fin 4) (by decide)
  rw [show Finset.Icc ((2 : Fin 4).1 + 1) 4 = {3, 4} by decide, Finset.sum_pair (by decide)] at hrat
  norm_num at hrat; exact_mod_cast hrat

/-- Counterexample on `(m, n, j) = (3, 4, 3)` (`j > n - m + 1`) refuting the misprinted
`((n : ℚ) - m - 1)` factor in the first prescribed-first-entry summation: the actual count is `12`
whereas the `(n - m - 1)` sum evaluates to `0`. -/
theorem card_rectParkingFunctions_start_three_four_ne_misprinted :
    (((rectParkingFunctions 3 4).filter fun α ↦ α ⟨0, by decide⟩ = (2 : Fin 4)).card : ℚ) = 12 ∧
      (∑ i ∈ Finset.Icc ((2 : Fin 4).1 + 1) 4,
        ((3 - 1).choose (4 - i) : ℚ) * ((4 : ℚ) - 3 - 1) *
          (i : ℚ) ^ ((i : ℤ) + 3 - 4 - 2) *
          ((4 - i + 1 : ℕ) : ℚ) ^ ((4 : ℤ) - i - 1)) = 0 ∧
      (((rectParkingFunctions 3 4).filter fun α ↦ α ⟨0, by decide⟩ = (2 : Fin 4)).card : ℚ) ≠
        ∑ i ∈ Finset.Icc ((2 : Fin 4).1 + 1) 4,
          ((3 - 1).choose (4 - i) : ℚ) * ((4 : ℚ) - 3 - 1) *
            (i : ℚ) ^ ((i : ℤ) + 3 - 4 - 2) *
            ((4 - i + 1 : ℕ) : ℚ) ^ ((4 : ℤ) - i - 1) := by
  have hcard :
      (((rectParkingFunctions 3 4).filter fun α ↦ α ⟨0, by decide⟩ = (2 : Fin 4)).card : ℚ) = 12 :=
    by exact_mod_cast card_rectParkingFunctions_three_four_start_three
  have hmis : (∑ i ∈ Finset.Icc ((2 : Fin 4).1 + 1) 4,
      ((3 - 1).choose (4 - i) : ℚ) * ((4 : ℚ) - 3 - 1) * (i : ℚ) ^ ((i : ℤ) + 3 - 4 - 2) *
        ((4 - i + 1 : ℕ) : ℚ) ^ ((4 : ℤ) - i - 1)) = 0 := by
    rw [show Finset.Icc ((2 : Fin 4).1 + 1) 4 = {3, 4} by decide, Finset.sum_pair (by decide)]
    norm_num
  exact ⟨hcard, hmis, by rw [hcard, hmis]; norm_num⟩

/-- Counterexample on `(m, n, j) = (2, 2, 1)` (`j ≤ n - m + 1`) refuting the misprinted
`((n : ℚ) - m - 1)` factor in the second prescribed-first-entry formula: the actual count is `2`
whereas the `(n - m - 1)` expression evaluates to `0`. -/
theorem card_rectParkingFunctions_start_two_two_ne_misprinted :
    (((rectParkingFunctions 2 2).filter fun α ↦ α ⟨0, by decide⟩ = (0 : Fin 2)).card : ℚ) = 2 ∧
      ((2 : ℚ) ^ ((2 : ℤ) - 2) +
        ∑ i ∈ Finset.Icc (2 - 2 + 2 : ℕ) 2,
          ((2 - 1).choose (2 - i) : ℚ) * ((2 : ℚ) - 2 - 1) *
            (i : ℚ) ^ ((i : ℤ) + 2 - 2 - 2) *
            ((2 - i + 1 : ℕ) : ℚ) ^ ((2 : ℤ) - i - 1)) = 0 ∧
      (((rectParkingFunctions 2 2).filter fun α ↦ α ⟨0, by decide⟩ = (0 : Fin 2)).card : ℚ) ≠
        (2 : ℚ) ^ ((2 : ℤ) - 2) +
          ∑ i ∈ Finset.Icc (2 - 2 + 2 : ℕ) 2,
            ((2 - 1).choose (2 - i) : ℚ) * ((2 : ℚ) - 2 - 1) *
              (i : ℚ) ^ ((i : ℤ) + 2 - 2 - 2) *
              ((2 - i + 1 : ℕ) : ℚ) ^ ((2 : ℤ) - i - 1) := by
  have hcard :
      (((rectParkingFunctions 2 2).filter
          fun α ↦ α ⟨0, by decide⟩ = (0 : Fin 2)).card : ℚ) = 2 := by
    have h := card_rectParkingFunctions_filter_first_rat_of_le
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (0 : Fin 2) (by decide)
    rw [show Finset.Icc (2 - 2 + 2 : ℕ) 2 = {2} by decide, Finset.sum_singleton] at h
    norm_num at h; rw [rectParkingFunctions_same, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
    exact h
  have hmis : ((2 : ℚ) ^ ((2 : ℤ) - 2) + ∑ i ∈ Finset.Icc (2 - 2 + 2 : ℕ) 2,
      ((2 - 1).choose (2 - i) : ℚ) * ((2 : ℚ) - 2 - 1) * (i : ℚ) ^ ((i : ℤ) + 2 - 2 - 2) *
        ((2 - i + 1 : ℕ) : ℚ) ^ ((2 : ℤ) - i - 1)) = 0 := by
    rw [show Finset.Icc (2 - 2 + 2 : ℕ) 2 = {2} by decide, Finset.sum_singleton]; norm_num
  exact ⟨hcard, hmis, by rw [hcard, hmis]; norm_num⟩

end FirstEntryEnumeration

/-! ### Concrete Section 4 benchmark examples -/

section Examples

/-- The zero-indexed preference tuple `![2, 6, 1, 0, 6, 1] : Fin 6 → Fin 8` representing the
one-indexed sequence `(3, 7, 2, 1, 7, 2)` on `8` parking spots. -/
def exampleShuffle78 : Fin 6 → Fin 8 := ![2, 6, 1, 0, 6, 1]

/-- Definitional unfolding of `exampleShuffle78`. -/
theorem exampleShuffle78_def : exampleShuffle78 = (![2, 6, 1, 0, 6, 1] : Fin 6 → Fin 8) := by rfl

/-- The `< 5` zero-indexed subsequence of `exampleShuffle78` is `[2, 1, 0, 1]` (representing
one-indexed `(3, 2, 1, 2) ∈ PF_{4, 5}`). -/
theorem belowSubseq_exampleShuffle78 :
    belowSubseq 6 exampleShuffle78 = ([2, 1, 0, 1] : List (Fin 5)) := by
  simp [exampleShuffle78_def, belowSubseq_succ, belowSubseq_def]

/-- The `≥ 6` shifted subsequence of `exampleShuffle78` is `[0, 0]` (representing one-indexed
`(1, 1) ∈ PF_{2, 2}` before shifting by `6`). -/
theorem aboveSubseq_exampleShuffle78 :
    aboveSubseq 6 exampleShuffle78 = ([0, 0] : List (Fin 2)) := by
  simp [exampleShuffle78_def, aboveSubseq_succ, aboveSubseq_def]

/-- `exampleShuffle78` is a `(7, 8)`-parking function shuffle at `k = 6` (`Sh_7(5, 2)`). -/
theorem mem_parkingShuffles_exampleShuffle78 :
    exampleShuffle78 ∈ parkingShuffles 7 8 6 := by
  refine (mem_parkingShuffles_iff_subseq (m := 7) (n := 8) (k := 6) (w := exampleShuffle78)).mpr
    ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro i; rw [exampleShuffle78_def]
    exact Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp)
      (Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp) (fun j ↦ j.elim0)))))) i
  · rw [← length_belowSubseq, belowSubseq_exampleShuffle78]; rfl
  · refine ⟨(![2, 1, 0, 1] : Fin 4 → Fin 5), ?_,
      belowSubseq_exampleShuffle78.trans (by simp [List.ofFn_succ])⟩
    rw [mem_rectParkingFunctions, isRectParkingFunction_iff_exists_perm_le]
    refine ⟨by decide, Equiv.swap 0 (Fin.succ 0), fun i ↦ ?_⟩
    exact Fin.cases (by simp) (Fin.cases (by simp) (Fin.cases (by simp [Equiv.swap_apply_def])
      (Fin.cases (by simp [Equiv.swap_apply_def]) (fun j ↦ j.elim0)))) i
  · refine ⟨(![0, 0] : Fin 2 → Fin 2), ?_,
      aboveSubseq_exampleShuffle78.trans (by simp [List.ofFn_succ])⟩
    rw [mem_parkingFunctions, isParkingFunction_iff_exists_perm_le]
    exact ⟨Equiv.refl _, Fin.cases (by simp) (Fin.cases (by simp) (fun j ↦ j.elim0))⟩

private lemma outcome_step {m n : ℕ} {x : Fin m → Fin n} {i : Fin m} {p : Fin n}
    (hle : x i ≤ p) (hunocc : ∀ k : Fin m, k.1 < i.1 → classicalOutcome x k ≠ some p)
    (hprev : ∀ s : Fin n, x i ≤ s → s < p →
      ∃ k : Fin m, k.1 < i.1 ∧ classicalOutcome x k = some s) :
    classicalOutcome x i = some p := by
  rw [classicalOutcome_eq_some_iff]
  refine ⟨hle, ?_, fun s hxs hsp ↦ mem_classicalOccupiedBefore.mpr (hprev s hxs hsp)⟩
  rw [mem_classicalOccupiedBefore]; rintro ⟨k, hki, hkp⟩; exact hunocc k hki hkp

private lemma outcome_step_eq {m n : ℕ} {x : Fin m → Fin n} {i : Fin m} {p : Fin n}
    (heq : x i = p) (hunocc : ∀ k : Fin m, k.1 < i.1 → classicalOutcome x k ≠ some p) :
    classicalOutcome x i = some p :=
  outcome_step (heq ▸ le_rfl) hunocc fun _ hxs hsp ↦
    absurd (lt_of_le_of_lt (heq ▸ hxs) hsp) (lt_irrefl _)

/-- Sequential parking outcome of `exampleShuffle78` on `8` spots: cars park at zero-indexed spots
`(2, 6, 1, 0, 7, 3)` (one-indexed `(3, 7, 2, 1, 8, 4)`), leaving spot `5` (one-indexed `6`) as the
highest unoccupied spot. -/
theorem classicalOutcome_exampleShuffle78 :
    classicalOutcome exampleShuffle78 = ![some 2, some 6, some 1, some 0, some 7, some 3] := by
  let c0 : Fin 6 := 0; let c1 : Fin 6 := (0 : Fin 5).succ; let c2 : Fin 6 := (0 : Fin 4).succ.succ
  let c3 : Fin 6 := (0 : Fin 3).succ.succ.succ; let c4 : Fin 6 := (0 : Fin 2).succ.succ.succ.succ
  let c5 : Fin 6 := (0 : Fin 1).succ.succ.succ.succ.succ
  have hp : exampleShuffle78 c0 = 2 ∧ exampleShuffle78 c1 = 6 ∧ exampleShuffle78 c2 = 1 ∧
      exampleShuffle78 c3 = 0 ∧ exampleShuffle78 c4 = 6 ∧ exampleShuffle78 c5 = 1 := by
    simp [exampleShuffle78_def, c0, c1, c2, c3, c4, c5]
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := hp
  have h0 : classicalOutcome exampleShuffle78 c0 = some 2 := by
    simpa [c0, hp0] using classicalOutcome_zero exampleShuffle78 (by decide)
  have h1 : classicalOutcome exampleShuffle78 c1 = some 6 := outcome_step_eq hp1
    (Fin.cases (by rw [show (0 : Fin 6) = c0 from rfl, h0]; decide)
      (fun j hj ↦ by dsimp [c1] at hj; omega))
  have h2 : classicalOutcome exampleShuffle78 c2 = some 1 := outcome_step_eq hp2
    (Fin.cases (by rw [show (0 : Fin 6) = c0 from rfl, h0]; decide) (Fin.cases
      (by rw [show (0 : Fin 5).succ = c1 from rfl, h1]; decide)
      (fun j hj ↦ by dsimp [c2] at hj; omega)))
  have h3 : classicalOutcome exampleShuffle78 c3 = some 0 := outcome_step_eq hp3
    (Fin.cases (by rw [show (0 : Fin 6) = c0 from rfl, h0]; decide) (Fin.cases
      (by rw [show (0 : Fin 5).succ = c1 from rfl, h1]; decide) (Fin.cases
        (by rw [show (0 : Fin 4).succ.succ = c2 from rfl, h2]; decide)
        (fun j hj ↦ by dsimp [c3] at hj; omega))))
  have h4 : classicalOutcome exampleShuffle78 c4 = some 7 := outcome_step (by rw [hp4]; decide)
    (Fin.cases (by rw [show (0 : Fin 6) = c0 from rfl, h0]; decide) (Fin.cases
      (by rw [show (0 : Fin 5).succ = c1 from rfl, h1]; decide) (Fin.cases
        (by rw [show (0 : Fin 4).succ.succ = c2 from rfl, h2]; decide) (Fin.cases
          (by rw [show (0 : Fin 3).succ.succ.succ = c3 from rfl, h3]; decide)
          (fun j hj ↦ by dsimp [c4] at hj; omega)))))
    (fun s hxs hsp ↦ by rw [hp4, Fin.le_def] at hxs; rw [Fin.lt_def] at hsp; exact
      ⟨c1, by decide, by rw [show s = 6 from Fin.ext (by dsimp at hxs hsp ⊢; omega)]; exact h1⟩)
  have h5 : classicalOutcome exampleShuffle78 c5 = some 3 := outcome_step (by rw [hp5]; decide)
    (Fin.cases (by rw [show (0 : Fin 6) = c0 from rfl, h0]; decide) (Fin.cases
      (by rw [show (0 : Fin 5).succ = c1 from rfl, h1]; decide) (Fin.cases
        (by rw [show (0 : Fin 4).succ.succ = c2 from rfl, h2]; decide) (Fin.cases
          (by rw [show (0 : Fin 3).succ.succ.succ = c3 from rfl, h3]; decide) (Fin.cases
            (by rw [show (0 : Fin 2).succ.succ.succ.succ = c4 from rfl, h4]; decide)
            (fun j hj ↦ by dsimp [c5] at hj; omega))))))
    (fun s hxs hsp ↦ by
      rw [hp5, Fin.le_def] at hxs; rw [Fin.lt_def] at hsp
      rcases show s.1 = 1 ∨ s.1 = 2 by dsimp at hxs hsp; omega with hs1 | hs2
      exacts [⟨c2, by decide, by rw [show s = 1 from Fin.ext hs1]; exact h2⟩,
        ⟨c0, by decide, by rw [show s = 2 from Fin.ext hs2]; exact h0⟩])
  exact funext (Fin.cases (by simpa [c0] using h0) (Fin.cases (by simpa [c1] using h1)
    (Fin.cases (by simpa [c2] using h2) (Fin.cases (by simpa [c3] using h3)
      (Fin.cases (by simpa [c4] using h4) (Fin.cases (by simpa [c5] using h5)
        (fun j ↦ j.elim0)))))))

/-- The set of valid prepended first entries `A^8_{(3, 7, 2, 1, 7, 2)}` on `exampleShuffle78`
equals `Finset.Iic (5 : Fin 8)` (representing one-indexed `[6] = {1, 2, 3, 4, 5, 6}`). -/
theorem validFirstEntries_exampleShuffle78 :
    validFirstEntries (by decide : 1 ≤ 7) exampleShuffle78 = Finset.Iic (5 : Fin 8) := by
  rw [validFirstEntries_eq_Iic_iff_mem_parkingShuffles (m := 7) (n := 8)
    (by decide) (by decide) exampleShuffle78 (5 : Fin 8)]
  exact mem_parkingShuffles_exampleShuffle78

end Examples


end Papers.arxiv_2406_12941
