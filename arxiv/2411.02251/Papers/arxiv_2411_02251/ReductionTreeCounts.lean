module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02251.ReductionTree

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Row and Column Counts for the Completeness Tree Configuration

Proves that the explicit tree predicate `reducedTreePred c r φ σ` has exactly `r` trees in every
row and `c` trees in every column of `buildNonemptyReduced c r φ`.

## Main results

- `Papers.arxiv_2411_02251.reducedTreePred_rowCount`: every row has `r` trees.
- `Papers.arxiv_2411_02251.reducedTreePred_colCount`: every column has `c` trees.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

private lemma card_arith0_fin {C a k : ℕ} (hk : ∀ u < k, a + 2 * u < C) :
    (Finset.univ.filter fun j : Fin C ↦
      ((List.range k).any fun u ↦ decide (j.val = a + 2 * u)) = true).card = k := by
  simpa only [add_zero] using card_arith_fin (C := C) (a := a) (k := k) (off := 0) hk

private lemma mul_add_inj {m q₁ q₂ u₁ u₂ : ℕ} (hu₁ : u₁ < m) (hu₂ : u₂ < m)
    (h : m * q₁ + u₁ = m * q₂ + u₂) : q₁ = q₂ ∧ u₁ = u₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · have := Nat.mul_le_mul_left m (show q₁ + 1 ≤ q₂ by omega); linarith
    · exact heq
    · have := Nat.mul_le_mul_left m (show q₂ + 1 ≤ q₁ by omega); linarith
  exact ⟨hq, by subst hq; omega⟩

private lemma iffBaseRow_add_le {c : ℕ} (hc : 0 < c) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) {vi : ℕ} (hvi : vi < (varList φ).length) :
    iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi])) ≤
      4 * c * (3 * φ.length + (varList φ).length + 1) := by
  have hR_eq : 4 * c * (3 * φ.length + (varList φ).length + 1) =
      4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; zify [hc1]; ring
  rw [hR_eq]; simp only [iffBaseRow_eq]
  have htake : (varList φ).take (vi + 1) = (varList φ).take vi ++ [(varList φ)[vi]] :=
    List.take_succ_eq_append_getElem hvi
  have hsplit : varList φ = (varList φ).take (vi + 1) ++ (varList φ).drop (vi + 1) :=
    (List.take_append_drop _ _).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append, htake, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  omega

private lemma reducedTreePred_rowCount_aux {c r R C : ℕ} (hc : 0 < c) (hr : 0 < r)
    {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3) (_hN : 0 < φ.length) (σ : ℕ → Bool)
    (hR : R = 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hC : C = 4 * r * (3 * φ.length + (varList φ).length + 1)) :
    ∀ i : Fin R,
      (Finset.univ.filter fun j : Fin C ↦
        reducedTreePred c r φ σ i.val j.val = true).card = r := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hC_eq : C = c0 + 4 * r := by rw [hC]; dsimp only [c0, cIFF]; ring
  have hR_eq : R = 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [hR, sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; zify [hc1]; ring
  intro i
  simp only [reducedTreePred_eq]
  by_cases hb0 : i.val < 4 * c
  · simp only [hb0, ↓reduceDIte]
    have hbij : (Finset.univ.filter fun j : Fin C ↦
        (if hc0 : c0 ≤ j.val ∧ j.val < c0 + 4 * r then
          decide ((⟨i.val, hb0⟩, ⟨j.val - c0, by omega⟩) ∈ shuriken1 c r)
        else false) = true).card =
        ((shuriken1 c r).filter fun p ↦ p.1 = ⟨i.val, hb0⟩).card := by
      refine Finset.card_bij (fun j hj ↦ (⟨i.val, hb0⟩, ⟨j.val - c0, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        split_ifs at hj with h; omega⟩)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        split_ifs at hj with h; exact ⟨decide_eq_true_eq.mp hj, trivial⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        split_ifs at hj₁ with h1; split_ifs at hj₂ with h2
        have := congrArg (fun p : Square (4 * c) (4 * r) ↦ p.2.val) heq
        dsimp at this; exact Fin.ext (by omega)
      · rintro ⟨i', j'⟩ hp
        simp only [Finset.mem_filter] at hp
        obtain ⟨hmem, rfl⟩ := hp
        refine ⟨⟨c0 + j'.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [show c0 ≤ c0 + j'.val ∧ c0 + j'.val < c0 + 4 * r by omega, and_self,
            ↓reduceDIte, hmem, decide_true, Nat.add_sub_cancel_left]
        · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    rw [hbij]
    exact (shuriken1_isValidTreeConfig c r).rowCount ⟨i.val, hb0⟩
  · simp only [hb0, ↓reduceDIte]
    by_cases hb1 : i.val < 4 * c + 9 * φ.length
    · simp only [hb1, ↓reduceIte]
      set q := (i.val - 4 * c) / 9; set s := (i.val - 4 * c) % 9
      have hq : q < φ.length := by omega
      have hspec := clauseSpec_bounds h3 hq
      have h6rq : cIFF + 6 * r * q + 6 * r ≤ c0 := by
        have := Nat.mul_le_mul_left (6 * r) (show q + 1 ≤ φ.length by omega)
        have hstep : 6 * r * q + 6 * r = 6 * r * (q + 1) := by ring
        dsimp only [c0]; omega
      by_cases hs0 : s = 0 ∨ s = 3 ∨ s = 6
      · simp only [hs0, ↓reduceIte]
        refine card_inTooth_fin _ ?_
        have hblt : orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1
            (clauseSpec φ q).2.2.1
            (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
            (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s + 1 ≤
            totalIFFBlocks φ := by
          rw [orChoiceBlock_eq]; split_ifs <;> omega
        have := Nat.mul_le_mul_left (2 * r) hblt
        have hstep : 2 * r * (orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1
            (clauseSpec φ q).2.2.1
            (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
            (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s + 1) =
            2 * r * orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1
              (clauseSpec φ q).2.2.1
              (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
              (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s +
              2 * r := by ring
        omega
      · simp only [hs0, ↓reduceIte]
        by_cases hs1 : s = 1
        · simp only [hs1, ↓reduceIte]; exact card_arith0_fin fun u hu ↦ by omega
        · simp only [hs1, ↓reduceIte]
          by_cases hs2 : s = 2
          · simp only [hs2, ↓reduceIte]; exact card_arith0_fin fun u hu ↦ by omega
          · simp only [hs2, ↓reduceIte]
            by_cases hs4 : s = 4
            · simp only [hs4, ↓reduceIte]; exact card_arith0_fin fun u hu ↦ by omega
            · simp only [hs4, ↓reduceIte]
              by_cases hs5 : s = 5
              · simp only [hs5, ↓reduceIte]; exact card_arith_fin fun u hu ↦ by omega
              · simp only [hs5, ↓reduceIte]
                by_cases hs7 : s = 7
                · simp only [hs7, ↓reduceIte]; exact card_arith_fin fun u hu ↦ by omega
                · simp only [hs7, ↓reduceIte]; exact card_arith_fin fun u hu ↦ by omega
    · simp only [hb1, ↓reduceIte]
      by_cases hb2 : i.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
      · simp only [hb2, ↓reduceIte]
        set t := i.val - (4 * c + 9 * φ.length)
        set q := (t / 6) % φ.length; set s := t % 6
        have hq : q < φ.length := Nat.mod_lt _ _hN
        have h6rq : cIFF + 6 * r * q + 6 * r ≤ c0 := by
          have := Nat.mul_le_mul_left (6 * r) (show q + 1 ≤ φ.length by omega)
          have hstep : 6 * r * q + 6 * r = 6 * r * (q + 1) := by ring
          dsimp only [c0]; omega
        by_cases hs0 : s = 0
        · simp only [hs0, ↓reduceIte]; exact card_arith_fin fun u hu ↦ by omega
        · simp only [hs0, ↓reduceIte]
          by_cases hs1 : s = 1
          · simp only [hs1, ↓reduceIte]; exact card_arith_fin fun u hu ↦ by omega
          · simp only [hs1, ↓reduceIte]
            by_cases hs2 : s = 2
            · simp only [hs2, ↓reduceIte]; exact card_arith0_fin fun u hu ↦ by omega
            · simp only [hs2, ↓reduceIte]
              by_cases hs3 : s = 3
              · simp only [hs3, ↓reduceIte]; exact card_arith0_fin fun u hu ↦ by omega
              · simp only [hs3, ↓reduceIte]
                by_cases hs4 : s = 4
                · simp only [hs4, ↓reduceIte]; exact card_arith0_fin fun u hu ↦ by omega
                · simp only [hs4, ↓reduceIte]; exact card_arith_fin fun u hu ↦ by omega
      · simp only [hb2, ↓reduceIte]
        have hidx_lt : i.val - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
            ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
          have := i.isLt; omega
        obtain ⟨vi, hvi, s, hs, hdec⟩ :=
          exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
        have hi_eq : i.val = iffBaseRow c φ vi + s := by simp only [iffBaseRow_eq] at hdec ⊢; omega
        rw [hi_eq, find_iff_owner hvi hs, List.getD_eq_getElem _ _ hvi]
        have hle := gateBlockStart_add_le hvi
        set a := varCount φ ((varList φ)[vi])
        have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
        have h2r_le : ∀ x, x ≤ a + 2 → 2 * r * gateBlockStart φ vi + 2 * r * x ≤ cIFF :=
          fun x hx ↦ by
            rw [hcIFF_eq]
            calc 2 * r * gateBlockStart φ vi + 2 * r * x
                = 2 * r * (gateBlockStart φ vi + x) := by ring
              _ ≤ 2 * r * totalIFFBlocks φ := Nat.mul_le_mul_left _ (by omega)
        have h1a := h2r_le 1 (by omega)
        have ha1 := h2r_le (a + 1) (by omega)
        have ha2 := h2r_le (a + 2) (le_refl _)
        have hwa : 2 * r * (a + 1) + 2 * r = 2 * r * (a + 2) := by ring
        have h2r_a1 : 2 * r * 1 + 2 * r ≤ 2 * r * (a + 1) :=
          calc 2 * r * 1 + 2 * r = 2 * r * 2 := by ring
            _ ≤ 2 * r * (a + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2r_a2 : 2 * r * 1 + 4 * r ≤ 2 * r * (a + 2) :=
          calc 2 * r * 1 + 4 * r = 2 * r * 3 := by ring
            _ ≤ 2 * r * (a + 2) := Nat.mul_le_mul_left _ (by omega)
        simp only [Nat.add_sub_cancel_left]
        by_cases hs0 : s = 0
        · simp only [hs0, ↓reduceIte]
          cases hval : σ ((varList φ)[vi])
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact card_arith0_fin fun u hu ↦ by omega
          · simp only [↓reduceIte]
            have hcard := card_singleton_or_arith (C := C)
              (x := 2 * r * gateBlockStart φ vi + (2 * r - 1))
              (a := 2 * r * gateBlockStart φ vi + 2 * r * (a + 1)) (k := r - 1) (off := 1)
              (by omega) (fun u hu ↦ by omega) (fun u hu ↦ by omega)
            simpa [show 1 + (r - 1) = r by omega] using hcard
        · simp only [hs0, ↓reduceIte]
          by_cases hs1 : s = 1
          · simp only [hs1, ↓reduceIte]
            cases hval : σ ((varList φ)[vi])
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact card_arith_fin fun u hu ↦ by omega
            · simp only [↓reduceIte]
              have hcomm : ∀ j : Fin C,
                  (((List.range (r - 1)).any fun u ↦ decide (j.val =
                    2 * r * gateBlockStart φ vi + 2 * u + 1)) ||
                    decide (j.val = 2 * r * gateBlockStart φ vi + 2 * r * (a + 2) - 1)) =
                  (decide (j.val = 2 * r * gateBlockStart φ vi + 2 * r * (a + 2) - 1) ||
                    (List.range (r - 1)).any fun u ↦ decide (j.val =
                      2 * r * gateBlockStart φ vi + 2 * u + 1)) :=
                fun _ ↦ Bool.or_comm _ _
              simp_rw [hcomm]
              have hcard := card_singleton_or_arith (C := C)
                (x := 2 * r * gateBlockStart φ vi + 2 * r * (a + 2) - 1)
                (a := 2 * r * gateBlockStart φ vi) (k := r - 1) (off := 1)
                (by omega) (fun u hu ↦ by omega) (fun u hu ↦ by omega)
              simpa [show 1 + (r - 1) = r by omega] using hcard
          · simp only [hs1, ↓reduceIte]
            by_cases hva : s < a + 2
            · simp only [hva, ↓reduceIte]
              have hstep : 2 * r * (s - 1) + 2 * r = 2 * r * s := by
                rw [show 2 * r * s = 2 * r * ((s - 1) + 1) by congr 1; omega]; ring
              have hsle := h2r_le s (by omega)
              exact card_arith_fin fun u hu ↦ by split_ifs <;> omega
            · simp only [hva, ↓reduceIte]
              by_cases hpa : s = a + 2
              · simp only [hpa, ↓reduceIte]
                exact card_arith_fin fun u hu ↦ by split_ifs <;> omega
              · simp only [hpa, ↓reduceIte]
                by_cases hba : s = a + 3
                · simp only [hba, ↓reduceIte]
                  exact card_arith0_fin fun u hu ↦ by omega
                · simp only [hba, ↓reduceIte]
                  set u' := (s - (a + 4)) % (2 * (a + 2))
                  have hu'_lt : u' < 2 * (a + 2) := Nat.mod_lt _ (by omega)
                  by_cases hu1 : u' < a + 1
                  · simp only [hu1, ↓reduceIte]
                    have hle' := h2r_le (u' + 2) (by omega)
                    have hstep : 2 * r * (u' + 1) + 2 * r = 2 * r * (u' + 2) := by ring
                    exact card_arith_fin fun w hw ↦ by omega
                  · simp only [hu1, ↓reduceIte]
                    by_cases hu2 : u' < 2 * a + 3
                    · simp only [hu2, ↓reduceIte]
                      have hle' := h2r_le (u' - (a + 1) + 1) (by omega)
                      have hstep : 2 * r * (u' - (a + 1)) + 2 * r =
                          2 * r * (u' - (a + 1) + 1) := by ring
                      exact card_arith0_fin fun w hw ↦ by omega
                    · simp only [hu2, ↓reduceIte]
                      exact card_arith_fin fun w hw ↦ by omega

/-- Every row `i` of `buildNonemptyReduced c r φ` contains exactly `r` trees under
`reducedTreePred c r φ σ`. -/
lemma reducedTreePred_rowCount {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool) :
    let N := φ.length; let M := (varList φ).length
    let R := 4 * c * (3 * N + M + 1); let C := 4 * r * (3 * N + M + 1)
    let T : Finset (Square R C) :=
      Finset.univ.filter fun p ↦ reducedTreePred c r φ σ p.1.val p.2.val = true
    ∀ i : Fin R, (T.filter fun p ↦ p.1 = i).card = r := by
  dsimp only
  intro i
  have hfilt_card :
      ((Finset.univ.filter fun p : Square (4 * c * (3 * φ.length + (varList φ).length + 1))
          (4 * r * (3 * φ.length + (varList φ).length + 1)) ↦
          reducedTreePred c r φ σ p.1.val p.2.val = true).filter fun p ↦ p.1 = i).card =
      (Finset.univ.filter fun j : Fin (4 * r * (3 * φ.length + (varList φ).length + 1)) ↦
        reducedTreePred c r φ σ i.val j.val = true).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2 ▸ hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨(i, j), by simp [hj], rfl⟩
  rw [hfilt_card]
  exact reducedTreePred_rowCount_aux hc hr h3 hN σ rfl rfl i

private lemma colCount_shuriken {c r R C : ℕ} (hc : 0 < c) (hr : 0 < r)
    {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool)
    (hR : R = 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hC : C = 4 * r * (3 * φ.length + (varList φ).length + 1))
    (j : Fin C)
    (hj_c0 : 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length ≤ j.val) :
    (Finset.univ.filter fun i : Fin R ↦
      reducedTreePred c r φ σ i.val j.val = true).card = c := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hC_eq : C = c0 + 4 * r := by rw [hC]; dsimp only [c0, cIFF]; ring
  have hR_ge : 4 * c ≤ R := by
    rw [hR]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h0_of_tree : ∀ i : Fin R,
      reducedTreePred c r φ σ i.val j.val = true → i.val < 4 * c := by
    intro i hi
    by_contra hge
    have hb := reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i.isLt) hi
    by_cases h1 : i.val < 4 * c + 9 * φ.length
    · have h1b := hb.2.1 (by omega) h1
      set q := (i.val - 4 * c) / 9; set s := (i.val - 4 * c) % 9
      have hq : q < φ.length := by omega
      have h6rq : cIFF + 6 * r * q + 6 * r ≤ c0 := by
        have := Nat.mul_le_mul_left (6 * r) (show q + 1 ≤ φ.length by omega)
        have hstep : 6 * r * q + 6 * r = 6 * r * (q + 1) := by ring
        dsimp only [c0]; omega
      have hs9 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
          s = 8 := by omega
      rcases hs9 with hs | hs | hs | hs | hs | hs | hs | hs | hs
      · have := h1b.1 (Or.inl hs); dsimp only [c0, cIFF] at hj_c0; omega
      · have := h1b.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
      · have := h1b.2.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
      · have := h1b.1 (Or.inr (Or.inl hs)); dsimp only [c0, cIFF] at hj_c0; omega
      · have := h1b.2.2.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
      · have := h1b.2.2.2.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
      · have := h1b.1 (Or.inr (Or.inr hs)); dsimp only [c0, cIFF] at hj_c0; omega
      · have := h1b.2.2.2.2.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
      · have := h1b.2.2.2.2.2.2 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
    · by_cases h2 : i.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length
      · have h2b := hb.2.2.1 (by omega) h2
        set q := ((i.val - (4 * c + 9 * φ.length)) / 6) % φ.length
        set s := (i.val - (4 * c + 9 * φ.length)) % 6
        have hq : q < φ.length := Nat.mod_lt _ hN
        have h6rq : cIFF + 6 * r * q + 6 * r ≤ c0 := by
          have := Nat.mul_le_mul_left (6 * r) (show q + 1 ≤ φ.length by omega)
          have hstep : 6 * r * q + 6 * r = 6 * r * (q + 1) := by ring
          dsimp only [c0]; omega
        dsimp only [q] at h6rq
        have hs6 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
        rcases hs6 with hs | hs | hs | hs | hs | hs
        · have := h2b.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
        · have := h2b.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
        · have := h2b.2.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
        · have := h2b.2.2.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
        · have := h2b.2.2.2.2.1 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
        · have := h2b.2.2.2.2.2 hs; dsimp only [c0, cIFF] at h6rq hj_c0 ⊢; omega
      · have := hb.2.2.2 (by omega); dsimp only [c0, cIFF] at hj_c0; omega
  have hc0j : 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length ≤ j.val ∧
      j.val < 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length + 4 * r := by
    dsimp only [c0, cIFF] at hj_c0 hC_eq; omega
  have hbij : (Finset.univ.filter fun i : Fin R ↦
      reducedTreePred c r φ σ i.val j.val = true).card =
      ((shuriken1 c r).filter fun p ↦ p.2 = ⟨j.val - c0, by omega⟩).card := by
    refine Finset.card_bij
      (fun i hi ↦ (⟨i.val, h0_of_tree i (Finset.mem_filter.mp hi).2⟩,
        ⟨j.val - c0, by omega⟩)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h0 := h0_of_tree i hi
      rw [reducedTreePred_eq] at hi
      simp only [h0, hc0j, and_self, ↓reduceDIte] at hi
      exact ⟨decide_eq_true_eq.mp hi, trivial⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (fun p : Square (4 * c) (4 * r) ↦ p.1.val) heq)
    · rintro ⟨i', j'⟩ hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨hmem, hj'eq⟩ := hp
      have hj'_val : j'.val = j.val - c0 := congrArg Fin.val hj'eq
      refine ⟨⟨i'.val, by omega⟩, ?_, Prod.ext rfl hj'eq.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [reducedTreePred_eq]
      simp only [i'.isLt, hc0j, and_self, ↓reduceDIte, decide_eq_true_eq]
      convert hmem using 1
      exact Prod.ext rfl (Fin.ext (by dsimp; dsimp only [c0, cIFF] at hj'_val; omega))
  rw [hbij]
  exact (shuriken1_isValidTreeConfig c r).colCount ⟨j.val - c0, by omega⟩

private lemma colCount_gray {c r R C : ℕ} (hc : 0 < c) (hr : 0 < r)
    {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool)
    (hR : R = 4 * c * (3 * φ.length + (varList φ).length + 1))
    (_hC : C = 4 * r * (3 * φ.length + (varList φ).length + 1))
    (j : Fin C)
    (hj_iff : 2 * r * (3 * φ.length + 2 * (varList φ).length) ≤ j.val)
    (hj_c0 : j.val < 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length) :
    (Finset.univ.filter fun i : Fin R ↦
      reducedTreePred c r φ σ i.val j.val = true).card = c := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  set c0 := cIFF + 6 * r * φ.length
  have hR_eq : R = 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [hR, sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; zify [hc1]; ring
  set q := (j.val - cIFF) / (6 * r); set off := (j.val - cIFF) % (6 * r)
  have hq : q < φ.length := Nat.div_lt_of_lt_mul (by omega)
  have hoff : off < 6 * r := Nat.mod_lt _ (by omega)
  have hj_eq : j.val = cIFF + 6 * r * q + off := by
    have := Nat.div_add_mod (j.val - cIFF) (6 * r); dsimp only [q, off]; omega
  let s₁ : ℕ := if off < 2 * r then (if off % 2 = 0 then 1 else 5)
    else if off < 4 * r then (if off % 2 = 0 then 2 else 7)
    else (if off % 2 = 0 then 4 else 8)
  let s₂ : ℕ := if off < 2 * r then (if off % 2 = 0 then 2 else 5)
    else if off < 4 * r then (if off % 2 = 0 then 3 else 0)
    else (if off % 2 = 0 then 4 else 1)
  have hbij : (Finset.univ.filter fun i : Fin R ↦
      reducedTreePred c r φ σ i.val j.val = true).card =
      (Finset.univ : Finset (Option (Fin (c - 1)))).card := by
    refine Finset.card_bij
      (fun i hi ↦ if h : i.val < 4 * c + 9 * φ.length then none
        else some ⟨((i.val - (4 * c + 9 * φ.length)) / 6) / φ.length, by
          have hlt : i.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length := by
            by_contra hge
            have := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i.isLt)
              (Finset.mem_filter.mp hi).2).2.2.2 (by omega)
            dsimp only [cIFF] at hj_iff; omega
          have hdiv6 : (i.val - (4 * c + 9 * φ.length)) / 6 < (c - 1) * φ.length :=
            Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; omega)
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm φ.length (c - 1)]; exact hdiv6)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1_lt : i₁.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length := by
        by_contra hge
        have := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i₁.isLt) hi₁).2.2.2 (by omega)
        dsimp only [cIFF] at hj_iff; omega
      have h2_lt : i₂.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length := by
        by_contra hge
        have := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i₂.isLt) hi₂).2.2.2 (by omega)
        dsimp only [cIFF] at hj_iff; omega
      have h1_ge : 4 * c ≤ i₁.val := by
        by_contra hlt
        have := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i₁.isLt) hi₁).1 (by omega)
        dsimp only [c0, cIFF] at hj_c0; omega
      have h2_ge : 4 * c ≤ i₂.val := by
        by_contra hlt
        have := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i₂.isLt) hi₂).1 (by omega)
        dsimp only [c0, cIFF] at hj_c0; omega
      have huniq_b1 : ∀ (i : Fin R), 4 * c ≤ i.val → i.val < 4 * c + 9 * φ.length →
          reducedTreePred c r φ σ i.val j.val = true → i.val = 4 * c + 9 * q + s₁ := by
        intro i hge hlt ht
        have htb := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i.isLt) ht).2.1 hge hlt
        rw [reducedTreePred_eq] at ht
        simp only [show ¬ i.val < 4 * c by omega, hlt, ↓reduceDIte, ↓reduceIte] at ht
        set qi := (i.val - 4 * c) / 9; set si := (i.val - 4 * c) % 9
        by_cases hs0 : si = 0 ∨ si = 3 ∨ si = 6
        · have := htb.1 hs0; dsimp only [cIFF] at hj_iff; omega
        · simp only [hs0, ↓reduceIte] at ht
          by_cases hs1 : si = 1
          · simp only [hs1, ↓reduceIte, List.any_eq_true, List.mem_range,
              decide_eq_true_eq] at ht
            rcases ht with ⟨u, hu, heq'⟩
            have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
              (show 2 * u < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
            dsimp [s₁]; split_ifs <;> omega
          · simp only [hs1, ↓reduceIte] at ht
            by_cases hs2 : si = 2
            · simp only [hs2, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq] at ht
              rcases ht with ⟨u, hu, heq'⟩
              have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                (show 2 * r + 2 * u < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
              dsimp [s₁]; split_ifs <;> omega
            · simp only [hs2, ↓reduceIte] at ht
              by_cases hs4 : si = 4
              · simp only [hs4, ↓reduceIte, List.any_eq_true, List.mem_range,
                  decide_eq_true_eq] at ht
                rcases ht with ⟨u, hu, heq'⟩
                have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                  (show 4 * r + 2 * u < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
                dsimp [s₁]; split_ifs <;> omega
              · simp only [hs4, ↓reduceIte] at ht
                by_cases hs5 : si = 5
                · simp only [hs5, ↓reduceIte, List.any_eq_true, List.mem_range,
                    decide_eq_true_eq] at ht
                  rcases ht with ⟨u, hu, heq'⟩
                  have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                    (show 2 * u + 1 < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
                  dsimp [s₁]; split_ifs <;> omega
                · simp only [hs5, ↓reduceIte] at ht
                  by_cases hs7 : si = 7
                  · simp only [hs7, ↓reduceIte, List.any_eq_true, List.mem_range,
                      decide_eq_true_eq] at ht
                    rcases ht with ⟨u, hu, heq'⟩
                    have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                      (show 2 * r + 2 * u + 1 < 6 * r by omega) hoff
                      (by dsimp only [cIFF] at hj_eq; omega)
                    dsimp [s₁]; split_ifs <;> omega
                  · simp only [hs7, ↓reduceIte, List.any_eq_true, List.mem_range,
                      decide_eq_true_eq] at ht
                    rcases ht with ⟨u, hu, heq'⟩
                    have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                      (show 4 * r + 2 * u + 1 < 6 * r by omega) hoff
                      (by dsimp only [cIFF] at hj_eq; omega)
                    dsimp [s₁]; split_ifs <;> omega
      have huniq_b2 : ∀ (i : Fin R), 4 * c + 9 * φ.length ≤ i.val →
          i.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length →
          reducedTreePred c r φ σ i.val j.val = true →
          i.val = 4 * c + 9 * φ.length +
            6 * (((i.val - (4 * c + 9 * φ.length)) / 6 / φ.length) * φ.length + q) + s₂ := by
        intro i hge hlt ht
        rw [reducedTreePred_eq] at ht
        simp only [show ¬ i.val < 4 * c by omega, show ¬ i.val < 4 * c + 9 * φ.length by omega,
          hlt, ↓reduceDIte, ↓reduceIte] at ht
        set t := i.val - (4 * c + 9 * φ.length); set si := t % 6; set qi := (t / 6) % φ.length
        have hdiv_mod : (t / 6 / φ.length) * φ.length + qi = t / 6 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (t / 6) φ.length
        by_cases hs0 : si = 0
        · simp only [hs0, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
          rcases ht with ⟨u, hu, heq'⟩
          have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
            (show 2 * r + 2 * u + 1 < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
          dsimp [s₂]; split_ifs <;> omega
        · simp only [hs0, ↓reduceIte] at ht
          by_cases hs1 : si = 1
          · simp only [hs1, ↓reduceIte, List.any_eq_true, List.mem_range,
              decide_eq_true_eq] at ht
            rcases ht with ⟨u, hu, heq'⟩
            have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
              (show 4 * r + 2 * u + 1 < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
            dsimp [s₂]; split_ifs <;> omega
          · simp only [hs1, ↓reduceIte] at ht
            by_cases hs2 : si = 2
            · simp only [hs2, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq] at ht
              rcases ht with ⟨u, hu, heq'⟩
              have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                (show 2 * u < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
              dsimp [s₂]; split_ifs <;> omega
            · simp only [hs2, ↓reduceIte] at ht
              by_cases hs3 : si = 3
              · simp only [hs3, ↓reduceIte, List.any_eq_true, List.mem_range,
                  decide_eq_true_eq] at ht
                rcases ht with ⟨u, hu, heq'⟩
                have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                  (show 2 * r + 2 * u < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
                dsimp [s₂]; split_ifs <;> omega
              · simp only [hs3, ↓reduceIte] at ht
                by_cases hs4 : si = 4
                · simp only [hs4, ↓reduceIte, List.any_eq_true, List.mem_range,
                    decide_eq_true_eq] at ht
                  rcases ht with ⟨u, hu, heq'⟩
                  have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                    (show 4 * r + 2 * u < 6 * r by omega) hoff
                    (by dsimp only [cIFF] at hj_eq; omega)
                  dsimp [s₂]; split_ifs <;> omega
                · simp only [hs4, ↓reduceIte, List.any_eq_true, List.mem_range,
                    decide_eq_true_eq] at ht
                  rcases ht with ⟨u, hu, heq'⟩
                  have hpair := mul_add_inj (m := 6 * r) (q₁ := qi) (q₂ := q)
                    (show 2 * u + 1 < 6 * r by omega) hoff (by dsimp only [cIFF] at hj_eq; omega)
                  dsimp [s₂]; split_ifs <;> omega
      by_cases h1 : i₁.val < 4 * c + 9 * φ.length <;>
        by_cases h2 : i₂.val < 4 * c + 9 * φ.length
      · exact Fin.ext ((huniq_b1 i₁ h1_ge h1 hi₁).trans (huniq_b1 i₂ h2_ge h2 hi₂).symm)
      · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd heq (by simp)
      · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd heq (by simp)
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hd_eq := congrArg Fin.val (Option.some.inj heq)
        dsimp at hd_eq
        exact Fin.ext ((huniq_b2 i₁ (by omega) h1_lt hi₁).trans
          (by rw [hd_eq]; exact (huniq_b2 i₂ (by omega) h2_lt hi₂).symm))
    · rintro (⟨⟩ | ⟨d, hd⟩) _
      · refine ⟨⟨4 * c + 9 * q + s₁, by dsimp [s₁]; split_ifs <;> omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [reducedTreePred_eq]
          have hlt1 : 4 * c + 9 * q + s₁ < 4 * c + 9 * φ.length := by
            dsimp [s₁]; split_ifs <;> omega
          have hge1 : ¬ 4 * c + 9 * q + s₁ < 4 * c := by dsimp [s₁]; split_ifs <;> omega
          simp only [hge1, hlt1, ↓reduceDIte, ↓reduceIte]
          have hq' : (4 * c + 9 * q + s₁ - 4 * c) / 9 = q := by dsimp [s₁]; split_ifs <;> omega
          have hs' : (4 * c + 9 * q + s₁ - 4 * c) % 9 = s₁ := by
            dsimp [s₁]; split_ifs <;> omega
          rw [hq', hs']
          by_cases h1 : off < 2 * r
          · by_cases h2 : off % 2 = 0
            · have hs1 : s₁ = 1 := by dsimp [s₁]; simp [h1, h2]
              rw [hs1]
              simp only [show ¬((1 : ℕ) = 0 ∨ 1 = 3 ∨ 1 = 6) by decide, ↓reduceIte,
                List.any_eq_true, List.mem_range, decide_eq_true_eq]
              exact ⟨off / 2, by omega, by omega⟩
            · have hs1 : s₁ = 5 := by dsimp [s₁]; simp [h1, h2]
              rw [hs1]
              simp only [show ¬((5 : ℕ) = 0 ∨ 5 = 3 ∨ 5 = 6) by decide,
                show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
                show (5 : ℕ) ≠ 4 by decide, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq]
              exact ⟨off / 2, by omega, by omega⟩
          · by_cases h1' : off < 4 * r
            · by_cases h2 : off % 2 = 0
              · have hs1 : s₁ = 2 := by dsimp [s₁]; simp [h1, h1', h2]
                rw [hs1]
                simp only [show ¬((2 : ℕ) = 0 ∨ 2 = 3 ∨ 2 = 6) by decide,
                  show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.any_eq_true, List.mem_range,
                  decide_eq_true_eq]
                exact ⟨(off - 2 * r) / 2, by omega, by omega⟩
              · have hs1 : s₁ = 7 := by dsimp [s₁]; simp [h1, h1', h2]
                rw [hs1]
                simp only [show ¬((7 : ℕ) = 0 ∨ 7 = 3 ∨ 7 = 6) by decide,
                  show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide,
                  show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide, ↓reduceIte,
                  List.any_eq_true, List.mem_range, decide_eq_true_eq]
                exact ⟨(off - 2 * r) / 2, by omega, by omega⟩
            · by_cases h2 : off % 2 = 0
              · have hs1 : s₁ = 4 := by dsimp [s₁]; simp [h1, h1', h2]
                rw [hs1]
                simp only [show ¬((4 : ℕ) = 0 ∨ 4 = 3 ∨ 4 = 6) by decide,
                  show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte,
                  List.any_eq_true, List.mem_range, decide_eq_true_eq]
                exact ⟨(off - 4 * r) / 2, by omega, by omega⟩
              · have hs1 : s₁ = 8 := by dsimp [s₁]; simp [h1, h1', h2]
                rw [hs1]
                simp only [show ¬((8 : ℕ) = 0 ∨ 8 = 3 ∨ 8 = 6) by decide,
                  show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide,
                  show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide,
                  show (8 : ℕ) ≠ 7 by decide, ↓reduceIte, List.any_eq_true, List.mem_range,
                  decide_eq_true_eq]
                exact ⟨(off - 4 * r) / 2, by omega, by omega⟩
        · simp only [show 4 * c + 9 * q + s₁ < 4 * c + 9 * φ.length by
            dsimp [s₁]; split_ifs <;> omega, ↓reduceDIte]
      · have hdq : d * φ.length + q < (c - 1) * φ.length := by
          calc d * φ.length + q < d * φ.length + φ.length := Nat.add_lt_add_left hq _
            _ = (d + 1) * φ.length := by rw [Nat.succ_mul]
            _ ≤ (c - 1) * φ.length := Nat.mul_le_mul_right _ hd
        have hi_lt : 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ <
            4 * c + 9 * φ.length + 6 * (c - 1) * φ.length := by
          have : 6 * (d * φ.length + q) + 6 ≤ 6 * ((c - 1) * φ.length) := by omega
          dsimp [s₂]; split_ifs <;> linarith
        refine ⟨⟨4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [reducedTreePred_eq]
          simp only [show ¬ 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ < 4 * c by
              omega,
            show ¬ 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ <
              4 * c + 9 * φ.length by omega, hi_lt, ↓reduceDIte, ↓reduceIte]
          have hmod : (4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ -
              (4 * c + 9 * φ.length)) % 6 = s₂ := by dsimp [s₂]; split_ifs <;> omega
          have hdiv : (4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ -
              (4 * c + 9 * φ.length)) / 6 % φ.length = q := by
            rw [show (4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ -
                (4 * c + 9 * φ.length)) / 6 = d * φ.length + q by
                dsimp [s₂]; split_ifs <;> omega,
              Nat.mul_comm d φ.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
          rw [hmod, hdiv]
          by_cases h1 : off < 2 * r
          · by_cases h2 : off % 2 = 0
            · have hs2 : s₂ = 2 := by dsimp [s₂]; simp [h1, h2]
              rw [hs2]
              simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq]
              exact ⟨off / 2, by omega, by omega⟩
            · have hs2 : s₂ = 5 := by dsimp [s₂]; simp [h1, h2]
              rw [hs2]
              simp only [show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
                show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
                show (5 : ℕ) ≠ 4 by decide, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq]
              exact ⟨off / 2, by omega, by omega⟩
          · by_cases h1' : off < 4 * r
            · by_cases h2 : off % 2 = 0
              · have hs2 : s₂ = 3 := by dsimp [s₂]; simp [h1, h1', h2]
                rw [hs2]
                simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                  show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, List.any_eq_true, List.mem_range,
                  decide_eq_true_eq]
                exact ⟨(off - 2 * r) / 2, by omega, by omega⟩
              · have hs2 : s₂ = 0 := by dsimp [s₂]; simp [h1, h1', h2]
                rw [hs2]
                simp only [↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq]
                exact ⟨(off - 2 * r) / 2, by omega, by omega⟩
            · by_cases h2 : off % 2 = 0
              · have hs2 : s₂ = 4 := by dsimp [s₂]; simp [h1, h1', h2]
                rw [hs2]
                simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
                  show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
                  List.any_eq_true, List.mem_range, decide_eq_true_eq]
                exact ⟨(off - 4 * r) / 2, by omega, by omega⟩
              · have hs2 : s₂ = 1 := by dsimp [s₂]; simp [h1, h1', h2]
                rw [hs2]
                simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, List.any_eq_true,
                  List.mem_range, decide_eq_true_eq]
                exact ⟨(off - 4 * r) / 2, by omega, by omega⟩
        · simp only [show ¬ 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ <
              4 * c + 9 * φ.length by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp
          rw [show (4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s₂ -
              (4 * c + 9 * φ.length)) / 6 = d * φ.length + q by dsimp [s₂]; split_ifs <;> omega,
            Nat.mul_comm d φ.length, Nat.mul_add_div hN, Nat.div_eq_of_lt hq, add_zero]
  rw [hbij, Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega

private lemma band1_tree_occBlock {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool)
    {i j : ℕ} (hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hge : 4 * c ≤ i) (hlt : i < 4 * c + 9 * φ.length)
    (hj : j < 2 * r * (3 * φ.length + 2 * (varList φ).length))
    (ht : reducedTreePred c r φ σ i j = true) :
    let q := (i - 4 * c) / 9; let s := (i - 4 * c) % 9; let b := j / (2 * r)
    (s = 0 ∨ s = 3 ∨ s = 6) ∧
    orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1 (clauseSpec φ q).2.2.1
      (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
      (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s = b ∧
    (∃ t' < 3, occBlock φ q t' = b) ∧
    inTooth r b (blockVal φ σ b) j = true := by
  dsimp only
  have htb := (reducedTreePred_bounds hc hr h3 hN σ hi ht).2.1 hge hlt
  rw [reducedTreePred_eq] at ht
  simp only [show ¬ i < 4 * c by omega, hlt, ↓reduceDIte, ↓reduceIte] at ht
  set q := (i - 4 * c) / 9; set s := (i - 4 * c) % 9; set b := j / (2 * r)
  have hs_tooth : s = 0 ∨ s = 3 ∨ s = 6 := by
    have h9 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
        s = 8 := by omega
    rcases h9 with h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · have := htb.2.1 h; omega
    · have := htb.2.2.1 h; omega
    · exact Or.inr (Or.inl h)
    · have := htb.2.2.2.1 h; omega
    · have := htb.2.2.2.2.1 h; omega
    · exact Or.inr (Or.inr h)
    · have := htb.2.2.2.2.2.1 h; omega
    · have := htb.2.2.2.2.2.2 h; omega
  simp only [hs_tooth, ↓reduceIte] at ht
  set b' := orChoiceBlock (clauseSpec φ q).1.1 (clauseSpec φ q).2.1.1 (clauseSpec φ q).2.2.1
    (decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2))
    (decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)) s
  have hb'_eq : b' = b := by
    have ht' := ht
    simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht'
    rcases ht' with ⟨u', hu', hj'_eq⟩
    have hj_eq : j = 2 * r * b + j % (2 * r) := (Nat.div_add_mod j (2 * r)).symm
    have hw_lt : j % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
    have hpair := mul_add_inj (m := 2 * r) (q₁ := b') (q₂ := b)
      (show 2 * u' + (if blockVal φ σ b' = true then 1 else 0) < 2 * r by split_ifs <;> omega)
      hw_lt (by omega)
    exact hpair.1
  have hb'_in : b' = (clauseSpec φ q).1.1 ∨ b' = (clauseSpec φ q).2.1.1 ∨
      b' = (clauseSpec φ q).2.2.1 := by
    dsimp [b']; simp only [orChoiceBlock_eq]; split_ifs <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  have hocc_ex : ∃ t' < 3, occBlock φ q t' = b := by
    have hfrom : ∀ p : ℕ × Bool,
        (p = (occBlock φ q 0, ((φ.getD q []).getD 0 (0, false)).2) ∨
        p = (occBlock φ q 1, ((φ.getD q []).getD 1 (0, false)).2) ∨
        p = (occBlock φ q 2, ((φ.getD q []).getD 2 (0, false)).2)) →
        b' = p.1 → ∃ t' < 3, occBlock φ q t' = b := by
      intro p hp hm
      rcases hp with h | h | h
      · exact ⟨0, by omega, (congrArg Prod.fst h).symm.trans (hm.symm.trans hb'_eq)⟩
      · exact ⟨1, by omega, (congrArg Prod.fst h).symm.trans (hm.symm.trans hb'_eq)⟩
      · exact ⟨2, by omega, (congrArg Prod.fst h).symm.trans (hm.symm.trans hb'_eq)⟩
    rcases hb'_in with hm | hm | hm
    · exact hfrom _ ((clauseSpec_mem_iff (φ := φ) (q := q) _).mp (Or.inl rfl)) hm
    · exact hfrom _ ((clauseSpec_mem_iff (φ := φ) (q := q) _).mp (Or.inr (Or.inl rfl))) hm
    · exact hfrom _ ((clauseSpec_mem_iff (φ := φ) (q := q) _).mp (Or.inr (Or.inr rfl))) hm
  exact ⟨hs_tooth, hb'_eq, hocc_ex, hb'_eq ▸ ht⟩

private lemma band3_tree_owner {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (σ : ℕ → Bool)
    {i j vi : ℕ} (hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hge2 : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ i)
    (hvi : vi < (varList φ).length)
    (hbs1 : gateBlockStart φ vi ≤ j / (2 * r))
    (hbs2 : j / (2 * r) < gateBlockStart φ vi + varCount φ ((varList φ)[vi]) + 2)
    (ht : reducedTreePred c r φ σ i j = true) :
    iffBaseRow c φ vi ≤ i ∧
      i < iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi])) := by
  have hR_eq : 4 * c * (3 * φ.length + (varList φ).length + 1) =
      4 * c + 9 * φ.length + 6 * (c - 1) * φ.length +
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; zify [hc1]; ring
  have hidx_lt : i - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) <
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by omega
  obtain ⟨vi', hvi', s', hs', hdec'⟩ :=
    exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
  have hi_eq' : i = iffBaseRow c φ vi' + s' := by simp only [iffBaseRow_eq] at hdec' ⊢; omega
  rw [reducedTreePred_eq] at ht
  simp only [show ¬ i < 4 * c by omega, show ¬ i < 4 * c + 9 * φ.length by omega,
    show ¬ i < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length by omega, ↓reduceDIte,
    ↓reduceIte] at ht
  rw [hi_eq', find_iff_owner hvi' hs', List.getD_eq_getElem _ _ hvi'] at ht
  set a' := varCount φ ((varList φ)[vi']); set bs' := gateBlockStart φ vi'
  have ha'_pos : 0 < a' := varCount_pos_of_mem (List.getElem_mem hvi')
  simp only [Nat.add_sub_cancel_left] at ht
  have hj_in' : 2 * r * bs' ≤ j ∧ j < 2 * r * (bs' + (a' + 2)) := by
    have hmul_add : ∀ x y, 2 * r * (x + y) = 2 * r * x + 2 * r * y := fun _ _ ↦ by ring
    have hmul_lt : ∀ x, x < a' + 2 → 2 * r * x + 2 * r ≤ 2 * r * (a' + 2) := fun x hx ↦
      calc 2 * r * x + 2 * r = 2 * r * (x + 1) := by ring
        _ ≤ 2 * r * (a' + 2) := Nat.mul_le_mul_left _ (by omega)
    by_cases hs0 : s' = 0
    · simp only [hs0, ↓reduceIte] at ht
      cases hval : σ ((varList φ)[vi'])
      · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
          decide_eq_true_eq] at ht
        rcases ht with ⟨u, hu, rfl⟩
        have := hmul_lt (a' + 1) (by omega); rw [hmul_add bs' (a' + 2)]; omega
      · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_range] at ht
        have := hmul_lt (a' + 1) (by omega); have :=
          hmul_lt 0 (by omega); rw [hmul_add bs' (a' + 2)]
        rcases ht with rfl | ⟨u, hu, rfl⟩ <;> omega
    · simp only [hs0, ↓reduceIte] at ht
      by_cases hs1 : s' = 1
      · simp only [hs1, ↓reduceIte] at ht
        cases hval : σ ((varList φ)[vi'])
        · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
            decide_eq_true_eq] at ht
          rcases ht with ⟨u, hu, rfl⟩; have :=
            hmul_lt 0 (by omega); rw [hmul_add bs' (a' + 2)]; omega
        · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
            List.mem_range] at ht
          have := hmul_lt 0 (by omega); rw [hmul_add bs' (a' + 2)]
          rcases ht with ⟨u, hu, rfl⟩ | rfl <;> omega
      · simp only [hs1, ↓reduceIte] at ht
        by_cases hva : s' < a' + 2
        · simp only [hva, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
          rcases ht with ⟨u, hu, rfl⟩
          have := hmul_lt (s' - 1) (by omega); rw [hmul_add bs' (a' + 2)]; split_ifs <;> omega
        · simp only [hva, ↓reduceIte] at ht
          by_cases hpa : s' = a' + 2
          · simp only [hpa, ↓reduceIte, List.any_eq_true, List.mem_range,
              decide_eq_true_eq] at ht
            rcases ht with ⟨u, hu, rfl⟩
            have := hmul_lt (a' + 1) (by omega); rw [hmul_add bs' (a' + 2)]; split_ifs <;> omega
          · simp only [hpa, ↓reduceIte] at ht
            by_cases hba : s' = a' + 3
            · simp only [hba, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq] at ht
              rcases ht with ⟨u, hu, rfl⟩; have :=
                hmul_lt 0 (by omega); rw [hmul_add bs' (a' + 2)]; omega
            · simp only [hba, ↓reduceIte] at ht
              set u' := (s' - (a' + 4)) % (2 * (a' + 2))
              have hu'_lt : u' < 2 * (a' + 2) := Nat.mod_lt _ (by omega)
              by_cases hu1 : u' < a' + 1
              · simp only [hu1, ↓reduceIte, List.any_eq_true, List.mem_range,
                  decide_eq_true_eq] at ht
                rcases ht with ⟨w, hw, rfl⟩
                have := hmul_lt (u' + 1) (by omega); rw [hmul_add bs' (a' + 2)]; omega
              · simp only [hu1, ↓reduceIte] at ht
                by_cases hu2 : u' < 2 * a' + 3
                · simp only [hu2, ↓reduceIte, List.any_eq_true, List.mem_range,
                    decide_eq_true_eq] at ht
                  rcases ht with ⟨w, hw, rfl⟩
                  have := hmul_lt (u' - (a' + 1)) (by omega); rw [hmul_add bs' (a' + 2)]; omega
                · simp only [hu2, ↓reduceIte, List.any_eq_true, List.mem_range,
                    decide_eq_true_eq] at ht
                  rcases ht with ⟨w, hw, rfl⟩
                  have := hmul_lt 0 (by omega); rw [hmul_add bs' (a' + 2)]; omega
  have hle_b : bs' ≤ j / (2 * r) := by
    have hj_eq : j = 2 * r * (j / (2 * r)) + j % (2 * r) := (Nat.div_add_mod j (2 * r)).symm
    by_contra hlt
    have := Nat.mul_le_mul_left (2 * r) (show j / (2 * r) + 1 ≤ bs' by omega)
    have hstep : 2 * r * (j / (2 * r) + 1) = 2 * r * (j / (2 * r)) + 2 * r := by ring
    have := Nat.mod_lt j (show 0 < 2 * r by omega)
    omega
  have hlt_b : j / (2 * r) < bs' + a' + 2 := by
    have hj_eq : j = 2 * r * (j / (2 * r)) + j % (2 * r) := (Nat.div_add_mod j (2 * r)).symm
    by_contra hge
    have := Nat.mul_le_mul_left (2 * r) (show bs' + (a' + 2) ≤ j / (2 * r) by omega)
    omega
  have hown' : blockOwnerIdx φ (j / (2 * r)) = vi' := blockOwnerIdx_eq hvi' hle_b hlt_b
  have hvi_eq : vi' = vi := hown'.symm.trans (blockOwnerIdx_eq hvi hbs1 hbs2)
  subst hvi_eq; dsimp only [a'] at hs'; omega

private lemma band3_core_row_eq {c r : ℕ} (_hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (σ : ℕ → Bool) {i j vi : ℕ} (hvi : vi < (varList φ).length)
    (hbs1 : gateBlockStart φ vi ≤ j / (2 * r))
    (hbs2 : j / (2 * r) < gateBlockStart φ vi + varCount φ ((varList φ)[vi]) + 2)
    (hge3 : iffBaseRow c φ vi ≤ i)
    (hlt3 : i < iffBaseRow c φ vi + (varCount φ ((varList φ)[vi]) + 4))
    (ht' : reducedTreePred c r φ σ i j = true) :
    let a := varCount φ ((varList φ)[vi]); let b := j / (2 * r); let w := j % (2 * r)
    let t := b - gateBlockStart φ vi; let val := σ ((varList φ)[vi])
    ¬ (1 ≤ t ∧ t ≤ a ∧ decide (w % 2 = 1) = val) ∧
    i - iffBaseRow c φ vi =
      if t = 0 then
        if w % 2 = 0 then a + 3 else if val ∧ w = 2 * r - 1 then 0 else 1
      else if t = a + 1 then
        if w % 2 = 0 then (if val then a + 2 else 0)
        else if val then (if w = 2 * r - 1 then 1 else 0) else a + 2
      else t + 1 := by
  dsimp only
  set a := varCount φ ((varList φ)[vi]); set b := j / (2 * r); set w := j % (2 * r)
  set bs := gateBlockStart φ vi; set t := b - bs; set val := σ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  have hw_lt : w < 2 * r := Nat.mod_lt _ (by omega)
  have hj_eq : j = 2 * r * b + w := (Nat.div_add_mod j (2 * r)).symm
  have hge2 : ¬ i < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length := by
    have : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ iffBaseRow c φ vi := by
      simp only [iffBaseRow_eq]; omega
    omega
  rw [reducedTreePred_eq] at ht'
  simp only [show ¬ i < 4 * c by omega, show ¬ i < 4 * c + 9 * φ.length by omega, hge2,
    ↓reduceDIte, ↓reduceIte] at ht'
  have hs'_lt : i - iffBaseRow c φ vi < iffGateRowCount c a := by
    simp only [iffGateRowCount_eq]; omega
  rw [show i = iffBaseRow c φ vi + (i - iffBaseRow c φ vi) by omega,
    find_iff_owner hvi hs'_lt, List.getD_eq_getElem _ _ hvi] at ht'
  set s' := i - iffBaseRow c φ vi
  simp only [Nat.add_sub_cancel_left] at ht'
  rw [show varCount φ ((varList φ)[vi]) = a from rfl,
    show σ ((varList φ)[vi]) = val from rfl, show gateBlockStart φ vi = bs from rfl] at ht'
  by_cases hs0 : s' = 0
  · simp only [hs0, ↓reduceIte] at ht'
    cases hval : val
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
        decide_eq_true_eq] at ht'
      rcases ht' with ⟨u, hu, h⟩
      have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs + (a + 1)) hw_lt
        (show 2 * u < 2 * r by omega) (by rw [← hj_eq, h]; ring)
      exact ⟨by omega,
        by simp only [Bool.false_eq_true, false_and, ↓reduceIte]; split_ifs <;> omega⟩
    · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range] at ht'
      rcases ht' with h | ⟨u, hu, h⟩
      · have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs) hw_lt
          (show 2 * r - 1 < 2 * r by omega) (by rw [← hj_eq, h])
        exact ⟨by omega, by simp only [true_and, ↓reduceIte]; split_ifs <;> omega⟩
      · have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs + (a + 1)) hw_lt
          (show 2 * u + 1 < 2 * r by omega) (by rw [← hj_eq, h]; ring)
        exact ⟨by omega, by simp only [true_and, ↓reduceIte]; split_ifs <;> omega⟩
  · simp only [hs0, ↓reduceIte] at ht'
    by_cases hs1 : s' = 1
    · simp only [hs1, ↓reduceIte] at ht'
      cases hval : val
      · simp only [hval, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
          decide_eq_true_eq] at ht'
        rcases ht' with ⟨u, hu, h⟩
        have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs) hw_lt
          (show 2 * u + 1 < 2 * r by omega) (by rw [← hj_eq, h]; ring)
        exact ⟨by omega,
          by simp only [Bool.false_eq_true, false_and, ↓reduceIte]; split_ifs <;> omega⟩
      · simp only [hval, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_range] at ht'
        rcases ht' with ⟨u, hu, h⟩ | h
        · have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs) hw_lt
            (show 2 * u + 1 < 2 * r by omega) (by rw [← hj_eq, h]; ring)
          exact ⟨by omega, by simp only [true_and, ↓reduceIte]; split_ifs <;> omega⟩
        · have hstep : 2 * r * (bs + (a + 1)) + (2 * r - 1) =
              2 * r * bs + 2 * r * (a + 2) - 1 := by
            have : 2 * r * (a + 2) = 2 * r * (a + 1) + 2 * r := by ring
            have : 2 * r * (bs + (a + 1)) = 2 * r * bs + 2 * r * (a + 1) := by ring
            omega
          have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs + (a + 1)) hw_lt
            (show 2 * r - 1 < 2 * r by omega) (by rw [← hj_eq, h, hstep])
          exact ⟨by omega, by simp only [true_and, ↓reduceIte]; split_ifs <;> omega⟩
    · simp only [hs1, ↓reduceIte] at ht'
      by_cases hva : s' < a + 2
      · simp only [hva, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht'
        rcases ht' with ⟨u, hu, h⟩
        have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs + (s' - 1)) hw_lt
          (show 2 * u + (if val = true then 0 else 1) < 2 * r by split_ifs <;> omega)
          (by rw [← hj_eq, h]; ring)
        cases hval : val
        · simp only [hval, Bool.false_eq_true, ↓reduceIte] at this
          exact ⟨by simp only [decide_eq_false_iff_not]; omega,
            by simp only [Bool.false_eq_true, false_and, ↓reduceIte]; split_ifs <;> omega⟩
        · simp only [hval, ↓reduceIte] at this
          exact ⟨by simp only [decide_eq_true_eq]; omega,
            by simp only [true_and, ↓reduceIte]; split_ifs <;> omega⟩
      · simp only [hva, ↓reduceIte] at ht'
        by_cases hpa : s' = a + 2
        · simp only [hpa, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht'
          rcases ht' with ⟨u, hu, h⟩
          have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs + (a + 1)) hw_lt
            (show 2 * u + (if val = true then 0 else 1) < 2 * r by split_ifs <;> omega)
            (by rw [← hj_eq, h]; ring)
          cases hval : val
          · simp only [hval, Bool.false_eq_true, ↓reduceIte] at this
            exact ⟨by omega,
              by simp only [Bool.false_eq_true, false_and, ↓reduceIte]; split_ifs <;> omega⟩
          · simp only [hval, ↓reduceIte] at this
            exact ⟨by omega, by simp only [true_and, ↓reduceIte]; split_ifs <;> omega⟩
        · simp only [hpa, ↓reduceIte] at ht'
          have hsba : s' = a + 3 := by omega
          simp only [hsba, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht'
          rcases ht' with ⟨u, hu, h⟩
          have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs) hw_lt
            (show 2 * u < 2 * r by omega) (by rw [← hj_eq, h])
          exact ⟨by omega, by cases val <;> simp only [Bool.false_eq_true, true_and, false_and,
            ↓reduceIte] <;> split_ifs <;> omega⟩

private lemma orChoiceBlock_exists {b0 b1 b2 b : ℕ} {t1 t2 : Bool}
    (hm : b = b0 ∨ b = b1 ∨ b = b2) :
    ∃ s, (s = 0 ∨ s = 3 ∨ s = 6) ∧ orChoiceBlock b0 b1 b2 t1 t2 s = b := by
  cases t2 <;> cases t1 <;> rcases hm with rfl | rfl | rfl <;>
    first | (refine ⟨0, Or.inl rfl, ?_⟩; simp [orChoiceBlock_eq]; done)
          | (refine ⟨3, Or.inr (Or.inl rfl), ?_⟩; simp [orChoiceBlock_eq]; done)
          | (refine ⟨6, Or.inr (Or.inr rfl), ?_⟩; simp [orChoiceBlock_eq])

private lemma orChoiceBlock_inj {b0 b1 b2 s₁ s₂ : ℕ} {t1 t2 : Bool}
    (h01 : b0 < b1) (h12 : b1 < b2)
    (hs1 : s₁ = 0 ∨ s₁ = 3 ∨ s₁ = 6) (hs2 : s₂ = 0 ∨ s₂ = 3 ∨ s₂ = 6)
    (heq : orChoiceBlock b0 b1 b2 t1 t2 s₁ = orChoiceBlock b0 b1 b2 t1 t2 s₂) :
    s₁ = s₂ := by
  rcases hs1 with rfl | rfl | rfl <;> rcases hs2 with rfl | rfl | rfl <;>
    cases t2 <;> cases t1 <;> simp [orChoiceBlock_eq] at heq <;> omega

private lemma colCount_iff_core {c r R C : ℕ} (hc : 0 < c) (hr : 0 < r)
    {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool)
    (hR : R = 4 * c * (3 * φ.length + (varList φ).length + 1))
    (j : Fin C)
    (hj_iff : j.val < 2 * r * (3 * φ.length + 2 * (varList φ).length))
    {vi : ℕ} (hvi : vi < (varList φ).length)
    (hbs1 : gateBlockStart φ vi ≤ j.val / (2 * r))
    (hbs2 : j.val / (2 * r) < gateBlockStart φ vi + varCount φ ((varList φ)[vi]) + 2) :
    let a := varCount φ ((varList φ)[vi])
    ∃! i₀ : Fin R,
      (i₀.val < 4 * c + 9 * φ.length ∨
        (iffBaseRow c φ vi ≤ i₀.val ∧ i₀.val < iffBaseRow c φ vi + (a + 4))) ∧
      reducedTreePred c r φ σ i₀.val j.val = true := by
  dsimp only
  set b := j.val / (2 * r); set w := j.val % (2 * r)
  have hw_lt : w < 2 * r := Nat.mod_lt _ (by omega)
  have hj_eq : j.val = 2 * r * b + w := (Nat.div_add_mod j.val (2 * r)).symm
  set a := varCount φ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  set bs := gateBlockStart φ vi; set t := b - bs
  have ht_lt : t < a + 2 := by omega
  set val := σ ((varList φ)[vi])
  have hval_b : blockVal φ σ b = val := by
    rw [blockVal_eq]; rw [blockOwnerIdx_eq hvi hbs1 hbs2, List.getD_eq_getElem _ _ hvi]
  have hR_ge : 4 * c + 9 * φ.length ≤ R := by
    rw [hR]
    have h1 : 9 * φ.length ≤ 12 * c * φ.length := by
      have := Nat.mul_le_mul_right φ.length (show 9 ≤ 12 * c by omega); linarith
    have h2 : 4 * c + 12 * c * φ.length ≤ 4 * c * (3 * φ.length + (varList φ).length + 1) := by
      have := Nat.mul_le_mul_left (4 * c) (show 3 * φ.length + 1 ≤
        3 * φ.length + (varList φ).length + 1 by omega)
      linarith
    omega
  have hbase_lt : iffBaseRow c φ vi + iffGateRowCount c a ≤ R :=
    hR ▸ iffBaseRow_add_le hc h3 hvi
  by_cases hband1_case : 1 ≤ t ∧ t ≤ a ∧ decide (w % 2 = 1) = val
  · obtain ⟨q, hq, t_lit, ht_lit, hocc_eq, hv_occ⟩ :=
      occBlock_exists h3 hvi (show t - 1 < a by omega)
    have hb_eq : b = occBlock φ q t_lit := by rw [hocc_eq]; omega
    have hmem_spec : b = (clauseSpec φ q).1.1 ∨ b = (clauseSpec φ q).2.1.1 ∨
        b = (clauseSpec φ q).2.2.1 := by
      have h := (clauseSpec_mem_iff (φ := φ) (q := q)
        (occBlock φ q t_lit, ((φ.getD q []).getD t_lit (0, false)).2)).mpr
      have hdisj : t_lit = 0 ∨ t_lit = 1 ∨ t_lit = 2 := by omega
      have hmem : (occBlock φ q t_lit, ((φ.getD q []).getD t_lit (0, false)).2) =
          (clauseSpec φ q).1 ∨
          (occBlock φ q t_lit, ((φ.getD q []).getD t_lit (0, false)).2) =
            (clauseSpec φ q).2.1 ∨
          (occBlock φ q t_lit, ((φ.getD q []).getD t_lit (0, false)).2) =
            (clauseSpec φ q).2.2 := by
        apply h
        rcases hdisj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hmem with hm | hm | hm
      · exact Or.inl (hb_eq.trans (congrArg Prod.fst hm))
      · exact Or.inr (Or.inl (hb_eq.trans (congrArg Prod.fst hm)))
      · exact Or.inr (Or.inr (hb_eq.trans (congrArg Prod.fst hm)))
    set t1 := decide (blockVal φ σ (clauseSpec φ q).2.1.1 = (clauseSpec φ q).2.1.2)
    set t2 := decide (blockVal φ σ (clauseSpec φ q).2.2.1 = (clauseSpec φ q).2.2.2)
    obtain ⟨s₀, hs0_1, hs0_2⟩ := orChoiceBlock_exists (t1 := t1) (t2 := t2) hmem_spec
    refine ⟨⟨4 * c + 9 * q + s₀, by rcases hs0_1 with h | h | h <;> omega⟩,
      ⟨Or.inl (by dsimp only; rcases hs0_1 with h | h | h <;> omega), ?_⟩, ?_⟩
    · rw [reducedTreePred_eq]
      have hlt1 : 4 * c + 9 * q + s₀ < 4 * c + 9 * φ.length := by
        rcases hs0_1 with h | h | h <;> omega
      have hge1 : ¬ 4 * c + 9 * q + s₀ < 4 * c := by omega
      simp only [hge1, hlt1, ↓reduceDIte, ↓reduceIte]
      have hq' : (4 * c + 9 * q + s₀ - 4 * c) / 9 = q := by
        rcases hs0_1 with h | h | h <;> omega
      have hs' : (4 * c + 9 * q + s₀ - 4 * c) % 9 = s₀ := by
        rcases hs0_1 with h | h | h <;> omega
      rw [hq', hs']
      dsimp only [t1, t2] at hs0_2
      simp only [hs0_1, ↓reduceIte, hs0_2, hval_b, inTooth_eq, List.any_eq_true,
        List.mem_range, decide_eq_true_eq]
      exact ⟨w / 2, by omega, by rw [hj_eq]; cases hval : val <;> simp_all <;> omega⟩
    · rintro i' ⟨hcase, ht'⟩
      rcases hcase with hlt1 | ⟨hge3, hlt3⟩
      · have hge1 : 4 * c ≤ i'.val := by
          by_contra h
          have := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i'.isLt) ht').1 (by omega)
          omega
        obtain ⟨hs'_tooth, hb'_eq, ⟨t', ht', hocc'⟩, _⟩ :=
          band1_tree_occBlock hc hr h3 hN σ (hR ▸ i'.isLt) hge1 hlt1 hj_iff ht'
        set q' := (i'.val - 4 * c) / 9; set s' := (i'.val - 4 * c) % 9
        have hq'_lt : q' < φ.length := by omega
        have hq'_eq : q' = q := (occBlock_injective h3 hq'_lt ht' hq ht_lit (hocc'.trans hb_eq)).1
        have hsb := clauseSpec_bounds h3 hq
        have hs'_eq : s' = s₀ := by
          dsimp only [q'] at hb'_eq hq'_eq
          simp only [hq'_eq] at hb'_eq
          exact orChoiceBlock_inj hsb.2.1 hsb.2.2.1 hs'_tooth hs0_1 (hb'_eq.trans hs0_2.symm)
        dsimp only [q', s'] at hq'_eq hs'_eq
        exact Fin.ext (by dsimp only; omega)
      · exact absurd hband1_case (band3_core_row_eq hc hr σ hvi hbs1 hbs2 hge3 hlt3 ht').1
  · let s₀ : ℕ :=
      if t = 0 then
        if w % 2 = 0 then a + 3
        else if val ∧ w = 2 * r - 1 then 0 else 1
      else if t = a + 1 then
        if w % 2 = 0 then (if val then a + 2 else 0)
        else if val then (if w = 2 * r - 1 then 1 else 0) else a + 2
      else t + 1
    have hs0_lt : s₀ < a + 4 := by dsimp [s₀]; split_ifs <;> omega
    have hltR : iffBaseRow c φ vi + s₀ < R := by simp only [iffGateRowCount_eq] at hbase_lt; omega
    refine ⟨⟨iffBaseRow c φ vi + s₀, hltR⟩,
      ⟨Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩, ?_⟩
    · rw [reducedTreePred_eq]
      have hge_b : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ iffBaseRow c φ vi := by
        simp only [iffBaseRow_eq]; omega
      simp only [show ¬ iffBaseRow c φ vi + s₀ < 4 * c by omega,
        show ¬ iffBaseRow c φ vi + s₀ < 4 * c + 9 * φ.length by omega,
        show ¬ iffBaseRow c φ vi + s₀ < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length by
          omega, ↓reduceDIte, ↓reduceIte]
      rw [find_iff_owner hvi (by simp only [iffGateRowCount_eq]; omega),
        List.getD_eq_getElem _ _ hvi]
      simp only [Nat.add_sub_cancel_left]
      rw [show varCount φ ((varList φ)[vi]) = a from rfl,
        show σ ((varList φ)[vi]) = val from rfl, show gateBlockStart φ vi = bs from rfl]
      have hstep_b : 2 * r * b = 2 * r * bs + 2 * r * t := by
        rw [show 2 * r * bs + 2 * r * t = 2 * r * (bs + t) by ring, show bs + t = b by omega]
      by_cases ht0 : t = 0
      · by_cases hw0 : w % 2 = 0
        · have hs_eq : s₀ = a + 3 := by dsimp [s₀]; simp only [ht0, hw0, ↓reduceIte]
          rw [hs_eq]
          simp only [show a + 3 ≠ 0 by omega, show a + 3 ≠ 1 by omega,
            show ¬ a + 3 < a + 2 by omega, show a + 3 ≠ a + 2 by omega, ↓reduceIte,
            List.any_eq_true, List.mem_range, decide_eq_true_eq]
          exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, ht0]; omega⟩
        · by_cases hvw : val = true ∧ w = 2 * r - 1
          · have hs_eq : s₀ = 0 := by
              dsimp [s₀]; simp only [ht0, hw0, ↓reduceIte]
              simp only [hvw.1, hvw.2, and_self, ↓reduceIte]
            rw [hs_eq]
            simp only [hvw.1, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            left; rw [hj_eq, hstep_b, ht0]; omega
          · have hs_eq : s₀ = 1 := by dsimp [s₀]; simp only [ht0, hw0, hvw, ↓reduceIte]
            rw [hs_eq]
            simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            cases hval : val
            · simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq]
              exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, ht0]; omega⟩
            · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
                List.mem_range]
              simp only [hval, true_and] at hvw
              left; exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, ht0]; omega⟩
      · by_cases hta : t = a + 1
        · by_cases hw0 : w % 2 = 0
          · cases hval : val
            · have hs_eq : s₀ = 0 := by
                dsimp [s₀]; simp only [ht0, ↓reduceIte]
                simp only [hta, hw0, hval, Bool.false_eq_true, ↓reduceIte]
              rw [hs_eq]
              simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq]
              exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, hta]; omega⟩
            · have hs_eq : s₀ = a + 2 := by
                dsimp [s₀]; simp only [ht0, ↓reduceIte]
                simp only [hta, hw0, hval, ↓reduceIte]
              rw [hs_eq]
              simp only [show a + 2 ≠ 0 by omega, show a + 2 ≠ 1 by omega,
                show ¬ a + 2 < a + 2 by omega, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq]
              exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, hta]; omega⟩
          · cases hval : val
            · have hs_eq : s₀ = a + 2 := by
                dsimp [s₀]; simp only [ht0, ↓reduceIte]
                simp only [hta, hw0, hval, Bool.false_eq_true, ↓reduceIte]
              rw [hs_eq]
              simp only [show a + 2 ≠ 0 by omega, show a + 2 ≠ 1 by omega,
                show ¬ a + 2 < a + 2 by omega, Bool.false_eq_true, ↓reduceIte,
                List.any_eq_true, List.mem_range, decide_eq_true_eq]
              exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, hta]; omega⟩
            · by_cases hwr : w = 2 * r - 1
              · have hs_eq : s₀ = 1 := by
                  dsimp [s₀]; simp only [ht0, ↓reduceIte]; simp only [hta, hw0, hval, ↓reduceIte]
                  simp only [hwr, ↓reduceIte]
                rw [hs_eq]
                simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Bool.or_eq_true,
                  decide_eq_true_eq]
                right
                have h2ra : 2 * r * (a + 2) = 2 * r * (a + 1) + 2 * r := by ring
                rw [hj_eq, hstep_b, hta]; omega
              · have hs_eq : s₀ = 0 := by
                  dsimp [s₀]; simp only [ht0, ↓reduceIte]; simp only [hta, hw0, hval, ↓reduceIte]
                  simp only [hwr, ↓reduceIte]
                rw [hs_eq]
                simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
                  List.mem_range]
                right; exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, hta]; omega⟩
        · have hs_eq : s₀ = t + 1 := by dsimp [s₀]; simp only [ht0, hta, ↓reduceIte]
          rw [hs_eq]
          simp only [show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega,
            show t + 1 < a + 2 by omega, ↓reduceIte, List.any_eq_true, List.mem_range,
            decide_eq_true_eq]
          refine ⟨w / 2, by omega, ?_⟩
          rw [hj_eq, hstep_b, show t + 1 - 1 = t by omega]
          cases hval : val <;> simp_all <;> omega
    · rintro i' ⟨hcase, ht'⟩
      rcases hcase with hlt1 | ⟨hge3, hlt3⟩
      · exfalso
        have hge1 : 4 * c ≤ i'.val := by
          by_contra h
          have := (reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i'.isLt) ht').1 (by omega)
          omega
        obtain ⟨_, _, ⟨t', ht', hocc'⟩, htooth⟩ :=
          band1_tree_occBlock hc hr h3 hN σ (hR ▸ i'.isLt) hge1 hlt1 hj_iff ht'
        set q' := (i'.val - 4 * c) / 9
        have hq'_lt : q' < φ.length := by omega
        have h1ta : 1 ≤ t ∧ t ≤ a := by
          have hown' : blockOwnerIdx φ b = vi := blockOwnerIdx_eq hvi hbs1 hbs2
          have hv_idx : 3 * q' + t' < φ.vars.length := by rw [length_vars_of_exact3 h3]; omega
          have hv_eq' : φ.vars[3 * q' + t'] = ((φ.getD q' []).getD t' (0, false)).1 := by
            rw [List.getD_eq_getElem _ _ hq'_lt]; exact vars_getElem_of_exact3 h3 hq'_lt ht'
          set v' := ((φ.getD q' []).getD t' (0, false)).1
          have hmem_v : v' ∈ varList φ :=
            mem_firstVars_iff.mpr (hv_eq' ▸ List.getElem_mem hv_idx)
          have hvi' : (varList φ).idxOf v' < (varList φ).length :=
            List.idxOf_lt_length_iff.mpr hmem_v
          have hget' : (varList φ)[(varList φ).idxOf v']'hvi' = v' := List.getElem_idxOf hvi'
          have hk' : (φ.vars.take (3 * q' + t')).count v' < varCount φ v' := by
            rw [varCount_eq]
            conv_rhs => rw [← List.take_append_drop (3 * q' + t') φ.vars, List.count_append]
            have hpos : 0 < (φ.vars.drop (3 * q' + t')).count v' := by
              rw [List.count_pos_iff, List.mem_iff_getElem]
              exact ⟨0, by simp [hv_idx], by simp [hv_eq']⟩
            omega
          change occBlock φ q' t' = b at hocc'
          have hown'' : blockOwnerIdx φ b = (varList φ).idxOf v' := by
            rw [← hocc']
            exact blockOwnerIdx_eq hvi'
              (by rw [occBlock_eq]; dsimp only [v'] at hk' hget' ⊢; omega)
              (by rw [occBlock_eq]; dsimp only [v'] at hk' hget' ⊢; rw [hget']; omega)
          have hvi_eq : (varList φ).idxOf v' = vi := hown''.symm.trans hown'
          rw [occBlock_eq] at hocc'; dsimp only at hocc'
          rw [hvi_eq] at hocc'; simp only [hvi_eq] at hget'; rw [← hget'] at hk'
          dsimp only [v'] at hget'; rw [← hget'] at hocc'
          dsimp only [a, bs, t]; omega
        change inTooth r b (blockVal φ σ b) j.val = true at htooth
        simp only [hval_b, inTooth_eq, List.any_eq_true, List.mem_range,
          decide_eq_true_eq] at htooth
        rcases htooth with ⟨u', hu', hj'_eq⟩
        have hpair := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := b) hw_lt
          (show 2 * u' + (if val = true then 1 else 0) < 2 * r by split_ifs <;> omega)
          (by rw [← hj_eq, hj'_eq]; ring)
        apply hband1_case
        refine ⟨h1ta.1, h1ta.2, ?_⟩
        cases hval : val
        · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hpair
          simp only [decide_eq_false_iff_not]; omega
        · simp only [hval, ↓reduceIte] at hpair
          simp only [decide_eq_true_eq]; omega
      · have heq_s := (band3_core_row_eq hc hr σ hvi hbs1 hbs2 hge3 hlt3 ht').2
        exact Fin.ext (by dsimp only [s₀, a, b, w, bs, t, val] at heq_s ⊢; omega)

private lemma colCount_iff {c r R C : ℕ} (hc : 0 < c) (hr : 0 < r)
    {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool)
    (hR : R = 4 * c * (3 * φ.length + (varList φ).length + 1))
    (j : Fin C)
    (hj_iff : j.val < 2 * r * (3 * φ.length + 2 * (varList φ).length)) :
    (Finset.univ.filter fun i : Fin R ↦
      reducedTreePred c r φ σ i.val j.val = true).card = c := by
  set cIFF := 2 * r * (3 * φ.length + 2 * (varList φ).length)
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  set b := j.val / (2 * r); set w := j.val % (2 * r)
  have hb_lt : b < totalIFFBlocks φ := Nat.div_lt_of_lt_mul (by rw [← hcIFF_eq]; exact hj_iff)
  have hw_lt : w < 2 * r := Nat.mod_lt _ (by omega)
  have hj_eq : j.val = 2 * r * b + w := (Nat.div_add_mod j.val (2 * r)).symm
  have hown_ex : ∃ vi : ℕ, ∃ _ : vi < (varList φ).length,
      gateBlockStart φ vi ≤ b ∧
      b < gateBlockStart φ vi + varCount φ ((varList φ)[vi]) + 2 := by
    obtain ⟨vi, hvi, t, ht, hdec⟩ := exists_flatMap_idx (varList φ)
      (fun v ↦ varCount φ v + 2) b (by rw [totalIFFBlocks_eq_sum] at hb_lt; exact hb_lt)
    exact ⟨vi, hvi, by rw [gateBlockStart_eq]; omega, by rw [gateBlockStart_eq]; omega⟩
  obtain ⟨vi, hvi, hbs1, hbs2⟩ := hown_ex
  set a := varCount φ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  set bs := gateBlockStart φ vi; set t := b - bs
  have ht_lt : t < a + 2 := by omega
  let u_fill : ℕ := if w % 2 = 0 then (a + 1) + t
    else if t = 0 then 2 * a + 3 else t - 1
  have hu_fill : u_fill < 2 * (a + 2) := by dsimp [u_fill]; split_ifs <;> omega
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ :=
    colCount_iff_core hc hr h3 hN σ hR j hj_iff hvi hbs1 hbs2
  have hbase_lt : iffBaseRow c φ vi + iffGateRowCount c a ≤ R :=
    hR ▸ iffBaseRow_add_le hc h3 hvi
  have hge_band2 : ∀ i : Fin R,
      ¬ (i.val < 4 * c + 9 * φ.length ∨
        (iffBaseRow c φ vi ≤ i.val ∧ i.val < iffBaseRow c φ vi + (a + 4))) →
      reducedTreePred c r φ σ i.val j.val = true →
      4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ i.val := by
    intro i hnot ht
    by_contra hlt
    have hb := reducedTreePred_bounds hc hr h3 hN σ (hR ▸ i.isLt) ht
    by_cases h0 : i.val < 4 * c
    · have := hb.1 h0; dsimp only [cIFF] at hj_iff; omega
    · by_cases h1 : i.val < 4 * c + 9 * φ.length
      · omega
      · have h2b := hb.2.2.1 (by omega) (by omega)
        set s := (i.val - (4 * c + 9 * φ.length)) % 6
        have hs6 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
        rcases hs6 with hs | hs | hs | hs | hs | hs
        · have := h2b.1 hs; dsimp only [cIFF] at hj_iff; omega
        · have := h2b.2.1 hs; dsimp only [cIFF] at hj_iff; omega
        · have := h2b.2.2.1 hs; dsimp only [cIFF] at hj_iff; omega
        · have := h2b.2.2.2.1 hs; dsimp only [cIFF] at hj_iff; omega
        · have := h2b.2.2.2.2.1 hs; dsimp only [cIFF] at hj_iff; omega
        · have := h2b.2.2.2.2.2 hs; dsimp only [cIFF] at hj_iff; omega
  have hbij : (Finset.univ.filter fun i : Fin R ↦
      reducedTreePred c r φ σ i.val j.val = true).card =
      (Finset.univ : Finset (Option (Fin (c - 1)))).card := by
    refine Finset.card_bij
      (fun i hi ↦ if h : i.val < 4 * c + 9 * φ.length ∨
          (iffBaseRow c φ vi ≤ i.val ∧ i.val < iffBaseRow c φ vi + (a + 4)) then none
        else some ⟨(i.val - iffBaseRow c φ vi - (a + 4)) / (2 * (a + 2)), by
          have hmem := (Finset.mem_filter.mp hi).2
          have hge2 := hge_band2 i h hmem
          have hown := band3_tree_owner hc hr h3 σ (hR ▸ i.isLt) hge2 hvi hbs1 hbs2 hmem
          simp only [iffGateRowCount_eq] at hown
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [a] at hown ⊢; omega)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hfill_uniq : ∀ (i : Fin R),
          ¬ (i.val < 4 * c + 9 * φ.length ∨
            (iffBaseRow c φ vi ≤ i.val ∧ i.val < iffBaseRow c φ vi + (a + 4))) →
          reducedTreePred c r φ σ i.val j.val = true →
          i.val = iffBaseRow c φ vi + (a + 4) +
            ((i.val - iffBaseRow c φ vi - (a + 4)) / (2 * (a + 2))) * (2 * (a + 2)) + u_fill := by
        intro i hnot ht
        have hge2 := hge_band2 i hnot ht
        have hown := band3_tree_owner hc hr h3 σ (hR ▸ i.isLt) hge2 hvi hbs1 hbs2 ht
        set s' := i.val - iffBaseRow c φ vi
        have hs'_ge : a + 4 ≤ s' := by omega
        have hi_eq : i.val = iffBaseRow c φ vi + s' := by omega
        rw [reducedTreePred_eq] at ht
        simp only [show ¬ i.val < 4 * c by omega, show ¬ i.val < 4 * c + 9 * φ.length by omega,
          show ¬ i.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length by omega, ↓reduceDIte,
          ↓reduceIte] at ht
        rw [hi_eq, find_iff_owner hvi (by omega), List.getD_eq_getElem _ _ hvi] at ht
        simp only [Nat.add_sub_cancel_left] at ht
        rw [show varCount φ ((varList φ)[vi]) = a from rfl,
          show gateBlockStart φ vi = bs from rfl] at ht
        simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬ s' < a + 2 by omega,
          show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, ↓reduceIte] at ht
        set rem := s' - (a + 4); set K := 2 * (a + 2); set u' := rem % K
        have hu'_lt : u' < K := Nat.mod_lt _ (by omega)
        have hdiv_mod : (rem / K) * K + u' = rem := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod rem K
        have hu'_eq : u' = u_fill := by
          by_cases hu1 : u' < a + 1
          · simp only [hu1, ↓reduceIte, List.any_eq_true, List.mem_range,
              decide_eq_true_eq] at ht
            rcases ht with ⟨w', hw', h⟩
            have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs + (u' + 1)) hw_lt
              (show 2 * w' + 1 < 2 * r by omega) (by rw [← hj_eq, h]; ring)
            dsimp [u_fill]; split_ifs <;> omega
          · simp only [hu1, ↓reduceIte] at ht
            by_cases hu2 : u' < 2 * a + 3
            · simp only [hu2, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq] at ht
              rcases ht with ⟨w', hw', h⟩
              have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs + (u' - (a + 1))) hw_lt
                (show 2 * w' < 2 * r by omega) (by rw [← hj_eq, h]; ring)
              dsimp [u_fill]; split_ifs <;> omega
            · simp only [hu2, ↓reduceIte, List.any_eq_true, List.mem_range,
                decide_eq_true_eq] at ht
              rcases ht with ⟨w', hw', h⟩
              have := mul_add_inj (m := 2 * r) (q₁ := b) (q₂ := bs) hw_lt
                (show 2 * w' + 1 < 2 * r by omega) (by rw [← hj_eq, h]; ring)
              dsimp [u_fill]; split_ifs <;> omega
        omega
      by_cases h1 : i₁.val < 4 * c + 9 * φ.length ∨
          (iffBaseRow c φ vi ≤ i₁.val ∧ i₁.val < iffBaseRow c φ vi + (a + 4)) <;>
        by_cases h2 : i₂.val < 4 * c + 9 * φ.length ∨
          (iffBaseRow c φ vi ≤ i₂.val ∧ i₂.val < iffBaseRow c φ vi + (a + 4))
      · exact (hi₀_uniq i₁ ⟨h1, hi₁⟩).trans (hi₀_uniq i₂ ⟨h2, hi₂⟩).symm
      · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd heq (by simp)
      · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd heq (by simp)
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hd_eq := congrArg Fin.val (Option.some.inj heq); dsimp at hd_eq
        exact Fin.ext ((hfill_uniq i₁ h1 hi₁).trans
          (by rw [hd_eq]; exact (hfill_uniq i₂ h2 hi₂).symm))
    · rintro (⟨⟩ | ⟨d, hd⟩) _
      · have hi01 : i₀.val < 4 * c + 9 * φ.length ∨
            (iffBaseRow c φ vi ≤ i₀.val ∧ i₀.val < iffBaseRow c φ vi + (a + 4)) := hi₀.1
        refine ⟨i₀, by simp [hi₀.2], by simp only [hi01, ↓reduceDIte]⟩
      · have hdm : d * (2 * (a + 2)) + u_fill < (c - 1) * (2 * (a + 2)) := by
          calc d * (2 * (a + 2)) + u_fill < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
            _ = (d + 1) * (2 * (a + 2)) := by ring
            _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
        have hi_lt : iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill < R := by
          simp only [iffGateRowCount_eq] at hbase_lt; omega
        refine ⟨⟨iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill, hi_lt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [reducedTreePred_eq]
          have hge_b : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ iffBaseRow c φ vi := by
            simp only [iffBaseRow_eq]; omega
          simp only [show ¬ iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill < 4 * c by
              omega,
            show ¬ iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill <
              4 * c + 9 * φ.length by omega,
            show ¬ iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill <
              4 * c + 9 * φ.length + 6 * (c - 1) * φ.length by omega, ↓reduceDIte, ↓reduceIte]
          rw [show iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill =
              iffBaseRow c φ vi + ((a + 4) + d * (2 * (a + 2)) + u_fill) by omega,
            find_iff_owner hvi (by simp only [iffGateRowCount_eq]; dsimp only [a] at hdm ⊢; omega),
            List.getD_eq_getElem _ _ hvi]
          set s' := (a + 4) + d * (2 * (a + 2)) + u_fill
          simp only [Nat.add_sub_cancel_left]
          rw [show varCount φ ((varList φ)[vi]) = a from rfl,
            show gateBlockStart φ vi = bs from rfl]
          simp only [show s' ≠ 0 by omega, show s' ≠ 1 by omega, show ¬ s' < a + 2 by omega,
            show s' ≠ a + 2 by omega, show s' ≠ a + 3 by omega, ↓reduceIte]
          have hmod : (s' - (a + 4)) % (2 * (a + 2)) = u_fill := by
            rw [show s' - (a + 4) = d * (2 * (a + 2)) + u_fill by omega,
              Nat.mul_comm d _, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_fill]
          rw [hmod]
          have hstep_b : 2 * r * b = 2 * r * bs + 2 * r * t := by
            rw [show 2 * r * bs + 2 * r * t = 2 * r * (bs + t) by ring, show bs + t = b by omega]
          by_cases hw0 : w % 2 = 0
          · have huf : u_fill = a + 1 + t := by dsimp [u_fill]; simp [hw0]
            rw [huf]
            simp only [show ¬ a + 1 + t < a + 1 by omega, show a + 1 + t < 2 * a + 3 by omega,
              ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq]
            refine ⟨w / 2, by omega, ?_⟩
            rw [hj_eq, hstep_b, show a + 1 + t - (a + 1) = t by omega]; omega
          · by_cases ht0 : t = 0
            · have huf : u_fill = 2 * a + 3 := by dsimp [u_fill]; simp [hw0, ht0]
              rw [huf]
              simp only [show ¬ 2 * a + 3 < a + 1 by omega, show ¬ 2 * a + 3 < 2 * a + 3 by omega,
                ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq]
              exact ⟨w / 2, by omega, by rw [hj_eq, hstep_b, ht0]; omega⟩
            · have huf : u_fill = t - 1 := by dsimp [u_fill]; simp [hw0, ht0]
              rw [huf]
              simp only [show t - 1 < a + 1 by omega, ↓reduceIte, List.any_eq_true,
                List.mem_range, decide_eq_true_eq]
              refine ⟨w / 2, by omega, ?_⟩
              rw [hj_eq, hstep_b, show t - 1 + 1 = t by omega]; omega
        · have hnot : ¬ (iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill <
              4 * c + 9 * φ.length ∨
              (iffBaseRow c φ vi ≤ iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill ∧
                iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill <
                  iffBaseRow c φ vi + (a + 4))) := by
            have : 4 * c + 9 * φ.length ≤ iffBaseRow c φ vi := by simp only [iffBaseRow_eq]; omega
            omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp
          rw [show iffBaseRow c φ vi + (a + 4) + d * (2 * (a + 2)) + u_fill -
              iffBaseRow c φ vi - (a + 4) = d * (2 * (a + 2)) + u_fill by omega,
            Nat.mul_comm d _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu_fill, add_zero]
  rw [hbij, Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega

/-- Every column `j` of `buildNonemptyReduced c r φ` contains exactly `c` trees under
`reducedTreePred c r φ σ`. -/
lemma reducedTreePred_colCount {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length) (σ : ℕ → Bool) :
    let N := φ.length; let M := (varList φ).length
    let R := 4 * c * (3 * N + M + 1); let C := 4 * r * (3 * N + M + 1)
    let T : Finset (Square R C) :=
      Finset.univ.filter fun p ↦ reducedTreePred c r φ σ p.1.val p.2.val = true
    ∀ j : Fin C, (T.filter fun p ↦ p.2 = j).card = c := by
  dsimp only
  intro j
  have hfilt_card :
      ((Finset.univ.filter fun p : Square (4 * c * (3 * φ.length + (varList φ).length + 1))
          (4 * r * (3 * φ.length + (varList φ).length + 1)) ↦
          reducedTreePred c r φ σ p.1.val p.2.val = true).filter fun p ↦ p.2 = j).card =
      (Finset.univ.filter fun i : Fin (4 * c * (3 * φ.length + (varList φ).length + 1)) ↦
        reducedTreePred c r φ σ i.val j.val = true).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2 ▸ hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨(i, j), by simp [hi], rfl⟩
  rw [hfilt_card]
  by_cases hj_c0 : 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length ≤ j.val
  · exact colCount_shuriken hc hr h3 hN σ rfl rfl j hj_c0
  · by_cases hj_iff : 2 * r * (3 * φ.length + 2 * (varList φ).length) ≤ j.val
    · exact colCount_gray hc hr h3 hN σ rfl rfl j hj_iff (by omega)
    · exact colCount_iff hc hr h3 hN σ rfl j (by omega)

end Papers.arxiv_2411_02251
