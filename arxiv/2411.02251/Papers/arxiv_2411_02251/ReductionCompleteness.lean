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

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import Papers.arxiv_2411_02251.ReductionTreeCounts

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Completeness of the $(c, r)$-Tree Parks Reduction

Proves the forward (completeness) direction of the Karp reduction from `ExactThreeSAT` to
contiguous $(c, r)$-tree Parks (Sections 5–6 of `arXiv:2411.02251`).

## Main results

- `Papers.arxiv_2411_02251.reduceExactThreeSAT_complete`: if `φ ∈ ExactThreeSAT`, then
  `reduceExactThreeSAT c r φ ∈ contiguousParksLanguage c r`.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL Cslib.Complexity

private lemma inBlock_of_inTooth {r b j : ℕ} {odd : Bool}
    (ht : inTooth r b odd j = true) : inBlock r b j = true := by
  simp only [inTooth_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
  rcases ht with ⟨u, hu, h⟩
  have hmul : 2 * r * (b + 1) = 2 * r * b + 2 * r := by ring
  simp only [inBlock_eq, decide_eq_true_eq]
  split_ifs at h <;> omega

private lemma reducedTreePred_band3_eq {c r : ℕ} {φ : CNF ℕ} {σ : ℕ → Bool}
    {vi s j : ℕ} (hvi : vi < (varList φ).length)
    (hs : s < iffGateRowCount c (varCount φ ((varList φ)[vi]))) :
    reducedTreePred c r φ σ (iffBaseRow c φ vi + s) j =
      (let a := varCount φ ((varList φ)[vi])
       let gcol := 2 * r * gateBlockStart φ vi
       let val := σ ((varList φ)[vi])
       if s = 0 then
         if val then
           decide (j = gcol + (2 * r - 1)) ||
             (List.range (r - 1)).any fun u ↦ decide (j = gcol + 2 * r * (a + 1) + 2 * u + 1)
         else
           (List.range r).any fun u ↦ decide (j = gcol + 2 * r * (a + 1) + 2 * u)
       else if s = 1 then
         if val then
           ((List.range (r - 1)).any fun u ↦ decide (j = gcol + 2 * u + 1)) ||
             decide (j = gcol + 2 * r * (a + 2) - 1)
         else
           (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)
       else if s < a + 2 then
         (List.range r).any fun u ↦
           decide (j = gcol + 2 * r * (s - 1) + 2 * u + if val then 0 else 1)
       else if s = a + 2 then
         (List.range r).any fun u ↦
           decide (j = gcol + 2 * r * (a + 1) + 2 * u + if val then 0 else 1)
       else if s = a + 3 then
         (List.range r).any fun u ↦ decide (j = gcol + 2 * u)
       else
         let t := s - (a + 4)
         let rem := t % (2 * (a + 2))
         if rem < a + 1 then
           (List.range r).any fun u ↦ decide (j = gcol + 2 * r * (rem + 1) + 2 * u + 1)
         else if rem < 2 * a + 3 then
           let k := rem - (a + 1)
           (List.range r).any fun u ↦ decide (j = gcol + 2 * r * k + 2 * u)
         else
           (List.range r).any fun u ↦ decide (j = gcol + 2 * u + 1)) := by
  have hge_b : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ iffBaseRow c φ vi := by
    simp only [iffBaseRow_eq]; omega
  rw [reducedTreePred_eq]
  simp only [show ¬ iffBaseRow c φ vi + s < 4 * c by omega,
    show ¬ iffBaseRow c φ vi + s < 4 * c + 9 * φ.length by omega,
    show ¬ iffBaseRow c φ vi + s < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length by omega,
    ↓reduceDIte, ↓reduceIte]
  rw [find_iff_owner hvi hs, List.getD_eq_getElem _ _ hvi]
  simp only [Nat.add_sub_cancel_left]

private lemma parkOf_tree_band1 {c r : ℕ} {φ : CNF ℕ} {σ : ℕ → Bool}
    (hc : 0 < c) (hr : 0 < r) (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    (hsat : φ.eval σ = true)
    {i j : ℕ} (hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (h1 : 4 * c ≤ i) (h2 : i < 4 * c + 9 * φ.length)
    (ht : reducedTreePred c r φ σ i j = true) :
    let q := (i - 4 * c) / 9
    let s := (i - 4 * c) % 9
    ((reducedRows c r φ).getD i []).getD j 0 =
      4 * c + 9 * q +
        (if s = 0 then 0 else if s = 3 then 1 else if s = 6 then 2
         else if s = 1 then 3 else if s = 2 then 4 else if s = 4 then 5
         else if s = 5 then 6 else if s = 7 then 7 else 8) := by
  have hb := reducedTreePred_bounds hc hr h3 hN σ hi ht
  set q := (i - 4 * c) / 9
  set s := (i - 4 * c) % 9
  have hq : q < φ.length := by omega
  have hs : s < 9 := by omega
  have hpi : i = 4 * c + 9 * q + s := by omega
  have hspec := clauseSpec_bounds h3 hq
  have hcIFF_eq :
      2 * r * (3 * φ.length + 2 * (varList φ).length) = 2 * r * totalIFFBlocks φ := by
    rw [totalIFFBlocks_eq h3]
  have hmul_b1 : 2 * r * ((clauseSpec φ q).2.1.1 + 1) ≤
      2 * r * (3 * φ.length + 2 * (varList φ).length) := by
    rw [hcIFF_eq]; exact Nat.mul_le_mul_left (2 * r) (by omega)
  have hmul_b2 : 2 * r * ((clauseSpec φ q).2.2.1 + 1) ≤
      2 * r * (3 * φ.length + 2 * (varList φ).length) := by
    rw [hcIFF_eq]; exact Nat.mul_le_mul_left (2 * r) (by omega)
  rw [hpi, reducedRows_band1 φ hq hs]
  rw [reducedTreePred_eq] at ht
  simp only [show ¬ i < 4 * c by omega, h2, ↓reduceDIte, ↓reduceIte] at ht
  have htb := hb.2.1 h1 h2
  dsimp only at htb
  have hs9 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
      s = 8 := by omega
  rcases hs9 with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq
  · -- `s = 0` (`Yellow`)
    simp only [hs_eq, ↓reduceIte, buildORGateRows_eq, getD_zero, getD_map_range _ hj]
    simp only [show (i - 4 * c) % 9 = 0 from hs_eq] at ht
    set b0 := (clauseSpec φ q).1.1
    set b1 := (clauseSpec φ q).2.1.1; set p1 := (clauseSpec φ q).2.1.2
    set b2 := (clauseSpec φ q).2.2.1; set p2 := (clauseSpec φ q).2.2.2
    set t1 := decide (blockVal φ σ b1 = p1); set t2 := decide (blockVal φ σ b2 = p2)
    split_ifs with hc'
    · omega
    · exfalso
      rw [Bool.or_eq_true] at hc'
      by_cases ht2 : t2 = true
      · have hcb : orChoiceBlock b0 b1 b2 t1 t2 0 = b0 := by simp [orChoiceBlock_eq, ht2]
        rw [hcb] at ht
        exact hc' (Or.inl (inBlock_of_inTooth ht))
      · by_cases ht1 : t1 = true
        · have hcb : orChoiceBlock b0 b1 b2 t1 t2 0 = b0 := by simp [orChoiceBlock_eq, ht2, ht1]
          rw [hcb] at ht
          exact hc' (Or.inl (inBlock_of_inTooth ht))
        · have hcb : orChoiceBlock b0 b1 b2 t1 t2 0 = b1 := by simp [orChoiceBlock_eq, ht2, ht1]
          have hbv : blockVal φ σ b1 = !p1 := by
            have hne1 : blockVal φ σ b1 ≠ p1 := by simpa [t1] using ht1
            cases hbv1 : blockVal φ σ b1 <;> cases hp1 : p1 <;> simp [hbv1, hp1] at hne1 ⊢
          rw [hcb, hbv] at ht
          exact hc' (Or.inr ht)
  · simp only [hs_eq, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 3 by omega,
      show (1 : ℕ) ≠ 6 by omega, ↓reduceIte, buildORGateRows_eq, getD_succ, getD_zero,
      getD_map_range _ hj, decide_eq_true_eq]
    have htb1 := htb.2.1 hs_eq
    split_ifs <;> omega
  · simp only [hs_eq, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 3 by omega,
      show (2 : ℕ) ≠ 6 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, buildORGateRows_eq,
      getD_succ, getD_zero, getD_map_range _ hj, decide_eq_true_eq]
    have htb2 := htb.2.2.1 hs_eq
    split_ifs <;> omega
  · -- `s = 3` (`Brown`)
    simp only [hs_eq, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, buildORGateRows_eq,
      getD_succ, getD_zero, getD_map_range _ hj]
    simp only [show (i - 4 * c) % 9 = 3 from hs_eq] at ht
    set b0 := (clauseSpec φ q).1.1
    set b1 := (clauseSpec φ q).2.1.1; set p1 := (clauseSpec φ q).2.1.2
    set b2 := (clauseSpec φ q).2.2.1; set p2 := (clauseSpec φ q).2.2.2
    set t1 := decide (blockVal φ σ b1 = p1); set t2 := decide (blockVal φ σ b2 = p2)
    split_ifs with hc'
    · omega
    · exfalso
      rw [Bool.or_eq_true] at hc'
      by_cases ht2 : t2 = true
      · have hcb : orChoiceBlock b0 b1 b2 t1 t2 3 = b1 := by simp [orChoiceBlock_eq, ht2]
        rw [hcb] at ht
        exact hc' (Or.inl (inBlock_of_inTooth ht))
      · have hcb : orChoiceBlock b0 b1 b2 t1 t2 3 = b2 := by
          by_cases ht1 : t1 = true <;> simp [orChoiceBlock_eq, ht2, ht1]
        have hbv : blockVal φ σ b2 = !p2 := by
          have hne2 : blockVal φ σ b2 ≠ p2 := by simpa [t2] using ht2
          cases hbv2 : blockVal φ σ b2 <;> cases hp2 : p2 <;> simp [hbv2, hp2] at hne2 ⊢
        rw [hcb, hbv] at ht
        exact hc' (Or.inr ht)
  · simp only [hs_eq, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 3 by omega,
      show (4 : ℕ) ≠ 6 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
      ↓reduceIte, buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj, decide_eq_true_eq]
    have htb4 := htb.2.2.2.1 hs_eq
    split_ifs; all_goals omega
  · simp only [hs_eq, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 3 by omega,
      show (5 : ℕ) ≠ 6 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega,
      show (5 : ℕ) ≠ 4 by omega, ↓reduceIte, buildORGateRows_eq, getD_succ, getD_zero,
      getD_map_range _ hj, decide_eq_true_eq]
    have htb5 := htb.2.2.2.2.1 hs_eq
    split_ifs; omega
  · -- `s = 6` (`Red`) — uses `hsat`!
    simp only [hs_eq, show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 3 by omega, ↓reduceIte,
      buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj]
    simp only [show (i - 4 * c) % 9 = 6 from hs_eq] at ht
    set b0 := (clauseSpec φ q).1.1; set p0 := (clauseSpec φ q).1.2
    set b1 := (clauseSpec φ q).2.1.1; set p1 := (clauseSpec φ q).2.1.2
    set b2 := (clauseSpec φ q).2.2.1; set p2 := (clauseSpec φ q).2.2.2
    set t1 := decide (blockVal φ σ b1 = p1); set t2 := decide (blockVal φ σ b2 = p2)
    split_ifs with hc'
    · omega
    · exfalso
      rw [Bool.or_eq_true, Bool.or_eq_true] at hc'
      by_cases ht2 : t2 = true
      · have hcb : orChoiceBlock b0 b1 b2 t1 t2 6 = b2 := by simp [orChoiceBlock_eq, ht2]
        have hbv : blockVal φ σ b2 = p2 := by simpa [t2] using ht2
        rw [hcb, hbv] at ht; exact hc' (Or.inr ht)
      · by_cases ht1 : t1 = true
        · have hcb : orChoiceBlock b0 b1 b2 t1 t2 6 = b1 := by simp [orChoiceBlock_eq, ht2, ht1]
          have hbv : blockVal φ σ b1 = p1 := by simpa [t1] using ht1
          rw [hcb, hbv] at ht; exact hc' (Or.inl (Or.inr ht))
        · have hcb : orChoiceBlock b0 b1 b2 t1 t2 6 = b0 := by simp [orChoiceBlock_eq, ht2, ht1]
          have ht0 : blockVal φ σ b0 = p0 := by
            have hcl_mem : φ[q] ∈ φ := List.getElem_mem hq
            have hsat_q := List.all_eq_true.mp
              (by simpa [CNF.eval, List.all_eq_true] using hsat) φ[q] hcl_mem
            simp only [Clause.eval, List.any_eq_true] at hsat_q
            rcases hsat_q with ⟨l, hl_mem, hl_sat⟩
            obtain ⟨t_l, ht_l, hl_eq⟩ := List.mem_iff_getElem.mp hl_mem
            have hlen_q : φ[q].length = 3 := h3 φ[q] hcl_mem
            have ht_l3 : t_l < 3 := by omega
            have hget_l : (φ.getD q []).getD t_l (0, false) = l := by
              rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ (by omega)]; exact hl_eq
            have hbv_l : blockVal φ σ (occBlock φ q t_l) = l.2 := by
              rw [blockVal_occBlock h3 σ hq ht_l3, hget_l]
              simpa [Literal.eval] using hl_sat
            have hspec_l : (occBlock φ q t_l, l.2) = (clauseSpec φ q).1 ∨
                (occBlock φ q t_l, l.2) = (clauseSpec φ q).2.1 ∨
                (occBlock φ q t_l, l.2) = (clauseSpec φ q).2.2 := by
              rw [clauseSpec_mem_iff]
              have h3c : t_l = 0 ∨ t_l = 1 ∨ t_l = 2 := by omega
              rcases h3c with rfl | rfl | rfl
              · left; rw [hget_l]
              · right; left; rw [hget_l]
              · right; right; rw [hget_l]
            rcases hspec_l with hm | hm | hm
            · have h1' := congrArg Prod.fst hm; have h2' := congrArg Prod.snd hm
              dsimp only [b0, p0]; rw [← h1', ← h2']; exact hbv_l
            · exfalso; apply ht1
              have h1' := congrArg Prod.fst hm; have h2' := congrArg Prod.snd hm
              simp only [t1, decide_eq_true_eq]
              dsimp only [b1, p1]; rw [← h1', ← h2']; exact hbv_l
            · exfalso; apply ht2
              have h1' := congrArg Prod.fst hm; have h2' := congrArg Prod.snd hm
              simp only [t2, decide_eq_true_eq]
              dsimp only [b2, p2]; rw [← h1', ← h2']; exact hbv_l
          rw [hcb, ht0] at ht; exact hc' (Or.inl (Or.inl ht))
  · simp only [hs_eq, show (7 : ℕ) ≠ 0 by omega, show (7 : ℕ) ≠ 3 by omega,
      show (7 : ℕ) ≠ 6 by omega, show (7 : ℕ) ≠ 1 by omega, show (7 : ℕ) ≠ 2 by omega,
      show (7 : ℕ) ≠ 4 by omega, show (7 : ℕ) ≠ 5 by omega, ↓reduceIte, buildORGateRows_eq,
      getD_succ, getD_zero, getD_map_range _ hj, decide_eq_true_eq]
    have htb7 := htb.2.2.2.2.2.1 hs_eq
    split_ifs <;> omega
  · simp only [hs_eq, show (8 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 3 by omega,
      show (8 : ℕ) ≠ 6 by omega, show (8 : ℕ) ≠ 1 by omega, show (8 : ℕ) ≠ 2 by omega,
      show (8 : ℕ) ≠ 4 by omega, show (8 : ℕ) ≠ 5 by omega, show (8 : ℕ) ≠ 7 by omega,
      ↓reduceIte, buildORGateRows_eq, getD_succ, getD_zero, getD_map_range _ hj, decide_eq_true_eq]
    have htb8 := htb.2.2.2.2.2.2 hs_eq
    split_ifs; omega

private lemma parkOf_tree_band2 {c r : ℕ} {φ : CNF ℕ} {σ : ℕ → Bool}
    (hc : 0 < c) (hr : 0 < r) (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    {i j : ℕ} (hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (h1 : 4 * c + 9 * φ.length ≤ i)
    (h2 : i < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length)
    (ht : reducedTreePred c r φ σ i j = true) :
    ((reducedRows c r φ).getD i []).getD j 0 = i := by
  have hb := reducedTreePred_bounds hc hr h3 hN σ hi ht
  set t := i - (4 * c + 9 * φ.length)
  set dq := t / 6; set s := t % 6
  let d := dq / φ.length; let q := dq % φ.length
  have hdq : dq < (c - 1) * φ.length := by
    have ht_lt : t < 6 * ((c - 1) * φ.length) := by rw [← Nat.mul_assoc]; omega
    exact Nat.div_lt_of_lt_mul ht_lt
  have hd : d < c - 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm φ.length (c - 1)]; exact hdq)
  have hq : q < φ.length := Nat.mod_lt _ hN
  have hs : s < 6 := by omega
  have hdq_eq : d * φ.length + q = dq := by
    have := Nat.div_add_mod dq φ.length; rw [Nat.mul_comm] at this; exact this
  have hpi : i = 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s := by
    rw [hdq_eq]; omega
  rw [hpi, reducedRows_band2 φ hd hq hs]
  have htb := hb.2.2.1 h1 h2
  dsimp only at htb
  have hs6 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs6 with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq | hs_eq
  · have htb0 := htb.1 hs_eq
    simp only [hs_eq, buildGrayFillerRows_eq, getD_zero, getD_map_range _ hj, decide_eq_true_eq]
    split_ifs <;> omega
  · have htb1 := htb.2.1 hs_eq
    simp only [hs_eq, buildGrayFillerRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq]
    split_ifs <;> omega
  · have htb2 := htb.2.2.1 hs_eq
    rw [Nat.add_sub_assoc (by omega : 1 ≤ 2 * r)] at htb2
    simp only [hs_eq, buildGrayFillerRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq]
    split_ifs <;> omega
  · have htb3 := htb.2.2.2.1 hs_eq
    have h4r : 4 * r - 1 = 2 * r + (2 * r - 1) := by omega
    rw [Nat.add_sub_assoc (by omega : 1 ≤ 4 * r), h4r, ← Nat.add_assoc] at htb3
    simp only [hs_eq, buildGrayFillerRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq]
    split_ifs <;> omega
  · have htb4 := htb.2.2.2.2.1 hs_eq
    have h6r : 6 * r - 1 = 4 * r + (2 * r - 1) := by omega
    rw [Nat.add_sub_assoc (by omega : 1 ≤ 6 * r), h6r, ← Nat.add_assoc] at htb4
    simp only [hs_eq, buildGrayFillerRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq]
    split_ifs <;> omega
  · have htb5 := htb.2.2.2.2.2 hs_eq
    simp only [hs_eq, buildGrayFillerRows_eq, getD_succ, getD_zero, getD_map_range _ hj,
      decide_eq_true_eq]
    split_ifs <;> omega

private lemma parkOf_tree_band3_ge2 {c r : ℕ} {φ : CNF ℕ} {σ : ℕ → Bool}
    {vi s j : ℕ} (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hvi : vi < (varList φ).length)
    (hs : s < iffGateRowCount c (varCount φ ((varList φ)[vi])))
    (hs2 : 2 ≤ s)
    (ht : reducedTreePred c r φ σ (iffBaseRow c φ vi + s) j = true) :
    ((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0 = iffBaseRow c φ vi + s := by
  rw [reducedRows_band3 φ hvi hs, buildIFFGateRows_getD hs]
  rw [reducedTreePred_band3_eq hvi hs] at ht
  set a := varCount φ ((varList φ)[vi])
  set gcol := 2 * r * gateBlockStart φ vi
  have hs0 : s ≠ 0 := by omega
  have hs1 : s ≠ 1 := by omega
  simp only [hs0, hs1, ↓reduceIte] at ht ⊢
  by_cases hsa2 : s < a + 2
  · simp only [hsa2, ↓reduceIte] at ht ⊢
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
    rcases ht with ⟨w, hw, h⟩
    rw [getD_map_range _ hj]
    simp only [decide_eq_true_eq]
    dsimp only [a, gcol] at h ⊢
    have hmul : 2 * r * (s - 2 + 1) = 2 * r * (s - 1) := by congr 1; omega
    have hmul2 : 2 * r * (s - 2 + 2) = 2 * r * (s - 1) + 2 * r := by
      have : s - 2 + 2 = s - 1 + 1 := by omega
      rw [this]; ring
    have hmul3 : 2 * r * s = 2 * r * (s - 1) + 2 * r := by
      have : s = s - 1 + 1 := by omega
      conv_lhs => rw [this]
      ring
    split_ifs at h ⊢ <;> omega
  · simp only [hsa2, ↓reduceIte] at ht ⊢
    by_cases hse2 : s = a + 2
    · simp only [hse2, ↓reduceIte] at ht ⊢
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
      rcases ht with ⟨w, hw, h⟩
      rw [getD_map_range _ hj]
      simp only [decide_eq_true_eq]
      dsimp only [a, gcol] at h ⊢
      have hmul : 2 * r * (varCount φ ((varList φ)[vi]) + 2) =
          2 * r * (varCount φ ((varList φ)[vi]) + 1) + 2 * r := by ring
      split_ifs at h ⊢ <;> omega
    · simp only [hse2, ↓reduceIte] at ht ⊢
      by_cases hse3 : s = a + 3
      · simp only [hse3, ↓reduceIte] at ht ⊢
        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
        rcases ht with ⟨w, hw, h⟩
        rw [getD_map_range _ hj]
        simp only [decide_eq_true_eq]
        dsimp only [a, gcol] at h ⊢
        split_ifs <;> omega
      · simp only [hse3, ↓reduceIte] at ht ⊢
        set d := (s - (a + 4)) / (2 * (a + 2))
        set rem := (s - (a + 4)) % (2 * (a + 2))
        have hdiv : d * (2 * (a + 2)) + rem = s - (a + 4) := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        by_cases hrem1 : rem < a + 1
        · simp only [hrem1, ↓reduceIte] at ht ⊢
          simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
          rcases ht with ⟨w, hw, h⟩
          rw [getD_map_range _ hj]
          simp only [decide_eq_true_eq]
          dsimp only [a, gcol, d, rem] at *
          have hmul : 2 * r * ((s - (varCount φ ((varList φ)[vi]) + 4)) %
              (2 * (varCount φ ((varList φ)[vi]) + 2)) + 2) =
              2 * r * ((s - (varCount φ ((varList φ)[vi]) + 4)) %
                (2 * (varCount φ ((varList φ)[vi]) + 2)) + 1) + 2 * r := by ring
          split_ifs <;> omega
        · simp only [hrem1, ↓reduceIte] at ht ⊢
          by_cases hrem2 : rem < 2 * a + 3
          · simp only [hrem2, ↓reduceIte] at ht ⊢
            simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
            rcases ht with ⟨w, hw, h⟩
            rw [getD_map_range _ hj]
            simp only [decide_eq_true_eq]
            have hrem_lt : rem < 2 * (a + 2) := Nat.mod_lt _ (by omega)
            dsimp only [a, gcol, d, rem] at *
            split_ifs <;> omega
          · simp only [hrem2, ↓reduceIte] at ht ⊢
            simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht
            rcases ht with ⟨w, hw, h⟩
            rw [getD_map_range _ hj]
            simp only [decide_eq_true_eq]
            have hrem_lt : rem < 2 * (a + 2) := Nat.mod_lt _ (by omega)
            dsimp only [a, gcol, d, rem] at *
            split_ifs <;> omega

private lemma parkOf_tree_core01 {c r : ℕ} {φ : CNF ℕ} {σ : ℕ → Bool}
    (hc : 0 < c) (hr : 0 < r) {vi s j : ℕ}
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hvi : vi < (varList φ).length) (hs : s < 2)
    (ht : reducedTreePred c r φ σ (iffBaseRow c φ vi + s) j = true) :
    let a := varCount φ ((varList φ)[vi])
    let gcol := 2 * r * gateBlockStart φ vi
    let val := σ ((varList φ)[vi])
    if val then
      (((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0 = iffBaseRow c φ vi ↔
        (s = 0 ∧ j = gcol + (2 * r - 1)) ∨
        (s = 1 ∧ ∃ u < r - 1, j = gcol + 2 * u + 1)) ∧
      (((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0 = iffBaseRow c φ vi + 1 ↔
        (s = 0 ∧ ∃ u < r - 1, j = gcol + 2 * r * (a + 1) + 2 * u + 1) ∨
        (s = 1 ∧ j = gcol + 2 * r * (a + 2) - 1))
    else
      (((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0 = iffBaseRow c φ vi ↔
        s = 1) ∧
      (((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0 = iffBaseRow c φ vi + 1 ↔
        s = 0) := by
  set a := varCount φ ((varList φ)[vi])
  set gcol := 2 * r * gateBlockStart φ vi
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  have hbase_pos : 0 < iffBaseRow c φ vi := by simp only [iffBaseRow_eq]; omega
  have hmul : 2 * r * (a + 2) = 2 * r * (a + 1) + 2 * r := by ring
  have ha_mul : 2 * r ≤ 2 * r * (a + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hs_lt : s < iffGateRowCount c a := by simp only [iffGateRowCount_eq]; omega
  rw [reducedRows_band3 φ hvi hs_lt, buildIFFGateRows_getD hs_lt]
  rw [reducedTreePred_band3_eq hvi hs_lt] at ht
  cases hval : σ ((varList φ)[vi])
  · simp only [hval, ↓reduceIte, Bool.false_eq_true] at ht ⊢
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq] at ht ⊢
      rw [getD_map_range _ hj]
      rcases ht with ⟨u, hu, heq⟩
      dsimp only [a, gcol] at *
      have hne : ¬ j = 2 * r * gateBlockStart φ vi + (2 * r - 1) := by omega
      have hin :
          2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 1) ≤ j ∧
          j < 2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 2) := by
        omega
      simp only [hne, hin, and_self, ↓reduceIte]
      exact ⟨⟨fun h ↦ by omega, fun h ↦ by cases h⟩, trivial⟩
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, List.any_eq_true, List.mem_range,
        decide_eq_true_eq] at ht ⊢
      rw [getD_map_range _ hj]
      rcases ht with ⟨u, hu, heq⟩
      dsimp only [a, gcol] at *
      have hin : 2 * r * gateBlockStart φ vi + 1 ≤ j ∧
          j < 2 * r * gateBlockStart φ vi + 2 * r := by omega
      simp only [hin, and_self, ↓reduceIte]
      exact ⟨trivial, ⟨fun h ↦ by omega, fun h ↦ by cases h⟩⟩
  · simp only [hval, ↓reduceIte] at ht ⊢
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range] at ht ⊢
      rw [getD_map_range _ hj]
      dsimp only [a, gcol] at *
      rcases ht with heq | ⟨u, hu, heq⟩
      · simp only [heq, ↓reduceIte]
        refine ⟨⟨fun _ ↦ Or.inl ⟨trivial, trivial⟩, fun _ ↦ trivial⟩,
          ⟨fun h ↦ by omega, fun h ↦ by
            rcases h with ⟨_, u', hu', h'⟩ | ⟨h', _⟩ <;> omega⟩⟩
      · have hne : ¬ j = 2 * r * gateBlockStart φ vi + (2 * r - 1) := by omega
        have hin :
            2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 1) ≤ j ∧
            j < 2 * r * gateBlockStart φ vi + 2 * r * (varCount φ ((varList φ)[vi]) + 2) := by
          omega
        simp only [hne, hin, and_self, ↓reduceIte]
        refine ⟨⟨fun h ↦ by omega, fun h ↦ by
            rcases h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact h'.elim
            · omega⟩,
          ⟨fun _ ↦ Or.inl ⟨trivial, u, hu, heq⟩, fun _ ↦ trivial⟩⟩
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range] at ht ⊢
      rw [getD_map_range _ hj]
      dsimp only [a, gcol] at *
      rcases ht with ⟨u, hu, heq⟩ | heq
      · have hin : 2 * r * gateBlockStart φ vi + 1 ≤ j ∧
            j < 2 * r * gateBlockStart φ vi + 2 * r := by omega
        simp only [hin, and_self, ↓reduceIte]
        refine ⟨⟨fun _ ↦ Or.inr ⟨trivial, u, hu, heq⟩, fun _ ↦ trivial⟩,
          ⟨fun h ↦ by omega, fun h ↦ by
            rcases h with ⟨h', _⟩ | ⟨_, h'⟩ <;> omega⟩⟩
      · have hne : ¬ (2 * r * gateBlockStart φ vi + 1 ≤ j ∧
            j < 2 * r * gateBlockStart φ vi + 2 * r) := by omega
        simp only [hne, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        refine ⟨⟨fun h ↦ by omega, fun h ↦ by
            rcases h with ⟨h', _⟩ | ⟨_, u', hu', h'⟩ <;> omega⟩,
          ⟨fun _ ↦ Or.inr ⟨trivial, trivial⟩, fun _ ↦ trivial⟩⟩

private lemma parkOf_tree_core01_range {c r : ℕ} {φ : CNF ℕ} {σ : ℕ → Bool}
    (hc : 0 < c) (hr : 0 < r) {vi s j : ℕ}
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hvi : vi < (varList φ).length) (hs : s < 2)
    (ht : reducedTreePred c r φ σ (iffBaseRow c φ vi + s) j = true) :
    ((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0 = iffBaseRow c φ vi ∨
    ((reducedRows c r φ).getD (iffBaseRow c φ vi + s) []).getD j 0 = iffBaseRow c φ vi + 1 := by
  have hc01 := parkOf_tree_core01 hc hr hj hvi hs ht
  cases hval : σ ((varList φ)[vi])
  · simp only [hval, ↓reduceIte, Bool.false_eq_true] at hc01
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact Or.inr (hc01.2.mpr rfl)
    · exact Or.inl (hc01.1.mpr rfl)
  · simp only [hval, ↓reduceIte] at hc01
    have ha_pos : 0 < varCount φ ((varList φ)[vi]) := varCount_pos_of_mem (List.getElem_mem hvi)
    have hs_lt : s < iffGateRowCount c (varCount φ ((varList φ)[vi])) := by
      simp only [iffGateRowCount_eq]; omega
    rw [reducedTreePred_band3_eq hvi hs_lt] at ht
    simp only [hval, ↓reduceIte] at ht
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range] at ht
      rcases ht with h | ⟨u, hu, h⟩
      · exact Or.inl (hc01.1.mpr (Or.inl ⟨rfl, h⟩))
      · exact Or.inr (hc01.2.mpr (Or.inl ⟨rfl, u, hu, h⟩))
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range] at ht
      rcases ht with ⟨u, hu, h⟩ | h
      · exact Or.inl (hc01.1.mpr (Or.inr ⟨rfl, u, hu, h⟩))
      · exact Or.inr (hc01.2.mpr (Or.inr ⟨rfl, h⟩))

private lemma orPark_inv {sk sp : ℕ} (hsp : sp < 9)
    (h : sk = if sp = 0 then 0 else if sp = 3 then 1 else if sp = 6 then 2
         else if sp = 1 then 3 else if sp = 2 then 4 else if sp = 4 then 5
         else if sp = 5 then 6 else if sp = 7 then 7 else 8) :
    sp = if sk = 0 then 0 else if sk = 1 then 3 else if sk = 2 then 6
         else if sk = 3 then 1 else if sk = 4 then 2 else if sk = 5 then 4
         else if sk = 6 then 5 else if sk = 7 then 7 else 8 := by
  have hs9 : sp = 0 ∨ sp = 1 ∨ sp = 2 ∨ sp = 3 ∨ sp = 4 ∨ sp = 5 ∨ sp = 6 ∨ sp = 7 ∨
      sp = 8 := by omega
  rcases hs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.reduceEqDiff, ↓reduceIte] at h; rw [h]; decide)

private lemma orPark_div_mod {c k p1 : ℕ} (hk0 : 4 * c ≤ k)
    (h : k = 4 * c + 9 * ((p1 - 4 * c) / 9) +
      (if (p1 - 4 * c) % 9 = 0 then 0 else if (p1 - 4 * c) % 9 = 3 then 1
       else if (p1 - 4 * c) % 9 = 6 then 2 else if (p1 - 4 * c) % 9 = 1 then 3
       else if (p1 - 4 * c) % 9 = 2 then 4 else if (p1 - 4 * c) % 9 = 4 then 5
       else if (p1 - 4 * c) % 9 = 5 then 6 else if (p1 - 4 * c) % 9 = 7 then 7
       else 8)) :
    (p1 - 4 * c) / 9 = (k - 4 * c) / 9 ∧
    (p1 - 4 * c) % 9 =
      (if (k - 4 * c) % 9 = 0 then 0 else if (k - 4 * c) % 9 = 1 then 3
       else if (k - 4 * c) % 9 = 2 then 6 else if (k - 4 * c) % 9 = 3 then 1
       else if (k - 4 * c) % 9 = 4 then 2 else if (k - 4 * c) % 9 = 5 then 4
       else if (k - 4 * c) % 9 = 6 then 5 else if (k - 4 * c) % 9 = 7 then 7
       else 8) := by
  set sp := (p1 - 4 * c) % 9
  have hlt : (if sp = 0 then 0 else if sp = 3 then 1 else if sp = 6 then 2
      else if sp = 1 then 3 else if sp = 2 then 4 else if sp = 4 then 5
      else if sp = 5 then 6 else if sp = 7 then 7 else 8) < 9 := by
    split_ifs <;> omega
  have hq : (p1 - 4 * c) / 9 = (k - 4 * c) / 9 := by omega
  have hsk : (k - 4 * c) % 9 =
      if sp = 0 then 0 else if sp = 3 then 1 else if sp = 6 then 2
      else if sp = 1 then 3 else if sp = 2 then 4 else if sp = 4 then 5
      else if sp = 5 then 6 else if sp = 7 then 7 else 8 := by omega
  exact ⟨hq, orPark_inv (by omega) hsk⟩

private lemma card_band3_core0 {R C base gcol r : ℕ} (hr : 0 < r)
    (hbase : base + 1 < R) (hcol : gcol + 2 * r ≤ C) :
    (Finset.univ.filter fun p : Square R C ↦
      (p.1.val = base ∧ p.2.val = gcol + (2 * r - 1)) ∨
      (p.1.val = base + 1 ∧ ∃ u < r - 1, p.2.val = gcol + 2 * u + 1)).card = r := by
  suffices hcard : (Finset.univ.filter fun p : Square R C ↦
      (p.1.val = base ∧ p.2.val = gcol + (2 * r - 1)) ∨
      (p.1.val = base + 1 ∧ ∃ u < r - 1, p.2.val = gcol + 2 * u + 1)).card =
      (Finset.univ : Finset (Fin r)).card by
    simpa using hcard
  refine Finset.card_bij (fun p hp ↦ (⟨(p.2.val - gcol) / 2, by
    have h := (Finset.mem_filter.mp hp).2
    rcases h with ⟨_, hj⟩ | ⟨_, u, hu, hj⟩ <;> omega⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    have hv := congrArg Fin.val heq; dsimp only at hv
    rcases h1 with ⟨hi1, hj1⟩ | ⟨hi1, u1, hu1, hj1⟩ <;>
      rcases h2 with ⟨hi2, hj2⟩ | ⟨hi2, u2, hu2, hj2⟩
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro u _
    by_cases hlast : u.val = r - 1
    · refine ⟨(⟨base, by omega⟩, ⟨gcol + (2 * r - 1), by omega⟩),
        by simp [Finset.mem_filter], Fin.ext (by dsimp; omega)⟩
    · refine ⟨(⟨base + 1, by omega⟩, ⟨gcol + 2 * u.val + 1, by omega⟩),
        by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          right; exact ⟨u.val, by omega, rfl⟩,
        Fin.ext (by dsimp; omega)⟩

private lemma card_band3_core1 {R C base gcol a r : ℕ} (hr : 0 < r)
    (hbase : base + 1 < R) (hcol : gcol + 2 * r * (a + 2) ≤ C) :
    (Finset.univ.filter fun p : Square R C ↦
      (p.1.val = base ∧ ∃ u < r - 1, p.2.val = gcol + 2 * r * (a + 1) + 2 * u + 1) ∨
      (p.1.val = base + 1 ∧ p.2.val = gcol + 2 * r * (a + 2) - 1)).card = r := by
  have hmul : 2 * r * (a + 2) = 2 * r * (a + 1) + 2 * r := by ring
  suffices hcard : (Finset.univ.filter fun p : Square R C ↦
      (p.1.val = base ∧ ∃ u < r - 1, p.2.val = gcol + 2 * r * (a + 1) + 2 * u + 1) ∨
      (p.1.val = base + 1 ∧ p.2.val = gcol + 2 * r * (a + 2) - 1)).card =
      (Finset.univ : Finset (Fin r)).card by
    simpa using hcard
  refine Finset.card_bij
    (fun p hp ↦ (⟨(p.2.val - (gcol + 2 * r * (a + 1))) / 2, by
      have h := (Finset.mem_filter.mp hp).2
      rcases h with ⟨_, u, hu, hj⟩ | ⟨_, hj⟩ <;> omega⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    have hv := congrArg Fin.val heq; dsimp only at hv
    rcases h1 with ⟨hi1, u1, hu1, hj1⟩ | ⟨hi1, hj1⟩ <;>
      rcases h2 with ⟨hi2, u2, hu2, hj2⟩ | ⟨hi2, hj2⟩
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro u _
    by_cases hlast : u.val = r - 1
    · refine ⟨(⟨base + 1, by omega⟩, ⟨gcol + 2 * r * (a + 2) - 1, by omega⟩),
        by simp [Finset.mem_filter], Fin.ext (by dsimp; omega)⟩
    · refine ⟨(⟨base, by omega⟩, ⟨gcol + 2 * r * (a + 1) + 2 * u.val + 1, by omega⟩),
        by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          left; exact ⟨u.val, by omega, rfl⟩,
        Fin.ext (by dsimp; omega)⟩

private lemma orPark_inv_right {sk : ℕ} (hsk : sk < 9) :
    (let s := if sk = 0 then 0 else if sk = 1 then 3 else if sk = 2 then 6
              else if sk = 3 then 1 else if sk = 4 then 2 else if sk = 5 then 4
              else if sk = 6 then 5 else if sk = 7 then 7 else 8
     if s = 0 then 0 else if s = 3 then 1 else if s = 6 then 2
     else if s = 1 then 3 else if s = 2 then 4 else if s = 4 then 5
     else if s = 5 then 6 else if s = 7 then 7 else 8) = sk := by
  have hs9 : sk = 0 ∨ sk = 1 ∨ sk = 2 ∨ sk = 3 ∨ sk = 4 ∨ sk = 5 ∨ sk = 6 ∨ sk = 7 ∨
      sk = 8 := by omega
  rcases hs9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma reducedTreePred_parkCount_band3 {c r : ℕ} {φ : CNF ℕ} {σ : ℕ → Bool}
    (hc : 0 < c) (hr : 0 < r) (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    (hx_wf : (buildNonemptyReduced c r φ).IsWellFormed)
    (hrowCount : ∀ i : Fin ((buildNonemptyReduced c r φ).toPuzzle c r hx_wf).rows,
      ((Finset.univ.filter fun p : Square ((buildNonemptyReduced c r φ).toPuzzle c r hx_wf).rows
          ((buildNonemptyReduced c r φ).toPuzzle c r hx_wf).cols ↦
        reducedTreePred c r φ σ p.1.val p.2.val = true).filter fun p ↦ p.1 = i).card = r)
    (k : Fin ((buildNonemptyReduced c r φ).toPuzzle c r hx_wf).rows)
    (hk2 : ¬ k.val < 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) :
    ((Finset.univ.filter fun p : Square ((buildNonemptyReduced c r φ).toPuzzle c r hx_wf).rows
        ((buildNonemptyReduced c r φ).toPuzzle c r hx_wf).cols ↦
      reducedTreePred c r φ σ p.1.val p.2.val = true).filter fun p ↦
      ((buildNonemptyReduced c r φ).toPuzzle c r hx_wf).parkOf p = k).card = r := by
  set N := φ.length; set M := (varList φ).length
  set cIFF := 2 * r * (3 * N + 2 * M); set c0 := cIFF + 6 * r * N
  set R := 4 * c * (3 * N + M + 1); set C := 4 * r * (3 * N + M + 1)
  have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
  have hR_eq : R = 4 * c + 9 * N + 6 * (c - 1) * N +
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; dsimp only [R]; zify [hc1]; ring
  have hC_eq : C = c0 + 4 * r := by dsimp only [C, c0, cIFF]; ring
  let π := (buildNonemptyReduced c r φ).toPuzzle c r hx_wf
  have hπ_rows : π.rows = R := rfl
  have hπ_cols : π.cols = C := rfl
  let T : Finset (Square π.rows π.cols) :=
    Finset.univ.filter fun p ↦ reducedTreePred c r φ σ p.1.val p.2.val = true
  have hpark_eq : ∀ (p : Square π.rows π.cols), (π.parkOf p).val =
      ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
    buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
  have hk_lt : k.val < R := k.isLt
  have hrow_eq_of_park : ∀ (i₀ : Fin π.rows),
      (∀ p ∈ T, π.parkOf p = k ↔ p.1 = i₀) →
        (T.filter fun p ↦ π.parkOf p = k).card = r := by
    intro i₀ hiff
    have heq_f : T.filter (fun p ↦ π.parkOf p = k) = T.filter (fun p ↦ p.1 = i₀) := by
      ext p; simp only [Finset.mem_filter]; exact and_congr_right (hiff p)
    rw [heq_f]; exact hrowCount i₀
  have hidx_lt : k.val - (4 * c + 9 * N + 6 * (c - 1) * N) <
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by omega
  obtain ⟨vi, hvi, sk, hsk, hdec⟩ :=
    exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
  have hkeq : k.val = iffBaseRow c φ vi + sk := by
    simp only [iffBaseRow_eq]; dsimp only [N] at hk2 hdec; omega
  set a := varCount φ ((varList φ)[vi])
  have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
  have hbase_le : iffBaseRow c φ vi + iffGateRowCount c a ≤ R := by
    have hsplit : (varList φ).take vi ++ (varList φ)[vi] :: (varList φ).drop (vi + 1) =
        varList φ := by
      rw [List.cons_getElem_drop_succ (h := hvi), List.take_append_drop]
    have hsum := congrArg (fun l ↦ (l.map fun v ↦ iffGateRowCount c (varCount φ v)).sum) hsplit
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum
    dsimp only [a, N] at hR_eq ⊢; simp only [iffBaseRow_eq] at hR_eq ⊢
    omega
  have hbase_lt : iffBaseRow c φ vi + 1 < R := by
    simp only [iffGateRowCount_eq] at hbase_le; omega
  set gcol := 2 * r * gateBlockStart φ vi
  have hle_b := gateBlockStart_add_le hvi
  have h2r_le : gcol + 2 * r * (a + 2) ≤ cIFF := by
    rw [hcIFF_eq]
    calc gcol + 2 * r * (a + 2) = 2 * r * (gateBlockStart φ vi + (a + 2)) := by ring
      _ ≤ 2 * r * totalIFFBlocks φ := Nat.mul_le_mul_left (2 * r) hle_b
  by_cases hsk2 : 2 ≤ sk
  · refine hrow_eq_of_park k fun p hp ↦ ?_
    have ht : reducedTreePred c r φ σ p.1.val p.2.val = true := (Finset.mem_filter.mp hp).2
    constructor
    · intro hpk
      have hpv := congrArg Fin.val hpk
      have hres := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
        (hpark_eq p).symm (by omega)
      have hpr := hres.2.2.2 vi hvi (by omega) (by dsimp only [a] at hsk; omega)
      set sp := p.1.val - iffBaseRow c φ vi
      have hsp : sp < iffGateRowCount c a := by dsimp only [a]; omega
      have hpi : p.1.val = iffBaseRow c φ vi + sp := by omega
      by_cases hsp2 : 2 ≤ sp
      · have hpb := parkOf_tree_band3_ge2 p.2.isLt hvi hsp hsp2 (hpi ▸ ht)
        rw [← hpi, ← hpark_eq p] at hpb
        exact Fin.ext (hpb.symm.trans hpv)
      · exfalso
        have hrg := parkOf_tree_core01_range hc hr p.2.isLt hvi (by omega) (hpi ▸ ht)
        rw [← hpi, ← hpark_eq p, hpv] at hrg; omega
    · rintro rfl
      have hpb := parkOf_tree_band3_ge2 p.2.isLt hvi hsk hsk2 (hkeq ▸ ht)
      exact Fin.ext (by rw [hpark_eq p, hkeq]; exact hpb)
  · cases hval : σ ((varList φ)[vi])
    · let i₀ : Fin π.rows :=
        ⟨iffBaseRow c φ vi + (1 - sk), by simp only [iffGateRowCount_eq] at hsk; omega⟩
      refine hrow_eq_of_park i₀ fun p hp ↦ ?_
      have ht : reducedTreePred c r φ σ p.1.val p.2.val = true := (Finset.mem_filter.mp hp).2
      constructor
      · intro hpk
        have hpv := congrArg Fin.val hpk
        have hres := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
          (hpark_eq p).symm (by omega)
        have hpr := hres.2.2.2 vi hvi (by omega) (by dsimp only [a] at hsk; omega)
        set sp := p.1.val - iffBaseRow c φ vi
        have hsp : sp < iffGateRowCount c a := by dsimp only [a]; omega
        have hpi : p.1.val = iffBaseRow c φ vi + sp := by omega
        by_cases hsp2 : 2 ≤ sp
        · have hpb := parkOf_tree_band3_ge2 p.2.isLt hvi hsp hsp2 (hpi ▸ ht)
          rw [← hpi, ← hpark_eq p] at hpb; omega
        · have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega) (hpi ▸ ht)
          simp only [hval, ↓reduceIte, Bool.false_eq_true] at hc01
          rw [← hpi, ← hpark_eq p] at hc01
          rcases (show sk = 0 ∨ sk = 1 by omega) with rfl | rfl
          · have := hc01.1.mp (hpv.trans hkeq); exact Fin.ext (by dsimp [i₀]; omega)
          · have := hc01.2.mp (hpv.trans hkeq); exact Fin.ext (by dsimp [i₀]; omega)
      · intro hpi₀
        have hpi : p.1.val = iffBaseRow c φ vi + (1 - sk) := congrArg Fin.val hpi₀
        have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega) (hpi ▸ ht)
        simp only [hval, ↓reduceIte, Bool.false_eq_true] at hc01
        apply Fin.ext; rw [hpark_eq p, hkeq, hpi]
        rcases (show sk = 0 ∨ sk = 1 by omega) with rfl | rfl
        · exact hc01.1.mpr rfl
        · exact hc01.2.mpr rfl
    · rcases (show sk = 0 ∨ sk = 1 by omega) with rfl | rfl
      · have heq_set : T.filter (fun p ↦ π.parkOf p = k) =
            Finset.univ.filter fun p : Square π.rows π.cols ↦
              (p.1.val = iffBaseRow c φ vi ∧ p.2.val = gcol + (2 * r - 1)) ∨
              (p.1.val = iffBaseRow c φ vi + 1 ∧
                ∃ u < r - 1, p.2.val = gcol + 2 * u + 1) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hp, hpk⟩
            have ht : reducedTreePred c r φ σ p.1.val p.2.val = true :=
              (Finset.mem_filter.mp hp).2
            have hpv := congrArg Fin.val hpk
            have hres := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
              (hpark_eq p).symm (by omega)
            have hpr := hres.2.2.2 vi hvi (by omega) (by dsimp only [a] at hsk; omega)
            set sp := p.1.val - iffBaseRow c φ vi
            have hsp : sp < iffGateRowCount c a := by dsimp only [a]; omega
            have hpi : p.1.val = iffBaseRow c φ vi + sp := by omega
            by_cases hsp2 : 2 ≤ sp
            · have hpb := parkOf_tree_band3_ge2 p.2.isLt hvi hsp hsp2 (hpi ▸ ht)
              rw [← hpi, ← hpark_eq p] at hpb; omega
            · have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega) (hpi ▸ ht)
              simp only [hval, ↓reduceIte] at hc01
              rw [← hpi, ← hpark_eq p] at hc01
              rcases hc01.1.mp (hpv.trans hkeq) with ⟨hs0, hj0⟩ | ⟨hs1, hj1⟩
              · left; exact ⟨by omega, hj0⟩
              · right; exact ⟨by omega, hj1⟩
          · intro hdisj
            have hp_mem : p ∈ T := by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hdisj with ⟨hi, hj⟩ | ⟨hi, u, hu, hj⟩
              · have hi0 : p.1.val = iffBaseRow c φ vi + 0 := by omega
                rw [hi0, reducedTreePred_band3_eq hvi
                  (show 0 < iffGateRowCount c a by simp only [iffGateRowCount_eq]; omega)]
                dsimp only [gcol] at hj
                simp [hval, hj]
              · rw [hi, reducedTreePred_band3_eq hvi
                  (show 1 < iffGateRowCount c a by simp only [iffGateRowCount_eq]; omega)]
                simp only [hval, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
                  Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
                left; exact ⟨u, hu, hj⟩
            refine ⟨hp_mem, Fin.ext ?_⟩
            have ht : reducedTreePred c r φ σ p.1.val p.2.val = true :=
              (Finset.mem_filter.mp hp_mem).2
            rw [hpark_eq p, hkeq, add_zero]
            rcases hdisj with ⟨hi, hj⟩ | ⟨hi, u, hu, hj⟩
            · have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega : 0 < 2)
                (by simpa [hi] using ht)
              simp only [hval, ↓reduceIte] at hc01
              simpa [hi] using hc01.1.mpr (Or.inl ⟨trivial, hj⟩)
            · have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega : 1 < 2)
                (by simpa [hi] using ht)
              simp only [hval, ↓reduceIte] at hc01
              simpa [hi] using hc01.1.mpr (Or.inr ⟨trivial, u, hu, hj⟩)
        rw [heq_set]
        have h2r_one : gcol + 2 * r ≤ C := by
          have : 2 * r ≤ 2 * r * (a + 2) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact card_band3_core0 hr (by omega) (by omega)
      · have heq_set : T.filter (fun p ↦ π.parkOf p = k) =
            Finset.univ.filter fun p : Square π.rows π.cols ↦
              (p.1.val = iffBaseRow c φ vi ∧
                ∃ u < r - 1, p.2.val = gcol + 2 * r * (a + 1) + 2 * u + 1) ∨
              (p.1.val = iffBaseRow c φ vi + 1 ∧
                p.2.val = gcol + 2 * r * (a + 2) - 1) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hp, hpk⟩
            have ht : reducedTreePred c r φ σ p.1.val p.2.val = true :=
              (Finset.mem_filter.mp hp).2
            have hpv := congrArg Fin.val hpk
            have hres := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
              (hpark_eq p).symm (by omega)
            have hpr := hres.2.2.2 vi hvi (by omega) (by dsimp only [a] at hsk; omega)
            set sp := p.1.val - iffBaseRow c φ vi
            have hsp : sp < iffGateRowCount c a := by dsimp only [a]; omega
            have hpi : p.1.val = iffBaseRow c φ vi + sp := by omega
            by_cases hsp2 : 2 ≤ sp
            · have hpb := parkOf_tree_band3_ge2 p.2.isLt hvi hsp hsp2 (hpi ▸ ht)
              rw [← hpi, ← hpark_eq p] at hpb; omega
            · have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega) (hpi ▸ ht)
              simp only [hval, ↓reduceIte] at hc01
              rw [← hpi, ← hpark_eq p] at hc01
              rcases hc01.2.mp (hpv.trans hkeq) with ⟨hs0, hj0⟩ | ⟨hs1, hj1⟩
              · left; exact ⟨by omega, hj0⟩
              · right; exact ⟨by omega, hj1⟩
          · intro hdisj
            have hp_mem : p ∈ T := by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hdisj with ⟨hi, u, hu, hj⟩ | ⟨hi, hj⟩
              · have hi0 : p.1.val = iffBaseRow c φ vi + 0 := by omega
                rw [hi0, reducedTreePred_band3_eq hvi
                  (show 0 < iffGateRowCount c a by simp only [iffGateRowCount_eq]; omega)]
                simp only [hval, ↓reduceIte, Bool.or_eq_true, List.any_eq_true,
                  List.mem_range, decide_eq_true_eq]
                right; exact ⟨u, hu, hj⟩
              · rw [hi, reducedTreePred_band3_eq hvi
                  (show 1 < iffGateRowCount c a by simp only [iffGateRowCount_eq]; omega)]
                dsimp only [a, gcol] at hj
                simp [hval, hj]
            refine ⟨hp_mem, Fin.ext ?_⟩
            have ht : reducedTreePred c r φ σ p.1.val p.2.val = true :=
              (Finset.mem_filter.mp hp_mem).2
            rw [hpark_eq p, hkeq]
            rcases hdisj with ⟨hi, u, hu, hj⟩ | ⟨hi, hj⟩
            · have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega : 0 < 2)
                (by simpa [hi] using ht)
              simp only [hval, ↓reduceIte] at hc01
              simpa [hi] using hc01.2.mpr (Or.inl ⟨trivial, u, hu, hj⟩)
            · have hc01 := parkOf_tree_core01 hc hr p.2.isLt hvi (by omega : 1 < 2)
                (by simpa [hi] using ht)
              simp only [hval, ↓reduceIte] at hc01
              simpa [hi] using hc01.2.mpr (Or.inr ⟨trivial, hj⟩)
        rw [heq_set]
        exact card_band3_core1 hr (by omega) (by omega)

/-- Completeness: every satisfiable exact-3 CNF formula maps to a solvable contiguous
$(c, r)$-tree Parks puzzle. -/
theorem reduceExactThreeSAT_complete {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (hφ : φ ∈ ExactThreeSAT) :
    reduceExactThreeSAT c r φ ∈ contiguousParksLanguage c r := by
  obtain ⟨h3, σ, hsat⟩ := hφ
  have hsyn : exact3SyntaxCheck φ = true := by
    simpa [exact3SyntaxCheck_eq, List.all_eq_true] using h3
  refine ⟨reduceExactThreeSAT_isWellFormed hc hr φ,
    reduceExactThreeSAT_isContiguous hc hr φ, ?_⟩
  cases hφ_eq : φ with
  | nil =>
    have hred : reduceExactThreeSAT c r [] = emptySatParksInstance c r := by
      simp [reduceExactThreeSAT_eq, exact3SyntaxCheck_eq]
    have hwf_e : (emptySatParksInstance c r).IsWellFormed := by
      have := reduceExactThreeSAT_isWellFormed hc hr []; rwa [hred] at this
    suffices hsol : ((emptySatParksInstance c r).toPuzzle c r hwf_e).HasSolution by
      simpa [hred] using hsol
    rw [ParksPuzzle.hasSolution_iff]
    let π₀ := (emptySatParksInstance c r).toPuzzle c r hwf_e
    have hval := shuriken1_isValidTreeConfig c r
    let T₀ : Finset (Square π₀.rows π₀.cols) := shuriken1 c r
    refine ⟨T₀, ParksPuzzle.isValidSolution_iff.mpr ⟨hval, ?_⟩⟩
    intro k
    have hpark₀ : ∀ (p : Square π₀.rows π₀.cols), π₀.parkOf p = p.1 := by
      intro ⟨i, j⟩
      apply Fin.ext
      change ((emptySatParksInstance c r).colors).getD (i.val * (4 * r) + j.val) 0 = i.val
      change ((List.range (4 * c)).flatMap fun i' ↦ (List.range (4 * r)).map fun _ ↦ i').getD
        (i.val * (4 * r) + j.val) 0 = i.val
      rw [getD_flatMap_range_uniform (fun i' ↦ (List.range (4 * r)).map fun _ ↦ i')
        (fun _ _ ↦ by simp) (show i.val < 4 * c from i.isLt)
        (show j.val < 4 * r from j.isLt) 0]
      exact getD_map_range (fun _ ↦ i.val) (show j.val < 4 * r from j.isLt)
    have hfilter : T₀.filter (fun p ↦ π₀.parkOf p = k) = T₀.filter (fun p ↦ p.1 = k) := by
      ext p; simp only [Finset.mem_filter, hpark₀ p]
    rw [hfilter]; exact hval.rowCount k
  | cons cl0 rest =>
    rw [← hφ_eq]
    have hN : 0 < φ.length := by rw [hφ_eq]; exact Nat.succ_pos _
    have hemp : φ.isEmpty = false := by rw [hφ_eq]; rfl
    have hred : reduceExactThreeSAT c r φ = buildNonemptyReduced c r φ := by
      simp [reduceExactThreeSAT_eq, hsyn, hemp]
    set N := φ.length; set M := (varList φ).length
    set cIFF := 2 * r * (3 * N + 2 * M); set c0 := cIFF + 6 * r * N
    set R := 4 * c * (3 * N + M + 1); set C := 4 * r * (3 * N + M + 1)
    have hcIFF_eq : cIFF = 2 * r * totalIFFBlocks φ := by rw [totalIFFBlocks_eq h3]
    have hR_eq : R = 4 * c + 9 * N + 6 * (c - 1) * N +
        ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
      rw [sum_iffGateRowCount hc h3]; have hc1 : 1 ≤ c := hc; dsimp only [R]; zify [hc1]; ring
    have hC_eq : C = c0 + 4 * r := by dsimp only [C, c0, cIFF]; ring
    set x := buildNonemptyReduced c r φ
    have hx_wf : x.IsWellFormed := by
      have := reduceExactThreeSAT_isWellFormed hc hr φ; rwa [hred] at this
    suffices hsol : (x.toPuzzle c r hx_wf).HasSolution by
      simpa [hred] using hsol
    rw [ParksPuzzle.hasSolution_iff]
    let π := x.toPuzzle c r hx_wf
    have hπ_rows : π.rows = R := rfl
    have hπ_cols : π.cols = C := rfl
    have hpark_eq : ∀ (p : Square π.rows π.cols), (π.parkOf p).val =
        ((reducedRows c r φ).getD p.1.val []).getD p.2.val 0 := fun p ↦
      buildNonemptyReduced_parkAt hc hr h3 hN p.1.val p.2.val p.1.isLt p.2.isLt
    let T : Finset (Square π.rows π.cols) :=
      Finset.univ.filter fun p ↦ reducedTreePred c r φ σ p.1.val p.2.val = true
    have hrowCount : ∀ i : Fin π.rows, (T.filter fun p ↦ p.1 = i).card = r :=
      reducedTreePred_rowCount hc hr h3 hN σ
    have hcolCount : ∀ j : Fin π.cols, (T.filter fun p ↦ p.2 = j).card = c :=
      reducedTreePred_colCount hc hr h3 hN σ
    have hnoKingAdj : ∀ p ∈ T, ∀ q ∈ T, ¬ isKingAdj p q := by
      intro p hp q hq
      have hp' : reducedTreePred c r φ σ p.1.val p.2.val = true := (Finset.mem_filter.mp hp).2
      have hq' : reducedTreePred c r φ σ q.1.val q.2.val = true := (Finset.mem_filter.mp hq).2
      rw [isKingAdj_iff]; rintro ⟨hne, h1, h2, h3', h4'⟩
      by_cases hsame : p.1.val = q.1.val
      · have hcol_ne : p.2.val ≠ q.2.val :=
          fun hc' ↦ hne (Prod.ext (Fin.ext hsame) (Fin.ext hc'))
        have := reducedTreePred_row_sep hc hr h3 hN σ p.1.isLt hp' (hsame ▸ hq') hcol_ne; omega
      · by_cases hlt : p.1.val + 1 = q.1.val
        · have := reducedTreePred_adj_sep hc hr h3 hN σ (hlt ▸ q.1.isLt) hp' (hlt ▸ hq')
          omega
        · have hgt : q.1.val + 1 = p.1.val := by omega
          have := reducedTreePred_adj_sep hc hr h3 hN σ (hgt ▸ p.1.isLt) hq' (hgt ▸ hp'); omega
    refine ⟨T, ParksPuzzle.isValidSolution_iff.mpr
      ⟨isValidTreeConfig_iff.mpr ⟨hcolCount, hrowCount, hnoKingAdj⟩, ?_⟩⟩
    intro k
    have hpark_band0 : ∀ (p : Square π.rows π.cols), p ∈ T → p.1.val < 4 * c →
        (π.parkOf p).val = p.1.val := by
      intro p hp h0
      have ht : reducedTreePred c r φ σ p.1.val p.2.val = true := (Finset.mem_filter.mp hp).2
      have hb := reducedTreePred_bounds hc hr h3 hN σ p.1.isLt ht
      rw [hpark_eq, reducedRows_band0 φ h0]
      have hc0j := hb.1 h0
      have hj_lt : p.2.val < 4 * r * (3 * φ.length + (varList φ).length + 1) := p.2.isLt
      by_cases hi0 : p.1.val = 0
      · simp only [hi0, decide_true, ↓reduceIte, getD_map_range _ hj_lt]
      · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte,
          getD_map_range _ hj_lt, hc0j.1, decide_true]
    have hrow_eq_of_park : ∀ (i₀ : Fin π.rows),
        (∀ p ∈ T, π.parkOf p = k ↔ p.1 = i₀) →
          (T.filter fun p ↦ π.parkOf p = k).card = r := by
      intro i₀ hiff
      have heq_f : T.filter (fun p ↦ π.parkOf p = k) = T.filter (fun p ↦ p.1 = i₀) := by
        ext p; simp only [Finset.mem_filter]; exact and_congr_right (hiff p)
      rw [heq_f]; exact hrowCount i₀
    by_cases hk0 : k.val < 4 * c
    · refine hrow_eq_of_park k fun p hp ↦ ?_
      have ht : reducedTreePred c r φ σ p.1.val p.2.val = true := (Finset.mem_filter.mp hp).2
      constructor
      · intro hpk
        have hpv := congrArg Fin.val hpk
        by_cases h0 : p.1.val < 4 * c
        · exact Fin.ext (by rw [hpark_band0 p hp h0] at hpv; exact hpv)
        · by_cases h1 : p.1.val < 4 * c + 9 * N
          · have hpb := parkOf_tree_band1 hc hr h3 hN hsat p.1.isLt p.2.isLt (by omega) h1 ht
            rw [← hpark_eq p, hpv] at hpb; dsimp only at hpb; split_ifs at hpb <;> omega
          · by_cases h2 : p.1.val < 4 * c + 9 * N + 6 * (c - 1) * N
            · have hpb := parkOf_tree_band2 hc hr h3 hN p.1.isLt p.2.isLt (by omega) h2 ht
              rw [← hpark_eq p, hpv] at hpb; omega
            · have hidx_lt : p.1.val - (4 * c + 9 * N + 6 * (c - 1) * N) <
                  ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
                have := p.1.isLt; omega
              obtain ⟨vi, hvi, s, hs, hdec⟩ :=
                exists_flatMap_idx (varList φ)
                  (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
              have hpi : p.1.val = iffBaseRow c φ vi + s := by
                simp only [iffBaseRow_eq]; dsimp only [N] at h2 hdec; omega
              have hge_b : 4 * c + 9 * N + 6 * (c - 1) * N ≤ iffBaseRow c φ vi := by
                dsimp only [N]; simp only [iffBaseRow_eq]; omega
              by_cases hs2 : 2 ≤ s
              · have hpb := parkOf_tree_band3_ge2 p.2.isLt hvi hs hs2 (hpi ▸ ht)
                rw [← hpi, ← hpark_eq p, hpv] at hpb; omega
              · have hrg := parkOf_tree_core01_range hc hr p.2.isLt hvi (by omega) (hpi ▸ ht)
                rw [← hpi, ← hpark_eq p, hpv] at hrg; omega
      · rintro rfl; exact Fin.ext (hpark_band0 p hp hk0)
    · by_cases hk1 : k.val < 4 * c + 9 * N
      · set q := (k.val - 4 * c) / 9; set sk := (k.val - 4 * c) % 9
        let invRow : ℕ :=
          if sk = 0 then 0 else if sk = 1 then 3 else if sk = 2 then 6
          else if sk = 3 then 1 else if sk = 4 then 2 else if sk = 5 then 4
          else if sk = 6 then 5 else if sk = 7 then 7 else 8
        have hinv_lt : invRow < 9 := by dsimp only [invRow]; split_ifs <;> omega
        let i₀ : Fin π.rows := ⟨4 * c + 9 * q + invRow, by omega⟩
        refine hrow_eq_of_park i₀ fun p hp ↦ ?_
        have ht : reducedTreePred c r φ σ p.1.val p.2.val = true := (Finset.mem_filter.mp hp).2
        have hband_p : 4 * c ≤ p.1.val ∧ p.1.val < 4 * c + 9 * N ↔
            4 * c ≤ (π.parkOf p).val ∧ (π.parkOf p).val < 4 * c + 9 * N := by
          constructor
          · rintro ⟨h1, h2⟩
            have hpb := parkOf_tree_band1 hc hr h3 hN hsat p.1.isLt p.2.isLt h1 h2 ht
            rw [← hpark_eq p] at hpb; dsimp only at hpb; split_ifs at hpb <;> omega
          · rintro ⟨h1, h2⟩
            by_cases h0 : p.1.val < 4 * c
            · rw [hpark_band0 p hp h0] at h1; omega
            · by_cases h1' : p.1.val < 4 * c + 9 * N
              · exact ⟨by omega, h1'⟩
              · by_cases h2' : p.1.val < 4 * c + 9 * N + 6 * (c - 1) * N
                · have hpb := parkOf_tree_band2 hc hr h3 hN p.1.isLt p.2.isLt (by omega) h2' ht
                  rw [← hpark_eq p] at hpb; omega
                · exfalso
                  have hres := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
                    (hpark_eq p).symm (by omega)
                  set qp := ((π.parkOf p).val - 4 * c) / 9
                  have := hres.2.1 qp (by omega) (by omega) (by omega)
                  omega
        constructor
        · intro hpk
          have hpv := congrArg Fin.val hpk
          have hpb := hband_p.mpr ⟨by omega, by omega⟩
          have hpeq := parkOf_tree_band1 hc hr h3 hN hsat p.1.isLt p.2.isLt hpb.1 hpb.2 ht
          rw [← hpark_eq p, hpv] at hpeq
          rcases orPark_div_mod (by omega) hpeq with ⟨hqp', hsp'⟩
          exact Fin.ext (by dsimp only [i₀, q, invRow, sk] at *; omega)
        · intro hpi₀
          have hpv_row : p.1.val = 4 * c + 9 * q + invRow := congrArg Fin.val hpi₀
          apply Fin.ext
          have hpeq := parkOf_tree_band1 hc hr h3 hN hsat p.1.isLt p.2.isLt
            (by omega) (by omega) ht
          rw [← hpark_eq p] at hpeq
          have hq' : (p.1.val - 4 * c) / 9 = q := by omega
          have hs' : (p.1.val - 4 * c) % 9 = invRow := by omega
          dsimp only at hpeq
          rw [hq', hs'] at hpeq
          rw [hpeq, orPark_inv_right (by omega)]
          omega
      · by_cases hk2 : k.val < 4 * c + 9 * N + 6 * (c - 1) * N
        · refine hrow_eq_of_park k fun p hp ↦ ?_
          have ht : reducedTreePred c r φ σ p.1.val p.2.val = true := (Finset.mem_filter.mp hp).2
          constructor
          · intro hpk
            have hpv := congrArg Fin.val hpk
            have hres := reducedRows_color_in_band hc hr h3 hN p.1.isLt p.2.isLt
              (hpark_eq p).symm (by omega)
            let t := k.val - (4 * c + 9 * N); let dq := t / 6; let sk := t % 6
            let d := dq / N; let q := dq % N
            have hdq : dq < (c - 1) * N := by
              have ht_lt : t < 6 * ((c - 1) * N) := by rw [← Nat.mul_assoc]; omega
              exact Nat.div_lt_of_lt_mul ht_lt
            have hd : d < c - 1 :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm N (c - 1)]; exact hdq)
            have hq : q < N := Nat.mod_lt _ hN
            have hkeq : k.val = 4 * c + 9 * N + 6 * (d * N + q) + sk := by
              have hdq_eq : d * N + q = dq := by
                have := Nat.div_add_mod dq N; rw [Nat.mul_comm] at this; exact this
              rw [hdq_eq]; omega
            exact Fin.ext ((hres.2.2.1 d hd q hq sk (by omega) (hpv.trans hkeq)).trans hpv)
          · rintro rfl
            have hpb := parkOf_tree_band2 hc hr h3 hN p.1.isLt p.2.isLt (by omega) hk2 ht
            exact Fin.ext (by rw [hpark_eq p]; exact hpb)
        · exact reducedTreePred_parkCount_band3 hc hr h3 hN hx_wf hrowCount k hk2

end Papers.arxiv_2411_02251
