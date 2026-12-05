module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.SpiderNestDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Theorem 2.2 (Spider-Nest Characterization) and the `Clifford + (S4)` Calculus

This module proves Theorem 2.2 (`thm:sn-char`, Eq. `eq:sn-char`) and Eq. `sn-char-2` of
Kissinger and van de Wetering (`arXiv:2404.07828`), and defines the `Clifford + (S4)` calculus
(`CliffordS4Eq`, Section 3, Eq. `eq:s4-rule`) together with its soundness theorem
`CliffordS4Eq.sound`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

private def spiderNestEAB (n : ℕ) :
    Fin (2 + ((n + n) + (n + n))) ≃ Fin ((n + n) + ((1 + n) + (1 + n))) :=
  (midSwap 1 1 (n + n) (n + n)).trans
    ((finAddCongr (leftShiftWire 1 n) (leftShiftWire 1 n)).trans
      (midSwap n (1 + n) n (1 + n)))

private theorem spiderNestEAB_val (n : ℕ) (x : Fin (2 + ((n + n) + (n + n)))) :
    (spiderNestEAB n x).val =
      if x.val = 0 then n + n
      else if x.val = 1 then (n + n) + (1 + n)
      else if x.val < 2 + n then x.val - 2
      else if x.val < 2 + 2 * n then (n + n) + 1 + (x.val - (2 + n))
      else if x.val < 2 + 3 * n then n + (x.val - (2 + 2 * n))
      else (n + n) + (1 + n) + 1 + (x.val - (2 + 3 * n)) := by
  simp only [spiderNestEAB, Equiv.trans_apply]
  set a1 := midSwap 1 1 (n + n) (n + n) x
  have ha1 : a1.val = _ := midSwap_val 1 1 (n + n) (n + n) x
  set a2 := finAddCongr (leftShiftWire 1 n) (leftShiftWire 1 n) a1
  have ha2 : a2.val = _ := finAddCongr_val (leftShiftWire 1 n) (leftShiftWire 1 n) a1
  set a3 := midSwap n (1 + n) n (1 + n) a2
  have ha3 : a3.val = _ := midSwap_val n (1 + n) n (1 + n) a2
  change a3.val = _
  have hx_cases : x.val = 0 ∨ x.val = 1 ∨ (2 ≤ x.val ∧ x.val < 2 + n) ∨
      (2 + n ≤ x.val ∧ x.val < 2 + 2 * n) ∨ (2 + 2 * n ≤ x.val ∧ x.val < 2 + 3 * n) ∨
      (2 + 3 * n ≤ x.val ∧ x.val < 2 + 4 * n) := by omega
  rcases hx_cases with hx | hx | hx | hx | hx | hx <;>
  · split_ifs at ha1 <;> (try omega)
    split_ifs at ha2 <;> (try omega)
    rw [leftShiftWire_val] at ha2; dsimp only at ha2
    split_ifs at ha2 <;> (try omega)
    split_ifs at ha3 <;> (try omega)
    rw [ha3]
    split_ifs <;> omega

private def spiderNestEMid (n : ℕ) :
    Fin ((2 + 1) + (n + (n + n))) ≃ Fin ((n + 1) + ((1 + n) + (1 + n))) :=
  ((finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + (n + n))))).trans
    (midSwap 1 2 n (n + n))).trans
    (finAddCongr (blockSwap 1 n) (midSwap 1 1 n n))

private def spiderNestETop (n : ℕ) :
    Fin (((n + n) + ((1 + n) + (1 + n))) + 1) ≃
      Fin (((n + n) + 1) + ((1 + n) + (1 + n))) :=
  (finCongr (Nat.add_assoc (n + n) ((1 + n) + (1 + n)) 1)).trans
    ((finAddCongr (Equiv.refl (Fin (n + n))) (blockSwap ((1 + n) + (1 + n)) 1)).trans
      (finCongr (Nat.add_assoc (n + n) 1 ((1 + n) + (1 + n)))).symm)

private def spiderNestESw1 (n : ℕ) :
    Fin ((2 + 1) + ((n + n) + (n + n))) ≃ Fin ((2 + ((n + n) + (n + n))) + 1) :=
  (finCongr (Nat.add_assoc 2 1 ((n + n) + (n + n)))).trans
    ((finAddCongr (Equiv.refl (Fin 2)) (blockSwap 1 ((n + n) + (n + n)))).trans
      (finCongr (Nat.add_assoc 2 ((n + n) + (n + n)) 1)).symm)

private def spiderNestEAIn (n : ℕ) :
    Fin ((2 + 1) + ((n + n) + (n + n))) ≃ Fin (((n + n) + 1) + ((1 + n) + (1 + n))) :=
  ((finAddCongr (blockSwap 2 1) (Equiv.refl (Fin ((n + n) + (n + n))))).trans
    (midSwap 1 2 (n + n) (n + n))).trans
    (finAddCongr (blockSwap 1 (n + n)) (midSwap 1 1 n n))

private theorem spiderNest_eA_eq (n : ℕ) :
    (finAddCongr (Equiv.refl (Fin (2 + 1))) (midSwap n n n n)).trans (spiderNestEAIn n) =
      (spiderNestESw1 n).trans
        ((finAddCongr (spiderNestEAB n) (Equiv.refl (Fin 1))).trans (spiderNestETop n)) := by
  apply Equiv.ext; intro k; apply Fin.ext
  simp only [Equiv.trans_apply, spiderNestEAIn, spiderNestESw1, spiderNestETop]
  set l1 := finAddCongr (Equiv.refl (Fin (2 + 1))) (midSwap n n n n) k
  have hl1 : l1.val = _ := finAddCongr_val (Equiv.refl (Fin (2 + 1))) (midSwap n n n n) k
  set l2 := finAddCongr (blockSwap 2 1) (Equiv.refl (Fin ((n + n) + (n + n)))) l1
  have hl2 : l2.val = _ :=
    finAddCongr_val (blockSwap 2 1) (Equiv.refl (Fin ((n + n) + (n + n)))) l1
  set l3 := midSwap 1 2 (n + n) (n + n) l2
  have hl3 : l3.val = _ := midSwap_val 1 2 (n + n) (n + n) l2
  have hl4 := finAddCongr_val (blockSwap 1 (n + n)) (midSwap 1 1 n n) l3
  set r1 := finCongr (Nat.add_assoc 2 1 ((n + n) + (n + n))) k
  have hr1 : r1.val = k.val := rfl
  set r2 := finAddCongr (Equiv.refl (Fin 2)) (blockSwap 1 ((n + n) + (n + n))) r1
  have hr2 : r2.val = _ :=
    finAddCongr_val (Equiv.refl (Fin 2)) (blockSwap 1 ((n + n) + (n + n))) r1
  set r3 := (finCongr (Nat.add_assoc 2 ((n + n) + (n + n)) 1)).symm r2
  have hr3 : r3.val = r2.val := rfl
  set r4 := finAddCongr (spiderNestEAB n) (Equiv.refl (Fin 1)) r3
  have hr4 : r4.val = _ := finAddCongr_val (spiderNestEAB n) (Equiv.refl (Fin 1)) r3
  set r5 := finCongr (Nat.add_assoc (n + n) ((1 + n) + (1 + n)) 1) r4
  have hr5 : r5.val = r4.val := rfl
  set r6 := finAddCongr (Equiv.refl (Fin (n + n))) (blockSwap ((1 + n) + (1 + n)) 1) r5
  have hr6 : r6.val = _ :=
    finAddCongr_val (Equiv.refl (Fin (n + n))) (blockSwap ((1 + n) + (1 + n)) 1) r5
  have hr7 : ((finCongr (Nat.add_assoc (n + n) 1 ((1 + n) + (1 + n)))).symm r6).val = r6.val := rfl
  change (finAddCongr (blockSwap 1 (n + n)) (midSwap 1 1 n n) l3).val =
    ((finCongr (Nat.add_assoc (n + n) 1 ((1 + n) + (1 + n)))).symm r6).val
  rw [hl4, hr7]
  have hk_cases : (k.val = 0 ∨ k.val = 1) ∨ k.val = 2 ∨
      ((3 ≤ k.val ∧ k.val < 3 + n) ∨ (3 + 2 * n ≤ k.val ∧ k.val < 3 + 3 * n)) ∨
      ((3 + n ≤ k.val ∧ k.val < 3 + 2 * n) ∨ (3 + 3 * n ≤ k.val ∧ k.val < 3 + 4 * n)) := by
    omega
  rcases hk_cases with hk | hk | hk | hk
  · rcases hk with hk | hk <;>
    · split_ifs at hl1 <;> (try omega)
      simp only [Equiv.refl_apply] at hl1
      split_ifs at hl2 <;> (try omega)
      rw [blockSwap_val 2 1] at hl2; dsimp only at hl2
      split_ifs at hl2 <;> (try omega)
      split_ifs at hl3 <;> (try omega)
      split_ifs at hr2 <;> (try omega)
      simp only [Equiv.refl_apply] at hr2
      split_ifs at hr4 <;> (try omega)
      rw [spiderNestEAB_val] at hr4; dsimp only at hr4
      split_ifs at hr4 <;> (try omega)
      split_ifs at hr6 <;> (try omega)
      rw [blockSwap_val] at hr6; dsimp only at hr6
      split_ifs at hr6 <;> (try omega)
      split_ifs <;> (try omega)
      rw [midSwap_val]; dsimp only; split_ifs <;> omega
  · split_ifs at hl1 <;> (try omega)
    simp only [Equiv.refl_apply] at hl1
    split_ifs at hl2 <;> (try omega)
    rw [blockSwap_val 2 1] at hl2; dsimp only at hl2
    split_ifs at hl2 <;> (try omega)
    split_ifs at hl3 <;> (try omega)
    split_ifs at hr2 <;> (try omega)
    rw [blockSwap_val] at hr2; dsimp only at hr2
    split_ifs at hr2 <;> (try omega)
    split_ifs at hr4 <;> (try omega)
    simp only [Equiv.refl_apply] at hr4
    split_ifs at hr6 <;> (try omega)
    rw [blockSwap_val] at hr6; dsimp only at hr6
    split_ifs at hr6 <;> (try omega)
    split_ifs <;> (try omega)
    rw [blockSwap_val]; dsimp only; split_ifs <;> omega
  · rcases hk with hk | hk <;>
    · split_ifs at hl1 <;> (try omega)
      rw [midSwap_val] at hl1; dsimp only at hl1
      split_ifs at hl1 <;> (try omega)
      split_ifs at hl2 <;> (try omega)
      simp only [Equiv.refl_apply] at hl2
      split_ifs at hl3 <;> (try omega)
      split_ifs at hr2 <;> (try omega)
      rw [blockSwap_val] at hr2; dsimp only at hr2
      split_ifs at hr2 <;> (try omega)
      split_ifs at hr4 <;> (try omega)
      rw [spiderNestEAB_val] at hr4; dsimp only at hr4
      split_ifs at hr4 <;> (try omega)
      split_ifs at hr6 <;> (try omega)
      simp only [Equiv.refl_apply] at hr6
      split_ifs <;> (try omega)
      rw [blockSwap_val]; dsimp only; split_ifs <;> omega
  · rcases hk with hk | hk <;>
    · split_ifs at hl1 <;> (try omega)
      rw [midSwap_val] at hl1; dsimp only at hl1
      split_ifs at hl1 <;> (try omega)
      split_ifs at hl2 <;> (try omega)
      simp only [Equiv.refl_apply] at hl2
      split_ifs at hl3 <;> (try omega)
      split_ifs at hr2 <;> (try omega)
      rw [blockSwap_val] at hr2; dsimp only at hr2
      split_ifs at hr2 <;> (try omega)
      split_ifs at hr4 <;> (try omega)
      rw [spiderNestEAB_val] at hr4; dsimp only at hr4
      split_ifs at hr4 <;> (try omega)
      split_ifs at hr6 <;> (try omega)
      rw [blockSwap_val] at hr6; dsimp only at hr6
      split_ifs at hr6 <;> (try omega)
      split_ifs <;> (try omega)
      rw [midSwap_val]; dsimp only; split_ifs <;> omega

private theorem spiderNest_halfA (n : ℕ) :
    let g := comp (zEffectLayer (2 ^ n) (π / 4)) (arrow (snMatrix n))
    let cs2 : ZXDiagram 0 ((n + n) + (n + n)) :=
      comp (tens (zCopy n) (zCopy n))
        (comp (tens (zStateLayer n 0) (zStateLayer n 0)) (wire (finCongr (Nat.add_zero 0))))
    let cs1 : ZXDiagram 0 2 := comp (zCopy 1) (zSpider 0 1 0)
    let T1 : ZXDiagram 0 (n + (n + n)) :=
      comp (tens (zMerge n) (id (n + n))) (comp (wire (midSwap n n n n)) cs2)
    let T2 : ZXDiagram 1 (2 + 1) :=
      comp (tens (arrow cnotMat) (id 1)) (tens (id 1) cs1 : ZXDiagram 1 (2 + 1))
    CliffordZXEq (spiderNestStep (spiderNestDirect n))
      (comp (tens (id (n + 1)) (tens g g) :
          ZXDiagram ((n + 1) + ((1 + n) + (1 + n))) ((n + 1) + 0))
        (comp (wire (spiderNestEMid n)) (tens T2 T1))) := by
  intro g cs2 cs1 T1 T2
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
  have hn0 : finCongr (Nat.add_zero n) = Equiv.refl (Fin n) := by ext i; rfl
  have hnn0 : finCongr (Nat.add_zero (n + n)) = Equiv.refl (Fin (n + n)) := by ext i; rfl
  have htens2 : CliffordZXEq (tens (spiderNestDirect n) (spiderNestDirect n))
      (comp (tens (id (n + n)) (tens g g) : ZXDiagram ((n + n) + ((1 + n) + (1 + n))) ((n + n) + 0))
        (comp (wire (spiderNestEAB n))
          (comp (tens (id 2) cs2 : ZXDiagram (2 + 0) (2 + ((n + n) + (n + n))))
            (wire (finCongr (Nat.add_zero 2)).symm)))) := by
    have hd1 : CliffordZXEq (spiderNestDirect n)
        (comp (tens (id n) g)
          (comp (wire (leftShiftWire 1 n))
            (tens (id 1) (comp (zCopy n) (zStateLayer n 0))))) := by
      rw [spiderNestDirect_eq_comp, hn0, h10]
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _)))
    have hnat_g := CliffordZXEq.midSwap_natural (id n) g (id n) g
    have hnat_c := CliffordZXEq.midSwap_natural (id 1) (id 1)
      (comp (zCopy n) (zStateLayer n 0)) (comp (zCopy n) (zStateLayer n 0))
    have hm0n : midSwap n 0 n 0 = Equiv.refl (Fin (n + n)) := by
      apply Equiv.ext; intro k; apply Fin.ext
      change (midSwap n 0 n 0 k).val = k.val; simp only [midSwap_val]; split_ifs <;> omega
    have hm10 : midSwap 1 1 0 0 = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> decide
    rw [hm0n] at hnat_g; rw [hm10] at hnat_c
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong hd1 hd1) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
      (tens (id n) g)
      (comp (wire (leftShiftWire 1 n)) (tens (id 1) (comp (zCopy n) (zStateLayer n 0))))
      (tens (id n) g)
      (comp (wire (leftShiftWire 1 n)) (tens (id 1) (comp (zCopy n) (zStateLayer n 0)))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (wire (leftShiftWire 1 n)) (tens (id 1) (comp (zCopy n) (zStateLayer n 0)))
        (wire (leftShiftWire 1 n)) (tens (id 1) (comp (zCopy n) (zStateLayer n 0)))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hnat_g)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _))
          (CliffordZXEq.symm hnat_c)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.id_tens_id n n) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
      (CliffordZXEq.refl _)) ?_
    dsimp only [cs2]; rw [h20, h00]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_tens_id 1 1)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _)))))) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_id _))
  have hfork : CliffordZXEq spiderNestFork T2 := by
    have h12 : finCongr (by decide : 1 + 2 = 2 + 1) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> decide
    have h10s : (finCongr (Nat.add_zero 1)).symm = Equiv.refl (Fin 1) := by ext i; rfl
    refine CliffordZXEq.trans CliffordZXEq.spiderNestFork_eq_cnot ?_
    rw [h12, h10s]
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))
  have htens2' : CliffordZXEq (tens (spiderNestDirect n) (spiderNestDirect n))
      (comp (tens (id (n + n)) (tens g g) :
          ZXDiagram ((n + n) + ((1 + n) + (1 + n))) ((n + n) + 0))
        (comp (wire (spiderNestEAB n))
          (tens (id 2) cs2 : ZXDiagram (2 + 0) (2 + ((n + n) + (n + n)))))) := by
    have h20s : (finCongr (Nat.add_zero 2)).symm = Equiv.refl (Fin 2) := by ext i; rfl
    refine CliffordZXEq.trans htens2 ?_
    rw [h20s]
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _))
  have htop_A1 : CliffordZXEq
      (comp (tens (zMerge n) (id 1))
        (tens (tens (id (n + n)) (tens g g) :
          ZXDiagram ((n + n) + ((1 + n) + (1 + n))) ((n + n) + 0)) (id 1)))
      (comp (tens (tens (zMerge n) (id 1)) (tens g g) :
          ZXDiagram (((n + n) + 1) + ((1 + n) + (1 + n))) ((n + 1) + 0))
        (wire (spiderNestETop n))) := by
    have h1 : CliffordZXEq
        (comp (tens (zMerge n) (id 1))
          (tens (tens (id (n + n)) (tens g g) :
            ZXDiagram ((n + n) + ((1 + n) + (1 + n))) ((n + n) + 0)) (id 1)))
        (tens (tens (zMerge n) (tens g g)) (id 1)) := by
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.tens_cong ?_ (CliffordZXEq.id_comp _)
      have htz := CliffordZXEq.tens_zero_right (zMerge n)
      rw [hn0, hnn0] at htz
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _))
    have htaL := CliffordZXEq.tens_assoc (zMerge n) (tens g g) (id 1)
    have htaR := CliffordZXEq.tens_assoc (zMerge n) (id 1) (tens g g)
    have hsw := CliffordZXEq.tens_swap (tens g g) (id 1)
    have h_n01 : finCongr (Nat.add_assoc n 0 1) = Equiv.refl (Fin (n + 1)) := by ext i; rfl
    have h_n10 : finCongr (Nat.add_assoc n 1 0) = Equiv.refl (Fin (n + 1)) := by ext i; rfl
    have h_bs01 : blockSwap 0 1 = Equiv.refl (Fin 1) := by ext i; fin_cases i; decide
    rw [h_n01] at htaL; rw [h_n10] at htaR; rw [h_bs01] at hsw
    have hsw' : CliffordZXEq (tens (tens g g) (id 1))
        (comp (tens (id 1) (tens g g) : ZXDiagram (1 + ((1 + n) + (1 + n))) (1 + 0))
          (wire (blockSwap ((1 + n) + (1 + n)) 1))) :=
      CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hsw
    have htaR' : CliffordZXEq
        (tens (zMerge n)
          (tens (id 1) (tens g g) : ZXDiagram (1 + ((1 + n) + (1 + n))) (1 + 0)))
        (comp (tens (tens (zMerge n) (id 1)) (tens g g) :
            ZXDiagram (((n + n) + 1) + ((1 + n) + (1 + n))) ((n + 1) + 0))
          (wire (finCongr (Nat.add_assoc (n + n) 1 ((1 + n) + (1 + n)))).symm)) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.wire_inv_right
          (finCongr (Nat.add_assoc (n + n) 1 ((1 + n) + (1 + n))))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.symm
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) htaR))
        (CliffordZXEq.refl _)
    refine CliffordZXEq.trans h1 ?_
    refine CliffordZXEq.trans (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      htaL) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.comp_id _)) hsw')
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (zMerge n) (id (n + n))
        (tens (id 1) (tens g g)) (wire (blockSwap ((1 + n) + (1 + n)) 1))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.comp_cong htaR' (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
      (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.wire_comp _ _
  have htop_A2 : CliffordZXEq
      (comp (tens (id (n + 1)) (tens g g))
        (comp (wire (spiderNestEMid n)) (tens (id (2 + 1)) (tens (zMerge n) (id (n + n))))))
      (comp (tens (tens (zMerge n) (id 1)) (tens g g)) (wire (spiderNestEAIn n))) := by
    have hsw21 : CliffordZXEq
        (comp (wire (blockSwap 2 1)) (tens (id 2) (id 1)))
        (comp (tens (id 1) (id 2)) (wire (blockSwap 2 1))) :=
      CliffordZXEq.tens_swap (id 2) (id 1)
    have hsw1z : CliffordZXEq
        (comp (wire (blockSwap 1 n)) (tens (id 1) (zMerge n)))
        (comp (tens (zMerge n) (id 1)) (wire (blockSwap 1 (n + n)))) :=
      CliffordZXEq.tens_swap (id 1) (zMerge n)
    have hnatA := CliffordZXEq.midSwap_natural (id 1) (id 2) (zMerge n) (id (n + n))
    have he_mid_split : CliffordZXEq (wire (spiderNestEMid n))
        (comp (wire (finAddCongr (blockSwap 1 n) (midSwap 1 1 n n)))
          (comp (wire (midSwap 1 2 n (n + n)))
            (wire (finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + (n + n)))))))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.wire_comp _ _))
    have hstep1 : CliffordZXEq
        (comp (wire (finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + (n + n))))))
          (tens (id (2 + 1)) (tens (zMerge n) (id (n + n)))))
        (comp (tens (tens (id 1) (id 2)) (tens (zMerge n) (id (n + n))))
          (wire (finAddCongr (blockSwap 2 1) (Equiv.refl (Fin ((n + n) + (n + n))))))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _))
        (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_tens_id 2 1))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong hsw21
        (CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (tens (id 1) (id 2)) (wire (blockSwap 2 1))
        (tens (zMerge n) (id (n + n))) (id ((n + n) + (n + n))))) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_tens _ _)
    have hstep3 : CliffordZXEq
        (comp (wire (finAddCongr (blockSwap 1 n) (midSwap 1 1 n n)))
          (tens (tens (id 1) (zMerge n)) (tens (id 2) (id (n + n)))))
        (comp (tens (tens (zMerge n) (id 1)) (id ((1 + n) + (1 + n))))
          (wire (finAddCongr (blockSwap 1 (n + n)) (midSwap 1 1 n n)))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong hsw1z
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.id_tens_id 2 (n + n)))
          (CliffordZXEq.trans (CliffordZXEq.comp_id _)
            (CliffordZXEq.symm (CliffordZXEq.id_comp _))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (tens (zMerge n) (id 1)) (wire (blockSwap 1 (n + n)))
        (id ((1 + n) + (1 + n))) (wire (midSwap 1 1 n n)))) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_tens _ _)
    have htop_gg : CliffordZXEq
        (comp (tens (id (n + 1)) (tens g g))
          (tens (tens (zMerge n) (id 1)) (id ((1 + n) + (1 + n)))))
        (tens (tens (zMerge n) (id 1)) (tens g g)) :=
      CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong he_mid_split (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hstep1)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hnatA (CliffordZXEq.refl _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong hstep3 (CliffordZXEq.refl _)))
          (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong htop_gg (CliffordZXEq.refl _)))
          (CliffordZXEq.refl _)))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
      (CliffordZXEq.refl _)) (CliffordZXEq.wire_comp _ _)
  have hbot_A : CliffordZXEq (tens (tens (id 2) cs2) (id 1))
      (comp (wire (spiderNestESw1 n))
        (tens (id (2 + 1)) cs2 : ZXDiagram ((2 + 1) + 0) ((2 + 1) + ((n + n) + (n + n))))) := by
    have hta1 := CliffordZXEq.tens_assoc (id 2) cs2 (id 1)
    have hta2 := CliffordZXEq.tens_assoc (id 2) (id 1) cs2
    have hsw := CliffordZXEq.tens_swap (id 1) cs2
    have h201 : finCongr (Nat.add_assoc 2 0 1) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> rfl
    have h210 : finCongr (Nat.add_assoc 2 1 0) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> rfl
    have h10' : blockSwap 1 0 = Equiv.refl (Fin 1) := by ext i; fin_cases i; decide
    rw [h201] at hta1; rw [h210] at hta2; rw [h10'] at hsw
    have hsw' : CliffordZXEq (tens cs2 (id 1))
        (comp (wire (blockSwap 1 ((n + n) + (n + n))))
          (tens (id 1) cs2 : ZXDiagram (1 + 0) (1 + ((n + n) + (n + n))))) :=
      CliffordZXEq.symm (CliffordZXEq.trans hsw (CliffordZXEq.comp_id _))
    have hta1' : CliffordZXEq (tens (tens (id 2) cs2) (id 1))
        (comp (wire (finCongr (Nat.add_assoc 2 ((n + n) + (n + n)) 1)).symm)
          (tens (id 2) (tens cs2 (id 1)))) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_inv_left
          (finCongr (Nat.add_assoc 2 ((n + n) + (n + n)) 1))))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans hta1 (CliffordZXEq.comp_id _))
    refine CliffordZXEq.trans hta1' ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hsw')) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 2) (id 2)
        (wire (blockSwap 1 ((n + n) + (n + n)))) (tens (id 1) cs2)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
        (CliffordZXEq.symm (CliffordZXEq.trans hta2 (CliffordZXEq.comp_id _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_tens_id 2 1) (CliffordZXEq.refl _))
  -- Assemble Half A
  rw [spiderNestStep_eq_comp]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong htens2' (CliffordZXEq.refl _))
      hfork)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong
      (CliffordZXEq.trans
        (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
        (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (tens (id (n + n)) (tens g g))
          (comp (wire (spiderNestEAB n)) (tens (id 2) cs2)) (id 1) (id 1))))
      (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop_A1
    (CliffordZXEq.comp_cong
      (CliffordZXEq.trans
        (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
        (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (wire (spiderNestEAB n)) (tens (id 2) cs2) (id 1) (id 1))))
      (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) hbot_A) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
              (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.tens_zero_in_eq T2 cs2)))))))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq (spiderNest_eA_eq n).symm)
        (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _))
      (CliffordZXEq.refl _)) (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm htop_A2)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _))
      (CliffordZXEq.tens_comp _ _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
  exact CliffordZXEq.tens_cong
    (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.id_comp _))
    (CliffordZXEq.refl _)

private theorem spiderNest_halfC (n : ℕ) :
    let g := comp (zEffectLayer (2 ^ n) (π / 4)) (arrow (snMatrix n))
    let cs1 : ZXDiagram 0 2 := comp (zCopy 1) (zSpider 0 1 0)
    let cs_n : ZXDiagram 0 (n + n) := comp (zCopy n) (zStateLayer n 0)
    let T2 : ZXDiagram 1 (2 + 1) :=
      comp (tens (arrow cnotMat) (id 1)) (tens (id 1) cs1 : ZXDiagram 1 (2 + 1))
    CliffordZXEq
      (comp (tens (id (n + 1)) (tens g g) :
          ZXDiagram ((n + 1) + ((1 + n) + (1 + n))) ((n + 1) + 0))
        (comp (wire (spiderNestEMid n)) (tens T2 (comp (tens (id n) (zCopy n)) cs_n))))
      (spiderNestDirect (n + 1)) := by
  intro g cs1 cs_n T2
  let g' := comp (zEffectLayer (2 ^ (n + 1)) (π / 4)) (arrow (snMatrix (n + 1)))
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have hn10 : finCongr (Nat.add_zero (n + 1)) = Equiv.refl (Fin (n + 1)) := by ext i; rfl
  let e_in : Fin (1 + (n + 1)) ≃ Fin ((1 + 1) + n) :=
    (finAddCongr (Equiv.refl (Fin 1)) (blockSwap n 1)).trans
      (finCongr (Nat.add_assoc 1 1 n).symm)
  have hg_step : CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 0)))
        (comp (tens g g)
          (comp (wire (midSwap 1 1 n n))
            (comp (tens (arrow cnotMat) (zCopy n)) (wire e_in))))) g' := by
    let e_row : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ n + 2 ^ n) :=
      finCongr (by rw [pow_succ]; omega)
    have hgg : CliffordZXEq (comp (wire (finCongr (Nat.add_zero 0))) (tens g g))
        (comp (zEffectLayer (2 ^ n + 2 ^ n) (π / 4))
          (arrow (blockDiag (snMatrix n) (snMatrix n)))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.zEffectLayer_add (2 ^ n) (2 ^ n) (π / 4)))
        (CliffordZXEq.symm (CliffordZXEq.arrow_block (snMatrix n) (snMatrix n)))
    have hlin : CliffordZXEq
        (comp (wire (midSwap 1 1 n n))
          (comp (tens (arrow cnotMat) (zCopy n)) (wire e_in)))
        (arrow (permMatrix (midSwap 1 1 n n) *
          blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1) *
          permMatrix e_in)) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
          (CliffordZXEq.zCopy_eq_arrow_vstack n)) (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.arrow_block _ _))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.arrow_comp_wire _ e_in)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.wire_comp_arrow (midSwap 1 1 n n) _) ?_
      rw [Matrix.mul_assoc]; exact CliffordZXEq.refl _
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hgg hlin) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.arrow_comp _ _)) ?_
    have hmat : blockDiag (snMatrix n) (snMatrix n) *
        (permMatrix (midSwap 1 1 n n) *
          blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1) *
          permMatrix e_in) = permMatrix e_row * snMatrix (n + 1) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact snMatrix_step_eq n
    rw [hmat]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.wire_comp_arrow e_row (snMatrix (n + 1))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_wire e_row (π / 4))
      (CliffordZXEq.refl _)
  let e_C_mid : Fin ((2 + 1) + (n + n)) ≃ Fin ((n + 1) + (1 + (n + 1))) :=
    ((finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + n)))).trans
      (midSwap 1 2 n n)).trans
      (finAddCongr (blockSwap 1 n) e_in.symm)
  let e_C_bot : Fin (1 + ((n + 1) + (n + 1))) ≃ Fin ((1 + 2) + (n + n)) :=
    ((finAddCongr (Equiv.refl (Fin 1)) (midSwap n 1 n 1)).trans
      ((finAddCongr (Equiv.refl (Fin 1))
        (finAddCongr (Equiv.refl (Fin (n + n))) (blockSwap 1 1))).trans
        (finAddCongr (Equiv.refl (Fin 1)) (blockSwap (n + n) 2)))).trans
      (finCongr (Nat.add_assoc 1 2 (n + n)).symm)
  have htop_C : CliffordZXEq
      (comp (tens (id (n + 1)) (tens g g))
        (comp (wire (spiderNestEMid n))
          (tens (tens (arrow cnotMat) (id 1)) (tens (id n) (zCopy n)))))
      (comp (tens (id (n + 1)) g') (wire e_C_mid)) := by
    have hsw_c : CliffordZXEq
        (comp (wire (blockSwap 2 1)) (tens (arrow cnotMat) (id 1)))
        (comp (tens (id 1) (arrow cnotMat)) (wire (blockSwap 2 1))) :=
      CliffordZXEq.tens_swap (arrow cnotMat) (id 1)
    have hnatC := CliffordZXEq.midSwap_natural (id 1) (arrow cnotMat) (id n) (zCopy n)
    have he_mid_split : CliffordZXEq (wire (spiderNestEMid n))
        (comp (wire (finAddCongr (blockSwap 1 n) (midSwap 1 1 n n)))
          (comp (wire (midSwap 1 2 n (n + n)))
            (wire (finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + (n + n)))))))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.wire_comp _ _))
    have hstep1 : CliffordZXEq
        (comp (wire (finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + (n + n))))))
          (tens (tens (arrow cnotMat) (id 1)) (tens (id n) (zCopy n))))
        (comp (tens (tens (id 1) (arrow cnotMat)) (tens (id n) (zCopy n)))
          (wire (finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + n)))))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong hsw_c
        (CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (tens (id 1) (arrow cnotMat)) (wire (blockSwap 2 1))
        (tens (id n) (zCopy n)) (id (n + n)))) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_tens _ _)
    have hstep3 : CliffordZXEq
        (comp (tens (id (n + 1)) (tens g g))
          (comp (wire (finAddCongr (blockSwap 1 n) (midSwap 1 1 n n)))
            (tens (tens (id 1) (id n)) (tens (arrow cnotMat) (zCopy n)))))
        (comp (tens (id (n + 1)) g')
          (wire (finAddCongr (blockSwap 1 n) e_in.symm))) := by
      have hg_step' : CliffordZXEq
          (comp (tens g g)
            (comp (wire (midSwap 1 1 n n)) (tens (arrow cnotMat) (zCopy n))))
          (comp g' (wire e_in.symm)) := by
        have hg_clean : CliffordZXEq
            (comp (tens g g)
              (comp (wire (midSwap 1 1 n n))
                (comp (tens (arrow cnotMat) (zCopy n)) (wire e_in)))) g' := by
          rw [h00] at hg_step
          exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hg_step
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.wire_inv_right e_in))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) hg_clean
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_comp _ _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong
        (CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.id_tens_id 1 n))
            (CliffordZXEq.trans (CliffordZXEq.comp_id _)
              (CliffordZXEq.symm (CliffordZXEq.id_comp _)))))
        hg_step') ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (id (n + 1)) (wire (blockSwap 1 n)) g' (wire e_in.symm))) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_tens _ _)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong he_mid_split (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hstep1)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hnatC (CliffordZXEq.refl _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hstep3 (CliffordZXEq.refl _))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
      (CliffordZXEq.refl _)) (CliffordZXEq.wire_comp _ _)
  have hbot_C : CliffordZXEq (tens (tens (id 1) cs1 : ZXDiagram 1 (2 + 1)) cs_n)
      (comp (wire e_C_bot)
        (tens (id 1) (comp (zCopy (n + 1)) (zStateLayer (n + 1) 0)))) := by
    have hcs1_eq : CliffordZXEq cs1 (comp (zSpider 1 2 0) (zSpider 0 1 0)) := by
      have hz1 : CliffordZXEq (zCopy 1) (zSpider 1 2 0) := by
        have hm0 : midSwap 0 0 1 1 = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> decide
        have htz := CliffordZXEq.tens_zero_left (zSpider 1 2 0)
        have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by
          ext i; fin_cases i; rfl
        have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by
          ext i; fin_cases i <;> rfl
        rw [h01, h02] at htz
        change CliffordZXEq (comp (wire (midSwap 0 0 1 1)) (tens (id 0) (zSpider 1 2 0))) _
        rw [hm0]
        exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
      exact CliffordZXEq.comp_cong hz1 (CliffordZXEq.refl _)
    have hcs1_comm : CliffordZXEq cs1 (comp (wire (blockSwap 1 1)) cs1) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong (CliffordZXEq.zCopy_comm 1) (CliffordZXEq.refl _)))
    have hcs_succ : CliffordZXEq (comp (zCopy (n + 1)) (zStateLayer (n + 1) 0))
        (comp (wire (midSwap n n 1 1)) (tens cs_n cs1)) := by
      change CliffordZXEq
        (comp (comp (wire (midSwap n n 1 1)) (tens (zCopy n) (zSpider 1 2 0)))
          (comp (tens (zStateLayer n 0) (zSpider 0 1 0))
            (wire (finCongr (Nat.add_zero 0))))) _
      rw [h00]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.symm hcs1_eq))
    have hta := CliffordZXEq.tens_assoc (id 1) cs1 cs_n
    have h100 : finCongr (Nat.add_assoc 1 0 0) = Equiv.refl (Fin 1) := by ext i; rfl
    rw [h100] at hta
    have hsw := CliffordZXEq.tens_swap cs_n cs1
    have h00b : blockSwap 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h00b] at hsw
    have hcs_pair : CliffordZXEq (tens cs1 cs_n)
        (comp (wire (blockSwap (n + n) 2))
          (comp (wire (finAddCongr (Equiv.refl (Fin (n + n))) (blockSwap 1 1)))
            (comp (wire (midSwap n 1 n 1))
              (comp (zCopy (n + 1)) (zStateLayer (n + 1) 0))))) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.trans hsw
        (CliffordZXEq.comp_id _))) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong
        (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hcs1_comm) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (id (n + n)) cs_n (wire (blockSwap 1 1)) cs1)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (by
          have hi := CliffordZXEq.wire_inv_left (midSwap n n 1 1)
          rw [midSwap_symm] at hi; exact hi))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm hcs_succ)
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_inv_left
        (finCongr (Nat.add_assoc 1 2 (n + n)))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans hta (CliffordZXEq.comp_id _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hcs_pair)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 1) (id 1)
        (wire (blockSwap (n + n) 2)) _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
        (CliffordZXEq.trans (CliffordZXEq.tens_cong
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 1) (id 1)
            (wire (finAddCongr (Equiv.refl (Fin (n + n))) (blockSwap 1 1))) _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
          (CliffordZXEq.trans (CliffordZXEq.tens_cong
            (CliffordZXEq.symm (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _))
            (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 1) (id 1)
              (wire (midSwap n 1 n 1)) _)))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_comp _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_comp _ _)) ?_
    exact CliffordZXEq.wire_comp _ _
  have he_C : e_C_bot.trans e_C_mid = leftShiftWire 1 (n + 1) := by
    have he_in_symm : ∀ y : Fin ((1 + 1) + n),
        (e_in.symm y).val =
          if y.val = 0 then 0
          else if y.val = 1 then 1 + n
          else y.val - 1 := by
      intro y
      have hfin : e_in.symm y = ⟨if y.val = 0 then 0 else if y.val = 1 then 1 + n
          else y.val - 1, by split_ifs <;> omega⟩ := by
        apply e_in.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [e_in, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finAddCongr_val]
        have hy_cases : y.val = 0 ∨ y.val = 1 ∨ 2 ≤ y.val := by omega
        rcases hy_cases with h | h | h
        · simp [h]
        · split_ifs <;> (try omega)
          rw [blockSwap_val]; dsimp only; split_ifs <;> omega
        · split_ifs <;> (try omega)
          rw [blockSwap_val]; dsimp only; split_ifs <;> omega
      rw [hfin]
    apply Equiv.ext; intro k; apply Fin.ext
    simp only [Equiv.trans_apply]
    set b1 := finAddCongr (Equiv.refl (Fin 1)) (midSwap n 1 n 1) k
    have hb1 : b1.val = _ := finAddCongr_val (Equiv.refl (Fin 1)) (midSwap n 1 n 1) k
    set b2 := finAddCongr (Equiv.refl (Fin 1))
      (finAddCongr (Equiv.refl (Fin (n + n))) (blockSwap 1 1)) b1
    have hb2 : b2.val = _ := finAddCongr_val (Equiv.refl (Fin 1))
      (finAddCongr (Equiv.refl (Fin (n + n))) (blockSwap 1 1)) b1
    set b3 := finAddCongr (Equiv.refl (Fin 1)) (blockSwap (n + n) 2) b2
    have hb3 : b3.val = _ := finAddCongr_val (Equiv.refl (Fin 1)) (blockSwap (n + n) 2) b2
    set b4 := (finCongr (Nat.add_assoc 1 2 (n + n)).symm) b3
    have hb4 : b4.val = b3.val := rfl
    set m1 := finAddCongr (blockSwap 2 1) (Equiv.refl (Fin (n + n))) b4
    have hm1 : m1.val = _ := finAddCongr_val (blockSwap 2 1) (Equiv.refl (Fin (n + n))) b4
    set m2 := midSwap 1 2 n n m1
    have hm2 : m2.val = _ := midSwap_val 1 2 n n m1
    have hm3 := finAddCongr_val (blockSwap 1 n) e_in.symm m2
    have hy := leftShiftWire_val 1 (n + 1) k
    change (finAddCongr (blockSwap 1 n) e_in.symm m2).val = (leftShiftWire 1 (n + 1) k).val
    rw [hm3, hy]
    have hk_cases : k.val = 0 ∨ (1 ≤ k.val ∧ k.val < 1 + n) ∨ k.val = 1 + n ∨
        (2 + n ≤ k.val ∧ k.val < 2 + 2 * n) ∨ k.val = 2 + 2 * n := by omega
    rcases hk_cases with hk | hk | hk | hk | hk
    · split_ifs at hb1 <;> (try omega)
      simp only [Equiv.refl_apply] at hb1
      split_ifs at hb2 <;> (try omega); simp only [Equiv.refl_apply] at hb2
      split_ifs at hb3 <;> (try omega); simp only [Equiv.refl_apply] at hb3
      split_ifs at hm1 <;> (try omega)
      rw [blockSwap_val 2 1] at hm1; dsimp only at hm1
      split_ifs at hm1 <;> (try omega)
      split_ifs at hm2 <;> (try omega)
      split_ifs <;> (try omega)
      rw [he_in_symm]; dsimp only; split_ifs <;> omega
    · split_ifs at hb1 <;> (try omega)
      rw [midSwap_val] at hb1; dsimp only at hb1
      split_ifs at hb1 <;> (try omega)
      split_ifs at hb2 <;> (try omega)
      rw [finAddCongr_val (Equiv.refl (Fin (n + n))) (blockSwap 1 1)] at hb2; dsimp only at hb2
      split_ifs at hb2 <;> (try omega)
      simp only [Equiv.refl_apply] at hb2
      split_ifs at hb3 <;> (try omega)
      rw [blockSwap_val] at hb3; dsimp only at hb3
      split_ifs at hb3 <;> (try omega)
      split_ifs at hm1 <;> (try omega)
      simp only [Equiv.refl_apply] at hm1
      split_ifs at hm2 <;> (try omega)
      split_ifs <;> (try omega)
      rw [blockSwap_val]; dsimp only; split_ifs <;> omega
    · split_ifs at hb1 <;> (try omega)
      rw [midSwap_val] at hb1; dsimp only at hb1
      split_ifs at hb1 <;> (try omega)
      split_ifs at hb2 <;> (try omega)
      rw [finAddCongr_val (Equiv.refl (Fin (n + n))) (blockSwap 1 1)] at hb2; dsimp only at hb2
      split_ifs at hb2 <;> (try omega)
      rw [blockSwap_val 1 1] at hb2; dsimp only at hb2
      split_ifs at hb2 <;> (try omega)
      split_ifs at hb3 <;> (try omega)
      rw [blockSwap_val] at hb3; dsimp only at hb3
      split_ifs at hb3 <;> (try omega)
      split_ifs at hm1 <;> (try omega)
      rw [blockSwap_val 2 1] at hm1; dsimp only at hm1
      split_ifs at hm1 <;> (try omega)
      split_ifs at hm2 <;> (try omega)
      split_ifs <;> (try omega)
      rw [blockSwap_val]; dsimp only; split_ifs <;> omega
    · split_ifs at hb1 <;> (try omega)
      rw [midSwap_val] at hb1; dsimp only at hb1
      split_ifs at hb1 <;> (try omega)
      split_ifs at hb2 <;> (try omega)
      rw [finAddCongr_val (Equiv.refl (Fin (n + n))) (blockSwap 1 1)] at hb2; dsimp only at hb2
      split_ifs at hb2 <;> (try omega)
      simp only [Equiv.refl_apply] at hb2
      split_ifs at hb3 <;> (try omega)
      rw [blockSwap_val] at hb3; dsimp only at hb3
      split_ifs at hb3 <;> (try omega)
      split_ifs at hm1 <;> (try omega)
      simp only [Equiv.refl_apply] at hm1
      split_ifs at hm2 <;> (try omega)
      split_ifs <;> (try omega)
      rw [he_in_symm]; dsimp only; split_ifs <;> omega
    · split_ifs at hb1 <;> (try omega)
      rw [midSwap_val] at hb1; dsimp only at hb1
      split_ifs at hb1 <;> (try omega)
      split_ifs at hb2 <;> (try omega)
      rw [finAddCongr_val (Equiv.refl (Fin (n + n))) (blockSwap 1 1)] at hb2; dsimp only at hb2
      split_ifs at hb2 <;> (try omega)
      rw [blockSwap_val 1 1] at hb2; dsimp only at hb2
      split_ifs at hb2 <;> (try omega)
      split_ifs at hb3 <;> (try omega)
      rw [blockSwap_val] at hb3; dsimp only at hb3
      split_ifs at hb3 <;> (try omega)
      split_ifs at hm1 <;> (try omega)
      rw [blockSwap_val 2 1] at hm1; dsimp only at hm1
      split_ifs at hm1 <;> (try omega)
      split_ifs at hm2 <;> (try omega)
      split_ifs <;> (try omega)
      rw [he_in_symm]; dsimp only; split_ifs <;> omega
  -- Assemble Half C
  have h10s : (finCongr (Nat.add_zero 1)).symm = Equiv.refl (Fin 1) := by ext i; rfl
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (tens (arrow cnotMat) (id 1)) (tens (id 1) cs1 : ZXDiagram 1 (2 + 1))
        (tens (id n) (zCopy n)) cs_n)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop_C hbot_C) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq he_C) (CliffordZXEq.refl _)))) ?_
  rw [spiderNestDirect_eq_comp, hn10, h10s]
  exact CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _))))

/-- **Theorem 2.2 (`thm:sn-char`, Eq. `eq:sn-char`, direct form)**:
for every `n`, the inductive spider-nest map `spiderNestMap n` equals `spiderNestDirect n` in
`CliffordZXEq`. -/
theorem CliffordZXEq.spiderNestMap_eq_direct (n : ℕ) :
    CliffordZXEq (spiderNestMap n) (spiderNestDirect n) := by
  induction n with
  | zero =>
    have hsn0 : snMatrix 0 = (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
      ext i j; fin_cases i; fin_cases j; decide
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
    have hm0 : leftShiftWire 1 0 = Equiv.refl (Fin 1) := by ext i; fin_cases i; decide
    have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have htz1 := CliffordZXEq.tens_zero_left (zSpider 1 0 (π / 4))
    have htz2 := CliffordZXEq.tens_zero_right (id 1)
    rw [h00, h01] at htz1; rw [h10] at htz2
    rw [spiderNestMap_zero, spiderNestDirect_eq_comp, hsn0, h00, h10, hm0]
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_one (π / 4))
          (CliffordZXEq.arrow_id 1)) (CliffordZXEq.comp_id _)))
      (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.comp_id _)
          (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _))))) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz1 (CliffordZXEq.comp_id _)))
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz2 (CliffordZXEq.comp_id _)))) (CliffordZXEq.comp_id _)
  | succ n ih =>
    have hstep_ih : CliffordZXEq (spiderNestMap (n + 1)) (spiderNestStep (spiderNestDirect n)) := by
      rw [spiderNestMap_succ, spiderNestStep_eq_comp, spiderNestStep_eq_comp]
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.tens_cong ih ih)
          (CliffordZXEq.refl _)) (CliffordZXEq.refl _))
    exact CliffordZXEq.trans hstep_ih
      (CliffordZXEq.trans (spiderNest_halfA n)
        (CliffordZXEq.trans
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
                (CliffordZXEq.zMerge_zCopy_zStateLayer n))))
          (spiderNest_halfC n)))

/-- **Theorem 2.2 (`thm:sn-char`, Eq. `eq:sn-char`, scalable form)**:
for every `n`, the spider-nest map `spiderNestMap n` equals `spiderNestScalable n` in
`CliffordZXEq`. -/
theorem CliffordZXEq.spiderNestMap_eq_scalable (n : ℕ) :
    CliffordZXEq (spiderNestMap n) (spiderNestScalable n) :=
  CliffordZXEq.trans (CliffordZXEq.spiderNestMap_eq_direct n)
    (CliffordZXEq.symm (CliffordZXEq.spiderNestScalable_eq_direct n))

/-! ### 4. Composing `s_n` with an X-spider (`sn-char-2`) and the S4 rule (`eq:s4-rule`) -/

/-- The `m × k` all-ones binary matrix `𝟏`. -/
@[expose] def onesMatrix (m k : ℕ) : Matrix (Fin m) (Fin k) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Entry formula for `onesMatrix`. -/
@[simp] theorem onesMatrix_apply (m k : ℕ) (i : Fin m) (j : Fin k) :
    onesMatrix m k i j = 1 := rfl

/-- `rowArrow (fun _ ↦ 1) ≈ xSpider k 1 0` in `CliffordZXEq`. -/
theorem CliffordZXEq.rowArrow_ones (k : ℕ) :
    CliffordZXEq (rowArrow (fun _ : Fin k ↦ (1 : ZMod 2))) (xSpider k 1 0) := by
  induction k with
  | zero => exact CliffordZXEq.refl _
  | succ k ih =>
    rw [rowArrow_succ]; simp only [↓reduceIte]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong ih (CliffordZXEq.refl _))) ?_
    have hf := CliffordZXEq.xSpider_fuse k 0 1 1 0 0
    have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have ha : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have htz := CliffordZXEq.tens_zero_left (xSpider 2 1 0)
    rw [h01, h02] at htz; rw [ha] at hf
    have htop : CliffordZXEq (xSpider 2 1 0) (tens (id 0) (xSpider 2 1 0)) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop
      (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
    simpa [id] using hf

/-- `arrow (onesMatrix 1 k) ≈ xSpider k 1 0` in `CliffordZXEq`. -/
theorem CliffordZXEq.arrow_onesMatrix_one (k : ℕ) :
    CliffordZXEq (arrow (onesMatrix 1 k)) (xSpider k 1 0) := by
  change CliffordZXEq
    (comp (tens (zEffectLayer k 0) (rowArrow (onesMatrix 1 k (Fin.last 0)))) (zCopy k)) _
  have hsp : CliffordZXEq
      (tens (zEffectLayer k 0) (rowArrow (fun _ : Fin k ↦ (1 : ZMod 2))))
      (comp (tens (id 0) (rowArrow (fun _ : Fin k ↦ (1 : ZMod 2))))
        (tens (zEffectLayer k 0) (id k))) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
  have htz := CliffordZXEq.tens_zero_left (rowArrow (fun _ : Fin k ↦ (1 : ZMod 2)))
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  rw [h01] at htz
  have hrow_eq : onesMatrix 1 k (Fin.last 0) = fun _ : Fin k ↦ (1 : ZMod 2) := rfl
  rw [hrow_eq]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) htz)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.zCopy_delete_left k)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.rowArrow_ones k)

/-- **Equation `sn-char-2` (Section 2)**: composing the spider-nest map `s_n` with a `k`-input
X-spider on the left yields the all-ones-prefixed bitstring matrix `hstack (onesMatrix (2^n) k)
(bitstringMatrix n)`. -/
theorem CliffordZXEq.spiderNestMap_xSpider (k n : ℕ) :
    CliffordZXEq (comp (spiderNestMap n) (xSpider k 1 0))
      (comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens (id n)
            (comp (zEffectLayer (2 ^ n) (π / 4))
              (arrow (hstack (onesMatrix (2 ^ n) k) (bitstringMatrix n)))))
          (comp (wire (leftShiftWire k n))
            (comp (tens (id k) (comp (zCopy n) (zStateLayer n 0)))
              (wire (finCongr (Nat.add_zero k)).symm))))) := by
  have hn0 : finCongr (Nat.add_zero n) = Equiv.refl (Fin n) := by ext i; rfl
  have hk0 : (finCongr (Nat.add_zero k)).symm = Equiv.refl (Fin k) := by ext i; rfl
  have h10 : (finCongr (Nat.add_zero 1)).symm = Equiv.refl (Fin 1) := by ext i; rfl
  have hmat : snMatrix n * blockDiag (onesMatrix 1 k) (1 : Matrix (Fin n) (Fin n) (ZMod 2)) =
      hstack (onesMatrix (2 ^ n) k) (bitstringMatrix n) := by
    ext r j
    rw [Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_one]
    refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j
    · have hR : (∑ t : Fin n, snMatrix n r (Fin.natAdd 1 t) *
          blockDiag (onesMatrix 1 k) (1 : Matrix (Fin n) (Fin n) (ZMod 2))
            (Fin.natAdd 1 t) (Fin.castAdd n c)) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_; simp
      rw [hR, add_zero]
      simp
    · have hL : snMatrix n r (Fin.castAdd n 0) *
          blockDiag (onesMatrix 1 k) (1 : Matrix (Fin n) (Fin n) (ZMod 2))
            (Fin.castAdd n 0) (Fin.natAdd k c) = 0 := by simp
      rw [hL, zero_add, Finset.sum_eq_single c]
      · simp
      · intro t _ ht; simp [ht]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.spiderNestMap_eq_direct n)
    (CliffordZXEq.symm (CliffordZXEq.arrow_onesMatrix_one k))) ?_
  rw [spiderNestDirect_eq_comp, hn0, hk0, h10]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_comp _)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_id _) (CliffordZXEq.refl _))
          (CliffordZXEq.tens_zero_in_comm (arrow (onesMatrix 1 k))
            (comp (zCopy n) (zStateLayer n 0))))))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  have hnat := CliffordZXEq.midSwap_natural (id 0) (arrow (onesMatrix 1 k)) (id n) (id n)
  have hpush : CliffordZXEq
      (comp (wire (leftShiftWire 1 n)) (tens (arrow (onesMatrix 1 k)) (id (n + n))))
      (comp (tens (id n) (tens (arrow (onesMatrix 1 k)) (id n))) (wire (leftShiftWire k n))) := by
    have htz := CliffordZXEq.tens_zero_left (arrow (onesMatrix 1 k))
    have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    rw [h01] at htz
    have h0k : CliffordZXEq (arrow (onesMatrix 1 k))
        (comp (tens (id 0) (arrow (onesMatrix 1 k))) (wire (finCongr (Nat.zero_add k)).symm)) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (finCongr (Nat.zero_add k))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.symm
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) htz))
        (CliffordZXEq.refl _)
    have h0n : CliffordZXEq (comp (wire (finCongr (Nat.zero_add n))) (tens (id 0) (id n)))
        (comp (id n) (wire (finCongr (Nat.zero_add n)))) :=
      CliffordZXEq.tens_zero_left (id n)
    have hleft1 : CliffordZXEq (wire (leftShiftWire 1 n))
        (comp (wire (finAddCongr (finCongr (Nat.zero_add n)) (Equiv.refl (Fin (1 + n)))))
          (wire (midSwap 0 1 n n))) := by
      have hw : (midSwap 0 1 n n).trans
          (finAddCongr (finCongr (Nat.zero_add n)) (Equiv.refl (Fin (1 + n)))) =
          (finCongr (by omega : (0 + 1) + (n + n) = 1 + (n + n))).trans (leftShiftWire 1 n) := by
        apply Equiv.ext; intro x; apply Fin.ext
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, leftShiftWire_val,
          finAddCongr_val]
        set y := midSwap 0 1 n n x
        have hy : y.val = _ := midSwap_val 0 1 n n x
        split_ifs at hy <;> (try omega) <;> (split_ifs <;> simp <;> omega)
      have hcast : finCongr (by omega : (0 + 1) + (n + n) = 1 + (n + n)) =
          Equiv.refl (Fin (1 + (n + n))) := by ext i; rfl
      refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hw) ?_)
      rw [hcast]; exact CliffordZXEq.refl _
    have hleftk : ((finAddCongr (finCongr (Nat.zero_add k)).symm
        (Equiv.refl (Fin (n + n)))).trans (midSwap 0 k n n)).trans
        (finAddCongr (finCongr (Nat.zero_add n)) (Equiv.refl (Fin (k + n)))) =
        leftShiftWire k n := by
      apply Equiv.ext; intro x; apply Fin.ext
      simp only [Equiv.trans_apply, leftShiftWire_val]
      set x1 := finAddCongr (finCongr (Nat.zero_add k)).symm (Equiv.refl (Fin (n + n))) x
      have hx1 : x1.val = _ :=
        finAddCongr_val (finCongr (Nat.zero_add k)).symm (Equiv.refl (Fin (n + n))) x
      set x2 := midSwap 0 k n n x1
      have hx2 : x2.val = _ := midSwap_val 0 k n n x1
      have hx3 := finAddCongr_val (finCongr (Nat.zero_add n)) (Equiv.refl (Fin (k + n))) x2
      change (finAddCongr (finCongr (Nat.zero_add n)) (Equiv.refl (Fin (k + n))) x2).val = _
      rw [hx3]
      have hx_cases : x.val < k ∨ (k ≤ x.val ∧ x.val < k + n) ∨
          (k + n ≤ x.val ∧ x.val < k + 2 * n) := by omega
      rcases hx_cases with h | h | h <;>
      · split_ifs at hx1 <;> (try omega)
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_apply] at hx1
        split_ifs at hx2 <;> (try omega)
        split_ifs <;> simp <;> omega
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hleft1
      (CliffordZXEq.trans (CliffordZXEq.tens_cong h0k
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_tens_id n n))
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))))
        (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (tens (id 0) (arrow (onesMatrix 1 k))) (wire (finCongr (Nat.zero_add k)).symm)
          (tens (id n) (id n)) (id (n + n)))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong hnat (CliffordZXEq.wire_tens _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.tens_cong h0n
            (CliffordZXEq.trans (CliffordZXEq.id_comp _)
              (CliffordZXEq.symm (CliffordZXEq.comp_id _))))
            (CliffordZXEq.symm (CliffordZXEq.tens_comp
              (id n) (wire (finCongr (Nat.zero_add n)))
              (tens (arrow (onesMatrix 1 k)) (id n)) (id (k + n)))))))
      (CliffordZXEq.wire_comp _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
      (CliffordZXEq.refl _)) (CliffordZXEq.wire_comp_eq hleftk)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong hpush (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
                (CliffordZXEq.symm (CliffordZXEq.arrow_id n)))
                (CliffordZXEq.symm (CliffordZXEq.arrow_block (onesMatrix 1 k) 1))))
              (by
                have hc := CliffordZXEq.arrow_comp (snMatrix n)
                  (blockDiag (onesMatrix 1 k) (1 : Matrix (Fin n) (Fin n) (ZMod 2)))
                rw [hmat] at hc
                exact hc))))))
    (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _))))

/-- The **Clifford + S4 ZX-calculus** (Section 3, Fig. 1 + Eq. `eq:s4-rule`): the congruence
closure of `CliffordZXEq` augmented with the single S4 rule
`spiderNestMap 4 ≈ zStateLayer 4 0 ∘ zSpider 1 0 0`. -/
inductive CliffordS4Eq : {m n : ℕ} → ZXDiagram m n → ZXDiagram m n → Prop
  | ofClifford {m n : ℕ} {d₁ d₂ : ZXDiagram m n} : CliffordZXEq d₁ d₂ → CliffordS4Eq d₁ d₂
  | s4_rule :
      CliffordS4Eq (spiderNestMap 4) (comp (zStateLayer 4 0) (zSpider 1 0 0))
  | symm {m n : ℕ} {d₁ d₂ : ZXDiagram m n} : CliffordS4Eq d₁ d₂ → CliffordS4Eq d₂ d₁
  | trans {m n : ℕ} {d₁ d₂ d₃ : ZXDiagram m n} :
      CliffordS4Eq d₁ d₂ → CliffordS4Eq d₂ d₃ → CliffordS4Eq d₁ d₃
  | comp_cong {m k n : ℕ} {d₁ d₁' : ZXDiagram k n} {d₂ d₂' : ZXDiagram m k} :
      CliffordS4Eq d₁ d₁' → CliffordS4Eq d₂ d₂' → CliffordS4Eq (comp d₁ d₂) (comp d₁' d₂')
  | tens_cong {m₁ n₁ m₂ n₂ : ℕ} {d₁ d₁' : ZXDiagram m₁ n₁} {d₂ d₂' : ZXDiagram m₂ n₂} :
      CliffordS4Eq d₁ d₁' → CliffordS4Eq d₂ d₂' → CliffordS4Eq (tens d₁ d₂) (tens d₁' d₂')

/-- Reflexivity of `CliffordS4Eq`. -/
theorem CliffordS4Eq.refl {m n : ℕ} (d : ZXDiagram m n) : CliffordS4Eq d d :=
  CliffordS4Eq.ofClifford (CliffordZXEq.refl d)

/-- **Soundness of the Clifford + S4 ZX-calculus (Section 3, Eq. `eq:s4-as-gadgets`)**:
every equation derivable in `CliffordS4Eq` holds semantically up to a nonzero global scalar. -/
theorem CliffordS4Eq.sound {m n : ℕ} {d₁ d₂ : ZXDiagram m n} (h : CliffordS4Eq d₁ d₂) :
    ScalarEq d₁.sem d₂.sem := by
  induction h with
  | ofClifford hc => exact CliffordZXEq.sound hc
  | s4_rule =>
    have h1 : ScalarEq (spiderNestMap 4).sem (spiderNestScalable 4).sem :=
      CliffordZXEq.sound (CliffordZXEq.spiderNestMap_eq_scalable 4)
    have hD1 : ScalarEq (phaseGadgetDiag (snMatrix 4) (π / 4)).sem (id (1 + 4)).sem := by
      have htri : phaseGadgetUnitary (snMatrix 4) = 1 :=
        (phaseGadgetUnitary_eq_one_iff (snMatrix 4)).mpr isTriorthogonal_snMatrix_four
      have hsem := sem_phaseGadgetDiag (snMatrix 4) (π / 4)
      rw [← phaseGadgetUnitary_eq_withAngle, htri] at hsem
      exact ScalarEq.trans hsem (by rw [sem_id]; exact ScalarEq.refl _)
    have h2 : ScalarEq (spiderNestScalable 4).sem
        (comp (wire (finCongr (Nat.zero_add 4)))
          (comp (tens (zSpider 1 0 0) (id 4))
            (comp (tens (id 1) (zStateLayer 4 0))
              (wire (finCongr (Nat.add_zero 1)).symm)))).sem := by
      rw [spiderNestScalable_eq_comp]
      simp only [sem_comp]
      refine ScalarEq.mul (ScalarEq.refl _) (ScalarEq.mul (ScalarEq.refl _) ?_)
      have hcomp := ScalarEq.mul hD1 (ScalarEq.refl
        ((tens (id 1) (zStateLayer 4 0)).sem * (wire (finCongr (Nat.add_zero 1)).symm).sem))
      exact ScalarEq.trans hcomp (by rw [sem_id, Matrix.one_mul]; exact ScalarEq.refl _)
    have h3 : CliffordZXEq
        (comp (wire (finCongr (Nat.zero_add 4)))
          (comp (tens (zSpider 1 0 0) (id 4))
            (comp (tens (id 1) (zStateLayer 4 0))
              (wire (finCongr (Nat.add_zero 1)).symm))))
        (comp (zStateLayer 4 0) (zSpider 1 0 0)) := by
      have h04 : finCongr (Nat.zero_add 4) = Equiv.refl (Fin 4) := by ext i; fin_cases i <;> rfl
      have h10s : (finCongr (Nat.add_zero 1)).symm = Equiv.refl (Fin 1) := by ext i; rfl
      have h00 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have htzL := CliffordZXEq.tens_zero_left (zStateLayer 4 0)
      have htzR := CliffordZXEq.tens_zero_right (zSpider 1 0 0)
      have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
      have h00' : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      rw [h04, h00] at htzL; rw [h00', h10] at htzR; rw [h04, h10s]
      refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
        (CliffordZXEq.id_comp _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.trans
        (CliffordZXEq.tens_comp (id 0) (zSpider 1 0 0) (zStateLayer 4 0) (id 0))
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))) ?_
      exact CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htzL (CliffordZXEq.comp_id _)))
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htzR (CliffordZXEq.comp_id _)))
    exact ScalarEq.trans h1 (ScalarEq.trans h2 (CliffordZXEq.sound h3))
  | symm _ ih => exact ScalarEq.symm ih
  | trans _ _ ih₁ ih₂ => exact ScalarEq.trans ih₁ ih₂
  | comp_cong _ _ ih₁ ih₂ =>
    rw [sem_comp, sem_comp]
    exact ih₁.mul ih₂
  | tens_cong _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁, h₁⟩
    rcases ih₂ with ⟨c₂, hc₂, h₂⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    ext y x
    rw [sem_tens_apply, Matrix.smul_apply, smul_eq_mul, sem_tens_apply,
      h₁, h₂, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

end ZXDiagram

end Papers.arxiv_2404_07828
