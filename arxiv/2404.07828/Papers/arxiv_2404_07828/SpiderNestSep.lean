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

public import Papers.arxiv_2404_07828.SpiderNest

import Mathlib.Tactic.FinCases

/-!
# Section 3 (Part 1): Spider-Nest Separation (Lemma 3.3) and Monomial Block Elimination

This module proves the spider-nest separation and block monomial elimination results of Section 3
of Kissinger and van de Wetering (`arXiv:2404.07828`) unconditionally under standard Lean axioms:

* **Lemma 3.3 (`lem:sn-sep`, `CliffordS4Eq.spiderNestMap_sep`)**: for all `n ≥ 4`, the spider-nest
  map `spiderNestMap n` separates in `CliffordS4Eq` into `zStateLayer n 0 ∘ zSpider 1 0 0`.
* **Monomial block elimination (`CliffordS4Eq.phaseGadgetDiag_monomialBlock_eq_id`)**: for any `k`
  and `n ≥ 4`, the `2^n × (k + n)` phase-gadget matrix
  `hstack (onesMatrix (2^n) k) (bitstringMatrix n)` at angle `π / 4` equals `id (k + n)` in
  `CliffordS4Eq` (Eq. `eq:sn-x-spiders`).
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Lemma 3.3 (`lem:sn-sep`): separation of all spider nests `s_n` for `n ≥ 4` -/

/-- Helper: deleting both top inputs of `spiderNestFork` leaves `zSpider 0 1 0 ∘ zSpider 1 0 0`. -/
private theorem CliffordZXEq.zEffect_two_comp_spiderNestFork :
    CliffordZXEq
      (comp (tens (tens (zSpider 1 0 0) (zSpider 1 0 0)) (id 1)) spiderNestFork)
      (comp (wire (finCongr (Nat.zero_add 1)))
        (comp (tens (id 0) (zSpider 0 1 0))
          (comp (wire (finCongr (Nat.add_zero 0)).symm) (zSpider 1 0 0)))) := by
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have h12 : finCongr (by decide : 1 + 2 = 2 + 1) = Equiv.refl (Fin 3) := by
    ext i; fin_cases i <;> decide
  have hzE2 : CliffordZXEq (tens (zSpider 1 0 0) (zSpider 1 0 0)) (zEffectLayer 2 0) := by
    have htz := CliffordZXEq.tens_zero_left (zSpider 1 0 0)
    have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h01, h00'] at htz
    change CliffordZXEq _
      (comp (wire (finCongr (Nat.add_zero 0)))
        (tens (comp (wire (finCongr (Nat.add_zero 0))) (tens (id 0) (zSpider 1 0 0)))
          (zSpider 1 0 0)))
    rw [h00]
    refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_)
    exact CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))))
      (CliffordZXEq.refl _)
  have hfork : CliffordZXEq spiderNestFork
      (comp (tens (arrow cnotMat) (id 1))
        (tens (id 1) (comp (zCopy 1) (zSpider 0 1 0)) : ZXDiagram 1 (2 + 1))) := by
    refine CliffordZXEq.trans CliffordZXEq.spiderNestFork_eq_cnot ?_
    rw [h12, h10]; simp only [Equiv.refl_symm]
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))
  have hta := CliffordZXEq.tens_assoc (zSpider 1 0 0) (zSpider 1 0 0) (id 1)
  have h001 : finCongr (Nat.add_assoc 0 0 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> rfl
  rw [h001, h111] at hta
  have hta' : CliffordZXEq (tens (tens (zSpider 1 0 0) (zSpider 1 0 0)) (id 1) : ZXDiagram 3 1)
      (tens (zSpider 1 0 0) (tens (zSpider 1 0 0) (id 1)) : ZXDiagram 3 1) :=
    CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans hta (CliffordZXEq.comp_id _))
  have hdelL : CliffordZXEq (comp (tens (zSpider 1 0 0) (id 1)) (zCopy 1)) (id 1) := by
    have h := CliffordZXEq.zCopy_delete_left 1
    rw [h01] at h
    have hzE1 := CliffordZXEq.zEffectLayer_one 0
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.symm hzE1) (CliffordZXEq.refl _))
      (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) h
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hfork) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong hzE2 (CliffordZXEq.refl _))
        (CliffordZXEq.refl _))
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.trans (CliffordZXEq.arrow_delete_z cnotMat)
            (CliffordZXEq.symm hzE2))
          (CliffordZXEq.id_comp _))))
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hta' (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hdelL (CliffordZXEq.refl _))
        (CliffordZXEq.id_comp _)))) ?_
  rw [h01, h00]; simp only [Equiv.refl_symm]
  refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.id_comp _)) ?_
  have htzR := CliffordZXEq.tens_zero_right (zSpider 1 0 0)
  rw [h00, h10] at htzR
  have hzE : CliffordZXEq (zSpider 1 0 0) (tens (zSpider 1 0 0) (id 0)) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htzR (CliffordZXEq.comp_id _)))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hzE) ?_
  exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
    (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))

/-- Helper: one inductive step of `spiderNestStep` applied to a separated map
`zStateLayer n 0 ∘ zSpider 1 0 0` returns `zStateLayer (n + 1) 0 ∘ zSpider 1 0 0`. -/
private theorem CliffordZXEq.spiderNestStep_sep (n : ℕ) :
    CliffordZXEq (spiderNestStep (comp (zStateLayer n 0) (zSpider 1 0 0)))
      (comp (zStateLayer (n + 1) 0) (zSpider 1 0 0)) := by
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have hzM : CliffordZXEq (comp (zMerge n) (tens (zStateLayer n 0) (zStateLayer n 0)))
      (zStateLayer n 0) := by
    have h := CliffordZXEq.zMerge_zStateLayer n
    rw [h00] at h
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_id _))) h
  have htop : CliffordZXEq
      (comp (tens (zMerge n) (id 1))
        (tens (tens (zStateLayer n 0) (zStateLayer n 0)) (id 1)))
      (tens (zStateLayer n 0) (id 1)) :=
    CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong hzM (CliffordZXEq.id_comp _))
  rw [spiderNestStep_eq_comp]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (zStateLayer n 0) (zSpider 1 0 0)
        (zStateLayer n 0) (zSpider 1 0 0)))
      (CliffordZXEq.symm (CliffordZXEq.id_comp _))) (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.tens_comp
      (tens (zStateLayer n 0) (zStateLayer n 0)) (tens (zSpider 1 0 0) (zSpider 1 0 0))
      (id 1) (id 1))) (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop
    CliffordZXEq.zEffect_two_comp_spiderNestFork) ?_
  rw [h01, h00]; simp only [Equiv.refl_symm]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
    (CliffordZXEq.id_comp _)) ?_
  change CliffordZXEq (tens (zStateLayer n 0) (zSpider 0 1 0))
    (comp (tens (zStateLayer n 0) (zSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0))))
  rw [h00]; exact CliffordZXEq.symm (CliffordZXEq.comp_id _)

/-- **Lemma 3.3 (`lem:sn-sep`, Section 3)**:
for every `n ≥ 4`, the spider-nest map `spiderNestMap n` separates in `CliffordS4Eq`. -/
theorem CliffordS4Eq.spiderNestMap_sep {n : ℕ} (hn : 4 ≤ n) :
    CliffordS4Eq (spiderNestMap n) (comp (zStateLayer n 0) (zSpider 1 0 0)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero => exact CliffordS4Eq.s4_rule
  | succ d ih =>
    change CliffordS4Eq (spiderNestStep (spiderNestMap (4 + d)))
      (comp (zStateLayer (4 + d + 1) 0) (zSpider 1 0 0))
    refine CliffordS4Eq.trans ?_ (CliffordS4Eq.ofClifford (CliffordZXEq.spiderNestStep_sep (4 + d)))
    rw [spiderNestStep_eq_comp, spiderNestStep_eq_comp]
    exact CliffordS4Eq.comp_cong (CliffordS4Eq.refl _)
      (CliffordS4Eq.comp_cong (CliffordS4Eq.tens_cong (CliffordS4Eq.tens_cong ih ih)
        (CliffordS4Eq.refl _)) (CliffordS4Eq.refl _))

/-! ### 2. `zMerge` absorption helpers and monomial spider-nest elimination -/

/-- `zMerge n` absorbs `zStateLayer n 0` on its left `n` inputs:
`zMerge n ∘ (zStateLayer n 0 ⊗ id n) ∘ wire (0 + n ≃ n)⁻¹ ≈ id n`. -/
private theorem CliffordZXEq.zMerge_zStateLayer_left (n : ℕ) :
    CliffordZXEq
      (comp (zMerge n)
        (comp (tens (zStateLayer n 0) (id n)) (wire (finCongr (Nat.zero_add n)).symm)))
      (id n) := by
  induction n with
  | zero =>
    have h00 : (finCongr (Nat.zero_add 0)).symm = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hm0 : midSwap 0 0 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [zMerge_zero, zStateLayer_zero, h00]
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.id_tens_id 0 0))
  | succ n ih =>
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h01 : (finCongr (Nat.zero_add 1)).symm = Equiv.refl (Fin 1) := by
      ext i; fin_cases i; rfl
    have hnat := CliffordZXEq.midSwap_natural (zStateLayer n 0) (zSpider 0 1 0) (id n) (id 1)
    have hdel1 : CliffordZXEq (comp (zSpider 2 1 0) (tens (zSpider 0 1 0) (id 1))) (id 1) := by
      have hf := CliffordZXEq.zSpider_fuse 0 0 1 1 0 0
      have hz := CliffordZXEq.tens_zero_left (zSpider 2 1 0)
      have ha0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      have ha2 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
      have ha_ass : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [ha0, ha2] at hz; rw [ha_ass] at hf
      have hf' : CliffordZXEq
          (comp (tens (id 0) (zSpider 2 1 0)) (comp (wire (Equiv.refl (Fin 2)))
            (tens (zSpider 0 1 0) (id 1))))
          (zSpider 1 1 0) := by simpa using hf
      exact CliffordZXEq.trans
        (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.trans
          (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
          (CliffordZXEq.trans hf' CliffordZXEq.zSpider_id))
    have hw_eq : (finCongr (Nat.zero_add (n + 1))).symm.trans (midSwap 0 0 n 1) =
        finAddCongr (finCongr (Nat.zero_add n)).symm (finCongr (Nat.zero_add 1)).symm := by
      apply Equiv.ext; intro k; apply Fin.ext
      simp only [Equiv.trans_apply]
      rw [midSwap_val, finAddCongr_val]
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
      split_ifs <;> omega
    change CliffordZXEq
      (comp (comp (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1)))
        (comp (tens (comp (tens (zStateLayer n 0) (zSpider 0 1 0))
          (wire (finCongr (Nat.add_zero 0)))) (id (n + 1)))
          (wire (finCongr (Nat.zero_add (n + 1))).symm))) (id (n + 1))
    rw [h00]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
        (CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1))) (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong hnat (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp_eq hw_eq)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_comp _ _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong ih ?_) (CliffordZXEq.id_tens_id n 1)
    rw [h01]
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_id _)) hdel1

/-- Fusing `zMerge n` with `zCopy n ∘ zStateLayer n 0` on the right yields `zCopy n`. -/
private theorem CliffordZXEq.zMerge_right_zCopy_zStateLayer (n : ℕ) :
    CliffordZXEq
      (comp (tens (id n) (zMerge n))
        (comp (wire (finCongr (Nat.add_assoc n n n)))
          (comp (tens (comp (zCopy n) (zStateLayer n 0)) (id n))
            (wire (finCongr (Nat.zero_add n)).symm))))
      (zCopy n) := by
  induction n with
  | zero =>
    have h00 : (finCongr (Nat.zero_add 0)).symm = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have ha0 : finCongr (Nat.add_assoc 0 0 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [zMerge_zero, zCopy_zero, zStateLayer_zero, h00, ha0]
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id 0 0)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.comp_id _)
          (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _)
              (CliffordZXEq.refl _))
            (CliffordZXEq.id_tens_id 0 0))))) (CliffordZXEq.id_comp _)
  | succ n ih =>
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h01 : (finCongr (Nat.zero_add 1)).symm = Equiv.refl (Fin 1) := by
      ext i; fin_cases i; rfl
    have ha1 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> rfl
    -- 1-qubit base step: `(id 1 ⊗ zSpider 2 1 0) ∘ ((zSpider 1 2 0 ∘ zSpider 0 1 0) ⊗ id 1)`
    have h1 : CliffordZXEq
        (comp (tens (id 1) (zSpider 2 1 0))
          (tens (comp (zSpider 1 2 0) (zSpider 0 1 0)) (id 1) : ZXDiagram (0 + 1) (2 + 1)))
        (zSpider 1 2 0) := by
      have hf := CliffordZXEq.zSpider_fuse 0 1 1 1 0 0
      rw [ha1] at hf
      have h00r : (0 : ℝ) + 0 = 0 := add_zero 0
      rw [h00r] at hf
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong (CliffordZXEq.symm CliffordZXEq.zSpider_zero_two_eq)
          (CliffordZXEq.refl _))) ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))) hf
    let cs_n := comp (zCopy n) (zStateLayer n 0)
    let cs_1 := comp (zSpider 1 2 0) (zSpider 0 1 0)
    have hcs_succ : CliffordZXEq (comp (zCopy (n + 1)) (zStateLayer (n + 1) 0))
        (comp (wire (midSwap n n 1 1)) (tens cs_n cs_1)) := by
      change CliffordZXEq
        (comp (comp (wire (midSwap n n 1 1)) (tens (zCopy n) (zSpider 1 2 0)))
          (comp (tens (zStateLayer n 0) (zSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0))))) _
      rw [h00]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.tens_comp _ _ _ _)
    have htop_succ : CliffordZXEq (tens (id (n + 1)) (zMerge (n + 1)))
        (comp (wire (midSwap n n 1 1))
          (comp (tens (tens (id n) (zMerge n)) (tens (id 1) (zSpider 2 1 0)))
            (wire ((finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n 1 n 1)).trans
              (midSwap n 1 (n + n) 2))))) := by
      have hnat := CliffordZXEq.midSwap_natural (id n) (zMerge n) (id 1) (zSpider 2 1 0)
      have hinv_m : CliffordZXEq (comp (wire (midSwap n (n + n) 1 2))
          (wire (midSwap n 1 (n + n) 2))) (id ((n + 1) + ((n + n) + 2))) := by
        have h := CliffordZXEq.wire_inv_right (midSwap n (n + n) 1 2)
        rw [midSwap_symm] at h; exact h
      have hnat' : CliffordZXEq
          (tens (tens (id n) (id 1)) (tens (zMerge n) (zSpider 2 1 0)))
          (comp (wire (midSwap n n 1 1))
            (comp (tens (tens (id n) (zMerge n)) (tens (id 1) (zSpider 2 1 0)))
              (wire (midSwap n 1 (n + n) 2)))) := by
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm hinv_m)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat)
          (CliffordZXEq.refl _)) ?_
        exact CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)
      change CliffordZXEq
        (tens (id (n + 1)) (comp (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1)))) _
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong
        (CliffordZXEq.symm (CliffordZXEq.comp_id _)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
        (id (n + 1)) (id (n + 1)) (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.tens_cong
            (CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1))
          (CliffordZXEq.refl _)) hnat')
        (CliffordZXEq.wire_tens _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp _ _)
    let e_mid_L : Fin (((n + n) + (1 + 1)) + (n + 1)) ≃ Fin ((n + (n + n)) + (1 + (1 + 1))) :=
      ((finAddCongr (midSwap n n 1 1) (Equiv.refl (Fin (n + 1)))).trans
        (finCongr (Nat.add_assoc (n + 1) (n + 1) (n + 1)))).trans
        ((finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n 1 n 1)).trans
          (midSwap n 1 (n + n) 2))
    let e_mid_R : Fin (((n + n) + (1 + 1)) + (n + 1)) ≃ Fin ((n + (n + n)) + (1 + (1 + 1))) :=
      (midSwap (n + n) (1 + 1) n 1).trans
        (finAddCongr (finCongr (Nat.add_assoc n n n)) (finCongr (Nat.add_assoc 1 1 1)))
    have he_mid : e_mid_L = e_mid_R := by
      apply Equiv.ext; intro k; apply Fin.ext
      simp only [e_mid_L, e_mid_R, Equiv.trans_apply]
      set l1 := finAddCongr (midSwap n n 1 1) (Equiv.refl (Fin (n + 1))) k
      have hl1 : l1.val = _ := finAddCongr_val (midSwap n n 1 1) (Equiv.refl (Fin (n + 1))) k
      set l2 := finCongr (Nat.add_assoc (n + 1) (n + 1) (n + 1)) l1
      have hl2 : l2.val = l1.val := rfl
      set l3 := finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n 1 n 1) l2
      have hl3 : l3.val = _ := finAddCongr_val (Equiv.refl (Fin (n + 1))) (midSwap n 1 n 1) l2
      have hl4 := midSwap_val n 1 (n + n) 2 l3
      set r1 := midSwap (n + n) (1 + 1) n 1 k
      have hr1 : r1.val = _ := midSwap_val (n + n) (1 + 1) n 1 k
      have hr2 := finAddCongr_val (finCongr (Nat.add_assoc n n n))
        (finCongr (Nat.add_assoc 1 1 1)) r1
      change (midSwap n 1 (n + n) 2 l3).val = (finAddCongr (finCongr (Nat.add_assoc n n n))
        (finCongr (Nat.add_assoc 1 1 1)) r1).val
      rw [hl4, hr2]
      have hk_cases : k.val < n ∨ (n ≤ k.val ∧ k.val < n + n) ∨ k.val = n + n ∨
          k.val = n + n + 1 ∨ (n + n + 2 ≤ k.val ∧ k.val < n + n + 2 + n) ∨
          k.val = n + n + 2 + n := by omega
      rcases hk_cases with hk | hk | hk | hk | hk | hk
      · split_ifs at hl1 <;> (try omega)
        rw [midSwap_val] at hl1; dsimp only at hl1; split_ifs at hl1
        split_ifs at hl3 <;> (try omega); simp only [Equiv.refl_apply] at hl3
        split_ifs at hr1 <;> (try omega)
        split_ifs <;> simp <;> omega
      · split_ifs at hl1 <;> (try omega)
        rw [midSwap_val] at hl1; dsimp only at hl1; split_ifs at hl1 <;> (try omega)
        split_ifs at hl3 <;> (try omega)
        rw [midSwap_val] at hl3; dsimp only at hl3; split_ifs at hl3 <;> (try omega)
        split_ifs at hr1
        split_ifs <;> simp <;> omega
      · split_ifs at hl1 <;> (try omega)
        rw [midSwap_val] at hl1; dsimp only at hl1; split_ifs at hl1 <;> (try omega)
        split_ifs at hl3 <;> (try omega); simp only [Equiv.refl_apply] at hl3
        split_ifs at hr1
        split_ifs <;> simp <;> omega
      · split_ifs at hl1 <;> (try omega)
        rw [midSwap_val] at hl1; dsimp only at hl1; split_ifs at hl1 <;> (try omega)
        split_ifs at hl3 <;> (try omega)
        rw [midSwap_val] at hl3; dsimp only at hl3; split_ifs at hl3 <;> (try omega)
        split_ifs at hr1
        split_ifs <;> simp <;> omega
      · split_ifs at hl1 <;> (try omega); simp only [Equiv.refl_apply] at hl1
        split_ifs at hl3 <;> (try omega)
        rw [midSwap_val] at hl3; dsimp only at hl3; split_ifs at hl3 <;> (try omega)
        split_ifs at hr1 <;> (try omega)
        split_ifs <;> simp <;> omega
      · split_ifs at hl1 <;> (try omega); simp only [Equiv.refl_apply] at hl1
        split_ifs at hl3 <;> (try omega)
        rw [midSwap_val] at hl3; dsimp only at hl3; split_ifs at hl3 <;> (try omega)
        split_ifs at hr1 <;> (try omega)
        split_ifs <;> simp <;> omega
    have hnat_bot := CliffordZXEq.midSwap_natural cs_n cs_1 (id n) (id 1)
    have hw_bot : (finCongr (Nat.zero_add (n + 1))).symm.trans (midSwap 0 0 n 1) =
        finAddCongr (finCongr (Nat.zero_add n)).symm (finCongr (Nat.zero_add 1)).symm := by
      apply Equiv.ext; intro k; apply Fin.ext
      simp only [Equiv.trans_apply]
      rw [midSwap_val, finAddCongr_val]
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
      split_ifs <;> omega
    have h_inner : CliffordZXEq
        (comp (wire ((finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n 1 n 1)).trans
          (midSwap n 1 (n + n) 2)))
          (comp (wire (finCongr (Nat.add_assoc (n + 1) (n + 1) (n + 1))))
            (comp (comp (tens (wire (midSwap n n 1 1)) (id (n + 1)))
                (tens (tens cs_n cs_1) (tens (id n) (id 1))))
              (wire (finCongr (Nat.zero_add (n + 1))).symm))))
        (tens
          (comp (wire (finCongr (Nat.add_assoc n n n)))
            (comp (tens cs_n (id n)) (wire (finCongr (Nat.zero_add n)).symm)))
          (comp (wire (finCongr (Nat.add_assoc 1 1 1)))
            (comp (tens cs_1 (id 1)) (wire (finCongr (Nat.zero_add 1)).symm)))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong
              (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
              (CliffordZXEq.refl _))
            (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.wire_comp _ _))
          (CliffordZXEq.wire_comp_eq he_mid))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hnat_bot (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hw_bot)
              (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _))
        (CliffordZXEq.tens_comp _ _ _ _)) ?_
      exact CliffordZXEq.tens_comp _ _ _ _
    -- Assemble inductive step
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop_succ
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.tens_cong hcs_succ
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1))
              (CliffordZXEq.symm (CliffordZXEq.id_comp _))))
            (CliffordZXEq.symm (CliffordZXEq.tens_comp (wire (midSwap n n 1 1)) (tens cs_n cs_1)
              (id (n + 1)) (tens (id n) (id 1)))))
          (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    change CliffordZXEq (comp (wire (midSwap n n 1 1)) _)
      (comp (wire (midSwap n n 1 1)) (tens (zCopy n) (zSpider 1 2 0)))
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h_inner) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.tens_cong ih ?_
    rw [ha1, h01]
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))) h1

/-- Swapped version of `zMerge_right_zCopy_zStateLayer`: merging the first output of
`zCopy n ∘ zStateLayer n 0` with `id n` leaves `zCopy n`. -/
private def zMergeLeftWire (n : ℕ) : Fin ((n + n) + n) ≃ Fin ((n + n) + n) :=
  (finCongr (Nat.add_assoc n n n)).trans
    ((finAddCongr (Equiv.refl (Fin n)) (blockSwap n n)).trans
      (finCongr (Nat.add_assoc n n n)).symm)

private theorem CliffordZXEq.zMerge_left_zCopy_zStateLayer (n : ℕ) :
    CliffordZXEq
      (comp (tens (zMerge n) (id n))
        (comp (wire (zMergeLeftWire n))
          (comp (tens (comp (zCopy n) (zStateLayer n 0)) (id n))
            (wire (finCongr (Nat.zero_add n)).symm))))
      (zCopy n) := by
  have hw : (finAddCongr (blockSwap n n) (Equiv.refl (Fin n))).trans
      ((zMergeLeftWire n).trans (blockSwap (n + n) n)) = finCongr (Nat.add_assoc n n n) := by
    apply Equiv.ext; intro k; apply Fin.ext
    simp only [zMergeLeftWire, Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
    set x1 := finAddCongr (blockSwap n n) (Equiv.refl (Fin n)) k
    have hx1 : x1.val = _ := finAddCongr_val (blockSwap n n) (Equiv.refl (Fin n)) k
    set x2 := finCongr (Nat.add_assoc n n n) x1
    have hx2 : x2.val = x1.val := rfl
    set x3 := finAddCongr (Equiv.refl (Fin n)) (blockSwap n n) x2
    have hx3 : x3.val = _ := finAddCongr_val (Equiv.refl (Fin n)) (blockSwap n n) x2
    set x4 := (finCongr (Nat.add_assoc n n n)).symm x3
    have hx4 : x4.val = x3.val := rfl
    have hx5 := blockSwap_val (n + n) n x4
    change (blockSwap (n + n) n x4).val = k.val
    rw [hx5]
    have hk_cases : k.val < n ∨ (n ≤ k.val ∧ k.val < n + n) ∨
        (n + n ≤ k.val ∧ k.val < n + n + n) := by omega
    rcases hk_cases with h | h | h
    · split_ifs at hx1 <;> (try omega)
      rw [blockSwap_val] at hx1; dsimp only at hx1; split_ifs at hx1
      split_ifs at hx3 <;> (try omega)
      rw [blockSwap_val] at hx3; dsimp only at hx3; split_ifs at hx3 <;> (try omega)
      split_ifs <;> omega
    · split_ifs at hx1 <;> (try omega)
      rw [blockSwap_val] at hx1; dsimp only at hx1; split_ifs at hx1 <;> (try omega)
      split_ifs at hx3 <;> (try omega); simp only [Equiv.refl_apply] at hx3
      split_ifs <;> omega
    · split_ifs at hx1 <;> (try omega); simp only [Equiv.refl_apply] at hx1
      split_ifs at hx3 <;> (try omega)
      rw [blockSwap_val] at hx3; dsimp only at hx3; split_ifs at hx3 <;> (try omega)
      split_ifs <;> omega
  have hcs_sw : CliffordZXEq (comp (zCopy n) (zStateLayer n 0))
      (comp (wire (blockSwap n n)) (comp (zCopy n) (zStateLayer n 0))) := by
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
    exact CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.zCopy_comm n))
      (CliffordZXEq.refl _)
  have hsw_top := CliffordZXEq.tens_swap (zMerge n) (id n)
  have htop : CliffordZXEq (tens (zMerge n) (id n))
      (comp (wire (blockSwap n n))
        (comp (tens (id n) (zMerge n)) (wire (blockSwap (n + n) n)))) := by
    have hinv : CliffordZXEq (comp (wire (blockSwap n n)) (wire (blockSwap n n))) (id (n + n)) := by
      have hsq : (blockSwap n n).trans (blockSwap n n) = Equiv.refl (Fin (n + n)) := by
        apply Equiv.ext; intro i; apply Fin.ext
        simp only [Equiv.trans_apply, Equiv.refl_apply]
        set y := blockSwap n n i
        have hy : y.val = _ := blockSwap_val n n i
        rw [blockSwap_val]; split_ifs at hy <;> split_ifs <;> omega
      exact CliffordZXEq.wire_comp_eq hsq
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hinv)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsw_top
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.tens_cong hcs_sw
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
          (CliffordZXEq.symm (CliffordZXEq.tens_comp (wire (blockSwap n n))
            (comp (zCopy n) (zStateLayer n 0)) (id n) (id n))))
        (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_)
    (CliffordZXEq.zCopy_comm n)
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_)
    (CliffordZXEq.zMerge_right_zCopy_zStateLayer n)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
          (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp _ _))
      (CliffordZXEq.wire_comp_eq hw))
    (CliffordZXEq.refl _)

/-- Permutation pulling the `(k + n)`-wire effect block to the right past the rightmost `n` wires
in `wrap`. -/
private def wrapTopWire (k n : ℕ) :
    Fin ((k + (n + (k + n))) + n) ≃ Fin ((k + (n + n)) + (k + n)) :=
  (finCongr (Nat.add_assoc k (n + (k + n)) n)).trans
    ((finAddCongr (Equiv.refl (Fin k)) (finCongr (Nat.add_assoc n (k + n) n))).trans
      ((finAddCongr (Equiv.refl (Fin k))
        (finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n))).trans
        ((finAddCongr (Equiv.refl (Fin k)) (finCongr (Nat.add_assoc n n (k + n)).symm)).trans
          (finCongr (Nat.add_assoc k (n + n) (k + n)).symm))))

/-- Pulling an effect `E : ZXDiagram (k + n) 0` past `zMerge n` in `wrap`. -/
private theorem CliffordZXEq.wrap_pull_effect {k n : ℕ} (E : ZXDiagram (k + n) 0) :
    CliffordZXEq
      (comp (tens (id k) (zMerge n))
        (comp (wire (finCongr (Nat.add_assoc k n n)))
          (tens (tens (id k) (tens (id n) E)) (id n))))
      (comp (wire (finCongr (Nat.add_zero (k + n))))
        (comp (tens (id (k + n)) E)
          (comp (tens (tens (id k) (zMerge n)) (id (k + n)))
            (wire (wrapTopWire k n))))) := by
  have hk0 : finCongr (Nat.add_zero (k + n)) = Equiv.refl (Fin (k + n)) := by ext i; rfl
  have hk0' : finCongr (Nat.add_zero (k + (n + n))) = Equiv.refl (Fin (k + (n + n))) := by
    ext i; rfl
  have h1 := CliffordZXEq.tens_assoc (id k) (tens (id n) E) (id n)
  have h2 := CliffordZXEq.tens_assoc (id n) E (id n)
  have h3 := CliffordZXEq.tens_swap E (id n)
  have h4 := CliffordZXEq.tens_assoc (id n) (id n) E
  have h5 := CliffordZXEq.tens_assoc (id k) (tens (id n) (id n)) E
  have h0n : blockSwap 0 n = finCongr (Nat.zero_add n) := by
    apply Equiv.ext; intro i; apply Fin.ext
    simp only [blockSwap_val, finCongr_apply, Fin.val_cast]; split_ifs <;> omega
  have h2_out : finCongr (Nat.add_assoc n 0 n) =
      finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm := by
    apply Equiv.ext; intro i; apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finAddCongr_val, Equiv.refl_apply]
    split_ifs <;> simp; omega
  have h4_out : finCongr (Nat.add_assoc n n 0) = Equiv.refl (Fin (n + n)) := by ext i; rfl
  have h5_out : finCongr (Nat.add_assoc k (n + n) 0) = Equiv.refl (Fin (k + (n + n))) := by
    ext i; rfl
  have hstep23 : CliffordZXEq (tens (tens (id n) E) (id n) : ZXDiagram ((n + (k + n)) + n) (n + n))
      (comp (tens (n₁ := n + n) (n₂ := 0) (tens (id n) (id n)) E)
        (wire ((finCongr (Nat.add_assoc n (k + n) n)).trans
          ((finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)).trans
            (finCongr (Nat.add_assoc n n (k + n)).symm))))) := by
    have h2' : CliffordZXEq (tens (tens (id n) E) (id n))
        (comp (wire (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n))))
          (comp (tens (id n) (tens E (id n))) (wire (finCongr (Nat.add_assoc n (k + n) n))))) := by
      rw [h2_out] at h2
      have hinv2 : CliffordZXEq
          (comp (wire (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n))))
            (wire (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm)))
          (id (n + n)) := by
        have hw0 : (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm).trans
            (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n))) =
            Equiv.refl (Fin (n + n)) := by
          apply Equiv.ext; intro i; apply Fin.ext
          simp only [Equiv.trans_apply, Equiv.refl_apply]
          set y := finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm i
          have hy : y.val = _ :=
            finAddCongr_val (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm i
          rw [finAddCongr_val]
          simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_apply] at hy ⊢
          split_ifs at hy <;> split_ifs <;> omega
        exact CliffordZXEq.wire_comp_eq hw0
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hinv2)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) h2
    have h3' : CliffordZXEq (tens E (id n))
        (comp (wire (finCongr (Nat.zero_add n)).symm)
          (comp (tens (id n) E) (wire (blockSwap (k + n) n)))) := by
      rw [h0n] at h3
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_inv_left (finCongr (Nat.zero_add n))))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) h3
    have h4' : CliffordZXEq (tens (n₁ := n) (n₂ := n + 0) (id n) (tens (id n) E))
        (comp (tens (n₁ := n + n) (n₂ := 0) (tens (id n) (id n)) E)
          (wire (finCongr (Nat.add_assoc n n (k + n)).symm))) := by
      rw [h4_out] at h4
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (finCongr (Nat.add_assoc n n (k + n)))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) h4))
        (CliffordZXEq.refl _)
    have hinv_n : CliffordZXEq
        (comp (wire (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n))))
          (wire (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm)))
        (id (n + n)) := by
      have hw0 : (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm).trans
          (finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n))) =
          Equiv.refl (Fin (n + n)) := by
        apply Equiv.ext; intro i; apply Fin.ext
        simp only [Equiv.trans_apply, Equiv.refl_apply]
        set y := finAddCongr (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm i
        have hy : y.val = _ :=
          finAddCongr_val (Equiv.refl (Fin n)) (finCongr (Nat.zero_add n)).symm i
        rw [finAddCongr_val]
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_apply] at hy ⊢
        split_ifs at hy <;> split_ifs <;> omega
      exact CliffordZXEq.wire_comp_eq hw0
    refine CliffordZXEq.trans h2' ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.trans (CliffordZXEq.tens_cong
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)) h3')
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
            (CliffordZXEq.trans (CliffordZXEq.tens_cong
              (CliffordZXEq.symm (CliffordZXEq.comp_id _)) (CliffordZXEq.refl _))
              (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
                (CliffordZXEq.comp_cong h4' (CliffordZXEq.wire_tens _ _)))))))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.comp_cong hinv_n (CliffordZXEq.refl _)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_comp _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_comp _ _)) ?_
    exact CliffordZXEq.wire_comp _ _
  have h5' : CliffordZXEq (tens (n₁ := k) (n₂ := (n + n) + 0) (id k) (tens (tens (id n) (id n)) E))
      (comp (tens (n₁ := k + (n + n)) (n₂ := 0) (tens (id k) (tens (id n) (id n))) E)
        (wire (finCongr (Nat.add_assoc k (n + n) (k + n)).symm))) := by
    rw [h5_out] at h5
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.wire_inv_right
        (finCongr (Nat.add_assoc k (n + n) (k + n)))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) h5))
      (CliffordZXEq.refl _)
  have hbot : CliffordZXEq
      (comp (wire (finCongr (Nat.add_assoc k n n))) (tens (tens (id k) (tens (id n) E)) (id n)))
      (comp (tens (n₁ := k + (n + n)) (n₂ := 0) (id (k + (n + n))) E)
        (wire (wrapTopWire k n))) := by
    refine CliffordZXEq.trans h1 ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.comp_id _))
          hstep23)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
          (CliffordZXEq.comp_cong h5' (CliffordZXEq.wire_tens _ _))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
        (CliffordZXEq.id_tens_id n n)) (CliffordZXEq.id_tens_id k (n + n)))
        (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_comp _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.wire_comp _ _) ?_
    refine CliffordZXEq.wire_congr ?_
    apply Equiv.ext; intro i; apply Fin.ext
    simp only [wrapTopWire, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    set a1 := finCongr (Nat.add_assoc k (n + (k + n)) n) i
    have ha1 : a1.val = i.val := rfl
    have hL := finAddCongr_val (Equiv.refl (Fin k))
      ((finCongr (Nat.add_assoc n (k + n) n)).trans
        ((finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)).trans
          (finCongr (Nat.add_assoc n n (k + n)).symm))) a1
    set r1 := finAddCongr (Equiv.refl (Fin k)) (finCongr (Nat.add_assoc n (k + n) n)) a1
    have hr1 : r1.val = _ :=
      finAddCongr_val (Equiv.refl (Fin k)) (finCongr (Nat.add_assoc n (k + n) n)) a1
    set r2 := finAddCongr (Equiv.refl (Fin k))
      (finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)) r1
    have hr2 : r2.val = _ := finAddCongr_val (Equiv.refl (Fin k))
      (finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)) r1
    have hr3 := finAddCongr_val (Equiv.refl (Fin k))
      (finCongr (Nat.add_assoc n n (k + n)).symm) r2
    change (finAddCongr (Equiv.refl (Fin k))
        ((finCongr (Nat.add_assoc n (k + n) n)).trans
          ((finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)).trans
            (finCongr (Nat.add_assoc n n (k + n)).symm))) a1).val =
      (finAddCongr (Equiv.refl (Fin k)) (finCongr (Nat.add_assoc n n (k + n)).symm) r2).val
    rw [hL, hr3]
    by_cases hk : a1.val < k
    · simp only [hk, ↓reduceDIte, Equiv.refl_apply] at hr1 ⊢
      simp only [hr1, hk, ↓reduceDIte, Equiv.refl_apply] at hr2
      simp [hr2, hk]
    · simp only [hk, ↓reduceDIte, Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hr1 ⊢
      have hge1 : ¬ r1.val < k := by omega
      simp only [hge1, ↓reduceDIte] at hr2
      have hge2 : ¬ r2.val < k := by omega
      simp only [hge2, ↓reduceDIte]
      have hsub_eq : (⟨r1.val - k, by omega⟩ : Fin (n + ((k + n) + n))) =
          finCongr (Nat.add_assoc n (k + n) n) ⟨a1.val - k, by omega⟩ := by
        apply Fin.ext; simp [hr1]
      have hval2 : r2.val - k =
          (finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)
            (finCongr (Nat.add_assoc n (k + n) n) ⟨a1.val - k, by omega⟩)).val := by
        rw [← hsub_eq, hr2]; omega
      simp only [finCongr_apply, hval2]
  have hcomm : CliffordZXEq
      (comp (tens (id k) (zMerge n))
        (tens (n₁ := k + (n + n)) (n₂ := 0) (id (k + (n + n))) E))
      (comp (wire (finCongr (Nat.add_zero (k + n))))
        (comp (tens (id (k + n)) E) (tens (tens (id k) (zMerge n)) (id (k + n))))) := by
    have htz := CliffordZXEq.tens_zero_right (tens (id k) (zMerge n))
    rw [hk0, hk0'] at htz
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
      (CliffordZXEq.id_comp _)) ?_
    rw [hk0]
    refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_)
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hbot) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hcomm (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))

/-- **Monomial spider-nest elimination (block form, Eq. `eq:sn-x-spiders` / `eq:triortho-map2`)**:
for any `k` and `n ≥ 4`, the `2^n × (k + n)` phase-gadget matrix
`hstack (onesMatrix (2^n) k) (bitstringMatrix n)` at angle `π / 4` equals `id (k + n)` in
`CliffordS4Eq`. -/
theorem CliffordS4Eq.phaseGadgetDiag_monomialBlock_eq_id (k : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    CliffordS4Eq
      (phaseGadgetDiag (hstack (onesMatrix (2 ^ n) k) (bitstringMatrix n)) (π / 4))
      (id (k + n)) := by
  let wrap (f : ZXDiagram k n) : ZXDiagram (k + n) (k + n) :=
    comp (tens (id k) (zMerge n))
      (comp (wire (finCongr (Nat.add_assoc k n n)))
        (comp (tens (tens (id k) f) (id n))
          (tens (zCopy k) (id n))))
  -- Way A: in `CliffordS4Eq`, `spiderNestMap n ∘ xSpider k 1 0` separates into
  -- `zStateLayer n 0 ∘ zEffectLayer k 0`, so `wrap (...) ≈ id (k + n)`.
  have hsep_x : CliffordS4Eq (comp (spiderNestMap n) (xSpider k 1 0))
      (comp (zStateLayer n 0) (zEffectLayer k 0)) := by
    have hdel : CliffordZXEq (comp (zSpider 1 0 0) (xSpider k 1 0)) (zEffectLayer k 0) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.zEffectLayer_one 0))
        (CliffordZXEq.symm (CliffordZXEq.arrow_onesMatrix_one k))) ?_
      exact CliffordZXEq.arrow_delete_z (onesMatrix 1 k)
    refine CliffordS4Eq.trans
      (CliffordS4Eq.comp_cong (CliffordS4Eq.spiderNestMap_sep hn) (CliffordS4Eq.refl _)) ?_
    refine CliffordS4Eq.trans
      (CliffordS4Eq.ofClifford (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    exact CliffordS4Eq.comp_cong (CliffordS4Eq.refl _) (CliffordS4Eq.ofClifford hdel)
  have hwayA : CliffordS4Eq (wrap (comp (spiderNestMap n) (xSpider k 1 0))) (id (k + n)) := by
    have hwrap_sep :
        CliffordZXEq (wrap (comp (zStateLayer n 0) (zEffectLayer k 0))) (id (k + n)) := by
      dsimp only [wrap]
      have hk0 : finCongr (Nat.add_zero k) = Equiv.refl (Fin k) := by ext i; rfl
      have hdelk : CliffordZXEq (comp (tens (id k) (zEffectLayer k 0)) (zCopy k)) (id k) := by
        have h := CliffordZXEq.zCopy_delete_right k
        rw [hk0] at h
        exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) h
      have hsplit :
          CliffordZXEq (tens (tens (id k) (comp (zStateLayer n 0) (zEffectLayer k 0))) (id n))
          (comp (tens (tens (id k) (zStateLayer n 0)) (id n))
            (tens (tens (id k) (zEffectLayer k 0)) (id n))) := by
        refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_)
        exact CliffordZXEq.tens_cong
          (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _)))
          (CliffordZXEq.id_comp _)
      have hbot_del : CliffordZXEq
          (comp (tens (tens (id k) (zEffectLayer k 0)) (id n)) (tens (zCopy k) (id n)))
          (id (k + n)) :=
        CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.tens_cong hdelk (CliffordZXEq.id_comp _))
            (CliffordZXEq.id_tens_id k n))
      have hta2 := CliffordZXEq.tens_assoc (id k) (zStateLayer n 0) (id n)
      have hw_ass : finCongr (Nat.add_assoc k 0 n) =
          finAddCongr (Equiv.refl (Fin k)) (finCongr (Nat.zero_add n)).symm := by
        apply Equiv.ext; intro i; apply Fin.ext
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finAddCongr_val, Equiv.refl_apply]
        split_ifs <;> simp; omega
      rw [hw_ass] at hta2
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong hsplit (CliffordZXEq.refl _))
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
              (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hbot_del)
                (CliffordZXEq.comp_id _)))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hta2) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_comp _ _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_cong
        (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.id_comp _))
        (CliffordZXEq.zMerge_zStateLayer_left n)) (CliffordZXEq.id_tens_id k n)
    exact CliffordS4Eq.trans
      (CliffordS4Eq.comp_cong (CliffordS4Eq.refl _)
        (CliffordS4Eq.comp_cong (CliffordS4Eq.refl _)
          (CliffordS4Eq.comp_cong (CliffordS4Eq.tens_cong
            (CliffordS4Eq.tens_cong (CliffordS4Eq.refl _) hsep_x) (CliffordS4Eq.refl _))
            (CliffordS4Eq.refl _))))
      (CliffordS4Eq.ofClifford hwrap_sep)
  -- Way B: by `spiderNestMap_xSpider`, `wrap (spiderNestMap n ∘ xSpider k 1 0)` equals
  -- `phaseGadgetDiag (hstack (onesMatrix (2^n) k) (bitstringMatrix n)) (π / 4)`.
  have hwayB : CliffordZXEq (wrap (comp (spiderNestMap n) (xSpider k 1 0)))
      (phaseGadgetDiag (hstack (onesMatrix (2 ^ n) k) (bitstringMatrix n)) (π / 4)) := by
    let M := hstack (onesMatrix (2 ^ n) k) (bitstringMatrix n)
    let E : ZXDiagram (k + n) 0 := comp (zEffectLayer (2 ^ n) (π / 4)) (arrow M)
    let cs_n : ZXDiagram 0 (n + n) := comp (zCopy n) (zStateLayer n 0)
    have hn0 : finCongr (Nat.add_zero n) = Equiv.refl (Fin n) := by ext i; rfl
    have hk0 : (finCongr (Nat.add_zero k)).symm = Equiv.refl (Fin k) := by ext i; rfl
    have hsp : CliffordZXEq (comp (spiderNestMap n) (xSpider k 1 0))
        (comp (tens (id n) E) (comp (wire (leftShiftWire k n)) (tens (id k) cs_n))) := by
      refine CliffordZXEq.trans (CliffordZXEq.spiderNestMap_xSpider k n) ?_
      rw [hn0, hk0]
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _)))
    dsimp only [wrap]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong
          (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hsp) (CliffordZXEq.refl _))
          (CliffordZXEq.refl _)))) ?_
    have hsplit_mid : CliffordZXEq
        (tens (tens (id k) (comp (tens (id n) E)
          (comp (wire (leftShiftWire k n)) (tens (id k) cs_n)))) (id n))
        (comp (tens (tens (id k) (tens (id n) E)) (id n))
          (comp (wire (finAddCongr (finAddCongr (Equiv.refl (Fin k)) (leftShiftWire k n))
              (Equiv.refl (Fin n))))
            (tens (tens (id k) (tens (id k) cs_n)) (id n)))) := by
      refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _))
          (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (CliffordZXEq.trans (CliffordZXEq.comp_cong
                (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _))
              (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
                (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _))))
              (CliffordZXEq.id_comp _))))) ?_)
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      exact CliffordZXEq.tens_cong
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _)))
        (CliffordZXEq.id_comp _)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong hsplit_mid (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wrap_pull_effect E)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    -- Now reduce the remaining bottom diagram to `zCopy (k + n)`.
    have hbot_cs : CliffordZXEq
        (comp (tens (tens (id k) (tens (id k) cs_n)) (id n)) (tens (zCopy k) (id n)))
        (comp (wire ((finCongr (Nat.add_assoc (k + k) (n + n) n).symm).trans
            (finAddCongr (finCongr (Nat.add_assoc k k (n + n))) (Equiv.refl (Fin n)))))
          (tens (zCopy k) (comp (tens cs_n (id n)) (wire (finCongr (Nat.zero_add n)).symm)))) := by
      have hta_k := CliffordZXEq.tens_assoc (id k) (id k) cs_n
      have hk_in : finCongr (Nat.add_assoc k k 0) = Equiv.refl (Fin (k + k)) := by ext i; rfl
      rw [hk_in] at hta_k
      have htk : CliffordZXEq (tens (m₁ := k) (m₂ := k + 0) (id k) (tens (id k) cs_n))
          (comp (wire (finCongr (Nat.add_assoc k k (n + n))))
            (tens (m₁ := k + k) (m₂ := 0) (id (k + k)) cs_n)) := by
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm hta_k) ?_
        exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.tens_cong (CliffordZXEq.id_tens_id k k) (CliffordZXEq.refl _))
      have hta_kn := CliffordZXEq.tens_assoc (id (k + k)) cs_n (id n)
      have hkn_in : finCongr (Nat.add_assoc (k + k) 0 n) =
          finAddCongr (Equiv.refl (Fin (k + k))) (finCongr (Nat.zero_add n)).symm := by
        apply Equiv.ext; intro i; apply Fin.ext
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finAddCongr_val, Equiv.refl_apply]
        split_ifs <;> simp; omega
      rw [hkn_in] at hta_kn
      have hta_kn' : CliffordZXEq (tens (tens (id (k + k)) cs_n) (id n))
          (comp (wire (finCongr (Nat.add_assoc (k + k) (n + n) n)).symm)
            (comp (tens (id (k + k)) (tens cs_n (id n)))
              (tens (id (k + k)) (wire (finCongr (Nat.zero_add n)).symm)))) := by
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.wire_inv_left
            (finCongr (Nat.add_assoc (k + k) (n + n) n)))) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans hta_kn (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _))))
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.tens_cong htk
            (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) hta_kn')))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) (CliffordZXEq.refl _))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      exact CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _)
    have hw_main : (((finCongr (Nat.add_assoc (k + k) (n + n) n).symm).trans
        (finAddCongr (finCongr (Nat.add_assoc k k (n + n))) (Equiv.refl (Fin n)))).trans
          ((finAddCongr (finAddCongr (Equiv.refl (Fin k)) (leftShiftWire k n))
            (Equiv.refl (Fin n))).trans (wrapTopWire k n))) =
        (finAddCongr (Equiv.refl (Fin (k + k))) (zMergeLeftWire n)).trans
          (midSwap k k (n + n) n) := by
      apply Equiv.ext; intro x; apply Fin.ext
      simp only [Equiv.trans_apply, wrapTopWire, zMergeLeftWire, finCongr_symm, finCongr_apply,
        Fin.val_cast]
      set x1 := finAddCongr (finCongr (Nat.add_assoc k k (n + n))) (Equiv.refl (Fin n))
        ((finCongr (Nat.add_assoc (k + k) (n + n) n)).symm x)
      have hx1 : x1.val = _ := finAddCongr_val (finCongr (Nat.add_assoc k k (n + n)))
        (Equiv.refl (Fin n)) ((finCongr (Nat.add_assoc (k + k) (n + n) n)).symm x)
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_apply] at hx1
      set x2 := finAddCongr (finAddCongr (Equiv.refl (Fin k)) (leftShiftWire k n))
        (Equiv.refl (Fin n)) x1
      have hx2 : x2.val = _ := finAddCongr_val
        (finAddCongr (Equiv.refl (Fin k)) (leftShiftWire k n)) (Equiv.refl (Fin n)) x1
      set x3 := finCongr (Nat.add_assoc k (n + (k + n)) n) x2
      have hx3 : x3.val = x2.val := rfl
      set x4 := finAddCongr (Equiv.refl (Fin k)) (finCongr (Nat.add_assoc n (k + n) n)) x3
      have hx4 : x4.val = _ := finAddCongr_val (Equiv.refl (Fin k))
        (finCongr (Nat.add_assoc n (k + n) n)) x3
      set x5 := finAddCongr (Equiv.refl (Fin k))
        (finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)) x4
      have hx5 : x5.val = _ := finAddCongr_val (Equiv.refl (Fin k))
        (finAddCongr (Equiv.refl (Fin n)) (blockSwap (k + n) n)) x4
      set x6 := finAddCongr (Equiv.refl (Fin k))
        (finCongr (Nat.add_assoc n n (k + n)).symm) x5
      have hx6 : x6.val = _ := finAddCongr_val (Equiv.refl (Fin k))
        (finCongr (Nat.add_assoc n n (k + n)).symm) x5
      set y1 := finAddCongr (Equiv.refl (Fin (k + k))) (zMergeLeftWire n) x
      have hy1 : y1.val = _ := finAddCongr_val (Equiv.refl (Fin (k + k))) (zMergeLeftWire n) x
      have hy2 := midSwap_val k k (n + n) n y1
      change x6.val = (midSwap k k (n + n) n y1).val
      rw [hy2]
      have hx_cases : x.val < k ∨ (k ≤ x.val ∧ x.val < k + k) ∨
          (k + k ≤ x.val ∧ x.val < k + k + n) ∨ (k + k + n ≤ x.val ∧ x.val < k + k + 2 * n) ∨
          (k + k + 2 * n ≤ x.val ∧ x.val < k + k + 3 * n) := by omega
      rcases hx_cases with h | h | h | h | h
      · split_ifs at hx1 <;> (try omega)
        split_ifs at hx2 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin k)) (leftShiftWire k n)] at hx2
        dsimp only at hx2; split_ifs at hx2 <;> (try omega)
        simp only [Equiv.refl_apply] at hx2
        split_ifs at hx4 <;> (try omega); simp only [Equiv.refl_apply] at hx4
        split_ifs at hx5 <;> (try omega); simp only [Equiv.refl_apply] at hx5
        split_ifs at hx6 <;> (try omega); simp only [Equiv.refl_apply] at hx6
        split_ifs at hy1 <;> (try omega); simp only [Equiv.refl_apply] at hy1
        split_ifs <;> omega
      · split_ifs at hx1 <;> (try omega)
        split_ifs at hx2 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin k)) (leftShiftWire k n)] at hx2
        dsimp only at hx2; split_ifs at hx2 <;> (try omega)
        rw [leftShiftWire_val] at hx2; dsimp only at hx2; split_ifs at hx2 <;> (try omega)
        split_ifs at hx4 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx4
        split_ifs at hx5 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin n)) (blockSwap (k + n) n)] at hx5
        dsimp only at hx5; split_ifs at hx5 <;> (try omega)
        rw [blockSwap_val] at hx5; dsimp only at hx5; split_ifs at hx5 <;> (try omega)
        split_ifs at hx6 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx6
        split_ifs at hy1 <;> (try omega); simp only [Equiv.refl_apply] at hy1
        split_ifs <;> omega
      · split_ifs at hx1 <;> (try omega)
        split_ifs at hx2 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin k)) (leftShiftWire k n)] at hx2
        dsimp only at hx2; split_ifs at hx2 <;> (try omega)
        rw [leftShiftWire_val] at hx2; dsimp only at hx2; split_ifs at hx2 <;> (try omega)
        split_ifs at hx4 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx4
        split_ifs at hx5 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin n)) (blockSwap (k + n) n)] at hx5
        dsimp only at hx5; split_ifs at hx5 <;> (try omega)
        simp only [Equiv.refl_apply] at hx5
        split_ifs at hx6 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx6
        split_ifs at hy1 <;> (try omega)
        simp only [zMergeLeftWire, Equiv.trans_apply, finCongr_symm, finCongr_apply,
          Fin.val_cast] at hy1
        rw [finAddCongr_val (Equiv.refl (Fin n)) (blockSwap n n)] at hy1
        simp only [Fin.val_cast] at hy1
        split_ifs at hy1 <;> (try omega)
        simp only [Equiv.refl_apply] at hy1
        split_ifs <;> omega
      · split_ifs at hx1 <;> (try omega)
        split_ifs at hx2 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin k)) (leftShiftWire k n)] at hx2
        dsimp only at hx2; split_ifs at hx2 <;> (try omega)
        rw [leftShiftWire_val] at hx2; dsimp only at hx2; split_ifs at hx2 <;> (try omega)
        split_ifs at hx4 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx4
        split_ifs at hx5 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin n)) (blockSwap (k + n) n)] at hx5
        dsimp only at hx5; split_ifs at hx5 <;> (try omega)
        rw [blockSwap_val] at hx5; dsimp only at hx5; split_ifs at hx5 <;> (try omega)
        split_ifs at hx6 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx6
        split_ifs at hy1 <;> (try omega)
        simp only [zMergeLeftWire, Equiv.trans_apply, finCongr_symm, finCongr_apply,
          Fin.val_cast] at hy1
        rw [finAddCongr_val (Equiv.refl (Fin n)) (blockSwap n n)] at hy1
        simp only [Fin.val_cast] at hy1
        split_ifs at hy1 <;> (try omega)
        rw [blockSwap_val] at hy1; dsimp only at hy1; split_ifs at hy1 <;> (try omega)
        split_ifs <;> omega
      · split_ifs at hx1 <;> (try omega)
        split_ifs at hx2 <;> (try omega); simp only [Equiv.refl_apply] at hx2
        split_ifs at hx4 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx4
        split_ifs at hx5 <;> (try omega)
        rw [finAddCongr_val (Equiv.refl (Fin n)) (blockSwap (k + n) n)] at hx5
        dsimp only at hx5; split_ifs at hx5 <;> (try omega)
        rw [blockSwap_val] at hx5; dsimp only at hx5; split_ifs at hx5 <;> (try omega)
        split_ifs at hx6 <;> (try omega)
        simp only [finCongr_apply, Fin.val_cast] at hx6
        split_ifs at hy1 <;> (try omega)
        simp only [zMergeLeftWire, Equiv.trans_apply, finCongr_symm, finCongr_apply,
          Fin.val_cast] at hy1
        rw [finAddCongr_val (Equiv.refl (Fin n)) (blockSwap n n)] at hy1
        simp only [Fin.val_cast] at hy1
        split_ifs at hy1 <;> (try omega)
        rw [blockSwap_val] at hy1; dsimp only at hy1; split_ifs at hy1 <;> (try omega)
        split_ifs <;> omega
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hbot_cs)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.wire_comp _ _))
          (CliffordZXEq.wire_comp_eq hw_main))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.id_tens_id k n))) (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.midSwap_natural (id k) (id k) (zMerge n) (id n))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.zCopy_add k n))
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.id_tens_id k k) (CliffordZXEq.refl _))
      (CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _))
        (CliffordZXEq.tens_comp _ _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    exact CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.id_comp _))
      (CliffordZXEq.zMerge_left_zCopy_zStateLayer n)
  exact CliffordS4Eq.trans (CliffordS4Eq.symm (CliffordS4Eq.ofClifford hwayB)) hwayA

end ZXDiagram

end Papers.arxiv_2404_07828
