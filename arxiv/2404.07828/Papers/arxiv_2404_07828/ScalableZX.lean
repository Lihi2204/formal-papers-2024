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


public import Papers.arxiv_2404_07828.ScalableArrows

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Scalable ZX-Calculus: Arrow Composition, Block Rules, and Permutations

This module proves the full scalable arrow algebra of Section 1.2 (Eqs. `eq:arrow-copy`,
`eq:arrow-block-matrix`) of Kissinger and van de Wetering (`arXiv:2404.07828`) purely in
`CliffordZXEq`: `arrow_copy_z`, `arrow_delete_z`, `rowArrow_comp_arrow`, `arrow_comp`,
`arrow_vstack`, `rowArrow_append`, `arrow_hstack`, `arrow_block`, `arrow_id`, `arrow_perm`,
`wire_comp_arrow`, `arrow_comp_wire`, `zCopy_wire`, and `arrow_copy_x`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram


/-- **Scalable Z-copy law for arrows** (Eq. `eq:arrow-copy` left). -/
private theorem zEffectLayer_zero_copy_cancel (m : ℕ) :
    CliffordZXEq (comp (tens (zEffectLayer m 0) (zEffectLayer m 0)) (zCopy m))
      (zEffectLayer m 0) := by
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have hm0 : finCongr (Nat.add_zero m) = Equiv.refl (Fin m) := by ext i; rfl
  have hsp : CliffordZXEq (tens (zEffectLayer m 0) (zEffectLayer m 0))
      (comp (tens (zEffectLayer m 0) (id 0)) (tens (id m) (zEffectLayer m 0))) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
  have htz := CliffordZXEq.tens_zero_right (zEffectLayer m 0)
  rw [h00, hm0] at htz
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (by have h := CliffordZXEq.zCopy_delete_right m; rw [hm0] at h; exact h))) ?_
  exact CliffordZXEq.comp_id _

theorem CliffordZXEq.arrow_copy_z {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    CliffordZXEq (comp (zCopy n) (arrow A))
      (comp (tens (arrow A) (arrow A)) (zCopy m)) := by
  induction n with
  | zero =>
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.symm (zEffectLayer_zero_copy_cancel m))
  | succ n ih =>
    let A' : Matrix (Fin n) (Fin m) (ZMod 2) := fun i j ↦ A i.castSucc j
    let r : Fin m → ZMod 2 := A (Fin.last n)
    have hnat := CliffordZXEq.midSwap_natural (arrow A') (arrow A') (rowArrow r) (rowArrow r)
    have hcopy4 : CliffordZXEq
        (comp (wire (midSwap m m m m)) (comp (tens (zCopy m) (zCopy m)) (zCopy m)))
        (comp (tens (zCopy m) (zCopy m)) (zCopy m)) := by
      clear A A' r hnat ih
      induction m with
      | zero =>
        have hm : midSwap 0 0 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
        rw [hm]; exact CliffordZXEq.id_comp _
      | succ m ihm =>
        have hz4_1 : CliffordZXEq
            (comp (wire (midSwap 1 1 1 1))
              (comp (tens (zSpider 1 2 0) (zSpider 1 2 0)) (zSpider 1 2 0)))
            (comp (tens (zSpider 1 2 0) (zSpider 1 2 0)) (zSpider 1 2 0)) := by
          have hz14 : CliffordZXEq (comp (tens (zSpider 1 2 0) (zSpider 1 2 0)) (zSpider 1 2 0))
              (zSpider 1 4 0) := by
            have hstep1 : CliffordZXEq (comp (tens (id 1) (zSpider 1 2 0)) (zSpider 1 2 0))
                (zSpider 1 3 0) := by
              have hf := CliffordZXEq.zSpider_fuse 1 1 0 2 0 0
              have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
              have he1 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
              have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
              have he3 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
              rw [he1, he2] at htz; rw [he3] at hf
              refine CliffordZXEq.trans ?_ (by simpa using hf)
              refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ?_)
              exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
                (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
                  (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
            have hstep2 : CliffordZXEq (comp (tens (zSpider 1 2 0) (id 2)) (zSpider 1 3 0))
                (zSpider 1 4 0) := by
              have hf := CliffordZXEq.zSpider_fuse 1 2 0 2 0 0
              have htz := CliffordZXEq.tens_zero_right (zSpider 1 3 0)
              have he1 : finCongr (Nat.add_zero 3) = Equiv.refl (Fin 3) := by ext i; rfl
              have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
              have he3 : finCongr (Nat.add_assoc 2 1 0) = Equiv.refl (Fin 3) := by ext i; rfl
              rw [he1, he2] at htz; rw [he3] at hf
              have hsw := CliffordZXEq.tens_swap (zSpider 1 2 0) (id 2)
              have hpo := CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 2 2) 0
              have hpi := CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 2) 0
              have h13 : CliffordZXEq (comp (wire (blockSwap 1 2)) (zSpider 1 3 0))
                  (zSpider 1 3 0) :=
                CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                  (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hpi
              have hinv2 : CliffordZXEq (comp (wire (blockSwap 2 2)) (wire (blockSwap 2 2)))
                  (id 4) :=
                CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
                  (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide))
              refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
              refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hinv2)
                (CliffordZXEq.refl _)) ?_
              refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
              refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
                  (CliffordZXEq.comp_cong hsw (CliffordZXEq.refl _)))) ?_
              refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
                  (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h13))) ?_
              have hfuse2 : CliffordZXEq (comp (tens (id 2) (zSpider 1 2 0)) (zSpider 1 3 0))
                  (zSpider 1 4 0) := by
                refine CliffordZXEq.trans ?_ (by simpa using hf)
                refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ?_)
                exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
                  (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
                    (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
              exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hfuse2)
                (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                  (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hpo)
            have hsp : CliffordZXEq (tens (zSpider 1 2 0) (zSpider 1 2 0))
                (comp (tens (zSpider 1 2 0) (id 2)) (tens (id 1) (zSpider 1 2 0))) :=
              CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
                (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
            exact CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _))
              (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
                (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hstep1) hstep2))
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hz14) ?_
          refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hz14)
          exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
            (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (midSwap 1 1 1 1) 0)
        let e4 : Fin (((m + m) + (m + m)) + (2 + 2)) ≃
            Fin (((m + 1) + (m + 1)) + ((m + 1) + (m + 1))) :=
          (midSwap (m + m) (m + m) 2 2).trans
            (finAddCongr (midSwap m m 1 1) (midSwap m m 1 1))
        have hsplit4 : CliffordZXEq (comp (tens (zCopy (m + 1)) (zCopy (m + 1))) (zCopy (m + 1)))
            (comp (wire e4)
              (tens (comp (tens (zCopy m) (zCopy m)) (zCopy m))
                (comp (tens (zSpider 1 2 0) (zSpider 1 2 0)) (zSpider 1 2 0)))) := by
          have htop : CliffordZXEq (tens (zCopy (m + 1)) (zCopy (m + 1)))
              (comp (wire (finAddCongr (midSwap m m 1 1) (midSwap m m 1 1)))
                (tens (tens (zCopy m) (zSpider 1 2 0)) (tens (zCopy m) (zSpider 1 2 0)))) :=
            CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
              (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
          have hnat4 := CliffordZXEq.midSwap_natural (zCopy m) (zCopy m)
            (zSpider 1 2 0) (zSpider 1 2 0)
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop (CliffordZXEq.refl _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
              (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat4) (CliffordZXEq.refl _)))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
          exact CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
            (CliffordZXEq.tens_comp _ _ _ _)
        have hw4 : e4.trans (midSwap (m + 1) (m + 1) (m + 1) (m + 1)) =
            (finAddCongr (midSwap m m m m) (midSwap 1 1 1 1)).trans e4 := by
          apply Equiv.ext; intro k; apply Fin.ext
          simp only [e4, Equiv.trans_apply]
          set x1 := midSwap (m + m) (m + m) 2 2 k
          have hx1 : x1.val = _ := midSwap_val (m + m) (m + m) 2 2 k
          set x2 := finAddCongr (midSwap m m 1 1) (midSwap m m 1 1) x1
          have hx2 : x2.val = _ := finAddCongr_val (midSwap m m 1 1) (midSwap m m 1 1) x1
          have hx3 := midSwap_val (m + 1) (m + 1) (m + 1) (m + 1) x2
          set y1 := finAddCongr (midSwap m m m m) (midSwap 1 1 1 1) k
          have hy1 : y1.val = _ := finAddCongr_val (midSwap m m m m) (midSwap 1 1 1 1) k
          set y2 := midSwap (m + m) (m + m) 2 2 y1
          have hy2 : y2.val = _ := midSwap_val (m + m) (m + m) 2 2 y1
          have hy3 := finAddCongr_val (midSwap m m 1 1) (midSwap m m 1 1) y2
          change (midSwap (m + 1) (m + 1) (m + 1) (m + 1) x2).val =
            (finAddCongr (midSwap m m 1 1) (midSwap m m 1 1) y2).val
          rw [hx3, hy3]
          have hk_cases : k.val < m ∨ (m ≤ k.val ∧ k.val < 2 * m) ∨
              (2 * m ≤ k.val ∧ k.val < 3 * m) ∨ (3 * m ≤ k.val ∧ k.val < 4 * m) ∨
              k.val = 4 * m ∨ k.val = 4 * m + 1 ∨ k.val = 4 * m + 2 ∨ k.val = 4 * m + 3 := by
            omega
          rcases hk_cases with h | h | h | h | h | h | h | h <;>
          · split_ifs at hx1 <;> (try omega)
            split_ifs at hx2 <;> (try omega)
            rw [midSwap_val] at hx2; dsimp only at hx2
            split_ifs at hx2 <;> (try omega)
            split_ifs at hy1 <;> (try omega)
            rw [midSwap_val] at hy1; dsimp only at hy1
            split_ifs at hy1 <;> (try omega)
            split_ifs at hy2 <;> (try omega)
            split_ifs <;> (try omega)
            rw [midSwap_val]; dsimp only
            split_ifs <;> omega
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsplit4) ?_
        refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hsplit4)
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hw4)
            (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _))) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
        exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong ihm hz4_1)
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (ih A') (CliffordZXEq.rowArrow_copy_z r)))
          (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong hnat (CliffordZXEq.refl _))) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hcopy4) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _)

/-- `zEffectLayer n 0` deletes `arrow A`. -/
theorem CliffordZXEq.arrow_delete_z {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    CliffordZXEq (comp (zEffectLayer n 0) (arrow A)) (zEffectLayer m 0) := by
  induction n with
  | zero => exact CliffordZXEq.id_comp _
  | succ n ih =>
    let A' : Matrix (Fin n) (Fin m) (ZMod 2) := fun i j ↦ A i.castSucc j
    let r : Fin m → ZMod 2 := A (Fin.last n)
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    rw [h00]
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (ih A') (CliffordZXEq.rowArrow_delete_z r)))
      (CliffordZXEq.refl _)) (zEffectLayer_zero_copy_cancel m)

/-- Row arrow composed with matrix arrow: `rowArrow v ∘ arrow B ≈ rowArrow (v ᵥ* B)`. -/
theorem CliffordZXEq.rowArrow_comp_arrow {n m : ℕ}
    (v : Fin n → ZMod 2) (B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    CliffordZXEq (comp (rowArrow v) (arrow B)) (rowArrow (v ᵥ* B)) := by
  induction n with
  | zero =>
    have hv0 : v ᵥ* B = 0 := by ext j; simp [vecMul]
    rw [hv0]; exact CliffordZXEq.symm (CliffordZXEq.rowArrow_zero m)
  | succ n ih =>
    let v' : Fin n → ZMod 2 := fun i ↦ v i.castSucc
    let B' : Matrix (Fin n) (Fin m) (ZMod 2) := fun i j ↦ B i.castSucc j
    let r : Fin m → ZMod 2 := B (Fin.last n)
    rw [rowArrow_succ]
    by_cases hv : v (Fin.last n) = 1
    · simp only [hv, ↓reduceIte]
      have hvb : v ᵥ* B = v' ᵥ* B' + r := by
        ext j
        simp only [vecMul, dotProduct, Pi.add_apply, Fin.sum_univ_castSucc, hv, one_mul]
        rfl
      rw [hvb]
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong
            (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.tens_cong (ih v' B') (CliffordZXEq.id_comp _)))
            (CliffordZXEq.refl _)))) ?_
      exact CliffordZXEq.rowArrow_add (v' ᵥ* B') r
    · have hv0 : v (Fin.last n) = 0 := by
        generalize hb : v (Fin.last n) = b at hv ⊢
        fin_cases b
        · rfl
        · exact absurd rfl hv
      simp only [hv, ↓reduceIte]
      have hvb : v ᵥ* B = v' ᵥ* B' := by
        ext j
        simp only [vecMul, dotProduct, Fin.sum_univ_castSucc, hv0, zero_mul, add_zero]
        rfl
      rw [hvb]
      have hsp : CliffordZXEq (tens (rowArrow (v' ᵥ* B')) (zEffectLayer m 0))
          (comp (tens (rowArrow (v' ᵥ* B')) (id 0)) (tens (id m) (zEffectLayer m 0))) :=
        CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong
            (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.tens_cong (ih v' B') (CliffordZXEq.rowArrow_delete_z r)))
            (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.tens_zero_right (rowArrow (v' ᵥ* B'))) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.zCopy_delete_right m)) (CliffordZXEq.comp_id _)

/-- **Arrow composition rule**: `arrow A ∘ arrow B ≈ arrow (A * B)` in `CliffordZXEq`. -/
theorem CliffordZXEq.arrow_comp {p n m : ℕ}
    (A : Matrix (Fin p) (Fin n) (ZMod 2)) (B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    CliffordZXEq (comp (arrow A) (arrow B)) (arrow (A * B)) := by
  induction p with
  | zero => exact CliffordZXEq.arrow_delete_z B
  | succ p ih =>
    let A' : Matrix (Fin p) (Fin n) (ZMod 2) := fun i j ↦ A i.castSucc j
    let r : Fin n → ZMod 2 := A (Fin.last p)
    have hAB' : (fun i : Fin p ↦ fun j : Fin m ↦ (A * B) i.castSucc j) = A' * B := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hABr : (A * B) (Fin.last p) = r ᵥ* B := by
      ext j; simp [r, vecMul, Matrix.mul_apply, dotProduct]
    have hstep : CliffordZXEq
        (comp (comp (tens (arrow A') (rowArrow r)) (zCopy n)) (arrow B))
        (comp (tens (arrow (A' * B)) (rowArrow (r ᵥ* B))) (zCopy m)) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.arrow_copy_z B)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (ih A') (CliffordZXEq.rowArrow_comp_arrow r B))
    rw [arrow_succ, arrow_succ, hAB', hABr]
    exact hstep

/-- **Vertical block stacking** (Eq. `eq:arrow-block-matrix` left). -/
theorem CliffordZXEq.arrow_vstack {k₁ k₂ m : ℕ}
    (A : Matrix (Fin k₁) (Fin m) (ZMod 2)) (B : Matrix (Fin k₂) (Fin m) (ZMod 2)) :
    CliffordZXEq (arrow (vstack A B)) (comp (tens (arrow A) (arrow B)) (zCopy m)) := by
  induction k₂ with
  | zero =>
    have hAB : vstack A B = A := by
      ext i j
      change Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) (Fin.castAdd 0 i) = A i j
      rw [Fin.addCases_left]
    have hsp : CliffordZXEq (tens (arrow A) (zEffectLayer m 0))
        (comp (tens (arrow A) (id 0)) (tens (id m) (zEffectLayer m 0))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
    have htz := CliffordZXEq.tens_zero_right (arrow A)
    have h1 : finCongr (Nat.add_zero k₁) = Equiv.refl (Fin k₁) := by ext i; rfl
    rw [h1] at htz
    rw [hAB]
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) htz)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.zCopy_delete_right m)) (CliffordZXEq.comp_id _)
  | succ k₂ ih =>
    let B' : Matrix (Fin k₂) (Fin m) (ZMod 2) := fun i j ↦ B i.castSucc j
    let r : Fin m → ZMod 2 := B (Fin.last k₂)
    have hsub : (fun i : Fin (k₁ + k₂) ↦ fun j : Fin m ↦ vstack A B i.castSucc j) =
        vstack A B' := by
      ext i j
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · have h : (Fin.castAdd k₂ i₁).castSucc = Fin.castAdd (k₂ + 1) i₁ := by ext; simp
        rw [h, vstack_castAdd, vstack_castAdd]
      · have h : (Fin.natAdd k₁ i₂).castSucc = Fin.natAdd k₁ i₂.castSucc := by ext; simp
        rw [h, vstack_natAdd, vstack_natAdd]
    have hlast : vstack A B (Fin.last (k₁ + k₂)) = r := by
      ext j
      have h : Fin.last (k₁ + k₂) = Fin.natAdd k₁ (Fin.last k₂) := by ext; simp
      rw [h, vstack_natAdd]
    have hta := CliffordZXEq.tens_assoc (arrow A) (arrow B') (rowArrow r)
    have h1 : finCongr (Nat.add_assoc k₁ k₂ 1) = Equiv.refl (Fin (k₁ + k₂ + 1)) := by ext i; rfl
    rw [h1] at hta
    have hstep : CliffordZXEq
        (comp (tens (arrow (vstack A B')) (rowArrow r)) (zCopy m))
        (comp (tens (n₁ := k₁) (n₂ := k₂ + 1) (arrow A)
          (comp (tens (arrow B') (rowArrow r)) (zCopy m))) (zCopy m)) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.tens_cong (ih B') (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hta)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.zCopy_assoc m)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.refl _)))
        (CliffordZXEq.refl _)
    have hL : arrow (vstack A B) = comp (tens (arrow (vstack A B')) (rowArrow r)) (zCopy m) := by
      change comp (tens (arrow (fun i : Fin (k₁ + k₂) ↦ fun j : Fin m ↦ vstack A B i.castSucc j))
        (rowArrow (vstack A B (Fin.last (k₁ + k₂))))) (zCopy m) = _
      rw [hsub, hlast]
    rw [hL]
    exact hstep

/-- `rowArrow (Fin.addCases u v) ≈ xSpider 2 1 0 ∘ (rowArrow u ⊗ rowArrow v)`. -/
theorem CliffordZXEq.rowArrow_append {m₁ m₂ : ℕ} (u : Fin m₁ → ZMod 2) (v : Fin m₂ → ZMod 2) :
    CliffordZXEq (rowArrow (Fin.addCases u v))
      (comp (xSpider 2 1 0) (tens (rowArrow u) (rowArrow v))) := by
  induction m₂ with
  | zero =>
    have heq : (fun i : Fin (m₁ + 0) ↦ Fin.addCases (motive := fun _ ↦ ZMod 2) u v i) = u := by
      ext i
      change Fin.addCases (motive := fun _ ↦ ZMod 2) u v (Fin.castAdd 0 i) = u i
      rw [Fin.addCases_left]
    have hxr := CliffordZXEq.xSpider_zero_right
    have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
    have hm1 : finCongr (Nat.add_zero m₁) = Equiv.refl (Fin m₁) := by ext i; rfl
    rw [h10] at hxr
    have hxr' : CliffordZXEq (comp (xSpider 2 1 0) (tens (id 1) (xSpider 0 1 0))) (id 1) :=
      CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hxr
    have hsp : CliffordZXEq (tens (rowArrow u) (xSpider 0 1 0))
        (comp (tens (id 1) (xSpider 0 1 0)) (tens (rowArrow u) (id 0))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
    have htz := CliffordZXEq.tens_zero_right (rowArrow u)
    rw [h10, hm1] at htz
    change CliffordZXEq (rowArrow (fun i : Fin (m₁ + 0) ↦ Fin.addCases u v i)) _
    rw [heq]
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsp) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hxr' (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
  | succ m₂ ih =>
    let v' : Fin m₂ → ZMod 2 := fun i ↦ v i.castSucc
    have hsub : (fun i : Fin (m₁ + m₂) ↦ Fin.addCases (m := m₁) (n := m₂ + 1) u v i.castSucc) =
        Fin.addCases (m := m₁) (n := m₂) u v' := by
      ext i
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · have h : (Fin.castAdd m₂ i₁).castSucc = Fin.castAdd (m₂ + 1) i₁ := by ext; simp
        rw [h, Fin.addCases_left, Fin.addCases_left]
      · have h : (Fin.natAdd m₁ i₂).castSucc = Fin.natAdd m₁ i₂.castSucc := by ext; simp
        rw [h, Fin.addCases_right, Fin.addCases_right]
    have hlast : Fin.addCases (m := m₁) (n := m₂ + 1) u v (Fin.last (m₁ + m₂)) =
        v (Fin.last m₂) := by
      have h : Fin.last (m₁ + m₂) = Fin.natAdd m₁ (Fin.last m₂) := by ext; simp
      rw [h, Fin.addCases_right]
    have hm_ass : finCongr (Nat.add_assoc m₁ m₂ 1) = Equiv.refl (Fin (m₁ + m₂ + 1)) := by
      ext i; rfl
    have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> rfl
    have hL_eq : rowArrow (Fin.addCases u v) =
        if v (Fin.last m₂) = 1 then
          comp (xSpider 2 1 0) (tens (rowArrow (Fin.addCases u v')) (id 1))
        else
          comp (wire (finCongr (Nat.add_zero 1)))
            (tens (rowArrow (Fin.addCases u v')) (zSpider 1 0 0)) := by
      change (if Fin.addCases (m := m₁) (n := m₂ + 1) u v (Fin.last (m₁ + m₂)) = (1 : ZMod 2) then
          comp (xSpider 2 1 0)
            (tens (rowArrow (fun i : Fin (m₁ + m₂) ↦
              Fin.addCases (m := m₁) (n := m₂ + 1) u v i.castSucc)) (id 1))
        else
          comp (wire (finCongr (Nat.add_zero 1)))
            (tens (rowArrow (fun i : Fin (m₁ + m₂) ↦
              Fin.addCases (m := m₁) (n := m₂ + 1) u v i.castSucc)) (zSpider 1 0 0))) = _
      rw [hsub, hlast]
    rw [hL_eq, rowArrow_succ]
    by_cases hv : v (Fin.last m₂) = 1
    · simp only [hv, ↓reduceIte]
      have hta := CliffordZXEq.tens_assoc (rowArrow u) (rowArrow v') (id 1)
      rw [h111, hm_ass] at hta
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong (ih v') (CliffordZXEq.symm (CliffordZXEq.id_comp _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.tens_comp (xSpider 2 1 0)
          (tens (rowArrow u) (rowArrow v')) (id 1) (id 1)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.xSpider_add_assoc
        (CliffordZXEq.refl _)) ?_
      rw [h111]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans hta (CliffordZXEq.comp_id _)))) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _))
    · simp only [hv, ↓reduceIte]
      have hta := CliffordZXEq.tens_assoc (rowArrow u) (rowArrow v') (zSpider 1 0 0)
      have h110 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [h110, hm_ass] at hta
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong (ih v') (CliffordZXEq.symm (CliffordZXEq.id_comp _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.tens_comp (xSpider 2 1 0)
          (tens (rowArrow u) (rowArrow v')) (id 0) (zSpider 1 0 0)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.tens_zero_right (xSpider 2 1 0)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      have hw : finCongr (Nat.add_zero 2) =
          finAddCongr (Equiv.refl (Fin 1)) (finCongr (Nat.add_zero 1)) := by
        ext i; fin_cases i <;> decide
      rw [hw]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens (Equiv.refl (Fin 1))
          (finCongr (Nat.add_zero 1))))
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans hta (CliffordZXEq.comp_id _)))) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _))

/-- Helper factoring the `midSwap` naturality pull shared by `arrow_hstack`, `arrow_block`, and
`arrow_perm`. -/
private theorem CliffordZXEq.tens_comp_midSwap_pull
    {m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ k₁ k₂ p₁ p₂ : ℕ}
    (u₁ : ZXDiagram (n₁ + n₃) k₁) (u₂ : ZXDiagram (n₂ + n₄) k₂)
    (d₁ : ZXDiagram m₁ n₁) (d₂ : ZXDiagram m₂ n₂)
    (d₃ : ZXDiagram m₃ n₃) (d₄ : ZXDiagram m₄ n₄)
    (v₁ : ZXDiagram p₁ (m₁ + m₂)) (v₂ : ZXDiagram p₂ (m₃ + m₄)) :
    CliffordZXEq
      (comp (tens (comp u₁ (tens d₁ d₃)) (comp u₂ (tens d₂ d₄)))
        (comp (wire (midSwap m₁ m₂ m₃ m₄)) (tens v₁ v₂)))
      (comp (comp (tens u₁ u₂) (wire (midSwap n₁ n₂ n₃ n₄)))
        (tens (comp (tens d₁ d₂) v₁) (comp (tens d₃ d₄) v₂))) := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.tens_comp u₁ (tens d₁ d₃) u₂ (tens d₂ d₄)))
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.midSwap_natural d₁ d₂ d₃ d₄))
        (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.tens_comp _ _ _ _)

/-- **Horizontal block stacking** (Eq. `eq:arrow-block-matrix` middle). -/
theorem CliffordZXEq.arrow_hstack {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n) (Fin m₂) (ZMod 2)) :
    CliffordZXEq (arrow (hstack A B)) (comp (xAdd n) (tens (arrow A) (arrow B))) := by
  induction n with
  | zero =>
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    refine CliffordZXEq.trans (CliffordZXEq.zEffectLayer_add m₁ m₂ 0) ?_
    rw [h00]; exact CliffordZXEq.refl _
  | succ n ih =>
    let A' : Matrix (Fin n) (Fin m₁) (ZMod 2) := fun i j ↦ A i.castSucc j
    let B' : Matrix (Fin n) (Fin m₂) (ZMod 2) := fun i j ↦ B i.castSucc j
    let rA : Fin m₁ → ZMod 2 := A (Fin.last n)
    let rB : Fin m₂ → ZMod 2 := B (Fin.last n)
    have hsub : (fun i : Fin n ↦ fun j : Fin (m₁ + m₂) ↦ hstack A B i.castSucc j) =
        hstack A' B' := by
      ext i j
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · rw [hstack_castAdd, hstack_castAdd]
      · rw [hstack_natAdd, hstack_natAdd]
    have hlast : hstack A B (Fin.last n) = Fin.addCases rA rB := by
      ext j
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp [rA, rB]
    have hstep : CliffordZXEq
        (comp (tens (arrow (hstack A' B')) (rowArrow (Fin.addCases rA rB))) (zCopy (m₁ + m₂)))
        (comp (comp (tens (xAdd n) (xSpider 2 1 0)) (wire (midSwap n 1 n 1)))
          (tens (comp (tens (arrow A') (rowArrow rA)) (zCopy m₁))
            (comp (tens (arrow B') (rowArrow rB)) (zCopy m₂)))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.tens_cong (ih A' B') (CliffordZXEq.rowArrow_append rA rB))
        (CliffordZXEq.zCopy_add m₁ m₂)) ?_
      exact CliffordZXEq.tens_comp_midSwap_pull (xAdd n) (xSpider 2 1 0)
        (arrow A') (rowArrow rA) (arrow B') (rowArrow rB) (zCopy m₁) (zCopy m₂)
    rw [arrow_succ, hsub, hlast]
    exact hstep

/-- **Block-diagonal arrow rule** (Eq. `eq:arrow-block-matrix` right). -/
theorem CliffordZXEq.arrow_block {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n₂) (Fin m₂) (ZMod 2)) :
    CliffordZXEq (arrow (blockDiag A B)) (tens (arrow A) (arrow B)) := by
  have hzero : ∀ (k m : ℕ), CliffordZXEq (arrow (0 : Matrix (Fin k) (Fin m) (ZMod 2)))
      (comp (xStateLayer k 0) (zEffectLayer m 0)) := by
    intro k m
    induction k with
    | zero => exact CliffordZXEq.symm (CliffordZXEq.id_comp _)
    | succ k ihk =>
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have hsub : (fun i : Fin k ↦ fun j : Fin m ↦ (0 : Matrix (Fin (k + 1)) (Fin m) (ZMod 2))
          i.castSucc j) = 0 := rfl
      have hlast : (0 : Matrix (Fin (k + 1)) (Fin m) (ZMod 2)) (Fin.last k) = 0 := rfl
      have hstep : CliffordZXEq
          (comp (tens (arrow (0 : Matrix (Fin k) (Fin m) (ZMod 2)))
            (rowArrow (0 : Fin m → ZMod 2))) (zCopy m))
          (comp (comp (tens (xStateLayer k 0) (xSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0))))
            (zEffectLayer m 0)) := by
        rw [h00]
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.tens_cong ihk (CliffordZXEq.rowArrow_zero m)) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans ?_ (CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.comp_id _)) (CliffordZXEq.refl _))
        exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (zEffectLayer_zero_copy_cancel m)
      rw [arrow_succ, hsub, hlast]; exact hstep
  have hx_zr : ∀ n, CliffordZXEq
      (comp (xAdd n) (comp (tens (id n) (xStateLayer n 0)) (wire (finCongr (Nat.add_zero n)).symm)))
      (id n) := by
    intro n
    induction n with
    | zero =>
      have h0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      rw [h0]
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.id_tens_id 0 0))
    | succ n ihn =>
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have hnat := CliffordZXEq.midSwap_natural (id n) (id 1) (xStateLayer n 0) (xSpider 0 1 0)
      have hw : (finCongr (Nat.add_zero (n + 1))).symm.trans (midSwap n 1 0 0) =
          finAddCongr (finCongr (Nat.add_zero n)).symm (finCongr (Nat.add_zero 1)).symm := by
        apply Equiv.ext; intro k; apply Fin.ext
        simp only [Equiv.trans_apply, finAddCongr_val, finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [midSwap_val]
        simp only [Fin.val_cast]
        split_ifs <;> omega
      have hlayer : CliffordZXEq (tens (id (n + 1)) (xStateLayer (n + 1) 0))
          (tens (tens (id n) (id 1)) (tens (xStateLayer n 0) (xSpider 0 1 0))) := by
        refine CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1)) ?_
        change CliffordZXEq (comp (tens (xStateLayer n 0) (xSpider 0 1 0))
          (wire (finCongr (Nat.add_zero 0)))) _
        rw [h00]; exact CliffordZXEq.comp_id _
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong hlayer (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hnat (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hw)
              (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_comp _ _ _ _)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.tens_cong ihn CliffordZXEq.xSpider_zero_right)
          (CliffordZXEq.id_tens_id n 1))
  have hx_zl : ∀ n, CliffordZXEq
      (comp (xAdd n) (comp (tens (xStateLayer n 0) (id n)) (wire (finCongr (Nat.zero_add n)).symm)))
      (id n) := by
    intro n
    induction n with
    | zero =>
      have h0 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      rw [h0]
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.id_tens_id 0 0))
    | succ n ihn =>
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have hnat := CliffordZXEq.midSwap_natural (xStateLayer n 0) (xSpider 0 1 0) (id n) (id 1)
      have hw : (finCongr (Nat.zero_add (n + 1))).symm.trans (midSwap 0 0 n 1) =
          finAddCongr (finCongr (Nat.zero_add n)).symm (finCongr (Nat.zero_add 1)).symm := by
        apply Equiv.ext; intro k; apply Fin.ext
        simp only [Equiv.trans_apply, finAddCongr_val, finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [midSwap_val]
        simp only [Fin.val_cast]
        split_ifs <;> omega
      have hlayer : CliffordZXEq (tens (xStateLayer (n + 1) 0) (id (n + 1)))
          (tens (tens (xStateLayer n 0) (xSpider 0 1 0)) (tens (id n) (id 1))) := by
        refine CliffordZXEq.tens_cong ?_ (CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1))
        change CliffordZXEq (comp (tens (xStateLayer n 0) (xSpider 0 1 0))
          (wire (finCongr (Nat.add_zero 0)))) _
        rw [h00]; exact CliffordZXEq.comp_id _
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong hlayer (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hnat (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hw)
              (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_comp _ _ _ _)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.tens_cong ihn CliffordZXEq.xSpider_zero_left)
          (CliffordZXEq.id_tens_id n 1))
  have hleft : CliffordZXEq (arrow (hstack A (0 : Matrix (Fin n₁) (Fin m₂) (ZMod 2))))
      (comp (wire (finCongr (Nat.add_zero n₁))) (tens (arrow A) (zEffectLayer m₂ 0))) := by
    refine CliffordZXEq.trans (CliffordZXEq.arrow_hstack A 0) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_comp _)) (hzero n₁ m₂))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.wire_inv_left (finCongr (Nat.add_zero n₁)))))
            (CliffordZXEq.comp_assoc _ _ _))))
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (hx_zr n₁) (CliffordZXEq.refl _))
            (CliffordZXEq.id_comp _))))
      (CliffordZXEq.refl _)
  have hright : CliffordZXEq (arrow (hstack (0 : Matrix (Fin n₂) (Fin m₁) (ZMod 2)) B))
      (comp (wire (finCongr (Nat.zero_add n₂))) (tens (zEffectLayer m₁ 0) (arrow B))) := by
    refine CliffordZXEq.trans (CliffordZXEq.arrow_hstack 0 B) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong (hzero n₂ m₁) (CliffordZXEq.symm (CliffordZXEq.id_comp _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.wire_inv_left (finCongr (Nat.zero_add n₂)))))
            (CliffordZXEq.comp_assoc _ _ _))))
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (hx_zl n₂) (CliffordZXEq.refl _))
            (CliffordZXEq.id_comp _))))
      (CliffordZXEq.refl _)
  have hw_out : (midSwap n₁ 0 0 n₂).trans
      (finAddCongr (finCongr (Nat.add_zero n₁)) (finCongr (Nat.zero_add n₂))) =
      finAddCongr (finCongr (Nat.add_zero n₁)) (finCongr (Nat.zero_add n₂)) := by
    ext k
    simp only [Equiv.trans_apply, midSwap_val, finAddCongr_val, finCongr_apply, Fin.val_cast]
    split_ifs <;> omega
  refine CliffordZXEq.trans (CliffordZXEq.arrow_vstack (hstack A 0) (hstack 0 B)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong hleft hright) (CliffordZXEq.zCopy_add m₁ m₂)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp_midSwap_pull
    (wire (finCongr (Nat.add_zero n₁))) (wire (finCongr (Nat.zero_add n₂)))
    (arrow A) (zEffectLayer m₁ 0) (zEffectLayer m₂ 0) (arrow B) (zCopy m₁) (zCopy m₂)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
      (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hw_out)
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _))))
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
  have hL_fin : CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero n₁)))
        (comp (tens (arrow A) (zEffectLayer m₁ 0)) (zCopy m₁))) (arrow A) := by
    have hsp : CliffordZXEq (tens (arrow A) (zEffectLayer m₁ 0))
        (comp (tens (arrow A) (id 0)) (tens (id m₁) (zEffectLayer m₁ 0))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_zero_right (arrow A))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.zCopy_delete_right m₁)) (CliffordZXEq.comp_id _)
  have hR_fin : CliffordZXEq
      (comp (wire (finCongr (Nat.zero_add n₂)))
        (comp (tens (zEffectLayer m₂ 0) (arrow B)) (zCopy m₂))) (arrow B) := by
    have hsp : CliffordZXEq (tens (zEffectLayer m₂ 0) (arrow B))
        (comp (tens (id 0) (arrow B)) (tens (zEffectLayer m₂ 0) (id m₂))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_zero_left (arrow B))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.zCopy_delete_left m₂)) (CliffordZXEq.comp_id _)
  exact CliffordZXEq.tens_cong hL_fin hR_fin

/-- Identity matrix arrow: `arrow 1 ≈ id n`. -/
theorem CliffordZXEq.arrow_id (n : ℕ) :
    CliffordZXEq (arrow (1 : Matrix (Fin n) (Fin n) (ZMod 2))) (id n) := by
  induction n with
  | zero => exact CliffordZXEq.refl _
  | succ n ih =>
    have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) =
        blockDiag (1 : Matrix (Fin n) (Fin n) (ZMod 2)) (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
      ext i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have h : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
        rw [h]; simp
      · have h1' : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
        have h2' : j'.castSucc = Fin.castAdd 1 j' := by ext; simp
        have hne : Fin.natAdd n (0 : Fin 1) ≠ Fin.castAdd 1 j' := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [h1', h2']; simp [hne]
      · have h1' : i'.castSucc = Fin.castAdd 1 i' := by ext; simp
        have h2' : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
        have hne : Fin.castAdd 1 i' ≠ Fin.natAdd n (0 : Fin 1) := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [h1', h2']; simp [hne]
      · have h1' : i'.castSucc = Fin.castAdd 1 i' := by ext; simp
        have h2' : j'.castSucc = Fin.castAdd 1 j' := by ext; simp
        rw [h1', h2']; simp [Matrix.one_apply]
    have ha1 : CliffordZXEq (arrow (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) (id 1) := by
      have h10 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      have h0 : ((1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0) (Fin.last 0) = 1 := rfl
      have hr1 : CliffordZXEq (rowArrow ((1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0)) (id 1) := by
        rw [rowArrow_succ]
        simp only [h0, ↓reduceIte]
        have hzl := CliffordZXEq.xSpider_zero_left
        rw [h10] at hzl
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hzl
      change CliffordZXEq
        (comp (tens (zEffectLayer 1 0) (rowArrow ((1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0)))
          (zCopy 1)) (id 1)
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hr1) (CliffordZXEq.refl _)) ?_
      have hdl := CliffordZXEq.zCopy_delete_left 1
      rw [h10] at hdl
      exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hdl
    rw [h1]
    exact CliffordZXEq.trans (CliffordZXEq.arrow_block 1 1)
      (CliffordZXEq.trans (CliffordZXEq.tens_cong ih ha1) (CliffordZXEq.id_tens_id n 1))

/-- Permutation matrix arrow equals the corresponding wire bijection:
`arrow (permMatrix e) ≈ wire e` in `CliffordZXEq`. -/
theorem CliffordZXEq.arrow_perm {m n : ℕ} (e : Fin m ≃ Fin n) :
    CliffordZXEq (arrow (permMatrix e)) (wire e) := by
  have hm : m = n := by simpa using Fintype.card_congr e
  subst hm
  have hswap2 : CliffordZXEq (arrow (permMatrix (blockSwap 1 1))) (wire (blockSwap 1 1)) := by
    have hmat : permMatrix (blockSwap 1 1) =
        vstack (hstack (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1) (hstack 1 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h1 : CliffordZXEq (arrow (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) (id 1) :=
      CliffordZXEq.arrow_id 1
    have h01 : CliffordZXEq (arrow (hstack (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1))
        (comp (wire (finCongr (Nat.zero_add 1))) (tens (zEffectLayer 1 0) (id 1))) := by
      have hblk := CliffordZXEq.arrow_block (0 : Matrix (Fin 0) (Fin 1) (ZMod 2))
        (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
      have heq : blockDiag (0 : Matrix (Fin 0) (Fin 1) (ZMod 2))
          (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) =
          hstack (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 := by
        ext i j; fin_cases i; fin_cases j <;> decide
      have h01' : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      rw [heq] at hblk; rw [h01']
      exact CliffordZXEq.trans hblk
        (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _) h1)
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
    have h10 : CliffordZXEq (arrow (hstack (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0))
        (comp (wire (finCongr (Nat.add_zero 1))) (tens (id 1) (zEffectLayer 1 0))) := by
      have hblk := CliffordZXEq.arrow_block (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        (0 : Matrix (Fin 0) (Fin 1) (ZMod 2))
      have heq : blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
          (0 : Matrix (Fin 0) (Fin 1) (ZMod 2)) =
          hstack (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 := by
        ext i j; fin_cases i; fin_cases j <;> decide
      have h10' : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      rw [heq] at hblk; rw [h10']
      exact CliffordZXEq.trans hblk
        (CliffordZXEq.trans (CliffordZXEq.tens_cong h1 (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
    rw [hmat]
    refine CliffordZXEq.trans (CliffordZXEq.arrow_vstack _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong h01 h10) (CliffordZXEq.zCopy_add 1 1)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp_midSwap_pull
      (wire (finCongr (Nat.zero_add 1))) (wire (finCongr (Nat.add_zero 1)))
      (zEffectLayer 1 0) (id 1) (id 1) (zEffectLayer 1 0) (zCopy 1) (zCopy 1)) ?_
    have hw_bs : (midSwap 0 1 1 0).trans
        (finAddCongr (finCongr (Nat.zero_add 1)) (finCongr (Nat.add_zero 1))) =
        (finAddCongr (finCongr (Nat.zero_add 1)) (finCongr (Nat.add_zero 1))).trans
          (blockSwap 1 1) := by ext i; fin_cases i <;> decide
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans
        (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hw_bs)
          (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.trans
            (CliffordZXEq.tens_cong (CliffordZXEq.zCopy_delete_left 1)
              (CliffordZXEq.zCopy_delete_right 1))
            (CliffordZXEq.id_tens_id 1 1))))) ?_
    exact CliffordZXEq.comp_id _
  have hadj : ∀ (k : ℕ) (hk : k + 1 < m),
      CliffordZXEq (arrow (permMatrix (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)))
        (wire (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) := by
    intro k hk
    have hm_eq : k + 2 + (m - (k + 2)) = m := by omega
    let r : ℕ := m - (k + 2)
    have hconj : Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩ =
        ((finCongr hm_eq).symm.trans
          (finAddCongr (finAddCongr (Equiv.refl (Fin k)) (blockSwap 1 1))
            (Equiv.refl (Fin r)))).trans (finCongr hm_eq) := by
      apply Equiv.ext; intro i; apply Fin.ext
      simp only [Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.val_cast, finAddCongr_val,
        Equiv.refl_apply, Equiv.swap_apply_def]
      by_cases h1 : i = ⟨k, by omega⟩
      · subst h1
        have hk1 : ¬ k < k := Nat.lt_irrefl k
        have hk2 : k < k + 2 := by omega
        simp only [hk2, hk1, ↓reduceDIte, ↓reduceIte, Nat.sub_self]
        rw [blockSwap_val 1 1]
        simp
      · by_cases h2 : i = ⟨k + 1, hk⟩
        · subst h2
          have hk1 : ¬ k + 1 < k := by omega
          have hk2 : k + 1 < k + 2 := by omega
          simp only [h1, hk2, hk1, ↓reduceDIte, ↓reduceIte]
          rw [blockSwap_val 1 1]
          dsimp only
          split_ifs <;> omega
        · have hi_ne1 : i.val ≠ k := fun h ↦ h1 (Fin.ext h)
          have hi_ne2 : i.val ≠ k + 1 := fun h ↦ h2 (Fin.ext h)
          simp only [h1, h2, ↓reduceIte]
          split_ifs
          · omega
          · rw [blockSwap_val 1 1]; dsimp only; split_ifs <;> omega
          · change i.val = k + 2 + (i.val - (k + 2)); omega
    have hfinCongr : ∀ m' (hm' : m' = m),
        CliffordZXEq (arrow (permMatrix (finCongr hm'))) (wire (finCongr hm')) := by
      rintro m' rfl
      have hr : finCongr rfl = Equiv.refl (Fin m') := by ext i; rfl
      rw [hr, permMatrix_refl]; exact CliffordZXEq.arrow_id m'
    have hfinCongr_symm : ∀ m' (hm' : m' = m),
        CliffordZXEq (arrow (permMatrix (finCongr hm').symm)) (wire (finCongr hm').symm) := by
      rintro m' rfl
      have hr : (finCongr (rfl : m' = m')).symm = Equiv.refl (Fin m') := by ext i; rfl
      rw [hr, permMatrix_refl]; exact CliffordZXEq.arrow_id m'
    have hmid : CliffordZXEq
        (arrow (permMatrix (finAddCongr (finAddCongr (Equiv.refl (Fin k)) (blockSwap 1 1))
          (Equiv.refl (Fin r)))))
        (wire (finAddCongr (finAddCongr (Equiv.refl (Fin k)) (blockSwap 1 1))
          (Equiv.refl (Fin r)))) := by
      rw [permMatrix_finAddCongr, permMatrix_finAddCongr, permMatrix_refl, permMatrix_refl]
      refine CliffordZXEq.trans (CliffordZXEq.arrow_block _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong
        (CliffordZXEq.trans (CliffordZXEq.arrow_block _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.arrow_id k) hswap2))
        (CliffordZXEq.arrow_id r)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.wire_tens _ _)
        (CliffordZXEq.refl _)) (CliffordZXEq.wire_tens _ _)
    rw [hconj, permMatrix_trans, permMatrix_trans]
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.arrow_comp _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (hfinCongr (k + 2 + r) hm_eq)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.arrow_comp _ _))
        (CliffordZXEq.comp_cong hmid (hfinCongr_symm (k + 2 + r) hm_eq)))) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.wire_comp _ _)
  have hmul : ∀ p q : Equiv.Perm (Fin m),
      CliffordZXEq (arrow (permMatrix p)) (wire p) →
      CliffordZXEq (arrow (permMatrix q)) (wire q) →
      CliffordZXEq (arrow (permMatrix (p.trans q))) (wire (p.trans q)) := by
    intro p q hp hq
    rw [permMatrix_trans]
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.arrow_comp _ _))
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hq hp) (CliffordZXEq.wire_comp p q))
  have hswap_lt : ∀ (d : ℕ) (i j : Fin m), i.val + d = j.val →
      CliffordZXEq (arrow (permMatrix (Equiv.swap i j))) (wire (Equiv.swap i j)) := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have h : i = j := Fin.ext (by omega)
      subst h; rw [Equiv.swap_self, permMatrix_refl]; exact CliffordZXEq.arrow_id m
    | succ d ih =>
      intro i j hij
      cases d with
      | zero =>
        have hi : i = ⟨i.val, i.isLt⟩ := rfl
        have hj : j = ⟨i.val + 1, by omega⟩ := by ext; simp; omega
        rw [hi, hj]; exact hadj i.val (by omega)
      | succ d' =>
        let k : Fin m := ⟨i.val + 1, by omega⟩
        have h1' := hadj i.val (by omega)
        have h2' := ih k j (by simp [k]; omega)
        have hconj : Equiv.swap i j =
            ((Equiv.swap i k).trans (Equiv.swap k j)).trans (Equiv.swap i k) := by
          ext x
          have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [k] at this
          have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [k] at this; omega
          have hij' : i ≠ j := by intro h; have := congrArg Fin.val h; omega
          by_cases hxi : x = i
          · rcases hxi with rfl; simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk]
          · by_cases hxj : x = j
            · rcases hxj with rfl; simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hjk]
            · by_cases hxk : x = k
              · rcases hxk with rfl
                simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
                  Equiv.swap_apply_of_ne_of_ne hik hij']
              · simp [Equiv.swap_apply_of_ne_of_ne, hxi, hxj, hxk]
        rw [hconj]; exact hmul _ _ (hmul _ _ h1' h2') h1'
  have hswap : ∀ i j : Fin m,
      CliffordZXEq (arrow (permMatrix (Equiv.swap i j))) (wire (Equiv.swap i j)) := by
    intro i j
    rcases le_total i.val j.val with hle | hle
    · exact hswap_lt (j.val - i.val) i j (by omega)
    · rw [Equiv.swap_comm]; exact hswap_lt (i.val - j.val) j i (by omega)
  induction e using Equiv.Perm.swap_induction_on with
  | one =>
    rw [show (1 : Equiv.Perm (Fin m)) = Equiv.refl (Fin m) from rfl, permMatrix_refl]
    exact CliffordZXEq.arrow_id m
  | swap_mul f x y _ ih =>
    have heq : Equiv.swap x y * f = f.trans (Equiv.swap x y) := rfl
    rw [heq]; exact hmul f (Equiv.swap x y) ih (hswap x y)

/-- `wire e ∘ arrow A ≈ arrow (permMatrix e * A)`. -/
theorem CliffordZXEq.wire_comp_arrow {n m p : ℕ} (e : Fin n ≃ Fin p)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    CliffordZXEq (comp (wire e) (arrow A)) (arrow (permMatrix e * A)) :=
  CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.arrow_perm e))
    (CliffordZXEq.refl _)) (CliffordZXEq.arrow_comp (permMatrix e) A)

/-- `arrow A ∘ wire e ≈ arrow (A * permMatrix e)`. -/
theorem CliffordZXEq.arrow_comp_wire {n m p : ℕ} (A : Matrix (Fin n) (Fin p) (ZMod 2))
    (e : Fin m ≃ Fin p) :
    CliffordZXEq (comp (arrow A) (wire e)) (arrow (A * permMatrix e)) :=
  CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.arrow_perm e))) (CliffordZXEq.arrow_comp A (permMatrix e))

/-- `zCopy n ∘ wire e ≈ wire (finAddCongr e e) ∘ zCopy m`. -/
theorem CliffordZXEq.zCopy_wire {m n : ℕ} (e : Fin m ≃ Fin n) :
    CliffordZXEq (comp (zCopy n) (wire e)) (comp (wire (finAddCongr e e)) (zCopy m)) := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.arrow_perm e))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.arrow_copy_z (permMatrix e)) ?_
  exact CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.arrow_perm e)
      (CliffordZXEq.arrow_perm e)) (CliffordZXEq.wire_tens e e))
    (CliffordZXEq.refl _)

/-- **Scalable X-copy law for arrows** (Eq. `eq:arrow-copy` right):
`arrow A ∘ xAdd m ≈ xAdd n ∘ (arrow A ⊗ arrow A)`. -/
theorem CliffordZXEq.arrow_copy_x {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    CliffordZXEq (comp (arrow A) (xAdd m))
      (comp (xAdd n) (tens (arrow A) (arrow A))) := by
  have hmat : hstack A A = A * hstack (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1 := by
    rw [mul_hstack, Matrix.mul_one]
  have hx : CliffordZXEq (arrow (hstack (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1)) (xAdd m) :=
    CliffordZXEq.trans (CliffordZXEq.arrow_hstack 1 1)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.arrow_id m)
          (CliffordZXEq.arrow_id m)) (CliffordZXEq.id_tens_id m m)))
        (CliffordZXEq.comp_id _))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm hx)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.arrow_comp A (hstack 1 1)) ?_
  rw [← hmat]
  exact CliffordZXEq.arrow_hstack A A

end ZXDiagram

end Papers.arxiv_2404_07828
