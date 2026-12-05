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

public import Papers.arxiv_2404_07828.DiagCliffordCZ

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Clifford Completeness in `CliffordZXEq`

This module completes the unconditional proof (under standard Lean axioms) that the Clifford
ZX-calculus (`CliffordZXEq`, Fig. 1 of `arXiv:2404.07828`) is complete for diagonal Clifford
(`π / 2` phase-gadget) diagrams:

* **Two-qubit `π` parity splitting (`phaseGadgetDiag_two_pair_split`)** and
  **3-qubit `π / 2` weight reduction (`phaseGadgetDiag_three_pi_div_two`)**.
* **List-matrix canonicalization (`listMatrix`, `canonList`)**: every `π / 2` phase-gadget
  diagram reduces in `CliffordZXEq` to a canonical list of weight-1 rows (multiplicity `< 4`)
  and distinct weight-2 rows (`i < j`).
* **Diagonal Clifford completeness (`phaseGadgetDiag_pi_div_two_eq_id_iff`)**:
  `CliffordZXEq (phaseGadgetDiag M (π / 2)) (id n) ↔ phaseGadgetUnitaryWithAngle M (π / 2) = 1`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Two-qubit `π` parity splitting and three-qubit `π / 2` weight reduction -/

private theorem permMatrix_mul_apply {k₁ k₂ n : ℕ} (e : Fin k₁ ≃ Fin k₂)
    (M : Matrix (Fin k₁) (Fin n) (ZMod 2)) (i : Fin k₂) (j : Fin n) :
    (permMatrix e * M) i j = M (e.symm i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
  · simp [permMatrix_apply]
  · intro b _ hb
    have hne : e b ≠ i := fun h ↦ hb (by rw [← h, Equiv.symm_apply_apply])
    simp [permMatrix_apply, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Two-qubit `π` parity splitting:
`D_{![![1, 1], ![1, 1]]}(π / 2) ≈ D_{![![1, 0], ![1, 0], ![0, 1], ![0, 1]]}(π / 2)`
(equivalently, `D_{11}(π) ≈ D_{10}(π) ∘ D_{01}(π)`). -/
theorem CliffordZXEq.phaseGadgetDiag_two_pair_split :
    CliffordZXEq
      (phaseGadgetDiag ![![(1 : ZMod 2), 1], ![1, 1]] (π / 2))
      (phaseGadgetDiag ![![(1 : ZMod 2), 0], ![1, 0], ![0, 1], ![0, 1]] (π / 2)) := by
  let S : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 0], ![0, 1]]
  let P : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
  have hsq : CliffordZXEq
      (comp (comp (phaseGadgetDiag S (π / 2)) (phaseGadgetDiag P (-(π / 2))))
        (comp (phaseGadgetDiag S (π / 2)) (phaseGadgetDiag P (-(π / 2)))))
      (id 2) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm CliffordZXEq.czDiag_eq_phaseGadget)
      (CliffordZXEq.symm CliffordZXEq.czDiag_eq_phaseGadget)) CliffordZXEq.czDiag_sq
  have hS2 : CliffordZXEq (comp (phaseGadgetDiag S (π / 2)) (phaseGadgetDiag S (π / 2)))
      (phaseGadgetDiag ![![(1 : ZMod 2), 0], ![1, 0], ![0, 1], ![0, 1]] (π / 2)) := by
    let f : Fin (2 + 2) → Fin 4 := fun x ↦
      match x.val with
      | 0 => 0
      | 1 => 2
      | 2 => 1
      | _ => 3
    have hf : Function.Bijective f :=
      ⟨by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [f],
       by intro y; fin_cases y
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨3, rfl⟩⟩
    let e : Fin (2 + 2) ≃ Fin 4 := Equiv.ofBijective f hf
    have he : permMatrix e * vstack S S =
        ![![(1 : ZMod 2), 0], ![1, 0], ![0, 1], ![0, 1]] := by
      have hsymm : ∀ a b : Fin 4, f a = b → e.symm b = a := fun a b hab ↦
        (Equiv.symm_apply_eq e).mpr hab.symm
      ext i j
      rw [permMatrix_mul_apply]
      fin_cases i
      · change vstack S S (e.symm 0) j = _; rw [hsymm 0 0 rfl]; fin_cases j <;> rfl
      · change vstack S S (e.symm 1) j = _; rw [hsymm 2 1 rfl]; fin_cases j <;> rfl
      · change vstack S S (e.symm 2) j = _; rw [hsymm 1 2 rfl]; fin_cases j <;> rfl
      · change vstack S S (e.symm 3) j = _; rw [hsymm 3 3 rfl]; fin_cases j <;> rfl
    refine CliffordZXEq.trans
      (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack S S (π / 2))) ?_
    rw [← he]
    exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_permRows e (vstack S S) (π / 2))
  have hP2_neg : CliffordZXEq (comp (phaseGadgetDiag P (-(π / 2))) (phaseGadgetDiag P (-(π / 2))))
      (phaseGadgetDiag P (π / 2 + π / 2)) := by
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_fusion P (-(π / 2)) (-(π / 2))) ?_
    have hper : -(π / 2) + -(π / 2) + 2 * π = π / 2 + π / 2 := by ring
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_period P _)) ?_
    rw [hper]; exact CliffordZXEq.refl _
  have hP2_pos : CliffordZXEq (phaseGadgetDiag ![![(1 : ZMod 2), 1], ![1, 1]] (π / 2))
      (phaseGadgetDiag P (π / 2 + π / 2)) := by
    have hv : vstack P P = ![![(1 : ZMod 2), 1], ![1, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [← hv]
    exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_vstack P P (π / 2))
      (CliffordZXEq.phaseGadgetDiag_fusion P (π / 2) (π / 2))
  have hP2_sq : CliffordZXEq
      (comp (phaseGadgetDiag P (π / 2 + π / 2)) (phaseGadgetDiag P (π / 2 + π / 2))) (id 2) := by
    have h2pi : (π / 2 + π / 2) + (π / 2 + π / 2) = 0 + 2 * π := by ring
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_fusion P _ _) ?_
    rw [h2pi]
    exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_period P 0)
      (CliffordZXEq.phaseGadgetDiag_zeroAngle P)
  have hSP : CliffordZXEq
      (comp (phaseGadgetDiag ![![(1 : ZMod 2), 0], ![1, 0], ![0, 1], ![0, 1]] (π / 2))
        (phaseGadgetDiag P (π / 2 + π / 2)))
      (id 2) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hS2)
      (CliffordZXEq.symm hP2_neg)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.phaseGadgetDiag_comm_diff S P (π / 2) (-(π / 2))) (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))))) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) hsq
  refine CliffordZXEq.trans hP2_pos ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
  refine CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.symm hSP) (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hP2_sq)
    (CliffordZXEq.comp_id _)

/-- Helper: embedding a 2-qubit phase-gadget diagram into 3 qubits on wires `(1, 2)` via
`id 1 ⊗ D_M(α) ≈ D_{(0 | M)}(α)`. -/
private theorem CliffordZXEq.id_one_tens_phaseGadgetDiag {k : ℕ}
    (M : Matrix (Fin k) (Fin 2) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (tens (id 1) (phaseGadgetDiag M α))
      (phaseGadgetDiag (hstack (0 : Matrix (Fin k) (Fin 1) (ZMod 2)) M) α) := by
  let P_proj : Matrix (Fin 2) (Fin (1 + 2)) (ZMod 2) :=
    hstack (0 : Matrix (Fin 2) (Fin 1) (ZMod 2)) (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
  have hMP : M * P_proj = hstack (0 : Matrix (Fin k) (Fin 1) (ZMod 2)) M := by
    ext r j
    rw [Matrix.mul_apply]
    refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j
    · simp only [P_proj, hstack_castAdd, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
    · rw [Finset.sum_eq_single c]
      · simp [P_proj]
      · intro t _ ht; simp [P_proj, ht]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_arr : CliffordZXEq (arrow P_proj)
      (comp (wire (finCongr (Nat.zero_add 2))) (tens (zEffectLayer 1 0) (id 2))) := by
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have h02a : CliffordZXEq (arrow (0 : Matrix (Fin 2) (Fin 1) (ZMod 2)))
        (comp (xStateLayer 2 0) (zEffectLayer 1 0)) := by
      have h0mat : (0 : Matrix (Fin 2) (Fin 1) (ZMod 2)) =
          (0 : Matrix (Fin 2) (Fin 0) (ZMod 2)) * (0 : Matrix (Fin 0) (Fin 1) (ZMod 2)) := by
        ext i j; simp
      have h02_arr : CliffordZXEq (arrow (0 : Matrix (Fin 2) (Fin 0) (ZMod 2)))
          (xStateLayer 2 0) := by
        have h01_arr : CliffordZXEq (arrow (0 : Matrix (Fin 1) (Fin 0) (ZMod 2)))
            (xStateLayer 1 0) := by
          change CliffordZXEq (comp (tens (zEffectLayer 0 0) (xSpider 0 1 0)) (zCopy 0)) _
          rw [xStateLayer_succ, h00]; exact CliffordZXEq.refl _
        change CliffordZXEq
          (comp (tens (arrow (0 : Matrix (Fin 1) (Fin 0) (ZMod 2))) (xSpider 0 1 0)) (zCopy 0)) _
        rw [xStateLayer_succ, h00]
        exact CliffordZXEq.comp_cong (CliffordZXEq.tens_cong h01_arr (CliffordZXEq.refl _))
          (CliffordZXEq.refl _)
      rw [h0mat]
      exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.arrow_comp
        (0 : Matrix (Fin 2) (Fin 0) (ZMod 2)) (0 : Matrix (Fin 0) (Fin 1) (ZMod 2))))
        (CliffordZXEq.comp_cong h02_arr (CliffordZXEq.refl _))
    have hxadd2 : CliffordZXEq (comp (xAdd 2) (tens (xStateLayer 2 0) (id 2))) (id 2) := by
      have hxz : CliffordZXEq (comp (xSpider 2 1 0) (tens (xSpider 0 1 0) (id 1))) (id 1) := by
        have hx := CliffordZXEq.xSpider_zero_left
        have h01' : (finCongr (Nat.zero_add 1)).symm = Equiv.refl (Fin 1) := by
          ext i; fin_cases i; rfl
        rw [h01'] at hx
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hx
      have h1 : CliffordZXEq (comp (xAdd 1) (tens (xStateLayer 1 0) (id 1))) (id 1) := by
        have hm00 : midSwap 0 1 0 1 = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> decide
        have htz := CliffordZXEq.tens_zero_left (xSpider 2 1 0)
        have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
        rw [h01, h02] at htz
        have hx1s : CliffordZXEq (xStateLayer 1 0) (xSpider 0 1 0) := by
          have htzs := CliffordZXEq.tens_zero_left (xSpider 0 1 0)
          have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
          rw [h01, h00'] at htzs
          change CliffordZXEq (comp (tens (id 0) (xSpider 0 1 0))
            (wire (finCongr (Nat.add_zero 0)))) _
          rw [h00]
          exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans htzs (CliffordZXEq.comp_id _)))
        change CliffordZXEq (comp (comp (tens (id 0) (xSpider 2 1 0)) (wire (midSwap 0 1 0 1)))
          (tens (xStateLayer 1 0) (id 1))) _
        rw [hm00]
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_id _)
          (CliffordZXEq.tens_cong hx1s (CliffordZXEq.refl _))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
          (CliffordZXEq.refl _)) ?_
        exact hxz
      have hnat := CliffordZXEq.midSwap_natural (xStateLayer 1 0) (xSpider 0 1 0) (id 1) (id 1)
      have hm01 : midSwap 0 0 1 1 = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> decide
      rw [hm01] at hnat
      change CliffordZXEq
        (comp (comp (tens (xAdd 1) (xSpider 2 1 0)) (wire (midSwap 1 1 1 1)))
          (tens (comp (tens (xStateLayer 1 0) (xSpider 0 1 0))
            (wire (finCongr (Nat.add_zero 0)))) (id 2))) _
      rw [h00]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
          (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans hnat (CliffordZXEq.comp_id _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      exact CliffordZXEq.trans (CliffordZXEq.tens_cong h1 hxz) (CliffordZXEq.id_tens_id 1 1)
    rw [h02]
    refine CliffordZXEq.trans (CliffordZXEq.arrow_hstack _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong h02a (CliffordZXEq.trans (CliffordZXEq.arrow_id 2)
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (xStateLayer 2 0) (zEffectLayer 1 0)
        (id 2) (id 2)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong hxadd2 (CliffordZXEq.refl _))
      (CliffordZXEq.refl _)
  have h120 : finCongr (Nat.add_zero (1 + 2)) = Equiv.refl (Fin (1 + 2)) := by ext i; rfl
  have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
  have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have h00 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have htz_eff := CliffordZXEq.tens_zero_left (comp (zEffectLayer k α) (arrow M))
  rw [h00, h02] at htz_eff
  have heff_split : CliffordZXEq
      (comp (zEffectLayer k α) (arrow (hstack (0 : Matrix (Fin k) (Fin 1) (ZMod 2)) M)))
      (tens (zEffectLayer 1 0) (comp (zEffectLayer k α) (arrow M))) := by
    rw [← hMP]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.arrow_comp M P_proj))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans hP_arr (by rw [h02]; exact CliffordZXEq.id_comp _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz_eff (CliffordZXEq.comp_id _))))
      (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))
  have hnat := CliffordZXEq.midSwap_natural (id 1) (zEffectLayer 1 0) (id 2)
    (comp (zEffectLayer k α) (arrow M))
  have hm1020 : midSwap 1 0 2 0 = Equiv.refl (Fin (1 + 2)) := by ext i; fin_cases i <;> decide
  rw [hm1020] at hnat
  have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have hdr1 : CliffordZXEq (comp (tens (id 1) (zEffectLayer 1 0)) (zCopy 1)) (id 1) := by
    have hdr := CliffordZXEq.zCopy_delete_right 1
    rw [h10] at hdr
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hdr
  refine CliffordZXEq.symm ?_
  rw [phaseGadgetDiag_eq_comp, h120]
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 2)) heff_split)
    (CliffordZXEq.zCopy_add 1 2)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
  refine CliffordZXEq.tens_cong hdr1 ?_
  rw [phaseGadgetDiag_eq_comp, h20]
  exact CliffordZXEq.symm (CliffordZXEq.id_comp _)

/-- **3-qubit `π / 2` weight-reduction identity in `CliffordZXEq`**:
a single weight-3 `π / 2` phase gadget decomposes in `CliffordZXEq` into 12 `π / 2` phase
gadgets of Hamming weight `≤ 2`. -/
theorem CliffordZXEq.phaseGadgetDiag_three_pi_div_two :
    let M3 : Matrix (Fin 1) (Fin 3) (ZMod 2) := ![![1, 1, 1]]
    let M2 : Matrix (Fin 12) (Fin 3) (ZMod 2) :=
      ![![1, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 0, 1], ![1, 0, 1],
        ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, 1], ![0, 1, 1],
        ![1, 1, 0], ![0, 0, 1]]
    CliffordZXEq (phaseGadgetDiag M3 (π / 2)) (phaseGadgetDiag M2 (π / 2)) := by
  intro M3 M2
  let S2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 0], ![0, 1]]
  let P2 : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
  let CZ2 : Matrix (Fin 5) (Fin 2) (ZMod 2) := ![![1, 0], ![0, 1], ![1, 1], ![1, 1], ![1, 1]]
  have hcz_5 : CliffordZXEq czDiag (phaseGadgetDiag CZ2 (π / 2)) := by
    have hneg := CliffordZXEq.phaseGadgetDiag_neg_pi_div_two ![(1 : ZMod 2), 1]
    have hP2_eq : Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ ![(1 : ZMod 2), 1] j) = P2 := by
      ext i j; fin_cases i; fin_cases j <;> rfl
    rw [hP2_eq] at hneg
    have hv : vstack S2 (Matrix.of fun (_ : Fin 3) (j : Fin 2) ↦ ![(1 : ZMod 2), 1] j) = CZ2 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine CliffordZXEq.trans CliffordZXEq.czDiag_eq_phaseGadget ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hneg) ?_
    rw [← hv]
    exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack _ _ (π / 2))
  have hP2_eq_cz : CliffordZXEq (phaseGadgetDiag P2 (π / 2))
      (comp czDiag (phaseGadgetDiag S2 (π / 2))) := by
    have h1 : CliffordZXEq (comp czDiag (phaseGadgetDiag P2 (π / 2)))
        (phaseGadgetDiag S2 (π / 2)) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.czDiag_eq_phaseGadget
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_comm_diff P2 P2 (-(π / 2)) (π / 2))
          (CliffordZXEq.phaseGadgetDiag_inv P2 (π / 2)))) ?_
      exact CliffordZXEq.comp_id _
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm CliffordZXEq.czDiag_sq)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) h1
  let cnot01 : Matrix (Fin 3) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
  let cnot12 : Matrix (Fin 3) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]
  let cnot02 : Matrix (Fin 3) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
  let swap01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hcnot01_sq : cnot01 * cnot01 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcnot_conj : cnot01 * cnot12 * cnot01 = cnot02 * cnot12 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcnot02_swap : cnot02 = permMatrix swap01 * cnot12 * permMatrix swap01 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hswap01_sq : swap01.trans swap01 = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> decide
  have hswap01_H : CliffordZXEq (comp (wire swap01) (tens (id 2) hadamard))
      (comp (tens (id 2) hadamard) (wire swap01)) := by
    have hsw : swap01 = finAddCongr (blockSwap 1 1) (Equiv.refl (Fin 1)) := by
      ext i; fin_cases i <;> decide
    rw [hsw]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_tens (blockSwap 1 1) (Equiv.refl (Fin 1))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.symm (CliffordZXEq.comp_id _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
      (id 2) (wire (blockSwap 1 1)) hadamard (id 1))) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_tens (blockSwap 1 1) (Equiv.refl (Fin 1)))
  have hcnot01_H : CliffordZXEq (comp (arrow cnot01) (tens (id 2) hadamard))
      (comp (tens (id 2) hadamard) (arrow cnot01)) := by
    have hbd : cnot01 = blockDiag cnotMat (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have ha : CliffordZXEq (arrow cnot01) (tens (arrow cnotMat) (id 1)) := by
      rw [hbd]
      exact CliffordZXEq.trans (CliffordZXEq.arrow_block cnotMat 1)
        (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.arrow_id 1))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong ha (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.symm (CliffordZXEq.comp_id _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
      (id 2) (arrow cnotMat) hadamard (id 1))) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ha)
  have hcz12_eq : CliffordZXEq (tens (id 1) czDiag)
      (comp (tens (id 2) hadamard : ZXDiagram 3 3)
        (comp (arrow cnot12) (tens (id 2) hadamard : ZXDiagram 3 3))) := by
    have hbd : cnot12 = blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) cnotMat := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have ha : CliffordZXEq (arrow cnot12) (tens (id 1) (arrow cnotMat)) := by
      rw [hbd]
      exact CliffordZXEq.trans (CliffordZXEq.arrow_block 1 cnotMat)
        (CliffordZXEq.tens_cong (CliffordZXEq.arrow_id 1) (CliffordZXEq.refl _))
    have h2H : CliffordZXEq (tens (id 2) hadamard)
        (tens (id 1) (tens (id 1) hadamard) : ZXDiagram 3 3) := by
      have hta := CliffordZXEq.tens_assoc (id 1) (id 1) hadamard
      have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h111] at hta
      exact CliffordZXEq.trans (CliffordZXEq.tens_cong
        (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1)) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans hta (CliffordZXEq.comp_id _)))
    rw [czDiag_eq_comp]
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong h2H
      (CliffordZXEq.comp_cong ha h2H)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_comp _ _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    exact CliffordZXEq.tens_cong (CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _)
  have h2H_sq : CliffordZXEq (comp (tens (id 2) hadamard) (tens (id 2) hadamard)) (id 3) :=
    CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _)
        CliffordZXEq.hadamard_cancel) (CliffordZXEq.id_tens_id 2 1))
  have hcnot01_cz12 : CliffordZXEq
      (comp (arrow cnot01) (comp (tens (id 1) czDiag) (arrow cnot01)))
      (comp (comp (wire swap01) (comp (tens (id 1) czDiag) (wire swap01)))
        (tens (id 1) czDiag)) := by
    have hcz02_eq : CliffordZXEq
        (comp (wire swap01) (comp (tens (id 1) czDiag) (wire swap01)))
        (comp (tens (id 2) hadamard) (comp (arrow cnot02) (tens (id 2) hadamard))) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong hcz12_eq (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong hswap01_H (CliffordZXEq.refl _))
            (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm hswap01_H))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.arrow_comp_wire cnot12 swap01)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.wire_comp_arrow swap01 _) ?_
      rw [← Matrix.mul_assoc, ← hcnot02_swap]
      exact CliffordZXEq.refl _
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong hcz12_eq (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong hcnot01_H (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm hcnot01_H))))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_assoc _ _ _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.arrow_comp cnot01 cnot12)
            (CliffordZXEq.refl _))
            (CliffordZXEq.trans (CliffordZXEq.arrow_comp (cnot01 * cnot12) cnot01)
              (by
                rw [hcnot_conj]
                exact CliffordZXEq.symm (CliffordZXEq.arrow_comp cnot02 cnot12)))))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hcz02_eq hcz12_eq) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong h2H_sq (CliffordZXEq.refl _))
          (CliffordZXEq.id_comp _)))) ?_
    exact CliffordZXEq.comp_assoc _ _ _
  have hM3_eq : hstack (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) P2 * cnot01 = M3 := by
    ext i j; fin_cases i; fin_cases j <;> decide
  have hLHS : CliffordZXEq (phaseGadgetDiag M3 (π / 2))
      (comp (arrow cnot01)
        (comp (tens (id 1) (phaseGadgetDiag P2 (π / 2))) (arrow cnot01))) := by
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_one_tens_phaseGadgetDiag P2 _)
        (CliffordZXEq.refl _))
        (CliffordZXEq.phaseGadgetDiag_comp_arrow _ cnot01 (π / 2)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.arrow_comp cnot01 cnot01)
        (by rw [hcnot01_sq]; exact CliffordZXEq.arrow_id 3))
      (CliffordZXEq.refl _)) ?_
    rw [hM3_eq]
    exact CliffordZXEq.id_comp _
  have hStep : CliffordZXEq
      (comp (arrow cnot01)
        (comp (tens (id 1) (phaseGadgetDiag P2 (π / 2))) (arrow cnot01)))
      (comp (comp (wire swap01) (comp (tens (id 1) czDiag) (wire swap01)))
        (comp (tens (id 1) czDiag)
          (phaseGadgetDiag
            (hstack (0 : Matrix (Fin 2) (Fin 1) (ZMod 2)) S2 * cnot01) (π / 2)))) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
          hP2_eq_cz)
        (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 1) (id 1) czDiag
            (phaseGadgetDiag S2 (π / 2))))))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.id_one_tens_phaseGadgetDiag S2 (π / 2)) (CliffordZXEq.refl _))
          (CliffordZXEq.phaseGadgetDiag_comp_arrow _ cnot01 (π / 2))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hcnot01_cz12 (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)
  let A1 : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
    hstack (0 : Matrix (Fin 5) (Fin 1) (ZMod 2)) CZ2 * permMatrix swap01
  let A2 : Matrix (Fin 5) (Fin 3) (ZMod 2) := hstack (0 : Matrix (Fin 5) (Fin 1) (ZMod 2)) CZ2
  let A3 : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    hstack (0 : Matrix (Fin 2) (Fin 1) (ZMod 2)) S2 * cnot01
  have hcz12_5 : CliffordZXEq (tens (id 1) czDiag) (phaseGadgetDiag A2 (π / 2)) :=
    CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hcz_5)
      (CliffordZXEq.id_one_tens_phaseGadgetDiag CZ2 (π / 2))
  have hcz02_5 : CliffordZXEq
      (comp (wire swap01) (comp (tens (id 1) czDiag) (wire swap01)))
      (phaseGadgetDiag A1 (π / 2)) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hcz12_5 (CliffordZXEq.refl _))
        (CliffordZXEq.phaseGadgetDiag_comp_wire A2 swap01 (π / 2)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq hswap01_sq)
      (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)
  let e12 : Fin (5 + (5 + 2)) ≃ Fin 12 := finCongr (by decide : 5 + (5 + 2) = 12)
  have hM2_eq : permMatrix e12 * vstack A1 (vstack A2 A3) = M2 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  refine CliffordZXEq.trans hLHS (CliffordZXEq.trans hStep ?_)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hcz02_5
    (CliffordZXEq.trans (CliffordZXEq.comp_cong hcz12_5 (CliffordZXEq.refl _))
      (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack A2 A3 (π / 2))))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm
    (CliffordZXEq.phaseGadgetDiag_vstack A1 (vstack A2 A3) (π / 2))) ?_
  rw [← hM2_eq]
  exact CliffordZXEq.symm
    (CliffordZXEq.phaseGadgetDiag_permRows e12 (vstack A1 (vstack A2 A3)) (π / 2))

/-! ### 2. List-based phase-gadget matrices, weight reduction, and canonical form -/

/-- Matrix whose rows are the elements of a list `L` of binary vectors of length `n`. -/
@[expose] def listMatrix {n : ℕ} (L : List (Fin n → ZMod 2)) :
    Matrix (Fin L.length) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ L.get i j

/-- Standard basis vector `e_i ∈ (ZMod 2)^n`. -/
@[expose] def eVec (n : ℕ) (i : Fin n) : Fin n → ZMod 2 :=
  fun j ↦ if j = i then 1 else 0

/-- Pair parity vector `e_i + e_j ∈ (ZMod 2)^n`. -/
@[expose] def pairVec (n : ℕ) (i j : Fin n) : Fin n → ZMod 2 :=
  fun t ↦ eVec n i t + eVec n j t

/-- Hamming weight of a binary vector `v : Fin n → ZMod 2`. -/
@[expose] def rowWeight {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j ↦ v j ≠ 0).card

theorem CliffordZXEq.phaseGadgetDiag_listMatrix_nil (n : ℕ) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (listMatrix ([] : List (Fin n → ZMod 2))) α) (id n) :=
  CliffordZXEq.phaseGadgetDiag_nil (listMatrix []) α

theorem CliffordZXEq.phaseGadgetDiag_listMatrix_append {n : ℕ}
    (L₁ L₂ : List (Fin n → ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (listMatrix (L₁ ++ L₂)) α)
      (comp (phaseGadgetDiag (listMatrix L₁) α) (phaseGadgetDiag (listMatrix L₂) α)) := by
  let e : Fin (L₁.length + L₂.length) ≃ Fin (L₁ ++ L₂).length :=
    finCongr List.length_append.symm
  have hsub : permMatrix e * vstack (listMatrix L₁) (listMatrix L₂) = listMatrix (L₁ ++ L₂) := by
    ext i j
    rw [permMatrix_mul_apply]
    simp only [listMatrix, Matrix.of_apply, List.get_eq_getElem]
    change vstack (listMatrix L₁) (listMatrix L₂) ⟨i.val, _⟩ j = (L₁ ++ L₂)[i.val] j
    have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
    by_cases h : i.val < L₁.length
    · have hcast : (⟨i.val, by rw [← hlen]; exact i.isLt⟩ :
          Fin (L₁.length + L₂.length)) = Fin.castAdd L₂.length ⟨i.val, h⟩ := by
        ext; rfl
      rw [hcast, vstack_castAdd, List.getElem_append_left h]; rfl
    · have hge : L₁.length ≤ i.val := Nat.le_of_not_lt h
      have hlt : i.val - L₁.length < L₂.length := by have := i.isLt; omega
      have hcast : (⟨i.val, by rw [← hlen]; exact i.isLt⟩ :
          Fin (L₁.length + L₂.length)) = Fin.natAdd L₁.length ⟨i.val - L₁.length, hlt⟩ := by
        ext; simp; omega
      rw [hcast, vstack_natAdd, List.getElem_append_right hge]; rfl
  rw [← hsub]
  exact CliffordZXEq.trans
    (CliffordZXEq.phaseGadgetDiag_permRows e (vstack (listMatrix L₁) (listMatrix L₂)) α)
    (CliffordZXEq.phaseGadgetDiag_vstack (listMatrix L₁) (listMatrix L₂) α)

theorem CliffordZXEq.phaseGadgetDiag_listMatrix_cons {n : ℕ}
    (v : Fin n → ZMod 2) (L : List (Fin n → ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (listMatrix (v :: L)) α)
      (comp (phaseGadgetDiag (listMatrix [v]) α) (phaseGadgetDiag (listMatrix L) α)) :=
  CliffordZXEq.phaseGadgetDiag_listMatrix_append [v] L α

theorem CliffordZXEq.phaseGadgetDiag_listMatrix_perm {n : ℕ}
    {L₁ L₂ : List (Fin n → ZMod 2)} (h : L₁.Perm L₂) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (listMatrix L₁) α) (phaseGadgetDiag (listMatrix L₂) α) := by
  induction h with
  | nil => exact CliffordZXEq.refl _
  | cons x _ ih =>
    exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons x _ α)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) ih)
        (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_cons x _ α)))
  | swap x y L =>
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons y (x :: L) α) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.phaseGadgetDiag_listMatrix_cons x L α)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.phaseGadgetDiag_comm (listMatrix [y]) (listMatrix [x]) α)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_cons y L α))) ?_
    exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_cons x (y :: L) α)
  | trans _ _ ih₁ ih₂ => exact CliffordZXEq.trans ih₁ ih₂

theorem CliffordZXEq.phaseGadgetDiag_eq_listMatrix {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag M α) (phaseGadgetDiag (listMatrix (List.ofFn M)) α) := by
  let e : Fin k ≃ Fin (List.ofFn M).length := finCongr List.length_ofFn.symm
  have hsub : permMatrix e * M = listMatrix (List.ofFn M) := by
    ext i j
    rw [permMatrix_mul_apply]
    simp only [listMatrix, Matrix.of_apply, List.get_eq_getElem]
    change M (e.symm i) j = (List.ofFn (fun r : Fin k ↦ M r))[i.val] j
    rw [List.getElem_ofFn]; rfl
  rw [← hsub]
  exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_permRows e M α)

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private theorem rowWeight_add_eVec_lt {n : ℕ} {v : Fin n → ZMod 2} {i : Fin n} (hi : v i ≠ 0) :
    rowWeight (v + eVec n i) < rowWeight v := by
  have hsub : Finset.univ.filter (fun j ↦ (v + eVec n i) j ≠ 0) ⊂
      Finset.univ.filter (fun j ↦ v j ≠ 0) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
      rw [Finset.mem_filter]
      rintro ⟨_, hne⟩
      apply hne
      simp only [Pi.add_apply, eVec, ↓reduceIte, zmod2_eq_one_of_ne_zero hi]
      decide
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hji : j = i
      · subst hji; exact hi
      · simpa [Pi.add_apply, eVec, hji] using hj.2
  exact Finset.card_lt_card hsub

private theorem rowWeight_eVec {n : ℕ} (i : Fin n) : rowWeight (eVec n i) = 1 := by
  have hf : Finset.univ.filter (fun j : Fin n ↦ eVec n i j ≠ 0) = {i} := by
    ext j; simp [eVec]
  rw [rowWeight, hf, Finset.card_singleton]

private theorem rowWeight_pairVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rowWeight (pairVec n i j) = 2 := by
  have hf : Finset.univ.filter (fun t : Fin n ↦ pairVec n i j t ≠ 0) = {i, j} := by
    ext t
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, pairVec, eVec]
    by_cases hti : t = i
    · subst hti; simp [hij]
    · by_cases htj : t = j
      · subst htj; simp [Ne.symm hij]
      · simp [hti, htj]
  rw [rowWeight, hf, Finset.card_pair hij]

private theorem rowWeight_eq_zero_iff {n : ℕ} (v : Fin n → ZMod 2) :
    rowWeight v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext j
    have hmem : j ∉ Finset.univ.filter (fun t ↦ v t ≠ 0) := by
      rw [Finset.card_eq_zero.mp h]; exact Finset.notMem_empty _
    simpa using hmem
  · intro h; subst h; simp [rowWeight]

private theorem rowWeight_eq_one_iff {n : ℕ} (v : Fin n → ZMod 2) :
    rowWeight v = 1 ↔ ∃ i : Fin n, v = eVec n i := by
  constructor
  · intro h
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    ext j
    have hmem : j ∈ Finset.univ.filter (fun t ↦ v t ≠ 0) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    rw [Finset.mem_filter] at hmem
    simp only [Finset.mem_univ, true_and] at hmem
    by_cases hji : j = i
    · subst hji
      simp [eVec, zmod2_eq_one_of_ne_zero (hmem.mpr rfl)]
    · have hz : v j = 0 := by
        by_contra hne; exact hji (hmem.mp hne)
      simp [eVec, hji, hz]
  · rintro ⟨i, rfl⟩; exact rowWeight_eVec i

private theorem rowWeight_eq_two_iff {n : ℕ} (v : Fin n → ZMod 2) :
    rowWeight v = 2 ↔ ∃ i j : Fin n, i < j ∧ v = pairVec n i j := by
  constructor
  · intro h
    rcases Finset.card_eq_two.mp h with ⟨a, b, hab, hset⟩
    have hpair : ∀ x y : Fin n, x < y →
        Finset.univ.filter (fun t ↦ v t ≠ 0) = {x, y} → v = pairVec n x y := by
      intro x y hxy hs
      ext t
      have hmem : v t ≠ 0 ↔ t = x ∨ t = y := by
        have := Finset.ext_iff.mp hs t
        simpa using this
      simp only [pairVec, eVec]
      by_cases htx : t = x
      · subst htx
        have h1 : v t = 1 := zmod2_eq_one_of_ne_zero (hmem.mpr (Or.inl rfl))
        simp [h1, ne_of_lt hxy]
      · by_cases hty : t = y
        · subst hty
          have h1 : v t = 1 := zmod2_eq_one_of_ne_zero (hmem.mpr (Or.inr rfl))
          simp [h1, ne_of_gt hxy]
        · have hz : v t = 0 := by
            by_contra hne; rcases hmem.mp hne with rfl | rfl <;> contradiction
          simp [hz, htx, hty]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, hpair a b hlt hset⟩
    · exact ⟨b, a, hgt, hpair b a hgt (by rw [Finset.pair_comm]; exact hset)⟩
  · rintro ⟨i, j, hij, rfl⟩; exact rowWeight_pairVec (ne_of_lt hij)

/-- Every single-row `π / 2` phase gadget reduces in `CliffordZXEq` to a list of `π / 2` phase
gadgets of Hamming weight `1` or `2`. -/
private theorem CliffordZXEq.phaseGadgetDiag_row_reduce_weight {n : ℕ} (v : Fin n → ZMod 2) :
    ∃ L : List (Fin n → ZMod 2), (∀ r ∈ L, rowWeight r = 1 ∨ rowWeight r = 2) ∧
      CliffordZXEq (phaseGadgetDiag (listMatrix [v]) (π / 2))
        (phaseGadgetDiag (listMatrix L) (π / 2)) := by
  have hstrong : ∀ w : ℕ, ∀ u : Fin n → ZMod 2, rowWeight u = w →
      ∃ L : List (Fin n → ZMod 2), (∀ r ∈ L, rowWeight r = 1 ∨ rowWeight r = 2) ∧
        CliffordZXEq (phaseGadgetDiag (listMatrix [u]) (π / 2))
          (phaseGadgetDiag (listMatrix L) (π / 2)) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro u hu
      by_cases hw0 : w = 0
      · subst hw0
        have hu0 : u = 0 := (rowWeight_eq_zero_iff u).mp hu
        refine ⟨[], by simp, ?_⟩
        have hzero : listMatrix [u] = (0 : Matrix (Fin 1) (Fin n) (ZMod 2)) := by
          ext r j; fin_cases r; simp [listMatrix, hu0]
        rw [hzero]
        exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_zeroRow n (π / 2))
          (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_nil n (π / 2)))
      · by_cases hw1 : w = 1
        · exact ⟨[u],
            by intro r hr; rw [List.mem_singleton] at hr; subst hr; exact Or.inl (by omega),
            CliffordZXEq.refl _⟩
        · by_cases hw2 : w = 2
          · exact ⟨[u],
              by intro r hr; rw [List.mem_singleton] at hr; subst hr; exact Or.inr (by omega),
              CliffordZXEq.refl _⟩
          · have hw3 : 3 ≤ w := by omega
            have hcard1 : 1 < (Finset.univ.filter fun j ↦ u j ≠ 0).card := by
              rw [← rowWeight, hu]; omega
            rcases Finset.one_lt_card.mp hcard1 with ⟨i₀, hi₀, i₁, hi₁, hne⟩
            have hu₀ : u i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
            have hu₁ : u i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
            let u' : Fin n → ZMod 2 := u + eVec n i₀ + eVec n i₁
            let P : Matrix (Fin 3) (Fin n) (ZMod 2) := ![eVec n i₀, eVec n i₁, u']
            let M3 : Matrix (Fin 1) (Fin 3) (ZMod 2) := ![![1, 1, 1]]
            let M2 : Matrix (Fin 12) (Fin 3) (ZMod 2) :=
              ![![1, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 0, 1], ![1, 0, 1],
                ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, 1], ![0, 1, 1],
                ![1, 1, 0], ![0, 0, 1]]
            have hpull := CliffordZXEq.phaseGadgetDiag_pullback M3 M2 P (π / 2)
              CliffordZXEq.phaseGadgetDiag_three_pi_div_two
            have hM3P : M3 * P = listMatrix [u] := by
              ext r j; fin_cases r
              rw [Matrix.mul_apply, Fin.sum_univ_three]
              change 1 * eVec n i₀ j + 1 * eVec n i₁ j + 1 * (u j + eVec n i₀ j + eVec n i₁ j) = u j
              rw [one_mul, one_mul, one_mul]
              have h2 : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> decide
              calc eVec n i₀ j + eVec n i₁ j + (u j + eVec n i₀ j + eVec n i₁ j)
                  = u j + (eVec n i₀ j + eVec n i₀ j) + (eVec n i₁ j + eVec n i₁ j) := by ring
                _ = u j := by rw [h2, h2, add_zero, add_zero]
            have hlt_all : ∀ k : Fin 12, rowWeight (fun j ↦ (M2 * P) k j) < w := by
              have h2 : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> decide
              have hu1_in : (u + eVec n i₀) i₁ ≠ 0 := by
                simp [Pi.add_apply, eVec, Ne.symm hne, hu₁]
              have hu'_lt : rowWeight u' < w := by
                have h1 := rowWeight_add_eVec_lt (v := u + eVec n i₀) hu1_in
                have h0 := rowWeight_add_eVec_lt hu₀
                dsimp only [u']; omega
              have hu_i0_lt : rowWeight (u + eVec n i₀) < w := by
                have := rowWeight_add_eVec_lt hu₀; omega
              have hu_i1_lt : rowWeight (u + eVec n i₁) < w := by
                have := rowWeight_add_eVec_lt hu₁; omega
              have he0_lt : rowWeight (eVec n i₀) < w := by rw [rowWeight_eVec]; omega
              have he1_lt : rowWeight (eVec n i₁) < w := by rw [rowWeight_eVec]; omega
              have hep_lt : rowWeight (pairVec n i₀ i₁) < w := by
                rw [rowWeight_pairVec hne]; omega
              have hrow0 : (fun j ↦ eVec n i₀ j + u' j) = u + eVec n i₁ := by
                ext j; simp only [u', Pi.add_apply]
                calc eVec n i₀ j + (u j + eVec n i₀ j + eVec n i₁ j)
                    = u j + eVec n i₁ j + (eVec n i₀ j + eVec n i₀ j) := by ring
                  _ = u j + eVec n i₁ j := by rw [h2, add_zero]
              have hrow1 : (fun j ↦ eVec n i₁ j + u' j) = u + eVec n i₀ := by
                ext j; simp only [u', Pi.add_apply]
                calc eVec n i₁ j + (u j + eVec n i₀ j + eVec n i₁ j)
                    = u j + eVec n i₀ j + (eVec n i₁ j + eVec n i₁ j) := by ring
                  _ = u j + eVec n i₀ j := by rw [h2, add_zero]
              intro k; fin_cases k
              · convert he0_lt using 1; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu'_lt using 1; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu_i1_lt using 1; rw [← hrow0]; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu_i1_lt using 1; rw [← hrow0]; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu_i1_lt using 1; rw [← hrow0]; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert he1_lt using 1; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu'_lt using 1; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu_i0_lt using 1; rw [← hrow1]; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu_i0_lt using 1; rw [← hrow1]; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hu_i0_lt using 1; rw [← hrow1]; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
              · convert hep_lt using 1; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P, pairVec]
              · convert hu'_lt using 1; congr 1; ext j
                rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [M2, P]
            -- Reduce each of the 12 rows via `ih` and concatenate
            have hlist_red : ∀ rows : List (Fin n → ZMod 2), (∀ r ∈ rows, rowWeight r < w) →
                ∃ L : List (Fin n → ZMod 2), (∀ r ∈ L, rowWeight r = 1 ∨ rowWeight r = 2) ∧
                  CliffordZXEq (phaseGadgetDiag (listMatrix rows) (π / 2))
                    (phaseGadgetDiag (listMatrix L) (π / 2)) := by
              intro rows
              induction rows with
              | nil =>
                intro _; exact ⟨[], by simp, CliffordZXEq.refl _⟩
              | cons r rs ihr =>
                intro hlt
                rcases ih (rowWeight r) (hlt r List.mem_cons_self) r rfl with ⟨Lr, hLr_w, hLr_eq⟩
                rcases ihr (fun s hs ↦ hlt s (List.mem_cons_of_mem r hs)) with
                  ⟨Lrs, hLrs_w, hLrs_eq⟩
                refine ⟨Lr ++ Lrs, ?_, ?_⟩
                · intro s hs
                  rcases List.mem_append.mp hs with h1 | h2
                  · exact hLr_w s h1
                  · exact hLrs_w s h2
                · exact CliffordZXEq.trans
                    (CliffordZXEq.phaseGadgetDiag_listMatrix_cons r rs (π / 2))
                    (CliffordZXEq.trans (CliffordZXEq.comp_cong hLr_eq hLrs_eq)
                      (CliffordZXEq.symm
                        (CliffordZXEq.phaseGadgetDiag_listMatrix_append Lr Lrs (π / 2))))
            have hofFn_lt : ∀ r ∈ List.ofFn (M2 * P), rowWeight r < w := by
              intro r hr
              rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
              exact hlt_all k
            rcases hlist_red (List.ofFn (M2 * P)) hofFn_lt with ⟨L, hLw, hLeq⟩
            rw [hM3P] at hpull
            exact ⟨L, hLw, CliffordZXEq.trans hpull
              (CliffordZXEq.trans
                (CliffordZXEq.phaseGadgetDiag_eq_listMatrix (M2 * P) (π / 2)) hLeq)⟩
  exact hstrong (rowWeight v) v rfl

/-- Canonical list of weight-1 rows (`e_i` repeated `(a i).val` times). -/
@[expose] def singleList (n : ℕ) (a : Fin n → Fin 4) : List (Fin n → ZMod 2) :=
  (List.finRange n).flatMap fun i ↦ List.replicate (a i).val (eVec n i)

/-- Canonical list of distinct weight-2 rows (`e_i + e_j` for `i < j` with `b i j = true`). -/
@[expose] def pairList (n : ℕ) (b : Fin n → Fin n → Bool) : List (Fin n → ZMod 2) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      if i < j ∧ b i j = true then [pairVec n i j] else []

/-- Canonical concatenation `singleList n a ++ pairList n b` of weight-1 and weight-2 rows. -/
@[expose] def canonList (n : ℕ) (a : Fin n → Fin 4) (b : Fin n → Fin n → Bool) :
    List (Fin n → ZMod 2) :=
  singleList n a ++ pairList n b

private theorem eVec_injective {n : ℕ} : Function.Injective (eVec n) := by
  intro i j h
  have := congr_fun h i
  simp only [eVec, ↓reduceIte] at this
  by_contra hne
  simp [hne] at this

private theorem pairVec_eq_pairVec_iff {n : ℕ} {i j p q : Fin n} (hij : i < j) (hpq : p < q) :
    pairVec n i j = pairVec n p q ↔ i = p ∧ j = q := by
  constructor
  · intro h
    have hs : Finset.univ.filter (fun t ↦ pairVec n i j t ≠ 0) =
        Finset.univ.filter (fun t ↦ pairVec n p q t ≠ 0) := by rw [h]
    have h1 : Finset.univ.filter (fun t ↦ pairVec n i j t ≠ 0) = {i, j} := by
      ext t; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, pairVec, eVec]
      by_cases hti : t = i
      · subst hti; simp [ne_of_lt hij]
      · by_cases htj : t = j
        · subst htj; simp [ne_of_gt hij]
        · simp [hti, htj]
    have h2 : Finset.univ.filter (fun t ↦ pairVec n p q t ≠ 0) = {p, q} := by
      ext t; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, pairVec, eVec]
      by_cases htp : t = p
      · subst htp; simp [ne_of_lt hpq]
      · by_cases htq : t = q
        · subst htq; simp [ne_of_gt hpq]
        · simp [htp, htq]
    rw [h1, h2] at hs
    have hi : i ∈ ({p, q} : Finset (Fin n)) := by rw [← hs]; simp
    have hj : j ∈ ({p, q} : Finset (Fin n)) := by rw [← hs]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
  · rintro ⟨rfl, rfl⟩; rfl

private theorem list_count_flatMap {α β : Type*} [DecidableEq β] (L : List α) (f : α → List β)
    (x : β) : (L.flatMap f).count x = (L.map fun a ↦ (f a).count x).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem singleList_count_eVec {n : ℕ} (a : Fin n → Fin 4) (i : Fin n) :
    (singleList n a).count (eVec n i) = (a i).val := by
  rw [singleList, list_count_flatMap]
  have hsum : ((List.finRange n).map
      fun j ↦ (List.replicate (a j).val (eVec n j)).count (eVec n i)).sum =
      ∑ j : Fin n, (List.replicate (a j).val (eVec n j)).count (eVec n i) := by
    rw [← List.sum_ofFn, List.ofFn_eq_map]
  rw [hsum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : eVec n j ≠ eVec n i := fun h ↦ hji (eVec_injective h)
    simp [List.count_replicate, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private theorem singleList_count_of_ne_eVec {n : ℕ} (a : Fin n → Fin 4) {v : Fin n → ZMod 2}
    (hv : ∀ i, v ≠ eVec n i) : (singleList n a).count v = 0 := by
  rw [singleList, list_count_flatMap]
  apply List.sum_eq_zero
  intro c hc
  rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
  simp [List.count_replicate, Ne.symm (hv j)]

private theorem pairList_count_pairVec {n : ℕ} (b : Fin n → Fin n → Bool) {i j : Fin n}
    (hij : i < j) :
    (pairList n b).count (pairVec n i j) = if b i j = true then 1 else 0 := by
  rw [pairList, list_count_flatMap]
  have h1 : ∀ p : Fin n,
      ((List.finRange n).flatMap fun q ↦
          if p < q ∧ b p q = true then [pairVec n p q] else []).count (pairVec n i j) =
      ∑ q : Fin n,
        (if p < q ∧ b p q = true then [pairVec n p q] else []).count (pairVec n i j) := by
    intro p
    rw [list_count_flatMap, ← List.sum_ofFn, List.ofFn_eq_map]
  have h2 : ((List.finRange n).map fun p ↦
      ((List.finRange n).flatMap fun q ↦
        if p < q ∧ b p q = true then [pairVec n p q] else []).count (pairVec n i j)).sum =
      ∑ p : Fin n, ∑ q : Fin n,
        (if p < q ∧ b p q = true then [pairVec n p q] else []).count (pairVec n i j) := by
    simp_rw [h1]
    rw [← List.sum_ofFn, List.ofFn_eq_map]
  rw [h2, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases hb : b i j = true <;> simp [hij, hb]
    · intro q _ hqj
      split_ifs with h
      · have hne : pairVec n i q ≠ pairVec n i j := by
          intro heq
          have := (pairVec_eq_pairVec_iff h.1 hij).mp heq
          exact hqj this.2
        simp [hne]
      · simp
    · intro hm; exact absurd (Finset.mem_univ j) hm
  · intro p _ hpi
    apply Finset.sum_eq_zero; intro q _
    split_ifs with h
    · have hne : pairVec n p q ≠ pairVec n i j := by
        intro heq
        have := (pairVec_eq_pairVec_iff h.1 hij).mp heq
        exact hpi this.1
      simp [hne]
    · simp
  · intro hm; exact absurd (Finset.mem_univ i) hm

private theorem pairList_count_of_ne_pairVec {n : ℕ} (b : Fin n → Fin n → Bool) {v : Fin n → ZMod 2}
    (hv : ∀ i j, i < j → v ≠ pairVec n i j) : (pairList n b).count v = 0 := by
  rw [pairList, list_count_flatMap]
  apply List.sum_eq_zero
  intro c hc
  rcases List.mem_map.mp hc with ⟨p, _, rfl⟩
  rw [list_count_flatMap]
  apply List.sum_eq_zero
  intro d hd
  rcases List.mem_map.mp hd with ⟨q, _, rfl⟩
  split_ifs with h
  · simp [Ne.symm (hv p q h.1)]
  · simp

/-- Inserting a weight-1 row `eVec n i` into `canonList n a b` increments `a i` modulo 4 in
`CliffordZXEq`. -/
private theorem CliffordZXEq.canonList_insert_single {n : ℕ} (i : Fin n)
    (a : Fin n → Fin 4) (b : Fin n → Fin n → Bool) :
    CliffordZXEq (phaseGadgetDiag (listMatrix (eVec n i :: canonList n a b)) (π / 2))
      (phaseGadgetDiag (listMatrix (canonList n (Function.update a i (a i + 1)) b)) (π / 2)) := by
  let a' := Function.update a i (a i + 1)
  by_cases h3 : (a i).val < 3
  · have hperm : (eVec n i :: canonList n a b).Perm (canonList n a' b) := by
      rw [List.perm_iff_count]
      intro v
      simp only [canonList, List.count_cons, List.count_append]
      by_cases hve : ∃ j, v = eVec n j
      · rcases hve with ⟨j, rfl⟩
        rw [singleList_count_eVec, singleList_count_eVec]
        by_cases hji : j = i
        · subst hji
          have ha' : (a' j).val = (a j).val + 1 := by
            simp only [a', Function.update_self, Fin.val_add]
            have : (a j).val + 1 < 4 := by omega
            simp [Nat.mod_eq_of_lt this]
          simp [ha']; omega
        · have hne : eVec n i ≠ eVec n j := fun h ↦ hji (eVec_injective h).symm
          have ha' : a' j = a j := Function.update_of_ne hji _ _
          simp [beq_iff_eq, hne, ha']
      · push Not at hve
        rw [singleList_count_of_ne_eVec a hve, singleList_count_of_ne_eVec a' hve]
        have hne : eVec n i ≠ v := (hve i).symm
        simp [beq_iff_eq, hne]
    exact CliffordZXEq.phaseGadgetDiag_listMatrix_perm hperm (π / 2)
  · have ha3 : (a i).val = 3 := by have := (a i).isLt; omega
    have ha'0 : (a' i).val = 0 := by
      simp only [a', Function.update_self, Fin.val_add, ha3]; decide
    have hperm : (eVec n i :: canonList n a b).Perm
        (List.replicate 4 (eVec n i) ++ canonList n a' b) := by
      rw [List.perm_iff_count]
      intro v
      simp only [canonList, List.count_cons, List.count_append, List.count_replicate]
      by_cases hve : ∃ j, v = eVec n j
      · rcases hve with ⟨j, rfl⟩
        rw [singleList_count_eVec, singleList_count_eVec]
        by_cases hji : j = i
        · subst hji; simp [ha3, ha'0]; omega
        · have hne : eVec n i ≠ eVec n j := fun h ↦ hji (eVec_injective h).symm
          have ha' : a' j = a j := Function.update_of_ne hji _ _
          simp [beq_iff_eq, hne, ha']
      · push Not at hve
        rw [singleList_count_of_ne_eVec a hve, singleList_count_of_ne_eVec a' hve]
        have hne : eVec n i ≠ v := (hve i).symm
        simp [beq_iff_eq, hne]
    have h4 : CliffordZXEq (phaseGadgetDiag (listMatrix (List.replicate 4 (eVec n i))) (π / 2))
        (id n) := by
      have hmat : listMatrix (List.replicate 4 (eVec n i)) =
          Matrix.of (fun (_ : Fin 4) j ↦ eVec n i j) := by
        ext r j; fin_cases r <;> simp [listMatrix]
      rw [hmat]; exact CliffordZXEq.phaseGadgetDiag_four_copies (eVec n i)
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_perm hperm (π / 2)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_append _ _ (π / 2)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong h4 (CliffordZXEq.refl _))
      (CliffordZXEq.id_comp _)

/-- Inserting a weight-2 row `pairVec n i j` (`i < j`) into `canonList n a b` updates `(a, b)` in
`CliffordZXEq`. -/
private theorem CliffordZXEq.canonList_insert_pair {n : ℕ} {i j : Fin n} (hij : i < j)
    (a : Fin n → Fin 4) (b : Fin n → Fin n → Bool) :
    ∃ a' b', CliffordZXEq (phaseGadgetDiag (listMatrix (pairVec n i j :: canonList n a b)) (π / 2))
      (phaseGadgetDiag (listMatrix (canonList n a' b')) (π / 2)) := by
  by_cases hb : b i j = true
  · let b' : Fin n → Fin n → Bool := fun p q ↦ if p = i ∧ q = j then false else b p q
    have hperm : (pairVec n i j :: canonList n a b).Perm
        ([pairVec n i j, pairVec n i j] ++ canonList n a b') := by
      rw [List.perm_iff_count]
      intro v
      simp only [canonList, List.count_cons, List.count_append, List.count_nil]
      by_cases hvp : ∃ p q, p < q ∧ v = pairVec n p q
      · rcases hvp with ⟨p, q, hpq, rfl⟩
        rw [pairList_count_pairVec b hpq, pairList_count_pairVec b' hpq]
        by_cases heq : p = i ∧ q = j
        · rcases heq with ⟨rfl, rfl⟩; simp [b', hb]; omega
        · have hne : pairVec n i j ≠ pairVec n p q := fun h ↦
            heq (And.imp Eq.symm Eq.symm ((pairVec_eq_pairVec_iff hij hpq).mp h))
          have hb' : b' p q = b p q := by
            dsimp only [b']; by_cases h' : p = i ∧ q = j
            · exact absurd h' heq
            · simp [h']
          simp [beq_iff_eq, hne, hb']
      · push Not at hvp
        rw [pairList_count_of_ne_pairVec b hvp, pairList_count_of_ne_pairVec b' hvp]
        have hne : pairVec n i j ≠ v := (hvp i j hij).symm
        simp [beq_iff_eq, hne]
    let P : Matrix (Fin 2) (Fin n) (ZMod 2) := ![eVec n i, eVec n j]
    let M₂L : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 1]]
    let M₂R : Matrix (Fin 4) (Fin 2) (ZMod 2) := ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
    have hpull := CliffordZXEq.phaseGadgetDiag_pullback M₂L M₂R P (π / 2)
      CliffordZXEq.phaseGadgetDiag_two_pair_split
    have hL : M₂L * P = listMatrix [pairVec n i j, pairVec n i j] := by
      ext r t; fin_cases r <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [M₂L, P, listMatrix, pairVec]
    have hR : M₂R * P = listMatrix [eVec n i, eVec n i, eVec n j, eVec n j] := by
      ext r t; fin_cases r <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [M₂R, P, listMatrix]
    rw [hL, hR] at hpull
    let a₁ := Function.update a j (a j + 1)
    let a₂ := Function.update a₁ j (a₁ j + 1)
    let a₃ := Function.update a₂ i (a₂ i + 1)
    let a₄ := Function.update a₃ i (a₃ i + 1)
    refine ⟨a₄, b', ?_⟩
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_perm hperm (π / 2)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_append _ _ (π / 2)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hpull (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm
      (CliffordZXEq.phaseGadgetDiag_listMatrix_append [eVec n i, eVec n i, eVec n j, eVec n j]
        (canonList n a b') (π / 2))) ?_
    change CliffordZXEq
      (phaseGadgetDiag (listMatrix (eVec n i :: eVec n i :: eVec n j :: eVec n j ::
        canonList n a b')) (π / 2)) _
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ (π / 2)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ (π / 2))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ (π / 2))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.canonList_insert_single j a b')))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ _))
          (CliffordZXEq.canonList_insert_single j a₁ b')))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ _))
        (CliffordZXEq.canonList_insert_single i a₂ b'))) ?_
    exact CliffordZXEq.trans
      (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ _))
      (CliffordZXEq.canonList_insert_single i a₃ b')
  · let b' : Fin n → Fin n → Bool := fun p q ↦ if p = i ∧ q = j then true else b p q
    have hperm : (pairVec n i j :: canonList n a b).Perm (canonList n a b') := by
      rw [List.perm_iff_count]
      intro v
      simp only [canonList, List.count_cons, List.count_append]
      by_cases hvp : ∃ p q, p < q ∧ v = pairVec n p q
      · rcases hvp with ⟨p, q, hpq, rfl⟩
        rw [pairList_count_pairVec b hpq, pairList_count_pairVec b' hpq]
        by_cases heq : p = i ∧ q = j
        · rcases heq with ⟨rfl, rfl⟩; simp [b', hb]
        · have hne : pairVec n i j ≠ pairVec n p q := fun h ↦
            heq (And.imp Eq.symm Eq.symm ((pairVec_eq_pairVec_iff hij hpq).mp h))
          have hb' : b' p q = b p q := by
            dsimp only [b']; by_cases h' : p = i ∧ q = j
            · exact absurd h' heq
            · simp [h']
          simp [beq_iff_eq, hne, hb']
      · push Not at hvp
        rw [pairList_count_of_ne_pairVec b hvp, pairList_count_of_ne_pairVec b' hvp]
        have hne : pairVec n i j ≠ v := (hvp i j hij).symm
        simp [beq_iff_eq, hne]
    exact ⟨a, b', CliffordZXEq.phaseGadgetDiag_listMatrix_perm hperm (π / 2)⟩

/-- Every `π / 2` phase-gadget diagram reduces in `CliffordZXEq` to canonical form
`canonList n a b`. -/
private theorem CliffordZXEq.phaseGadgetDiag_to_canonList {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    ∃ a b, CliffordZXEq (phaseGadgetDiag M (π / 2))
      (phaseGadgetDiag (listMatrix (canonList n a b)) (π / 2)) := by
  have hred_w : ∀ L : List (Fin n → ZMod 2), (∀ r ∈ L, rowWeight r = 1 ∨ rowWeight r = 2) →
      ∃ a b, CliffordZXEq (phaseGadgetDiag (listMatrix L) (π / 2))
        (phaseGadgetDiag (listMatrix (canonList n a b)) (π / 2)) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨fun _ ↦ 0, fun _ _ ↦ false, ?_⟩
      have he : canonList n (fun _ ↦ 0) (fun _ _ ↦ false) = [] := by
        simp [canonList, singleList, pairList]
      rw [he]; exact CliffordZXEq.refl _
    | cons r rs ih =>
      intro hw
      rcases ih (fun s hs ↦ hw s (List.mem_cons_of_mem r hs)) with ⟨a, b, hih⟩
      rcases hw r List.mem_cons_self with hw1 | hw2
      · rcases (rowWeight_eq_one_iff r).mp hw1 with ⟨i, rfl⟩
        refine ⟨Function.update a i (a i + 1), b, ?_⟩
        exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ (π / 2))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hih)
            (CliffordZXEq.trans (CliffordZXEq.symm
              (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ (π / 2)))
              (CliffordZXEq.canonList_insert_single i a b)))
      · rcases (rowWeight_eq_two_iff r).mp hw2 with ⟨i, j, hij, rfl⟩
        rcases CliffordZXEq.canonList_insert_pair hij a b with ⟨a', b', hins⟩
        exact ⟨a', b', CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ (π / 2))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hih)
            (CliffordZXEq.trans (CliffordZXEq.symm
              (CliffordZXEq.phaseGadgetDiag_listMatrix_cons _ _ (π / 2))) hins))⟩
  have hlist : ∀ L : List (Fin n → ZMod 2),
      ∃ L' : List (Fin n → ZMod 2), (∀ r ∈ L', rowWeight r = 1 ∨ rowWeight r = 2) ∧
        CliffordZXEq (phaseGadgetDiag (listMatrix L) (π / 2))
          (phaseGadgetDiag (listMatrix L') (π / 2)) := by
    intro L
    induction L with
    | nil => exact ⟨[], by simp, CliffordZXEq.refl _⟩
    | cons r rs ih =>
      rcases CliffordZXEq.phaseGadgetDiag_row_reduce_weight r with ⟨Lr, hLrw, hLreq⟩
      rcases ih with ⟨Lrs, hLrsw, hLrseq⟩
      refine ⟨Lr ++ Lrs, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · exact hLrw s h1
        · exact hLrsw s h2
      · exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_cons r rs (π / 2))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong hLreq hLrseq)
            (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_append Lr Lrs (π / 2))))
  rcases hlist (List.ofFn M) with ⟨L', hL'w, hL'eq⟩
  rcases hred_w L' hL'w with ⟨a, b, hcan⟩
  exact ⟨a, b, CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_eq_listMatrix M (π / 2))
    (CliffordZXEq.trans hL'eq hcan)⟩

/-! ### 3. Uniqueness of canonical form and Diagonal Clifford Completeness -/

private theorem cexp_pi_div_two_nat_eq_one_iff (w : ℕ) :
    Complex.exp (Complex.I * ↑(π / 2) * ↑w) = 1 ↔ 4 ∣ w := by
  have hexp : Complex.exp (Complex.I * ↑(π / 2) * ↑w) = Complex.I ^ w := by
    have hmul : Complex.I * ↑(π / 2) * ↑w = ↑w * (↑(π / 2) * Complex.I) := by ring
    rw [hmul, Complex.exp_nat_mul]
    have h1 : Complex.exp (↑(π / 2) * Complex.I) = Complex.I := by
      simp [Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [h1]
  rw [hexp]
  have hmod : Complex.I ^ w = Complex.I ^ (w % 4) := by
    conv_lhs => rw [← Nat.div_add_mod w 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hmod, Nat.dvd_iff_mod_eq_zero]
  have hlt : w % 4 < 4 := Nat.mod_lt w (by decide)
  interval_cases h : w % 4
  · simp
  · simp only [pow_one, Nat.one_ne_zero, iff_false]
    intro hI; have := congr_arg Complex.im hI; simp at this
  · simp [Complex.I_sq]; norm_num
  · simp [pow_succ]; norm_num [Complex.ext_iff]

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem phasePolyWeight_listMatrix {n : ℕ} (L : List (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) :
    phasePolyWeight (listMatrix L) x =
      (L.map fun v ↦ (dotProduct v x).val).sum := by
  rw [phasePolyWeight_eq_sum]
  have h1 : ∀ i : Fin L.length, (listMatrix L i ⬝ᵥ x).val = (dotProduct (L.get i) x).val := by
    intro i; rfl
  simp_rw [h1]
  rw [← List.sum_ofFn (f := fun i : Fin L.length ↦ (L.get i ⬝ᵥ x).val), List.ofFn_eq_map]
  change (List.map ((fun v ↦ (v ⬝ᵥ x).val) ∘ L.get) (List.finRange L.length)).sum = _
  rw [← List.map_map]
  congr 1
  simp

private theorem zmod2_val_eq_ite (a : ZMod 2) : a.val = if a = 1 then 1 else 0 := by
  fin_cases a <;> decide

private theorem canonWeight_formula {n : ℕ} (a : Fin n → Fin 4) (b : Fin n → Fin n → Bool)
    (x : Fin n → ZMod 2) :
    phasePolyWeight (listMatrix (canonList n a b)) x =
      (∑ i : Fin n, if x i = 1 then (a i).val else 0) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ b i j = true ∧ x i + x j = 1 then (1 : ℕ) else 0 := by
  rw [phasePolyWeight_listMatrix, canonList, List.map_append, List.sum_append]
  congr 1
  · rw [singleList, List.map_flatMap, list_sum_flatMap,
      ← List.ofFn_eq_map (f := fun i : Fin n ↦
        (List.map (fun v ↦ (v ⬝ᵥ x).val) (List.replicate (a i).val (eVec n i))).sum),
      List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot : dotProduct (eVec n i) x = x i := by
      simp [dotProduct, eVec]
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, hdot, zmod2_val_eq_ite]
    split_ifs <;> simp
  · rw [pairList, List.map_flatMap, list_sum_flatMap,
      ← List.ofFn_eq_map (f := fun i : Fin n ↦
        (List.map (fun v ↦ (v ⬝ᵥ x).val)
          ((List.finRange n).flatMap fun j ↦
            if i < j ∧ b i j = true then [pairVec n i j] else [])).sum),
      List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.map_flatMap, list_sum_flatMap,
      ← List.ofFn_eq_map (f := fun j : Fin n ↦
        (List.map (fun v ↦ (v ⬝ᵥ x).val)
          (if i < j ∧ b i j = true then [pairVec n i j] else [])).sum),
      List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot : dotProduct (pairVec n i j) x = x i + x j := by
      simp only [pairVec, dotProduct, add_mul, Finset.sum_add_distrib, eVec]
      simp
    by_cases h : i < j ∧ b i j = true
    · simp only [h, and_self, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, hdot, true_and, zmod2_val_eq_ite]
    · have hnot : ¬(i < j ∧ b i j = true ∧ x i + x j = 1) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
      simp [h, hnot]

private theorem canonList_trivial_of_unitary_eq_one {n : ℕ}
    (a : Fin n → Fin 4) (b : Fin n → Fin n → Bool)
    (h1 : phaseGadgetUnitaryWithAngle (listMatrix (canonList n a b)) (π / 2) = 1) :
    canonList n a b = [] := by
  have hdvd : ∀ x : Fin n → ZMod 2, 4 ∣ phasePolyWeight (listMatrix (canonList n a b)) x := by
    intro x
    let xb : Fin n → Bool := vecToZMod2.symm x
    have hxb : vecToZMod2 xb = x := Equiv.apply_symm_apply vecToZMod2 x
    have hdiag := congrFun (congrFun (congrArg Subtype.val h1) xb) xb
    rw [phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply] at hdiag
    simp only [↓reduceIte, hxb, Submonoid.coe_one, Matrix.one_apply_eq, Complex.ofReal_mul,
      Complex.ofReal_natCast, ← mul_assoc] at hdiag
    exact (cexp_pi_div_two_nat_eq_one_iff _).mp hdiag
  -- Step 1: Show `b i j = false` for all `i < j` using `w(e_i) + w(e_j) = w(e_i + e_j) + 2 * b_ij`
  have hb_false : ∀ i j : Fin n, i < j → b i j = false := by
    intro i j hij
    have hrel : phasePolyWeight (listMatrix (canonList n a b)) (eVec n i) +
        phasePolyWeight (listMatrix (canonList n a b)) (eVec n j) =
        phasePolyWeight (listMatrix (canonList n a b)) (pairVec n i j) +
          2 * (if b i j = true then 1 else 0) := by
      simp only [canonWeight_formula]
      have hsingle : (∑ t : Fin n, if eVec n i t = 1 then (a t).val else 0) +
          (∑ t : Fin n, if eVec n j t = 1 then (a t).val else 0) =
          ∑ t : Fin n, if pairVec n i j t = 1 then (a t).val else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [eVec, pairVec]
        by_cases hti : t = i
        · subst hti; simp [ne_of_lt hij]
        · by_cases htj : t = j
          · subst htj; simp [ne_of_gt hij]
          · simp [hti, htj]
      have hpair :
          (∑ p : Fin n, ∑ q : Fin n,
            if p < q ∧ b p q = true ∧ eVec n i p + eVec n i q = 1 then (1 : ℕ) else 0) +
          (∑ p : Fin n, ∑ q : Fin n,
            if p < q ∧ b p q = true ∧ eVec n j p + eVec n j q = 1 then (1 : ℕ) else 0) =
          (∑ p : Fin n, ∑ q : Fin n,
            if p < q ∧ b p q = true ∧ pairVec n i j p + pairVec n i j q = 1 then (1 : ℕ) else 0) +
          2 * (if b i j = true then 1 else 0) := by
        have hterm : ∀ p q : Fin n,
            (if p < q ∧ b p q = true ∧ eVec n i p + eVec n i q = 1 then (1 : ℕ) else 0) +
            (if p < q ∧ b p q = true ∧ eVec n j p + eVec n j q = 1 then (1 : ℕ) else 0) =
            (if p < q ∧ b p q = true ∧ pairVec n i j p + pairVec n i j q = 1 then (1 : ℕ) else 0) +
            (if p = i ∧ q = j ∧ b i j = true then 2 else 0) := by
          intro p q
          by_cases hlt : p < q
          · by_cases hb : b p q = true
            · by_cases hpq_ij : p = i ∧ q = j
              · rcases hpq_ij with ⟨rfl, rfl⟩
                simp [hlt, hb, eVec, pairVec, ne_of_lt hij, ne_of_gt hij]
              · have hnot : ¬(p = i ∧ q = j ∧ b i j = true) := fun h ↦ hpq_ij ⟨h.1, h.2.1⟩
                simp only [hlt, hb, true_and, hnot, ↓reduceIte, add_zero, eVec, pairVec]
                by_cases hpi : p = i <;> by_cases hqi : q = i <;>
                by_cases hpj : p = j <;> by_cases hqj : q = j <;>
                first | omega | simp_all
            · have hnot : ¬(p = i ∧ q = j ∧ b i j = true) := by
                rintro ⟨rfl, rfl, hbi⟩; exact hb hbi
              simp [hb, hnot]
          · have hnot : ¬(p = i ∧ q = j ∧ b i j = true) := by
              rintro ⟨rfl, rfl, _⟩; exact hlt hij
            simp [hlt, hnot]
        rw [← Finset.sum_add_distrib]
        simp_rw [← Finset.sum_add_distrib, hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · by_cases hbi : b i j = true <;> simp [hbi]
          · intro q _ hqj; simp [hqj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        · intro p _ hpi
          apply Finset.sum_eq_zero; intro q _; simp [hpi]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      omega
    have h4i := hdvd (eVec n i)
    have h4j := hdvd (eVec n j)
    have h4ij := hdvd (pairVec n i j)
    have h4b : 4 ∣ 2 * (if b i j = true then 1 else 0) := by
      have hsum : 4 ∣ phasePolyWeight (listMatrix (canonList n a b)) (eVec n i) +
          phasePolyWeight (listMatrix (canonList n a b)) (eVec n j) := dvd_add h4i h4j
      rw [hrel] at hsum
      exact (Nat.dvd_add_right h4ij).mp hsum
    by_cases hbt : b i j = true
    · simp [hbt] at h4b
    · exact Bool.eq_false_iff.mpr hbt
  -- Step 2: Show `a i = 0` for all `i` using `w(e_i) = (a i).val`
  have ha_zero : ∀ i : Fin n, (a i).val = 0 := by
    intro i
    have h4i := hdvd (eVec n i)
    rw [canonWeight_formula] at h4i
    have hpair0 : (∑ p : Fin n, ∑ q : Fin n,
        if p < q ∧ b p q = true ∧ eVec n i p + eVec n i q = 1 then (1 : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro q _
      split_ifs with h
      · exfalso; have := hb_false p q h.1; rw [h.2.1] at this; exact Bool.noConfusion this
      · rfl
    have hsingle : (∑ t : Fin n, if eVec n i t = 1 then (a t).val else 0) = (a i).val := by
      rw [Finset.sum_eq_single i]
      · simp [eVec]
      · intro t _ hti; simp [eVec, hti]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsingle, hpair0, add_zero] at h4i
    have hlt := (a i).isLt
    rcases h4i with ⟨q, hq⟩
    omega
  -- Step 3: Both `singleList n a` and `pairList n b` are empty
  have hs0 : singleList n a = [] := by
    rw [singleList, List.flatMap_eq_nil_iff]
    intro i _; rw [ha_zero i]; rfl
  have hp0 : pairList n b = [] := by
    rw [pairList, List.flatMap_eq_nil_iff]
    intro i _
    rw [List.flatMap_eq_nil_iff]
    intro j _
    split_ifs with h
    · exfalso; have := hb_false i j h.1; rw [h.2] at this; exact Bool.noConfusion this
    · rfl
  rw [canonList, hs0, hp0, List.nil_append]

/-- **Diagonal Clifford Completeness in `CliffordZXEq` (used in Theorem 3.4)**:
a `π / 2` phase-gadget diagram is provably equal to the identity in `CliffordZXEq` if and only if
its unitary `phaseGadgetUnitaryWithAngle M (π / 2)` equals `1`. -/
theorem CliffordZXEq.phaseGadgetDiag_pi_div_two_eq_id_iff {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    CliffordZXEq (phaseGadgetDiag M (π / 2)) (id n) ↔
      phaseGadgetUnitaryWithAngle M (π / 2) = 1 := by
  have hzero_unitary : phaseGadgetUnitaryWithAngle
      (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) (π / 2) = 1 := by
    apply Subtype.ext; ext y x
    rw [phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply, Submonoid.coe_one,
      Matrix.one_apply]
    simp [phasePolyWeight_eq_sum]
  constructor
  · intro h
    have hs1 : ScalarEq (phaseGadgetDiag M (π / 2)).sem (id n).sem := CliffordZXEq.sound h
    have hs2 : ScalarEq (phaseGadgetDiag (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) (π / 2)).sem
        (id n).sem :=
      CliffordZXEq.sound (CliffordZXEq.phaseGadgetDiag_nil _ (π / 2))
    have hs : ScalarEq (phaseGadgetUnitaryWithAngle M (π / 2) : Matrix _ _ ℂ)
        (phaseGadgetUnitaryWithAngle (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) (π / 2) :
          Matrix _ _ ℂ) :=
      ScalarEq.trans (ScalarEq.symm (sem_phaseGadgetDiag M (π / 2)))
        (ScalarEq.trans hs1 (ScalarEq.trans (ScalarEq.symm hs2) (sem_phaseGadgetDiag _ (π / 2))))
    have hu := (scalarEq_phaseGadgetUnitaryWithAngle_iff M
      (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) (π / 2) (π / 2)).mp hs
    rw [hu, hzero_unitary]
  · intro h1
    rcases CliffordZXEq.phaseGadgetDiag_to_canonList M with ⟨a, b, hcan⟩
    have hs : ScalarEq (phaseGadgetUnitaryWithAngle M (π / 2) : Matrix _ _ ℂ)
        (phaseGadgetUnitaryWithAngle (listMatrix (canonList n a b)) (π / 2) : Matrix _ _ ℂ) :=
      ScalarEq.trans (ScalarEq.symm (sem_phaseGadgetDiag M (π / 2)))
        (ScalarEq.trans (CliffordZXEq.sound hcan) (sem_phaseGadgetDiag _ (π / 2)))
    have hu := (scalarEq_phaseGadgetUnitaryWithAngle_iff M
      (listMatrix (canonList n a b)) (π / 2) (π / 2)).mp hs
    rw [h1] at hu
    have hempty := canonList_trivial_of_unitary_eq_one a b hu.symm
    refine CliffordZXEq.trans hcan ?_
    rw [hempty]
    exact CliffordZXEq.phaseGadgetDiag_listMatrix_nil n (π / 2)

end ZXDiagram

end Papers.arxiv_2404_07828
