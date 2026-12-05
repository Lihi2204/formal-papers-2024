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

public import Papers.arxiv_2404_07828.ScalableZX

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Scalable Phase-Gadget Diagrams and Their Clifford Algebra

This module formalizes scalable phase-gadget diagrams (Section 2, Eq. `eq:phase-gadget-scalable`)
of Kissinger and van de Wetering (`arXiv:2404.07828`):

* **Scalable phase-gadget diagrams (`phaseGadgetDiag`)**: Eq. `eq:phase-gadget-scalable`, with
  exact unitary semantics `sem_phaseGadgetDiag` (`ScalarEq (phaseGadgetDiag M α).sem
  (phaseGadgetUnitaryWithAngle M α)`) and `scalarEq_phaseGadgetUnitary_iff`.
* **Clifford ZX algebra of phase gadgets**: `phaseGadgetDiag_nil`, `phaseGadgetDiag_zeroAngle`,
  `phaseGadgetDiag_period`, `phaseGadgetDiag_vstack`, `phaseGadgetDiag_permRows`,
  `phaseGadgetDiag_comm`, `phaseGadgetDiag_comm_diff`, `phaseGadgetDiag_zeroRow`,
  `phaseGadgetDiag_fusion`, `phaseGadgetDiag_inv`, `phaseGadgetDiag_eight_copies`,
  `phaseGadgetDiag_comp_arrow`, `phaseGadgetDiag_comp_wire`, and `zCopy_eq_arrow_vstack`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Scalable phase-gadget diagrams (`phaseGadgetDiag`) and semantics -/

/-- Scalable phase-gadget diagram `D_M(α) : n → n` (Eq. `eq:phase-gadget-scalable`): copies the
`n` wires with `zCopy n` and applies `zEffectLayer k α ∘ arrow M` to the second copy. -/
@[expose] def phaseGadgetDiag {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    ZXDiagram n n :=
  comp (wire (finCongr (Nat.add_zero n)))
    (comp (tens (id n) (comp (zEffectLayer k α) (arrow M))) (zCopy n))

theorem phaseGadgetDiag_eq_comp {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    phaseGadgetDiag M α =
      comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens (id n) (comp (zEffectLayer k α) (arrow M))) (zCopy n)) := rfl

/-- Helper: `exp (I * α)` vs `1` encoded via `ZMod 2` value. -/
private theorem ite_zmod2_exp (b : ZMod 2) (α : ℝ) :
    (if decide (b = 1) then Complex.exp (Complex.I * (α : ℂ)) else (1 : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ) * (b.val : ℂ)) := by
  have hb : b = 0 ∨ b = 1 := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hb with rfl | rfl
  · rw [show decide ((0 : ZMod 2) = 1) = false by decide, show (0 : ZMod 2).val = 0 by decide]
    simp
  · rw [show decide ((1 : ZMod 2) = 1) = true by decide, show (1 : ZMod 2).val = 1 by decide]
    simp

/-- Exact semantics of `phaseGadgetDiag M α` (Eq. `eq:phase-gadget-scalable`):
`⟦phaseGadgetDiag M α⟧ ∝ phaseGadgetUnitaryWithAngle M α`. -/
theorem sem_phaseGadgetDiag {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    ScalarEq (phaseGadgetDiag M α).sem
      (phaseGadgetUnitaryWithAngle M α : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rcases sem_arrow M with ⟨c, hc, hM⟩
  refine ⟨c, hc, ?_⟩
  ext y x
  rw [phaseGadgetDiag, sem_wire_comp, sem_comp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply]
  rw [Finset.sum_eq_single (bitAppend x x)]
  · rw [sem_tens_apply, sem_id, sem_comp, Matrix.mul_apply, sem_zCopy_apply]
    simp only [bitLeft_bitAppend, bitRight_bitAppend, and_self, ↓reduceIte, mul_one,
      Matrix.one_apply]
    have hy_eq : bitLeft (y ∘ finCongr (Nat.add_zero n)) = y := by ext i; rfl
    rw [hy_eq]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, one_mul]
      let u0 : Fin k → Bool := fun j ↦ decide ((M *ᵥ vecToZMod2 y) j = 1)
      have hu0 : vecToZMod2 u0 = M *ᵥ vecToZMod2 y := by
        ext j
        simp only [vecToZMod2_apply, u0]
        generalize (M *ᵥ vecToZMod2 y) j = b
        have hb : b = 0 ∨ b = 1 := by
          fin_cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hb with rfl | rfl
        · rw [show decide ((0 : ZMod 2) = 1) = false by decide]; simp
        · rw [show decide ((1 : ZMod 2) = 1) = true by decide]; simp
      rw [Finset.sum_eq_single u0]
      · rw [sem_zEffectLayer_apply, hM, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hu0]
        simp only [↓reduceIte, mul_one]
        have hprod : (∏ i : Fin k, if u0 i then Complex.exp (Complex.I * (α : ℂ)) else 1) =
            Complex.exp (Complex.I * ((α * (phasePolyWeight M (vecToZMod2 y) : ℝ) : ℝ) : ℂ)) := by
          simp only [u0, ite_zmod2_exp, ← Complex.exp_sum, phasePolyWeight_eq_sum]
          congr 1
          rw [Complex.ofReal_mul, ← mul_assoc, Nat.cast_sum, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mulVec, Complex.ofReal_natCast]
        rw [hprod]; ring
      · intro u _ hu
        rw [hM, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        have hne : vecToZMod2 u ≠ M *ᵥ vecToZMod2 y := by
          intro heq
          apply hu
          ext j
          have hj := congrFun heq j
          simp only [vecToZMod2_apply] at hj
          simp only [u0, ← hj]
          have h01 : (0 : ZMod 2) ≠ 1 := by decide
          cases u j <;> simp [h01]
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hyx]
  · intro z _ hz
    rw [sem_zCopy_apply]
    have hne : ¬ (bitLeft z = x ∧ bitRight z = x) := by
      rintro ⟨hl, hr⟩
      exact hz (by rw [← bitAppend_bitLeft_bitRight z, hl, hr])
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Two diagonal phase-gadget unitaries are equal up to nonzero scalar iff they are equal, since
both have diagonal entry `1` on the all-zero bitstring `|0...0⟩`. -/
theorem scalarEq_phaseGadgetUnitaryWithAngle_iff {k₁ k₂ n : ℕ}
    (M : Matrix (Fin k₁) (Fin n) (ZMod 2)) (N : Matrix (Fin k₂) (Fin n) (ZMod 2)) (α β : ℝ) :
    ScalarEq
        (phaseGadgetUnitaryWithAngle M α : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (phaseGadgetUnitaryWithAngle N β : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ↔
      phaseGadgetUnitaryWithAngle M α = phaseGadgetUnitaryWithAngle N β := by
  constructor
  · rintro ⟨c, _, hEq⟩
    have h0 : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (θ : ℝ),
        (phaseGadgetUnitaryWithAngle A θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          (fun _ ↦ false) (fun _ ↦ false) = 1 := by
      intro k A θ
      rw [phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply]
      have hw : phasePolyWeight A (vecToZMod2 (fun _ : Fin n ↦ false)) = 0 := by
        rw [phasePolyWeight_eq_sum]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hv : vecToZMod2 (fun _ : Fin n ↦ false) = 0 := by
          ext i; simp [vecToZMod2_apply]
        rw [hv, dotProduct_zero]; rfl
      simp [hw]
    have hc1 : c = 1 := by
      have := congrFun (congrFun hEq (fun _ ↦ false)) (fun _ ↦ false)
      rw [Matrix.smul_apply, smul_eq_mul, h0 M α, h0 N β, mul_one] at this
      exact this.symm
    subst hc1
    rw [one_smul] at hEq
    exact Subtype.ext hEq
  · intro h; rw [h]; exact ScalarEq.refl _

/-- Specialization of `scalarEq_phaseGadgetUnitaryWithAngle_iff` to `π / 4` phase gadgets. -/
theorem scalarEq_phaseGadgetUnitary_iff {k₁ k₂ n : ℕ}
    (M : Matrix (Fin k₁) (Fin n) (ZMod 2)) (N : Matrix (Fin k₂) (Fin n) (ZMod 2)) :
    ScalarEq (phaseGadgetDiag M (π / 4)).sem (phaseGadgetDiag N (π / 4)).sem ↔
      phaseGadgetUnitary M = phaseGadgetUnitary N := by
  constructor
  · intro h
    have h1 := ScalarEq.trans (ScalarEq.symm (sem_phaseGadgetDiag M (π / 4)))
      (ScalarEq.trans h (sem_phaseGadgetDiag N (π / 4)))
    rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitary_eq_withAngle]
    exact (scalarEq_phaseGadgetUnitaryWithAngle_iff M N (π / 4) (π / 4)).mp h1
  · intro h
    refine ScalarEq.trans (sem_phaseGadgetDiag M (π / 4)) ?_
    rw [← phaseGadgetUnitary_eq_withAngle, h, phaseGadgetUnitary_eq_withAngle]
    exact ScalarEq.symm (sem_phaseGadgetDiag N (π / 4))

/-! ### 2. Algebraic laws of `phaseGadgetDiag` in `CliffordZXEq` -/

/-- `zEffectLayer 1 α ≈ zSpider 1 0 α`. -/
theorem CliffordZXEq.zEffectLayer_one (α : ℝ) :
    CliffordZXEq (zEffectLayer 1 α) (zSpider 1 0 α) := by
  have hz := CliffordZXEq.tens_zero_left (zSpider 1 0 α)
  have h10 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h00 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have h00' : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  rw [h10, h00] at hz
  change CliffordZXEq (comp (wire (finCongr (Nat.add_zero 0))) (tens (id 0) (zSpider 1 0 α))) _
  rw [h00']
  exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))

/-- `zStateLayer 1 α ≈ zSpider 0 1 α`. -/
theorem CliffordZXEq.zStateLayer_one (α : ℝ) :
    CliffordZXEq (zStateLayer 1 α) (zSpider 0 1 α) := by
  have hz := CliffordZXEq.tens_zero_left (zSpider 0 1 α)
  have h10 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h00 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have h00' : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  rw [h10, h00] at hz
  change CliffordZXEq (comp (tens (id 0) (zSpider 0 1 α)) (wire (finCongr (Nat.add_zero 0)))) _
  rw [h00']
  exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))

/-- `2π` periodicity of `zEffectLayer k`. -/
theorem CliffordZXEq.zEffectLayer_period (k : ℕ) (α : ℝ) :
    CliffordZXEq (zEffectLayer k (α + 2 * π)) (zEffectLayer k α) := by
  induction k with
  | zero => exact CliffordZXEq.refl _
  | succ k ih =>
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong ih (CliffordZXEq.zSpider_period 1 0 α))

/-- Fusing two `zEffectLayer` layers via `zCopy k`:
`(zEffectLayer k α ⊗ zEffectLayer k β) ∘ zCopy k ≈ zEffectLayer k (α + β)`. -/
theorem CliffordZXEq.zEffectLayer_fuse (k : ℕ) (α β : ℝ) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 0)))
        (comp (tens (zEffectLayer k α) (zEffectLayer k β)) (zCopy k)))
      (zEffectLayer k (α + β)) := by
  induction k with
  | zero =>
    have h0 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h0]
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.id_tens_id 0 0))
  | succ k ih =>
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have h1 : CliffordZXEq
        (comp (wire (finCongr (Nat.add_zero 0)))
          (comp (tens (zSpider 1 0 α) (zSpider 1 0 β)) (zSpider 1 2 0)))
        (zSpider 1 0 (α + β)) := by
      have hf1 : CliffordZXEq (comp (tens (id 1) (zSpider 1 0 β)) (zSpider 1 2 0))
          (zSpider 1 1 β) := by
        have hf := CliffordZXEq.zSpider_fuse 1 1 0 0 0 β
        have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
        have h2 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
        have h1' : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        have ha : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
        rw [h2, h1'] at htz; rw [ha] at hf
        have hf' : CliffordZXEq
            (comp (tens (id 1) (zSpider 1 0 β))
              (comp (id 2) (tens (zSpider 1 2 0) (id 0)))) (zSpider 1 1 β) := by
          simpa [id] using hf
        refine CliffordZXEq.trans ?_ hf'
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ?_)
        exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
      have hf2 : CliffordZXEq (comp (zSpider 1 0 α) (zSpider 1 1 β)) (zSpider 1 0 (α + β)) := by
        have hf := CliffordZXEq.zSpider_fuse 1 0 0 0 β α
        have htz1 := CliffordZXEq.tens_zero_left (zSpider 1 0 α)
        have htz2 := CliffordZXEq.tens_zero_right (zSpider 1 1 β)
        have h0' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
        have h1' : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
        have h1'' : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
        have ha : finCongr (Nat.add_assoc 0 1 0) = Equiv.refl (Fin 1) := by ext i; rfl
        rw [h0', h1'] at htz1; rw [h1''] at htz2; rw [ha] at hf
        have hf' : CliffordZXEq
            (comp (tens (id 0) (zSpider 1 0 α))
              (comp (id 1) (tens (zSpider 1 1 β) (id 0)))) (zSpider 1 0 (β + α)) := by
          simpa [id] using hf
        rw [add_comm β α] at hf'
        refine CliffordZXEq.trans ?_ hf'
        refine CliffordZXEq.comp_cong
          (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz1 (CliffordZXEq.comp_id _))))
          (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _)
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans htz2 (CliffordZXEq.comp_id _)))))
      have hsp : CliffordZXEq (tens (zSpider 1 0 α) (zSpider 1 0 β))
          (comp (tens (zSpider 1 0 α) (id 0)) (tens (id 1) (zSpider 1 0 β))) :=
        CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
      have htz := CliffordZXEq.tens_zero_right (zSpider 1 0 α)
      have h1' : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
      rw [h00, h1'] at htz; rw [h00]
      refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))) hf1) hf2
    have hnat := CliffordZXEq.midSwap_natural (zEffectLayer k α) (zSpider 1 0 α)
      (zEffectLayer k β) (zSpider 1 0 β)
    have h04 : midSwap 0 0 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hw_top : CliffordZXEq
        (comp (wire (finCongr (Nat.add_zero 0)))
          (tens (wire (finCongr (Nat.add_zero 0))) (wire (finCongr (Nat.add_zero 0)))))
        (comp (wire (finCongr (Nat.add_zero 0)))
          (comp (tens (wire (finCongr (Nat.add_zero 0))) (wire (finCongr (Nat.add_zero 0))))
            (wire (midSwap 0 0 0 0)))) := by
      rw [h04]
      exact CliffordZXEq.symm (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_id _))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (wire (finCongr (Nat.add_zero 0))) (tens (zEffectLayer k α) (zSpider 1 0 α))
          (wire (finCongr (Nat.add_zero 0))) (tens (zEffectLayer k β) (zSpider 1 0 β))))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hw_top (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong hnat (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong
            (by rw [← midSwap_symm]; exact CliffordZXEq.wire_inv_left _)
            (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_comp _ _ _ _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.tens_cong ih h1)

/-- Generic composition law for diagonal effects `g₁ g₂ : n → 0`: attaching `(g₁ ⊗ g₂) ∘ zCopy n`
to a copy of `n` wires equals the sequential composition of attaching `g₁` and attaching `g₂`. -/
theorem CliffordZXEq.phaseGadget_seq {n : ℕ} (g₁ g₂ : ZXDiagram n 0) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens (id n)
          (comp (wire (finCongr (Nat.add_zero 0))) (comp (tens g₁ g₂) (zCopy n)))) (zCopy n)))
      (comp
        (comp (wire (finCongr (Nat.add_zero n))) (comp (tens (id n) g₁) (zCopy n)))
        (comp (wire (finCongr (Nat.add_zero n))) (comp (tens (id n) g₂) (zCopy n)))) := by
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have hn0 : finCongr (Nat.add_zero n) = Equiv.refl (Fin n) := by ext i; rfl
  have hn00 : finCongr (Nat.add_assoc n 0 0) = Equiv.refl (Fin n) := by ext i; rfl
  have hta := CliffordZXEq.tens_assoc (id n) g₁ g₂
  rw [hn00] at hta
  -- Transform LHS into `((id n ⊗ g₁) ⊗ g₂) ∘ ((zCopy n ⊗ id n) ∘ zCopy n)`
  have hL : CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens (id n)
          (comp (wire (finCongr (Nat.add_zero 0))) (comp (tens g₁ g₂) (zCopy n)))) (zCopy n)))
      (comp (tens (tens (id n) g₁) g₂) (comp (tens (zCopy n) (id n)) (zCopy n))) := by
    rw [h00, hn0]
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.comp_id _))
        (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (id n) (id n) (tens g₁ g₂) (zCopy n)))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.zCopy_assoc n))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hta)
      (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _)
  -- Transform RHS into the same diagram
  have hR : CliffordZXEq
      (comp
        (comp (wire (finCongr (Nat.add_zero n))) (comp (tens (id n) g₁) (zCopy n)))
        (comp (wire (finCongr (Nat.add_zero n))) (comp (tens (id n) g₂) (zCopy n))))
      (comp (tens (tens (id n) g₁) g₂) (comp (tens (zCopy n) (id n)) (zCopy n))) := by
    rw [hn0]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_comp _)
      (CliffordZXEq.id_comp _)) ?_
    have htz := CliffordZXEq.tens_zero_right (comp (tens (id n) g₁) (zCopy n))
    rw [hn0] at htz
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
          (CliffordZXEq.trans (CliffordZXEq.id_comp _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _)))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (tens (id n) g₁) (zCopy n) g₂ (id n)))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.refl _
  exact CliffordZXEq.trans hL (CliffordZXEq.symm hR)

/-- Empty matrix phase-gadget diagram equals the identity. -/
theorem CliffordZXEq.phaseGadgetDiag_nil {n : ℕ} (M : Matrix (Fin 0) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag M α) (id n) := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
      (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _))) ?_
  exact CliffordZXEq.zCopy_delete_right n

/-- Zero-angle phase-gadget diagram equals the identity. -/
theorem CliffordZXEq.phaseGadgetDiag_zeroAngle {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    CliffordZXEq (phaseGadgetDiag M 0) (id n) := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
      (CliffordZXEq.arrow_delete_z M)) (CliffordZXEq.refl _))) ?_
  exact CliffordZXEq.zCopy_delete_right n

/-- `2π` periodicity of `phaseGadgetDiag`. -/
theorem CliffordZXEq.phaseGadgetDiag_period {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag M (α + 2 * π)) (phaseGadgetDiag M α) :=
  CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_period k α) (CliffordZXEq.refl _)))
      (CliffordZXEq.refl _))

/-- Vertical stacking of phase-gadget matrices corresponds to diagram composition. -/
theorem CliffordZXEq.phaseGadgetDiag_vstack {k₁ k₂ n : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (vstack M₁ M₂) α)
      (comp (phaseGadgetDiag M₁ α) (phaseGadgetDiag M₂ α)) := by
  have hg : CliffordZXEq (comp (zEffectLayer (k₁ + k₂) α) (arrow (vstack M₁ M₂)))
      (comp (wire (finCongr (Nat.add_zero 0)))
        (comp (tens (comp (zEffectLayer k₁ α) (arrow M₁))
          (comp (zEffectLayer k₂ α) (arrow M₂))) (zCopy n))) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_add k₁ k₂ α)
      (CliffordZXEq.arrow_vstack M₁ M₂)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _)
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hg)
      (CliffordZXEq.refl _))) (CliffordZXEq.phaseGadget_seq _ _)

/-- Permuting the rows of `M` leaves `phaseGadgetDiag M α` invariant in `CliffordZXEq`. -/
theorem CliffordZXEq.phaseGadgetDiag_permRows {k₁ k₂ n : ℕ} (e : Fin k₁ ≃ Fin k₂)
    (M : Matrix (Fin k₁) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (permMatrix e * M) α) (phaseGadgetDiag M α) := by
  have hg : CliffordZXEq (comp (zEffectLayer k₂ α) (arrow (permMatrix e * M)))
      (comp (zEffectLayer k₁ α) (arrow M)) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.wire_comp_arrow e M))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_wire e α) (CliffordZXEq.refl _)
  exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hg)
      (CliffordZXEq.refl _))

/-- Two phase-gadget diagrams (even at different angles) commute in `CliffordZXEq`. -/
theorem CliffordZXEq.phaseGadgetDiag_comm_diff {k₁ k₂ n : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin n) (ZMod 2)) (α β : ℝ) :
    CliffordZXEq (comp (phaseGadgetDiag M₁ α) (phaseGadgetDiag M₂ β))
      (comp (phaseGadgetDiag M₂ β) (phaseGadgetDiag M₁ α)) := by
  let g₁ := comp (zEffectLayer k₁ α) (arrow M₁)
  let g₂ := comp (zEffectLayer k₂ β) (arrow M₂)
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.phaseGadget_seq g₁ g₂)) ?_
  refine CliffordZXEq.trans ?_ (CliffordZXEq.phaseGadget_seq g₂ g₁)
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _) ?_)
      (CliffordZXEq.refl _))
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  have hsw := CliffordZXEq.tens_swap g₁ g₂
  have hbs0 : blockSwap 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  rw [hbs0] at hsw
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsw (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.zCopy_comm n)

/-- Specialization of `phaseGadgetDiag_comm_diff` to equal angles. -/
theorem CliffordZXEq.phaseGadgetDiag_comm {k₁ k₂ n : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (comp (phaseGadgetDiag M₁ α) (phaseGadgetDiag M₂ α))
      (comp (phaseGadgetDiag M₂ α) (phaseGadgetDiag M₁ α)) :=
  CliffordZXEq.phaseGadgetDiag_comm_diff M₁ M₂ α α

/-- A single all-zero row adds a trivial phase gadget and simplifies to `id n`. -/
theorem CliffordZXEq.phaseGadgetDiag_zeroRow (n : ℕ) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (0 : Matrix (Fin 1) (Fin n) (ZMod 2)) α) (id n) := by
  have harr0 : CliffordZXEq (arrow (0 : Matrix (Fin 1) (Fin n) (ZMod 2)))
      (comp (xSpider 0 1 0) (zEffectLayer n 0)) := by
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hn0 : finCongr (Nat.add_zero n) = Equiv.refl (Fin n) := by ext i; rfl
    change CliffordZXEq
      (comp (tens (zEffectLayer n 0) (rowArrow (0 : Fin n → ZMod 2))) (zCopy n)) _
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.rowArrow_zero n))
      (CliffordZXEq.refl _)) ?_
    have hsp : CliffordZXEq (tens (zEffectLayer n 0) (comp (xSpider 0 1 0) (zEffectLayer n 0)))
        (comp (tens (id 0) (xSpider 0 1 0)) (tens (zEffectLayer n 0) (zEffectLayer n 0))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _)))
    have htz := CliffordZXEq.tens_zero_left (xSpider 0 1 0)
    have h10 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h10, h00'] at htz
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))) ?_
    -- `(zEffectLayer n 0 ⊗ zEffectLayer n 0) ∘ zCopy n ≈ zEffectLayer n 0`
    have hsp2 : CliffordZXEq (tens (zEffectLayer n 0) (zEffectLayer n 0))
        (comp (tens (zEffectLayer n 0) (id 0)) (tens (id n) (zEffectLayer n 0))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
    have htz2 := CliffordZXEq.tens_zero_right (zEffectLayer n 0)
    rw [h00, hn0] at htz2
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp2 (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz2 (CliffordZXEq.comp_id _)))
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (by have h := CliffordZXEq.zCopy_delete_right n; rw [hn0] at h; exact h))) ?_
    exact CliffordZXEq.comp_id _
  have hg : CliffordZXEq (comp (zEffectLayer 1 α) (arrow (0 : Matrix (Fin 1) (Fin n) (ZMod 2))))
      (zEffectLayer n 0) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_one α) harr0) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.copy_state 0 α)
      (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hg)
      (CliffordZXEq.refl _))) (CliffordZXEq.zCopy_delete_right n)

/-- Phase-gadget angle fusion: `D_M(α) ∘ D_M(β) ≈ D_M(α + β)` in `CliffordZXEq`. -/
theorem CliffordZXEq.phaseGadgetDiag_fusion {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α β : ℝ) :
    CliffordZXEq (comp (phaseGadgetDiag M α) (phaseGadgetDiag M β))
      (phaseGadgetDiag M (α + β)) := by
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.phaseGadget_seq _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _) ?_)
      (CliffordZXEq.refl _))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
      (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.arrow_copy_z M)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_fuse k α β) (CliffordZXEq.refl _)

/-- Additive inverse of a phase-gadget diagram: `D_M(α) ∘ D_M(-α) ≈ id n`. -/
theorem CliffordZXEq.phaseGadgetDiag_inv {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (comp (phaseGadgetDiag M α) (phaseGadgetDiag M (-α))) (id n) := by
  refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_fusion M α (-α)) ?_
  rw [add_neg_cancel]
  exact CliffordZXEq.phaseGadgetDiag_zeroAngle M

/-- Eight copies of `D_M(π / 4)` cancel to `id n` in `CliffordZXEq`. -/
theorem CliffordZXEq.phaseGadgetDiag_eight_copies {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    CliffordZXEq (phaseGadgetDiag M (8 * (π / 4))) (id n) := by
  have h2pi : (8 : ℝ) * (π / 4) = 0 + 2 * π := by ring
  rw [h2pi]
  exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_period M 0)
    (CliffordZXEq.phaseGadgetDiag_zeroAngle M)

/-- Pushing a matrix arrow through a phase-gadget diagram:
`D_M(α) ∘ arrow A ≈ arrow A ∘ D_{M * A}(α)` in `CliffordZXEq`. -/
theorem CliffordZXEq.phaseGadgetDiag_comp_arrow {k n m : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (A : Matrix (Fin n) (Fin m) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (comp (phaseGadgetDiag M α) (arrow A))
      (comp (arrow A) (phaseGadgetDiag (M * A) α)) := by
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.arrow_copy_z A)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.arrow_comp M A)))))
      (CliffordZXEq.refl _))) ?_
  have hsp : CliffordZXEq (tens (arrow A) (comp (zEffectLayer k α) (arrow (M * A))))
      (comp (tens (arrow A) (id 0)) (tens (id m) (comp (zEffectLayer k α) (arrow (M * A))))) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _))
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_zero_right (arrow A))
    (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)

/-- Pushing a wire permutation through a phase-gadget diagram:
`D_M(α) ∘ wire e ≈ wire e ∘ D_{M * permMatrix e}(α)`. -/
theorem CliffordZXEq.phaseGadgetDiag_comp_wire {k m n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (e : Fin m ≃ Fin n) (α : ℝ) :
    CliffordZXEq (comp (phaseGadgetDiag M α) (wire e))
      (comp (wire e) (phaseGadgetDiag (M * permMatrix e) α)) := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.arrow_perm e))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_comp_arrow M (permMatrix e) α) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.arrow_perm e) (CliffordZXEq.refl _)

/-- `zCopy n` is a matrix arrow: `zCopy n ≈ arrow (vstack 1 1)`. -/
theorem CliffordZXEq.zCopy_eq_arrow_vstack (n : ℕ) :
    CliffordZXEq (zCopy n)
      (arrow (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)) :=
  CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.arrow_vstack 1 1)
    (CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.arrow_id n)
        (CliffordZXEq.arrow_id n)) (CliffordZXEq.id_tens_id n n))
      (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)))

/-- `zSpider 0 2 0 ≈ zSpider 1 2 0 ∘ zSpider 0 1 0`. -/
theorem CliffordZXEq.zSpider_zero_two_eq :
    CliffordZXEq (zSpider 0 2 0) (comp (zSpider 1 2 0) (zSpider 0 1 0)) := by
  have hf := CliffordZXEq.zSpider_fuse 0 0 0 2 0 0
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have ha : finCongr (Nat.add_assoc 0 1 0) = Equiv.refl (Fin 1) := by ext i; rfl
  have htz1 := CliffordZXEq.tens_zero_left (zSpider 1 2 0)
  have htz2 := CliffordZXEq.tens_zero_right (zSpider 0 1 0)
  rw [h02, h01] at htz1; rw [h10, h00] at htz2; rw [ha] at hf
  have hf' : CliffordZXEq
      (comp (tens (id 0) (zSpider 1 2 0))
        (comp (id 1) (tens (zSpider 0 1 0) (id 0)))) (zSpider 0 2 0) := by
    simpa [id] using hf
  refine CliffordZXEq.symm (CliffordZXEq.trans ?_ hf')
  exact CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htz1 (CliffordZXEq.comp_id _))))
    (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz2 (CliffordZXEq.comp_id _)))))

/-- Inserting a `0`-input state `s` on the right of `f` equals `f ⊗ s`. -/
theorem CliffordZXEq.tens_zero_in_eq {m p k : ℕ} (f : ZXDiagram m p) (s : ZXDiagram 0 k) :
    CliffordZXEq (comp (tens (id p) s) f) (tens f s) := by
  have hp0 : finCongr (Nat.add_zero p) = Equiv.refl (Fin p) := by ext i; rfl
  have hm0 : finCongr (Nat.add_zero m) = Equiv.refl (Fin m) := by ext i; rfl
  have htz := CliffordZXEq.tens_zero_right f
  rw [hp0, hm0] at htz
  have hf0 : CliffordZXEq f (tens f (id 0)) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hf0) ?_
  exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
    (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))

/-- Pushing a diagram `f : ZXDiagram m p` past a `0`-input state `s : ZXDiagram 0 k`. -/
theorem CliffordZXEq.tens_zero_in_comm {m p k : ℕ} (f : ZXDiagram m p) (s : ZXDiagram 0 k) :
    CliffordZXEq (comp (tens (id p) s) f) (comp (tens f (id k)) (tens (id m) s)) :=
  CliffordZXEq.trans (CliffordZXEq.tens_zero_in_eq f s)
    (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _))))

/-- Merging two copied `|+⟩^{⊗ n}` registers yields one output copy and two gadget copies:
`(zMerge n ⊗ id (n + n)) ∘ wire (midSwap n n n n) ∘ (zCopy n ⊗ zCopy n) ∘ (|+⟩^n ⊗ |+⟩^n)
 ≈ (id n ⊗ zCopy n) ∘ zCopy n ∘ |+⟩^n`. -/
theorem CliffordZXEq.zMerge_zCopy_zStateLayer (n : ℕ) :
    CliffordZXEq
      (comp (tens (zMerge n) (id (n + n)))
        (comp (wire (midSwap n n n n))
          (comp (tens (zCopy n) (zCopy n))
            (comp (tens (zStateLayer n 0) (zStateLayer n 0))
              (wire (finCongr (Nat.add_zero 0)))))))
      (comp (tens (id n) (zCopy n)) (comp (zCopy n) (zStateLayer n 0))) := by
  induction n with
  | zero =>
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hm0 : midSwap 0 0 0 0 = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h00, hm0]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id 0 0)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id 0 0)
          (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.id_tens_id 0 0)))
          (CliffordZXEq.id_comp _)))) ?_
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id 0 0)
        (CliffordZXEq.id_comp _)) (CliffordZXEq.id_comp _)))
  | succ n ih =>
    have h1 : CliffordZXEq
        (comp (tens (zSpider 2 1 0) (id 2))
          (comp (wire (midSwap 1 1 1 1))
            (comp (tens (zSpider 1 2 0) (zSpider 1 2 0))
              (comp (tens (zSpider 0 1 0) (zSpider 0 1 0))
                (wire (finCongr (Nat.add_zero 0)))))))
        (comp (tens (id 1) (zSpider 1 2 0)) (comp (zSpider 1 2 0) (zSpider 0 1 0))) := by
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have h03_R : CliffordZXEq
          (comp (tens (id 1) (zSpider 1 2 0)) (comp (zSpider 1 2 0) (zSpider 0 1 0)))
          (zSpider 0 3 0) := by
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm CliffordZXEq.zSpider_zero_two_eq)) ?_
        have hf := CliffordZXEq.zSpider_fuse 0 1 0 2 0 0
        have htz := CliffordZXEq.tens_zero_right (zSpider 0 2 0)
        have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
        have ha : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
        rw [h20, h00] at htz; rw [ha] at hf
        have hf' : CliffordZXEq
            (comp (tens (id 1) (zSpider 1 2 0))
              (comp (id 2) (tens (zSpider 0 2 0) (id 0)))) (zSpider 0 3 0) := by
          simpa [id] using hf
        refine CliffordZXEq.trans ?_ hf'
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ?_)
        exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
      have h03_L : CliffordZXEq
          (comp (tens (zSpider 2 1 0) (id 2))
            (comp (wire (midSwap 1 1 1 1))
              (comp (tens (zSpider 1 2 0) (zSpider 1 2 0))
                (comp (tens (zSpider 0 1 0) (zSpider 0 1 0))
                  (wire (finCongr (Nat.add_zero 0)))))))
          (zSpider 0 3 0) := by
        rw [h00]
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.comp_id _))
              (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
                (CliffordZXEq.tens_cong (CliffordZXEq.symm CliffordZXEq.zSpider_zero_two_eq)
                  (CliffordZXEq.symm CliffordZXEq.zSpider_zero_two_eq)))))) ?_
        have hstep1' : CliffordZXEq
            (comp (tens (id 1) (zSpider 2 1 0)) (tens (zSpider 0 2 0) (id 1) : ZXDiagram 1 3))
            (zSpider 1 2 0) := by
          have hf := CliffordZXEq.zSpider_fuse 0 1 1 1 0 0
          have ha : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
            ext i; fin_cases i <;> rfl
          rw [ha] at hf
          exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.id_comp _))) (by simpa [id] using hf)
        have hstep2' : CliffordZXEq (comp (tens (zSpider 1 2 0) (id 1)) (zSpider 0 2 0))
            (zSpider 0 3 0) := by
          have hinv_bs : CliffordZXEq (comp (wire (blockSwap 1 2)) (wire (blockSwap 2 1))) (id 3) :=
            CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
              (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide))
          have hsw12 := CliffordZXEq.tens_swap (zSpider 1 2 0) (id 1)
          have hp2 : CliffordZXEq (comp (wire (blockSwap 1 1)) (zSpider 0 2 0)) (zSpider 0 2 0) :=
            CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
              (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 0)) (blockSwap 1 1) 0)
          have hf := CliffordZXEq.zSpider_fuse 0 1 0 2 0 0
          have htz2 := CliffordZXEq.tens_zero_right (zSpider 0 2 0)
          have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
          have ha0 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
          rw [h20, h00] at htz2; rw [ha0] at hf
          have hstep2'' : CliffordZXEq (comp (tens (id 1) (zSpider 1 2 0)) (zSpider 0 2 0))
              (zSpider 0 3 0) := by
            refine CliffordZXEq.trans ?_ (by simpa [id] using hf)
            refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ?_)
            exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
              (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
                (CliffordZXEq.trans htz2 (CliffordZXEq.comp_id _)))
          refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong
            (CliffordZXEq.symm hinv_bs) (CliffordZXEq.refl _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
              (CliffordZXEq.comp_cong hsw12 (CliffordZXEq.refl _)))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
              (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hp2))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hstep2'') ?_
          exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
            (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 0)) (blockSwap 1 2) 0)
        let eTop : Equiv.Perm (Fin 3) := finAddCongr (blockSwap 1 1) (Equiv.refl (Fin 1))
        let eMid : Fin (2 + 2) ≃ Fin ((1 + 2) + 1) :=
          (finAddCongr (blockSwap 1 1) (Equiv.refl (Fin 2))).trans
            (finCongr (by decide : 2 + 2 = (1 + 2) + 1))
        have htop_perm : CliffordZXEq
            (comp (tens (zSpider 2 1 0) (id 2)) (wire (midSwap 1 1 1 1)))
            (comp (wire eTop)
              (comp (tens (tens (id 1) (zSpider 2 1 0)) (id 1)) (wire eMid))) := by
          have h12 : CliffordZXEq (tens (id 1) (zSpider 2 1 0))
              (comp (wire (blockSwap 1 1))
                (comp (tens (zSpider 2 1 0) (id 1)) (wire (blockSwap 1 2)))) := by
            have hsw1 := CliffordZXEq.tens_swap (id 1) (zSpider 2 1 0)
            have hi1 : CliffordZXEq (comp (wire (blockSwap 1 1)) (wire (blockSwap 1 1))) (id 2) :=
              CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
                (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide))
            refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
            refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hi1)
              (CliffordZXEq.refl _)) ?_
            refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
            exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsw1
          have hta1 := CliffordZXEq.tens_assoc (zSpider 2 1 0) (id 1) (id 1)
          have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
            ext i; fin_cases i <;> rfl
          have h211 : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by
            ext i; fin_cases i <;> rfl
          rw [h111, h211] at hta1
          have hta1' : CliffordZXEq (tens (tens (zSpider 2 1 0) (id 1)) (id 1))
              (tens (zSpider 2 1 0) (id 2) : ZXDiagram 4 3) :=
            CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans hta1 (CliffordZXEq.trans (CliffordZXEq.comp_id _)
                (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_tens_id 1 1))))
          have heMid_eq : eMid.trans
              (finAddCongr (blockSwap 1 2) (Equiv.refl (Fin 1))) = midSwap 1 1 1 1 := by
            ext i; fin_cases i <;> decide
          have heTop_inv : eTop.trans eTop = Equiv.refl (Fin 3) := by
            ext i; fin_cases i <;> decide
          refine CliffordZXEq.symm ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.comp_cong
              (CliffordZXEq.trans (CliffordZXEq.tens_cong h12
                (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
                (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
                  (wire (blockSwap 1 1))
                  (comp (tens (zSpider 2 1 0) (id 1)) (wire (blockSwap 1 2)))
                  (id 1) (id 1)))
                  (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
                    (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
                      (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
                      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
                        (tens (zSpider 2 1 0) (id 1)) (wire (blockSwap 1 2)) (id 1) (id 1)))
                        (CliffordZXEq.comp_cong hta1' (CliffordZXEq.wire_tens _ _)))))))
              (CliffordZXEq.refl _))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong
            (CliffordZXEq.wire_comp_eq heTop_inv)
            (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
          exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp_eq heMid_eq)
        have hmid_z02 : CliffordZXEq
            (comp (wire eMid) (tens (zSpider 0 2 0) (zSpider 0 2 0)))
            (comp (tens (tens (zSpider 0 2 0) (id 1) : ZXDiagram 1 3) (id 1))
              (zSpider 0 2 0) : ZXDiagram 0 4) := by
          have hp2 : CliffordZXEq (comp (wire (blockSwap 1 1)) (zSpider 0 2 0)) (zSpider 0 2 0) :=
            CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
              (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 0)) (blockSwap 1 1) 0)
          have hsp2 : CliffordZXEq (tens (zSpider 0 2 0) (zSpider 0 2 0))
              (comp (tens (zSpider 0 2 0) (id 2)) (tens (id 0) (zSpider 0 2 0))) :=
            CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
          have htz0 := CliffordZXEq.tens_zero_left (zSpider 0 2 0)
          have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by
            ext i; fin_cases i <;> rfl
          have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
          rw [h02, h00'] at htz0
          have hz02 : CliffordZXEq (tens (id 0) (zSpider 0 2 0)) (zSpider 0 2 0) :=
            CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans htz0 (CliffordZXEq.comp_id _))
          have hta2 := CliffordZXEq.tens_assoc (zSpider 0 2 0) (id 1) (id 1)
          have h211 : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by
            ext i; fin_cases i <;> rfl
          have h011 : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
            ext i; fin_cases i <;> rfl
          rw [h211, h011] at hta2
          have hta2' : CliffordZXEq (tens (zSpider 0 2 0) (id 2))
              (tens (tens (zSpider 0 2 0) (id 1)) (id 1) : ZXDiagram 2 4) :=
            CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
              (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1)))
              (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
                (CliffordZXEq.trans hta2 (CliffordZXEq.comp_id _))))
          have heMid' : CliffordZXEq (wire eMid)
              (comp (wire (finCongr (by decide : 2 + 2 = (1 + 2) + 1)))
                (tens (wire (blockSwap 1 1)) (id 2))) :=
            CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.wire_comp _ _))
          have hfc : finCongr (by decide : 2 + 2 = (1 + 2) + 1) = Equiv.refl (Fin 4) := by
            ext i; fin_cases i <;> decide
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong heMid' (CliffordZXEq.refl _)) ?_
          rw [hfc]
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_comp _)
            (CliffordZXEq.refl _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
          refine CliffordZXEq.trans (CliffordZXEq.tens_cong hp2 (CliffordZXEq.id_comp _)) ?_
          refine CliffordZXEq.trans hsp2 ?_
          exact CliffordZXEq.comp_cong hta2' hz02
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop_perm (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hmid_z02))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
            (CliffordZXEq.comp_cong
              (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
                (CliffordZXEq.tens_cong hstep1' (CliffordZXEq.id_comp _)))
              (CliffordZXEq.refl _)))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hstep2') ?_
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
          (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 0)) eTop 0)
      exact CliffordZXEq.trans h03_L (CliffordZXEq.symm h03_R)
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have hRHS : CliffordZXEq
        (comp (tens (id (n + 1)) (zCopy (n + 1))) (comp (zCopy (n + 1)) (zStateLayer (n + 1) 0)))
        (comp (wire (finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1)))
          (comp (wire (midSwap n (n + n) 1 2))
            (tens
              (comp (tens (id n) (zCopy n)) (comp (zCopy n) (zStateLayer n 0)))
              (comp (tens (id 1) (zSpider 1 2 0)) (comp (zSpider 1 2 0) (zSpider 0 1 0)))))) := by
      have hid := CliffordZXEq.symm (CliffordZXEq.id_tens_id n 1)
      have htop : CliffordZXEq (tens (id (n + 1)) (zCopy (n + 1)))
          (comp (wire (finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1)))
            (comp (wire (midSwap n (n + n) 1 2))
              (comp (tens (tens (id n) (zCopy n)) (tens (id 1) (zSpider 1 2 0)))
                (wire (midSwap n 1 n 1))))) := by
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong hid (CliffordZXEq.refl _)) ?_
        have hnat := CliffordZXEq.midSwap_natural (id n) (zCopy n) (id 1) (zSpider 1 2 0)
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (midSwap n n 1 1)))) ?_
        rw [midSwap_symm]
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat)
          (CliffordZXEq.refl _)) (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
      have hbot : CliffordZXEq (comp (zCopy (n + 1)) (zStateLayer (n + 1) 0))
          (comp (wire (midSwap n n 1 1))
            (comp (tens (comp (zCopy n) (zStateLayer n 0))
                (comp (zSpider 1 2 0) (zSpider 0 1 0)))
              (wire (finCongr (Nat.add_zero 0))))) := by
        change CliffordZXEq
          (comp (comp (wire (midSwap n n 1 1)) (tens (zCopy n) (zSpider 1 2 0)))
            (comp (tens (zStateLayer n 0) (zSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0))))) _
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        exact CliffordZXEq.comp_cong (CliffordZXEq.tens_comp _ _ _ _) (CliffordZXEq.refl _)
      have hinv : CliffordZXEq (comp (wire (midSwap n 1 n 1)) (wire (midSwap n n 1 1)))
          (id ((n + n) + 2)) := by
        rw [← midSwap_symm]; exact CliffordZXEq.wire_inv_left _
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop hbot) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong hinv (CliffordZXEq.refl _))
            (CliffordZXEq.id_comp _)))) ?_
      rw [h00]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_id _)) ?_
      exact CliffordZXEq.tens_comp _ _ _ _
    have hLHS : CliffordZXEq
        (comp (tens (zMerge (n + 1)) (id ((n + 1) + (n + 1))))
          (comp (wire (midSwap (n + 1) (n + 1) (n + 1) (n + 1)))
            (comp (tens (zCopy (n + 1)) (zCopy (n + 1)))
              (comp (tens (zStateLayer (n + 1) 0) (zStateLayer (n + 1) 0))
                (wire (finCongr (Nat.add_zero 0)))))))
        (comp (wire (finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1)))
          (comp (wire (midSwap n (n + n) 1 2))
            (tens
              (comp (tens (zMerge n) (id (n + n)))
                (comp (wire (midSwap n n n n))
                  (comp (tens (zCopy n) (zCopy n))
                    (comp (tens (zStateLayer n 0) (zStateLayer n 0))
                      (wire (finCongr (Nat.add_zero 0)))))))
              (comp (tens (zSpider 2 1 0) (id 2))
                (comp (wire (midSwap 1 1 1 1))
                  (comp (tens (zSpider 1 2 0) (zSpider 1 2 0))
                    (comp (tens (zSpider 0 1 0) (zSpider 0 1 0))
                      (wire (finCongr (Nat.add_zero 0)))))))))) := by
      have htop_M : CliffordZXEq (tens (zMerge (n + 1)) (id ((n + 1) + (n + 1))))
          (comp (wire (finAddCongr (Equiv.refl (Fin (n + 1))) (midSwap n n 1 1)))
            (comp (wire (midSwap n (n + n) 1 2))
              (comp (tens (tens (zMerge n) (id (n + n))) (tens (zSpider 2 1 0) (id 2)))
                (wire ((finAddCongr (midSwap n 1 n 1) (midSwap n 1 n 1)).trans
                  (midSwap (n + n) 2 (n + n) 2)))))) := by
        have h1' : CliffordZXEq (id ((n + 1) + (n + 1)))
            (comp (wire (midSwap n n 1 1))
              (comp (tens (id (n + n)) (id 2)) (wire (midSwap n 1 n 1)))) := by
          have hinv2 : CliffordZXEq (comp (wire (midSwap n n 1 1)) (wire (midSwap n 1 n 1)))
              (id ((n + 1) + (n + 1))) := by
            rw [← midSwap_symm]; exact CliffordZXEq.wire_inv_right _
          exact CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id (n + n) 2)
              (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _))) hinv2)
        have hnatM := CliffordZXEq.midSwap_natural (zMerge n) (zSpider 2 1 0) (id (n + n)) (id 2)
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong
          (CliffordZXEq.symm (CliffordZXEq.id_comp _)) h1') ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (id (n + 1)) (comp (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1)))
          (wire (midSwap n n 1 1))
          (comp (tens (id (n + n)) (id 2)) (wire (midSwap n 1 n 1))))) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (tens (zMerge n) (zSpider 2 1 0)) (wire (midSwap n 1 n 1))
          (tens (id (n + n)) (id 2)) (wire (midSwap n 1 n 1)))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans (CliffordZXEq.comp_cong
              (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (midSwap n (n + n) 1 2)))
              (CliffordZXEq.refl _))
              (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
                (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                  (by rw [midSwap_symm]; exact hnatM)))))
          (CliffordZXEq.wire_tens _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp _ _)
      have hbot_CS : CliffordZXEq
          (comp (tens (zCopy (n + 1)) (zCopy (n + 1)))
            (comp (tens (zStateLayer (n + 1) 0) (zStateLayer (n + 1) 0))
              (wire (finCongr (Nat.add_zero 0)))))
          (comp (wire ((midSwap (n + n) (n + n) 2 2).trans
              (finAddCongr (midSwap n n 1 1) (midSwap n n 1 1))))
            (tens
              (comp (tens (zCopy n) (zCopy n))
                (comp (tens (zStateLayer n 0) (zStateLayer n 0))
                  (wire (finCongr (Nat.add_zero 0)))))
              (comp (tens (zSpider 1 2 0) (zSpider 1 2 0))
                (comp (tens (zSpider 0 1 0) (zSpider 0 1 0))
                  (wire (finCongr (Nat.add_zero 0))))))) := by
        have hC : CliffordZXEq (tens (zCopy (n + 1)) (zCopy (n + 1)))
            (comp (wire (finAddCongr (midSwap n n 1 1) (midSwap n n 1 1)))
              (tens (tens (zCopy n) (zSpider 1 2 0)) (tens (zCopy n) (zSpider 1 2 0)))) :=
          CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))
        have hS : CliffordZXEq
            (comp (tens (zStateLayer (n + 1) 0) (zStateLayer (n + 1) 0))
              (wire (finCongr (Nat.add_zero 0))))
            (tens (tens (zStateLayer n 0) (zSpider 0 1 0))
              (tens (zStateLayer n 0) (zSpider 0 1 0))) := by
          rw [h00]
          refine CliffordZXEq.trans (CliffordZXEq.comp_id _) ?_
          exact CliffordZXEq.tens_cong
            (by change CliffordZXEq (comp _ (wire (finCongr (Nat.add_zero 0)))) _
                rw [h00]; exact CliffordZXEq.comp_id _)
            (by change CliffordZXEq (comp _ (wire (finCongr (Nat.add_zero 0)))) _
                rw [h00]; exact CliffordZXEq.comp_id _)
        have hnatC := CliffordZXEq.midSwap_natural (zCopy n) (zCopy n)
          (zSpider 1 2 0) (zSpider 1 2 0)
        have hnatS := CliffordZXEq.midSwap_natural (zStateLayer n 0) (zStateLayer n 0)
          (zSpider 0 1 0) (zSpider 0 1 0)
        have hm00 : wire (midSwap 0 0 0 0) = id (0 + 0) := by
          change wire (midSwap 0 0 0 0) = wire (Equiv.refl (Fin 0))
          congr 1; ext i; exact i.elim0
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong hC hS) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _))
              (by rw [← hm00]; exact CliffordZXEq.symm hnatS)))
            (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
              (CliffordZXEq.comp_cong (CliffordZXEq.symm hnatC) (CliffordZXEq.refl _))))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        refine CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) ?_
        rw [h00]
        refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
        exact CliffordZXEq.tens_cong
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
      have hw_mid : ((midSwap (n + n) (n + n) 2 2).trans
          (finAddCongr (midSwap n n 1 1) (midSwap n n 1 1))).trans
          ((midSwap (n + 1) (n + 1) (n + 1) (n + 1)).trans
            ((finAddCongr (midSwap n 1 n 1) (midSwap n 1 n 1)).trans
              (midSwap (n + n) 2 (n + n) 2))) =
          finAddCongr (midSwap n n n n) (midSwap 1 1 1 1) := by
        apply Equiv.ext; intro k; apply Fin.ext
        simp only [Equiv.trans_apply]
        set x1 := midSwap (n + n) (n + n) 2 2 k
        have hx1 : x1.val = _ := midSwap_val (n + n) (n + n) 2 2 k
        set x2 := finAddCongr (midSwap n n 1 1) (midSwap n n 1 1) x1
        have hx2 : x2.val = _ := finAddCongr_val (midSwap n n 1 1) (midSwap n n 1 1) x1
        set x3 := midSwap (n + 1) (n + 1) (n + 1) (n + 1) x2
        have hx3 : x3.val = _ := midSwap_val (n + 1) (n + 1) (n + 1) (n + 1) x2
        set x4 := finAddCongr (midSwap n 1 n 1) (midSwap n 1 n 1) x3
        have hx4 : x4.val = _ := finAddCongr_val (midSwap n 1 n 1) (midSwap n 1 n 1) x3
        have hx5 := midSwap_val (n + n) 2 (n + n) 2 x4
        have hy := finAddCongr_val (midSwap n n n n) (midSwap 1 1 1 1) k
        change (midSwap (n + n) 2 (n + n) 2 x4).val =
          (finAddCongr (midSwap n n n n) (midSwap 1 1 1 1) k).val
        rw [hx5, hy]
        have hk_cases : k.val < n ∨ (n ≤ k.val ∧ k.val < 2 * n) ∨
            (2 * n ≤ k.val ∧ k.val < 3 * n) ∨ (3 * n ≤ k.val ∧ k.val < 4 * n) ∨
            k.val = 4 * n ∨ k.val = 4 * n + 1 ∨ k.val = 4 * n + 2 ∨ k.val = 4 * n + 3 := by
          omega
        rcases hk_cases with h | h | h | h | h | h | h | h <;>
        · split_ifs at hx1 <;> (try omega)
          split_ifs at hx2 <;> (try omega)
          rw [midSwap_val] at hx2; dsimp only at hx2
          split_ifs at hx2 <;> (try omega)
          split_ifs at hx3 <;> (try omega)
          split_ifs at hx4 <;> (try omega)
          rw [midSwap_val] at hx4; dsimp only at hx4
          split_ifs at hx4 <;> (try omega)
          split_ifs <;> (try omega)
          rw [midSwap_val]; dsimp only
          split_ifs <;> omega
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop_M
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hbot_CS)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq hw_mid) (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _))
          (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_comp _ _ _ _)) ?_
      exact CliffordZXEq.tens_comp _ _ _ _
    refine CliffordZXEq.trans hLHS ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm hRHS)
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.tens_cong ih h1))

end ZXDiagram

end Papers.arxiv_2404_07828

