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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Clifford Completeness in `CliffordZXEq`

This module proves that the Clifford ZX-calculus (`CliffordZXEq`, Fig. 1 of `arXiv:2404.07828`)
is complete for diagonal Clifford (`π / 2` phase-gadget) circuits, without any external
completeness axioms:

* **Pullback of phase-gadget identities (`phaseGadgetDiag_pullback`)**: any `CliffordZXEq`
  identity `D_{M₁}(α) ≈ D_{M₂}(α)` on `m` qubits pulls back along any linear map `P : m × n`
  to `D_{M₁ * P}(α) ≈ D_{M₂ * P}(α)` on `n` qubits.
* **2-qubit `CZ` decomposition (`czDiag_eq_phaseGadget`)**: derived from the Euler rule
  (`CliffordZXEq.euler`), colour change, copy, and spider fusion, yielding both the `π` parity
  splitting `D_{11}(π) ≈ D_{10}(π) ∘ D_{01}(π)` and the 3-qubit `π / 2` weight-reduction law
  (`phaseGadgetDiag_three_pi_div_two`).
* **Diagonal Clifford completeness (`phaseGadgetDiag_pi_div_two_eq_id_iff`)**:
  `CliffordZXEq (phaseGadgetDiag M (π / 2)) (id n) ↔ phaseGadgetUnitaryWithAngle M (π / 2) = 1`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Phase-gadget pullback and repetition helpers -/

/-- Deleting all `n` output wires of `phaseGadgetDiag M α` yields the pure effect
`zEffectLayer k α ∘ arrow M`. -/
theorem CliffordZXEq.zEffectLayer_comp_phaseGadgetDiag {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (comp (zEffectLayer n 0) (phaseGadgetDiag M α))
      (comp (zEffectLayer k α) (arrow M)) := by
  have hn0 : finCongr (Nat.add_zero n) = Equiv.refl (Fin n) := by ext i; rfl
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have htzR := CliffordZXEq.tens_zero_right (zEffectLayer n 0)
  rw [h00, hn0] at htzR
  have hzE0 : CliffordZXEq (zEffectLayer n 0) (tens (zEffectLayer n 0) (id 0)) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htzR (CliffordZXEq.comp_id _)))
  have htzL := CliffordZXEq.tens_zero_left (comp (zEffectLayer k α) (arrow M))
  rw [h00'] at htzL
  rw [phaseGadgetDiag_eq_comp, hn0]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.id_comp _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.comp_cong hzE0 (CliffordZXEq.refl _))
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _))))
    (CliffordZXEq.refl _)) ?_
  have hsp : CliffordZXEq (tens (zEffectLayer n 0) (comp (zEffectLayer k α) (arrow M)))
      (comp (tens (id 0) (comp (zEffectLayer k α) (arrow M)))
        (tens (zEffectLayer n 0) (id n))) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) htzL)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.zCopy_delete_left n)) (CliffordZXEq.comp_id _)

/-- Pullback of any `CliffordZXEq` phase-gadget equation along an arbitrary binary linear map
`P : Matrix (Fin m) (Fin n) (ZMod 2)`:
if `D_{M₁}(α) ≈ D_{M₂}(α)` on `m` qubits, then `D_{M₁ * P}(α) ≈ D_{M₂ * P}(α)` on `n` qubits. -/
theorem CliffordZXEq.phaseGadgetDiag_pullback {k₁ k₂ m n : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin m) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin m) (ZMod 2))
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (α : ℝ)
    (h : CliffordZXEq (phaseGadgetDiag M₁ α) (phaseGadgetDiag M₂ α)) :
    CliffordZXEq (phaseGadgetDiag (M₁ * P) α) (phaseGadgetDiag (M₂ * P) α) := by
  have heff : CliffordZXEq (comp (zEffectLayer k₁ α) (arrow M₁))
      (comp (zEffectLayer k₂ α) (arrow M₂)) :=
    CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.zEffectLayer_comp_phaseGadgetDiag M₁ α))
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h)
        (CliffordZXEq.zEffectLayer_comp_phaseGadgetDiag M₂ α))
  have heffP : CliffordZXEq (comp (zEffectLayer k₁ α) (arrow (M₁ * P)))
      (comp (zEffectLayer k₂ α) (arrow (M₂ * P))) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.arrow_comp M₁ P)))
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong heff (CliffordZXEq.refl _))
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.arrow_comp M₂ P)))))
  rw [phaseGadgetDiag_eq_comp, phaseGadgetDiag_eq_comp]
  exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong (CliffordZXEq.refl _) heffP)
      (CliffordZXEq.refl _))

/-- Four copies of any row at angle `π / 2` cancel to the identity in `CliffordZXEq`. -/
theorem CliffordZXEq.phaseGadgetDiag_four_copies {n : ℕ} (v : Fin n → ZMod 2) :
    CliffordZXEq (phaseGadgetDiag (Matrix.of fun (_ : Fin 4) j ↦ v j) (π / 2)) (id n) := by
  let r : Matrix (Fin 1) (Fin n) (ZMod 2) := Matrix.of fun _ j ↦ v j
  have h1 : CliffordZXEq (comp (phaseGadgetDiag r (π / 2)) (phaseGadgetDiag r (π / 2)))
      (phaseGadgetDiag r (π / 2 + π / 2)) :=
    CliffordZXEq.phaseGadgetDiag_fusion r (π / 2) (π / 2)
  have h2 : CliffordZXEq (comp (phaseGadgetDiag r (π / 2 + π / 2))
      (phaseGadgetDiag r (π / 2 + π / 2))) (phaseGadgetDiag r (0 + 2 * π)) := by
    have hsum : (π / 2 + π / 2) + (π / 2 + π / 2) = 0 + 2 * π := by ring
    rw [← hsum]
    exact CliffordZXEq.phaseGadgetDiag_fusion r _ _
  have h4 : CliffordZXEq
      (comp (comp (phaseGadgetDiag r (π / 2)) (phaseGadgetDiag r (π / 2)))
        (comp (phaseGadgetDiag r (π / 2)) (phaseGadgetDiag r (π / 2)))) (id n) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong h1 h1)
      (CliffordZXEq.trans h2
        (CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_period r 0)
          (CliffordZXEq.phaseGadgetDiag_zeroAngle r)))
  have hmat2 : vstack r r = Matrix.of fun (_ : Fin 2) j ↦ v j := by
    ext i j; fin_cases i <;> rfl
  have hmat4 : vstack (Matrix.of fun (_ : Fin 2) j ↦ v j) (Matrix.of fun (_ : Fin 2) j ↦ v j) =
      Matrix.of fun (_ : Fin 4) j ↦ v j := by
    ext i j; fin_cases i <;> rfl
  have hv2 : CliffordZXEq (comp (phaseGadgetDiag r (π / 2)) (phaseGadgetDiag r (π / 2)))
      (phaseGadgetDiag (Matrix.of fun (_ : Fin 2) j ↦ v j) (π / 2)) := by
    rw [← hmat2]; exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack r r (π / 2))
  have hv4 : CliffordZXEq
      (comp (phaseGadgetDiag (Matrix.of fun (_ : Fin 2) j ↦ v j) (π / 2))
        (phaseGadgetDiag (Matrix.of fun (_ : Fin 2) j ↦ v j) (π / 2)))
      (phaseGadgetDiag (Matrix.of fun (_ : Fin 4) j ↦ v j) (π / 2)) := by
    rw [← hmat4]
    exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack _ _ (π / 2))
  exact CliffordZXEq.trans (CliffordZXEq.symm hv4)
    (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hv2) (CliffordZXEq.symm hv2)) h4)

/-- Negating the angle `π / 2` to `-(π / 2)` equals three copies of the row at angle `π / 2`. -/
theorem CliffordZXEq.phaseGadgetDiag_neg_pi_div_two {n : ℕ} (v : Fin n → ZMod 2) :
    CliffordZXEq (phaseGadgetDiag (Matrix.of fun (_ : Fin 1) j ↦ v j) (-(π / 2)))
      (phaseGadgetDiag (Matrix.of fun (_ : Fin 3) j ↦ v j) (π / 2)) := by
  let r : Matrix (Fin 1) (Fin n) (ZMod 2) := Matrix.of fun _ j ↦ v j
  have h3 : CliffordZXEq
      (comp (phaseGadgetDiag r (π / 2))
        (comp (phaseGadgetDiag r (π / 2)) (phaseGadgetDiag r (π / 2))))
      (phaseGadgetDiag r (-(π / 2) + 2 * π)) := by
    have h2 := CliffordZXEq.phaseGadgetDiag_fusion r (π / 2) (π / 2)
    have hsum : π / 2 + (π / 2 + π / 2) = -(π / 2) + 2 * π := by ring
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h2) ?_
    rw [← hsum]
    exact CliffordZXEq.phaseGadgetDiag_fusion r (π / 2) (π / 2 + π / 2)
  have hper := CliffordZXEq.phaseGadgetDiag_period r (-(π / 2))
  have hmat2 : vstack r r = Matrix.of fun (_ : Fin 2) j ↦ v j := by
    ext i j; fin_cases i <;> rfl
  have hmat3 : vstack r (Matrix.of fun (_ : Fin 2) j ↦ v j) =
      Matrix.of fun (_ : Fin 3) j ↦ v j := by
    ext i j; fin_cases i <;> rfl
  have hv2 : CliffordZXEq (comp (phaseGadgetDiag r (π / 2)) (phaseGadgetDiag r (π / 2)))
      (phaseGadgetDiag (Matrix.of fun (_ : Fin 2) j ↦ v j) (π / 2)) := by
    rw [← hmat2]; exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack r r (π / 2))
  have hv3 : CliffordZXEq
      (comp (phaseGadgetDiag r (π / 2))
        (comp (phaseGadgetDiag r (π / 2)) (phaseGadgetDiag r (π / 2))))
      (phaseGadgetDiag (Matrix.of fun (_ : Fin 3) j ↦ v j) (π / 2)) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hv2) ?_
    rw [← hmat3]
    exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack r _ (π / 2))
  exact CliffordZXEq.trans (CliffordZXEq.symm hper) (CliffordZXEq.trans (CliffordZXEq.symm h3) hv3)

/-! ### 2. Single-qubit Euler consequences and 2-qubit `CZ` decomposition -/

/-- `zSpider 1 1 (-α) ∘ zSpider 1 1 α ≈ id 1`. -/
theorem CliffordZXEq.zSpider_one_inv (α : ℝ) :
    CliffordZXEq (comp (zSpider 1 1 (-α)) (zSpider 1 1 α)) (id 1) := by
  have hf := CliffordZXEq.zSpider_comp_zSpider 1 1 α (-α)
  have h0 : α + -α = 0 := by ring
  rw [h0] at hf
  exact CliffordZXEq.trans hf CliffordZXEq.zSpider_id

/-- `xSpider 1 1 (-α) ∘ xSpider 1 1 α ≈ id 1`. -/
theorem CliffordZXEq.xSpider_one_inv (α : ℝ) :
    CliffordZXEq (comp (xSpider 1 1 (-α)) (xSpider 1 1 α)) (id 1) := by
  have hf := CliffordZXEq.xSpider_comp_xSpider 1 1 α (-α)
  have h0 : α + -α = 0 := by ring
  rw [h0] at hf
  exact CliffordZXEq.trans hf CliffordZXEq.xSpider_id

/-- `zSpider 1 1 α ∘ zSpider 0 1 β ≈ zSpider 0 1 (α + β)`. -/
theorem CliffordZXEq.zSpider_one_comp_state (α β : ℝ) :
    CliffordZXEq (comp (zSpider 1 1 α) (zSpider 0 1 β)) (zSpider 0 1 (α + β)) := by
  have h := CliffordZXEq.zSpider_comp_zSpider 0 1 β α
  simpa [add_comm] using h

/-- `xSpider 1 1 α ∘ xSpider 0 1 β ≈ xSpider 0 1 (α + β)`. -/
theorem CliffordZXEq.xSpider_one_comp_state (α β : ℝ) :
    CliffordZXEq (comp (xSpider 1 1 α) (xSpider 0 1 β)) (xSpider 0 1 (α + β)) := by
  have h := CliffordZXEq.xSpider_comp_xSpider 0 1 β α
  simpa [add_comm] using h

/-- `hadamard ∘ zSpider 0 1 α ≈ xSpider 0 1 α`. -/
theorem CliffordZXEq.hadamard_comp_zState (α : ℝ) :
    CliffordZXEq (comp hadamard (zSpider 0 1 α)) (xSpider 0 1 α) := by
  have hc := CliffordZXEq.color_change 0 1 α
  have h0 : hadamardLayer 0 = id 0 := rfl
  rw [h0] at hc
  refine CliffordZXEq.symm (CliffordZXEq.trans hc ?_)
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.hadamardLayer_one
    (CliffordZXEq.comp_id _)) (CliffordZXEq.refl _)

/-- `hadamard ∘ xSpider 0 1 α ≈ zSpider 0 1 α`. -/
theorem CliffordZXEq.hadamard_comp_xState (α : ℝ) :
    CliffordZXEq (comp hadamard (xSpider 0 1 α)) (zSpider 0 1 α) := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.hadamard_comp_zState α))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.hadamard_cancel
    (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)

/-- Consequence of `CliffordZXEq.euler`: `xSpider 0 1 (π / 2) ≈ zSpider 0 1 (-(π / 2))`. -/
theorem CliffordZXEq.xState_pi_div_two :
    CliffordZXEq (xSpider 0 1 (π / 2)) (zSpider 0 1 (-(π / 2))) := by
  have h1 : CliffordZXEq (xSpider 0 1 0)
      (comp (zSpider 1 1 (π / 2)) (comp (xSpider 1 1 (π / 2)) (zSpider 0 1 (π / 2)))) := by
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.hadamard_comp_zState 0)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.euler (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    simpa using CliffordZXEq.zSpider_one_comp_state (π / 2) 0
  have hcopy : CliffordZXEq (comp (zSpider 1 1 (-(π / 2))) (xSpider 0 1 0)) (xSpider 0 1 0) := by
    have hc := CliffordZXEq.copy_state 1 (-(π / 2))
    have hx1 : CliffordZXEq (xStateLayer 1 0) (xSpider 0 1 0) := by
      have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
      have htz := CliffordZXEq.tens_zero_left (xSpider 0 1 0)
      rw [h01, h00'] at htz
      change CliffordZXEq (comp (tens (id 0) (xSpider 0 1 0)) (wire (finCongr (Nat.add_zero 0)))) _
      rw [h00]
      exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
    exact CliffordZXEq.trans hc hx1
  have h2 : CliffordZXEq (xSpider 0 1 0)
      (comp (xSpider 1 1 (π / 2)) (zSpider 0 1 (π / 2))) := by
    refine CliffordZXEq.trans (CliffordZXEq.symm hcopy) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h1) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.zSpider_one_inv (π / 2))
      (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)
  have h3 : CliffordZXEq (xSpider 0 1 (-(π / 2))) (zSpider 0 1 (π / 2)) := by
    have hL : CliffordZXEq (comp (xSpider 1 1 (-(π / 2))) (xSpider 0 1 0))
        (xSpider 0 1 (-(π / 2))) := by
      simpa using CliffordZXEq.xSpider_one_comp_state (-(π / 2)) 0
    refine CliffordZXEq.trans (CliffordZXEq.symm hL) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h2) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.xSpider_one_inv (π / 2))
      (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _)
  refine CliffordZXEq.symm ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.hadamard_comp_xState (-(π / 2)))) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h3)
    (CliffordZXEq.hadamard_comp_zState (π / 2))

/-- 2-qubit `CZ` diagram defined by conjugating the target qubit of `arrow cnotMat` with
`hadamard`. -/
@[expose] def czDiag : ZXDiagram (1 + 1) (1 + 1) :=
  comp (tens (id 1) hadamard) (comp (arrow cnotMat) (tens (id 1) hadamard))

/-- Composition formula for `czDiag`. -/
theorem czDiag_eq_comp :
    czDiag = comp (tens (id 1) hadamard) (comp (arrow cnotMat) (tens (id 1) hadamard)) := rfl

/-- `czDiag` is self-inverse: `czDiag ∘ czDiag ≈ id 2`. -/
theorem CliffordZXEq.czDiag_sq : CliffordZXEq (comp czDiag czDiag) (id (1 + 1)) := by
  have hcnot_sq : cnotMat * cnotMat = (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hh : CliffordZXEq (comp (tens (id 1) hadamard) (tens (id 1) hadamard)) (id (1 + 1)) :=
    CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _)
        CliffordZXEq.hadamard_cancel) (CliffordZXEq.id_tens_id 1 1))
  rw [czDiag]
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.comp_cong hh (CliffordZXEq.refl _))
          (CliffordZXEq.id_comp _))))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong (CliffordZXEq.trans (CliffordZXEq.arrow_comp cnotMat cnotMat)
        (by rw [hcnot_sq]; exact CliffordZXEq.arrow_id 2)) (CliffordZXEq.refl _)))) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.id_comp _)) hh

/-- Helper: bending the middle wire of `zSpider 2 1 0` using `cap` and `zSpider 1 2 0`. -/
private theorem CliffordZXEq.zSpider_two_one_eq_cap :
    CliffordZXEq (zSpider 2 1 0)
      (comp (wire (finCongr (Nat.zero_add 1)))
        (comp (tens cap (id 1))
          (comp (wire (finCongr (by decide : 1 + 2 = 2 + 1))) (tens (id 1) (zSpider 1 2 0))))) := by
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h12 : finCongr (by decide : 1 + 2 = 2 + 1) = Equiv.refl (Fin 3) := by
    ext i; fin_cases i <;> decide
  have hsw := CliffordZXEq.tens_swap (zSpider 2 0 0) (id 1)
  have hsw' := CliffordZXEq.tens_swap (id 1) (zSpider 1 2 0)
  have hb01 : blockSwap 0 1 = Equiv.refl (Fin 1) := by ext i; fin_cases i; decide
  have ha0 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> rfl
  have hf2 := CliffordZXEq.zSpider_fuse 1 1 1 0 0 0
  rw [ha0] at hf2
  rw [hb01] at hsw
  let e_flip : Fin (1 + 2) ≃ Fin (1 + 2) := finAddCongr (Equiv.refl (Fin 1)) (blockSwap 1 1)
  have hp_cap : CliffordZXEq (comp (zSpider 2 0 0) (wire (blockSwap 1 1))) (zSpider 2 0 0) :=
    CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.zSpider_perm (blockSwap 1 1) (Equiv.refl (Fin 0)) 0)
  have hp_z12 : CliffordZXEq (comp (wire (blockSwap 1 1)) (zSpider 1 2 0)) (zSpider 1 2 0) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
      (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 1) 0)
  have htop : CliffordZXEq (tens (zSpider 2 0 0) (id 1))
      (comp (tens (id 1) (zSpider 2 0 0) : ZXDiagram (1 + 2) (1 + 0))
        (wire ((blockSwap 2 1).trans e_flip))) := by
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans hsw ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.comp_id _))
        (CliffordZXEq.symm hp_cap))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 1) (id 1) (zSpider 2 0 0)
        (wire (blockSwap 1 1))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
        (CliffordZXEq.refl _))
        (CliffordZXEq.wire_comp _ _))
  have hbot : CliffordZXEq
      (comp (wire (e_flip.trans (blockSwap 1 2))) (tens (id 1) (zSpider 1 2 0)))
      (comp (tens (zSpider 1 2 0) (id 1)) (wire (blockSwap 1 1))) := by
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) hp_z12)))) ?_
    exact hsw'
  have he_eq : (blockSwap 2 1).trans e_flip = e_flip.trans (blockSwap 1 2) := by
    ext i; fin_cases i <;> decide
  have hf2' : CliffordZXEq
      (comp (tens (id 1) (zSpider 2 0 0))
        (tens (zSpider 1 2 0) (id 1) : ZXDiagram (1 + 1) (2 + 1)))
      (zSpider 2 1 0) := by
    have h00 : (0 : ℝ) + 0 = 0 := add_zero 0
    rw [h00] at hf2
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.id_comp _))) hf2
  rw [h01, h12]
  refine CliffordZXEq.symm ?_
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong CliffordZXEq.cap_eq_zSpider (CliffordZXEq.refl _))
    (CliffordZXEq.id_comp _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop (CliffordZXEq.refl _)) ?_
  rw [he_eq]
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hbot) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hf2' (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
    (CliffordZXEq.zSpider_perm (blockSwap 1 1) (Equiv.refl (Fin 1)) 0)

/-- Helper: bending `zSpider 0 1 α` into an effect `zSpider 1 0 α` via `cup`. -/
private theorem CliffordZXEq.zState_eq_effect_cup (α : ℝ) :
    CliffordZXEq (zSpider 0 1 α)
      (comp (wire (finCongr (Nat.zero_add 1)))
        (comp (tens (zSpider 1 0 α) (id 1)) cup)) := by
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have ha : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have hf := CliffordZXEq.zSpider_fuse 0 1 0 0 0 α
  have htz := CliffordZXEq.tens_zero_right (zSpider 0 2 0)
  rw [h20, h00] at htz; rw [ha] at hf
  have hsw := CliffordZXEq.tens_swap (zSpider 1 0 α) (id 1)
  have hb01 : blockSwap 0 1 = Equiv.refl (Fin 1) := by ext i; fin_cases i; decide
  rw [hb01] at hsw
  have hp2 : CliffordZXEq (comp (wire (blockSwap 1 1)) (zSpider 0 2 0)) (zSpider 0 2 0) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
      (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 0)) (blockSwap 1 1) 0)
  rw [h01]
  refine CliffordZXEq.symm ?_
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    CliffordZXEq.cup_eq_zSpider) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsw (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hp2) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))))) ?_
  simpa [id] using hf

/-- Helper: bending one output and one input of `xSpider 2 1 0` via `cup` and `cap` yields
`xSpider 2 1 0`. -/
private theorem CliffordZXEq.xSpider_bend_two_one :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 1)))
        (comp (tens (id 1) cap)
          (comp (tens (tens (id 1) (xSpider 2 1 0) : ZXDiagram (1 + 2) (1 + 1)) (id 1) :
              ZXDiagram (3 + 1) (2 + 1))
            (comp (tens (tens cup (id 1) : ZXDiagram (0 + 1) (2 + 1)) (id 1) :
                ZXDiagram (1 + 1) (3 + 1))
              (wire (finCongr (Nat.zero_add 2)).symm)))))
      (xSpider 2 1 0) := by
  have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have h02 : (finCongr (Nat.zero_add 2)).symm = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have ha111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> rfl
  have hfx1 := CliffordZXEq.xSpider_fuse 0 1 1 1 0 0
  have hfx2 := CliffordZXEq.xSpider_fuse 1 1 1 0 0 0
  rw [ha111] at hfx1 hfx2
  have hstep1 : CliffordZXEq
      (comp (tens (id 1) (xSpider 2 1 0)) (tens cup (id 1) : ZXDiagram (0 + 1) (2 + 1)))
      (xSpider 1 2 0) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.tens_cong
        (CliffordZXEq.trans CliffordZXEq.cup_eq_zSpider
          (CliffordZXEq.symm CliffordZXEq.xCup_eq_zCup))
        (CliffordZXEq.refl _)) (CliffordZXEq.symm (CliffordZXEq.id_comp _))))
      (by simpa [id] using hfx1)
  have hstep2 : CliffordZXEq
      (comp (tens (id 1) cap) (tens (xSpider 1 2 0) (id 1) : ZXDiagram (1 + 1) (2 + 1)))
      (xSpider 2 1 0) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans CliffordZXEq.cap_eq_zSpider
          (CliffordZXEq.symm CliffordZXEq.xCap_eq_zCap)))
      (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
      (by simpa [id] using hfx2)
  rw [h10, h02]
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _))
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong hstep1 (CliffordZXEq.id_comp _))))) ?_
  exact hstep2

/-- Helper: `xSpider 1 1 α ≈ xSpider 2 1 0 ∘ (xSpider 0 1 α ⊗ id 1)`. -/
private theorem CliffordZXEq.xSpider_one_eq_two_state (α : ℝ) :
    CliffordZXEq (xSpider 1 1 α)
      (comp (xSpider 2 1 0) (comp (tens (xSpider 0 1 α) (id 1))
        (wire (finCongr (Nat.zero_add 1)).symm))) := by
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have ha : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have htz := CliffordZXEq.tens_zero_left (xSpider 2 1 0)
  rw [h01, h02] at htz
  have hf := CliffordZXEq.xSpider_fuse 0 0 1 1 α 0
  rw [ha] at hf
  have htop : CliffordZXEq (xSpider 2 1 0) (tens (id 0) (xSpider 2 1 0)) :=
    CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
  rw [h01]; simp only [Equiv.refl_symm]
  refine CliffordZXEq.symm ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop
    (CliffordZXEq.trans (CliffordZXEq.comp_id _) (CliffordZXEq.symm (CliffordZXEq.id_comp _)))) ?_
  simpa [id] using hf

/-- Helper: `phaseGadgetDiag ![![1, 1]] α` expanded explicitly as `zSpider 1 0 α ∘ xSpider 2 1 0`
on top of `zSpider 1 2 0 ⊗ zSpider 1 2 0`. -/
private theorem CliffordZXEq.phaseGadgetDiag_two_all_ones (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag ![![(1 : ZMod 2), 1]] α)
      (comp (tens (id 1) (tens (comp (zSpider 1 0 α) (xSpider 2 1 0)) (id 1)))
        (comp (wire (finCongr (by decide : (1 + 1) + (1 + 1) = 1 + (2 + 1))))
          (tens (zSpider 1 2 0) (zSpider 1 2 0)))) := by
  have hmat : ![![(1 : ZMod 2), 1]] = onesMatrix 1 2 := by
    ext i j; fin_cases i; fin_cases j <;> rfl
  have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
  have h101 : finCongr (Nat.add_assoc 1 0 1) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have h110 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have hb10 : blockSwap 1 0 = Equiv.refl (Fin 1) := by ext i; fin_cases i; decide
  let fx : ZXDiagram 2 0 := comp (zSpider 1 0 α) (xSpider 2 1 0)
  have hfx_eq : CliffordZXEq (comp (zEffectLayer 1 α) (arrow ![![(1 : ZMod 2), 1]])) fx := by
    rw [hmat]
    exact CliffordZXEq.comp_cong (CliffordZXEq.zEffectLayer_one α)
      (CliffordZXEq.arrow_onesMatrix_one 2)
  have hzc2 : CliffordZXEq (zCopy 2)
      (comp (wire (midSwap 1 1 1 1))
        (comp (wire (finAddCongr (Equiv.refl (Fin 2)) (blockSwap 1 1)))
          (tens (zSpider 1 2 0) (zSpider 1 2 0)))) := by
    have hp2 : CliffordZXEq (zSpider 1 2 0) (comp (wire (blockSwap 1 1)) (zSpider 1 2 0)) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
        (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 1) 0))
    refine CliffordZXEq.trans (CliffordZXEq.zCopy_add 1 1) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong CliffordZXEq.zCopy_one
      (CliffordZXEq.trans CliffordZXEq.zCopy_one hp2)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 2) (zSpider 1 2 0)
      (wire (blockSwap 1 1)) (zSpider 1 2 0))) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _)
  have htop_sw : CliffordZXEq (tens (id 2) fx)
      (comp (tens (id 1) (tens fx (id 1) : ZXDiagram 3 1) : ZXDiagram 4 2)
        (wire ((finCongr (Nat.add_assoc 1 1 2)).trans
          (finAddCongr (Equiv.refl (Fin 1)) (blockSwap 1 2))))) := by
    have hta1 := CliffordZXEq.tens_assoc (id 1) (id 1) fx
    have hsw := CliffordZXEq.tens_swap (id 1) fx
    rw [h110] at hta1; rw [hb10] at hsw
    have hsw' : CliffordZXEq (tens (id 1) fx)
        (comp (tens fx (id 1) : ZXDiagram (2 + 1) (0 + 1)) (wire (blockSwap 1 2))) :=
      CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hsw
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong
      (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1)) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans hta1 ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.comp_id _)) hsw')
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.tens_comp (id 1) (id 1) (tens fx (id 1))
        (wire (blockSwap 1 2))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
        (CliffordZXEq.refl _)) (CliffordZXEq.wire_comp _ _))
  have hw_eq : ((finAddCongr (Equiv.refl (Fin 2)) (blockSwap 1 1)).trans (midSwap 1 1 1 1)).trans
      ((finCongr (Nat.add_assoc 1 1 2)).trans
        (finAddCongr (Equiv.refl (Fin 1)) (blockSwap 1 2))) =
      finCongr (by decide : (1 + 1) + (1 + 1) = 1 + (2 + 1)) := by
    ext i; fin_cases i <;> decide
  rw [phaseGadgetDiag_eq_comp (M := (![![(1 : ZMod 2), 1]] : Matrix (Fin 1) (Fin 2) (ZMod 2)))]
  rw [h20]
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong (CliffordZXEq.refl _) hfx_eq) hzc2) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop_sw (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _) (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq hw_eq) (CliffordZXEq.refl _)

/-- Helper: `phaseGadgetDiag ![![1, 0], ![0, 1]] α ≈ zSpider 1 1 α ⊗ zSpider 1 1 α`. -/
private theorem CliffordZXEq.phaseGadgetDiag_two_single (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag ![![(1 : ZMod 2), 0], ![0, 1]] α)
      (tens (zSpider 1 1 α) (zSpider 1 1 α)) := by
  have hI : ![![(1 : ZMod 2), 0], ![0, 1]] = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h1 : ∀ β, CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 1)))
        (comp (tens (id 1) (zSpider 1 0 β)) (zSpider 1 2 0)))
      (zSpider 1 1 β) := by
    intro β
    have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
    have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
    have ha : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
    have hf := CliffordZXEq.zSpider_fuse 1 1 0 0 0 β
    rw [h20, h10] at htz; rw [ha] at hf; rw [h10]
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))))) ?_
    simpa [id] using hf
  have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
  have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
  have hzE2 : CliffordZXEq (zEffectLayer 2 α) (tens (zSpider 1 0 α) (zSpider 1 0 α)) := by
    have htz := CliffordZXEq.tens_zero_left (zSpider 1 0 α)
    have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have h00' : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    rw [h01, h00'] at htz
    change CliffordZXEq (comp (wire (finCongr (Nat.add_zero 0)))
      (tens (comp (wire (finCongr (Nat.add_zero 0))) (tens (id 0) (zSpider 1 0 α)))
        (zSpider 1 0 α))) _
    rw [h00]
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    exact CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))))
      (CliffordZXEq.refl _)
  have hzc2 : CliffordZXEq (zCopy 2)
      (comp (wire (midSwap 1 1 1 1)) (tens (zSpider 1 2 0) (zSpider 1 2 0))) :=
    CliffordZXEq.trans (CliffordZXEq.zCopy_add 1 1)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.tens_cong CliffordZXEq.zCopy_one CliffordZXEq.zCopy_one))
  have hnat := CliffordZXEq.midSwap_natural (id 1) (zSpider 1 0 α) (id 1) (zSpider 1 0 α)
  have hm10 : midSwap 1 0 1 0 = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> decide
  rw [hm10] at hnat
  have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have h1' : CliffordZXEq (comp (tens (id 1) (zSpider 1 0 α)) (zSpider 1 2 0))
      (zSpider 1 1 α) := by
    have hh := h1 α; rw [h10] at hh
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hh
  rw [hI, phaseGadgetDiag_eq_comp, h20]
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1))
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hzE2 (CliffordZXEq.arrow_id 2))
        (CliffordZXEq.comp_id _)))
    hzc2) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
    (CliffordZXEq.tens_cong h1' h1')

/-- **2-qubit `CZ` phase-gadget decomposition in `CliffordZXEq`**:
`czDiag ≈ D_{![![1, 0], ![0, 1]]}(π / 2) ∘ D_{![![1, 1]]}(-(π / 2))`. -/
theorem CliffordZXEq.czDiag_eq_phaseGadget :
    CliffordZXEq czDiag
      (comp (phaseGadgetDiag ![![(1 : ZMod 2), 0], ![0, 1]] (π / 2))
        (phaseGadgetDiag ![![(1 : ZMod 2), 1]] (-(π / 2)))) := by
  -- Step 1: Simplify `czDiag` via `arrow_cnotMat` + `color_change 2 1 0` to two Z-spiders linked
  -- by a single `hadamard` edge
  have hH_x21 : CliffordZXEq
      (comp hadamard (comp (xSpider 2 1 0) (tens (id 1) hadamard)))
      (comp (zSpider 2 1 0) (tens hadamard (id 1))) := by
    have hc := CliffordZXEq.color_change 2 1 0
    have hH2 : CliffordZXEq (hadamardLayer 2) (tens hadamard hadamard) := by
      have hH0 : hadamardLayer 0 = id 0 := rfl
      have hH1 : CliffordZXEq (hadamardLayer 1) hadamard := CliffordZXEq.hadamardLayer_one
      have hadd := CliffordZXEq.hadamardLayer_add 1 1
      exact CliffordZXEq.trans hadd (CliffordZXEq.tens_cong hH1 hH1)
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong
        (CliffordZXEq.trans hc (CliffordZXEq.comp_cong CliffordZXEq.hadamardLayer_one
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hH2)))
        (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong CliffordZXEq.hadamard_cancel
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) CliffordZXEq.hadamard_cancel)
  have hcz_link : CliffordZXEq czDiag
      (comp (tens (id 1) (zSpider 2 1 0))
        (comp (wire (finCongr (by decide : 2 + 1 = 1 + 2)))
          (comp (tens (tens (id 1) hadamard) (id 1)) (tens (zSpider 1 2 0) (id 1))))) := by
    have hfc : finCongr (by decide : 2 + 1 = 1 + 2) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> decide
    rw [czDiag]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong CliffordZXEq.arrow_cnotMat (CliffordZXEq.refl _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.tens_comp (id 1) (id 1) hadamard (xSpider 2 1 0))
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.tens_comp (zSpider 1 2 0) (id 1) (id 1) hadamard)
            (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))))) ?_
    have hbot : CliffordZXEq (tens (zSpider 1 2 0) hadamard)
        (comp (tens (id 2) hadamard) (tens (zSpider 1 2 0) (id 1))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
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
    have hH2 : CliffordZXEq (tens (id 1) (tens hadamard (id 1)))
        (tens (tens (id 1) hadamard) (id 1) : ZXDiagram 3 3) := by
      have hta := CliffordZXEq.tens_assoc (id 1) hadamard (id 1)
      have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h111] at hta
      exact CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans hta (CliffordZXEq.comp_id _)))
    rw [hfc]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans hbot (CliffordZXEq.comp_cong h2H (CliffordZXEq.refl _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_comp _)
            (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) hH_x21)))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp
        (id 1) (id 1) (zSpider 2 1 0) (tens hadamard (id 1)))
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _))))
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_cong hH2
      (CliffordZXEq.refl _))
  -- Step 2: Apply `euler` to the middle `hadamard` edge and pull out `zSpider 1 1 (π / 2)` on
  -- both qubits
  have hz12_pull : CliffordZXEq
      (comp (tens (id 1) (zSpider 1 1 (π / 2))) (zSpider 1 2 0))
      (comp (tens (zSpider 1 1 (π / 2)) (id 1)) (zSpider 1 2 0)) := by
    have hf1 := CliffordZXEq.zSpider_fuse 1 1 0 1 0 (π / 2)
    have h20 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
    have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
    have ha : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
    rw [h20, h10] at htz; rw [ha] at hf1
    have hR : CliffordZXEq (comp (tens (id 1) (zSpider 1 1 (π / 2))) (zSpider 1 2 0))
        (zSpider 1 2 (π / 2)) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
            (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))))) ?_
      simpa [id] using hf1
    have hsw := CliffordZXEq.tens_swap (zSpider 1 1 (π / 2)) (id 1)
    have hb11 : CliffordZXEq (comp (wire (blockSwap 1 1)) (wire (blockSwap 1 1))) (id 2) :=
      CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
        (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide))
    have hp := CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 1)
    have hL : CliffordZXEq (comp (tens (zSpider 1 1 (π / 2)) (id 1)) (zSpider 1 2 0))
        (zSpider 1 2 (π / 2)) := by
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hb11)
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hsw (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.symm (CliffordZXEq.comp_id _))) (hp 0))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hR) ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _))) (hp (π / 2))
    exact CliffordZXEq.trans hR (CliffordZXEq.symm hL)
  have hz21_pull : CliffordZXEq
      (comp (zSpider 2 1 0) (tens (zSpider 1 1 (π / 2)) (id 1)))
      (comp (zSpider 1 1 (π / 2)) (zSpider 2 1 0)) := by
    have hf1 := CliffordZXEq.zSpider_fuse 1 0 1 1 (π / 2) 0
    have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have ha : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have htz := CliffordZXEq.tens_zero_left (zSpider 2 1 0)
    rw [h01, h02] at htz; rw [ha] at hf1
    have hL : CliffordZXEq (comp (zSpider 2 1 0) (tens (zSpider 1 1 (π / 2)) (id 1)))
        (zSpider 2 1 (π / 2)) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _))))
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
      simpa [id] using hf1
    have hR : CliffordZXEq (comp (zSpider 1 1 (π / 2)) (zSpider 2 1 0)) (zSpider 2 1 (π / 2)) := by
      have h := CliffordZXEq.zSpider_comp_zSpider 2 1 0 (π / 2)
      simpa using h
    exact CliffordZXEq.trans hL (CliffordZXEq.symm hR)
  have hcz_euler : CliffordZXEq czDiag
      (comp (tens (zSpider 1 1 (π / 2)) (zSpider 1 1 (π / 2)))
        (comp (tens (id 1) (zSpider 2 1 0))
          (comp (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 1) : ZXDiagram 3 3)
            (tens (zSpider 1 2 0) (id 1))))) := by
    have hfc : finCongr (by decide : 2 + 1 = 1 + 2) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> decide
    have heul : CliffordZXEq (tens (tens (id 1) hadamard) (id 1))
        (comp (tens (tens (id 1) (zSpider 1 1 (π / 2))) (id 1))
          (comp (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 1))
            (tens (tens (id 1) (zSpider 1 1 (π / 2))) (id 1)))) := by
      have he1 : CliffordZXEq (tens (id 1) hadamard)
          (comp (tens (id 1) (zSpider 1 1 (π / 2)))
            (comp (tens (id 1) (xSpider 1 1 (π / 2))) (tens (id 1) (zSpider 1 1 (π / 2))))) :=
        CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _) CliffordZXEq.euler)
          (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.refl _))
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
              (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.trans (CliffordZXEq.tens_cong
                  (CliffordZXEq.symm (CliffordZXEq.id_comp _)) (CliffordZXEq.refl _))
                  (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))))))
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong he1
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
      exact CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)
    have hta_z : CliffordZXEq (tens (tens (id 1) (zSpider 1 1 (π / 2))) (id 1) : ZXDiagram 3 3)
        (tens (id 1) (tens (zSpider 1 1 (π / 2)) (id 1)) : ZXDiagram 3 3) := by
      have hta := CliffordZXEq.tens_assoc (id 1) (zSpider 1 1 (π / 2)) (id 1)
      have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h111] at hta
      exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans hta (CliffordZXEq.comp_id _))
    have hta_z0 : CliffordZXEq
        (tens (tens (zSpider 1 1 (π / 2)) (id 1)) (id 1) : ZXDiagram 3 3)
        (tens (zSpider 1 1 (π / 2)) (id 2) : ZXDiagram 3 3) := by
      have hta := CliffordZXEq.tens_assoc (zSpider 1 1 (π / 2)) (id 1) (id 1)
      have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h111] at hta
      exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans hta (CliffordZXEq.trans (CliffordZXEq.comp_id _)
          (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_tens_id 1 1))))
    have hcomm_x : CliffordZXEq
        (comp (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 1))
          (tens (tens (zSpider 1 1 (π / 2)) (id 1)) (id 1)))
        (comp (tens (tens (zSpider 1 1 (π / 2)) (id 1)) (id 1))
          (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 1))) :=
      CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.trans (CliffordZXEq.tens_cong
          (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.trans (CliffordZXEq.tens_cong
              (CliffordZXEq.trans (CliffordZXEq.id_comp _)
                (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
              (CliffordZXEq.trans (CliffordZXEq.comp_id _)
                (CliffordZXEq.symm (CliffordZXEq.id_comp _))))
              (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))))
          (CliffordZXEq.refl _))
          (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)))
    refine CliffordZXEq.trans hcz_link ?_
    rw [hfc]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.comp_cong heul (CliffordZXEq.refl _)))) ?_
    -- Push bottom `zSpider 1 1 (π / 2)` through `zSpider 1 2 0` onto wire 0, then above `xSpider`
    -- and `zSpider 2 1 0`; push top `zSpider 1 1 (π / 2)` through `zSpider 2 1 0` onto wire 1
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
                (CliffordZXEq.trans (CliffordZXEq.tens_cong hz12_pull
                  (CliffordZXEq.trans (CliffordZXEq.id_comp _)
                    (CliffordZXEq.symm (CliffordZXEq.id_comp _))))
                  (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))))))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong hcomm_x (CliffordZXEq.refl _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hta_z)
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) hz21_pull)
            (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp
              (id 1) (id 1) (zSpider 1 1 (π / 2)) (zSpider 2 1 0))
              (CliffordZXEq.tens_cong (CliffordZXEq.id_comp (id 1)) (CliffordZXEq.refl _)))))))
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hta_z0)
            (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.trans (CliffordZXEq.tens_cong
                (CliffordZXEq.trans (CliffordZXEq.id_comp _)
                  (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
                (CliffordZXEq.trans (CliffordZXEq.comp_id _)
                  (CliffordZXEq.symm (CliffordZXEq.id_comp _))))
                (CliffordZXEq.symm (CliffordZXEq.tens_comp
                  (zSpider 1 1 (π / 2)) (id 1) (id 1) (zSpider 2 1 0))))))
          (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _))
  -- Step 3: Rewrite the middle `xSpider 1 1 (π / 2)` link into `phaseGadgetDiag ![![1, 1]] (-π/2)`
  -- using `xState_pi_div_two`, `zState_eq_effect_cup`, `zSpider_two_one_eq_cap`, and
  -- `xSpider_bend_two_one`!
  have hmid_gadget : CliffordZXEq
      (comp (tens (id 1) (zSpider 2 1 0))
        (comp (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 1) : ZXDiagram 3 3)
          (tens (zSpider 1 2 0) (id 1))))
      (phaseGadgetDiag ![![(1 : ZMod 2), 1]] (-(π / 2))) := by
    have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
    have h02 : (finCongr (Nat.zero_add 2)).symm = Equiv.refl (Fin 2) := by
      ext i; fin_cases i <;> rfl
    have h12 : finCongr (by decide : 1 + 2 = 2 + 1) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> decide
    have hx_split : CliffordZXEq (xSpider 1 1 (π / 2))
        (comp (wire (finCongr (Nat.zero_add 1)))
          (comp (tens (zSpider 1 0 (-(π / 2))) (xSpider 2 1 0))
            (comp (tens cup (id 1) : ZXDiagram 1 3) (wire (finCongr (Nat.zero_add 1)).symm)))) := by
      have hs1 : CliffordZXEq (xSpider 0 1 (π / 2))
          (comp (wire (finCongr (Nat.zero_add 1)))
            (comp (tens (zSpider 1 0 (-(π / 2))) (id 1)) cup)) :=
        CliffordZXEq.trans CliffordZXEq.xState_pi_div_two
          (CliffordZXEq.zState_eq_effect_cup (-(π / 2)))
      have htzL := CliffordZXEq.tens_zero_left (xSpider 2 1 0)
      have h02' : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
      rw [h01, h02'] at htzL
      refine CliffordZXEq.trans (CliffordZXEq.xSpider_one_eq_two_state (π / 2)) ?_
      rw [h01] at hs1 ⊢; simp only [Equiv.refl_symm]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.tens_cong
          (CliffordZXEq.trans hs1 (CliffordZXEq.id_comp _))
          (CliffordZXEq.symm (CliffordZXEq.id_comp _))) (CliffordZXEq.refl _))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.tens_comp
          (tens (zSpider 1 0 (-(π / 2))) (id 1)) cup (id 1) (id 1))) (CliffordZXEq.refl _))) ?_
      have hta := CliffordZXEq.tens_assoc (zSpider 1 0 (-(π / 2))) (id 1) (id 1)
      have h011 : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
        ext i; fin_cases i <;> rfl
      have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h011, h111] at hta
      have hta' : CliffordZXEq (tens (tens (zSpider 1 0 (-(π / 2))) (id 1)) (id 1))
          (tens (zSpider 1 0 (-(π / 2))) (id 2) : ZXDiagram 3 2) :=
        CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans hta (CliffordZXEq.trans (CliffordZXEq.comp_id _)
            (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_tens_id 1 1))))
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htzL (CliffordZXEq.comp_id _))))
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong hta' (CliffordZXEq.refl _)))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
        (CliffordZXEq.refl _)) ?_
      exact CliffordZXEq.symm (CliffordZXEq.id_comp _)
    -- Plug `hx_split` and `zSpider_two_one_eq_cap` into the middle diagram and collapse via
    -- `xSpider_bend_two_one`!
    have hzx_core : CliffordZXEq
        (comp (tens (id 1) (zSpider 2 1 0))
          (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 1) : ZXDiagram 3 3))
        (comp (tens (id 1) (tens (comp (zSpider 1 0 (-(π / 2))) (xSpider 2 1 0)) (id 1)))
          (comp (wire (finCongr (by decide : (1 + 1) + (1 + 1) = 1 + (2 + 1))))
            (tens (id 2) (zSpider 1 2 0)))) := by
      -- Both sides have type `ZXDiagram 3 2`; reduce LHS by rewriting `zSpider 2 1 0` via
      -- `zSpider_two_one_eq_cap` and `xSpider 1 1 (π / 2)` via `hx_split`, then isolate
      -- `xSpider_bend_two_one`!
      have hcap := CliffordZXEq.zSpider_two_one_eq_cap
      rw [h01, h12] at hcap
      have hcap' : CliffordZXEq (zSpider 2 1 0)
          (comp (tens cap (id 1)) (tens (id 1) (zSpider 1 2 0) : ZXDiagram 2 3)) :=
        CliffordZXEq.trans hcap (CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _)))
      rw [h01] at hx_split; simp only [Equiv.refl_symm] at hx_split
      have hx' : CliffordZXEq (xSpider 1 1 (π / 2))
          (comp (tens (zSpider 1 0 (-(π / 2))) (xSpider 2 1 0))
            (tens cup (id 1) : ZXDiagram 1 3)) :=
        CliffordZXEq.trans hx_split (CliffordZXEq.trans (CliffordZXEq.id_comp _)
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _)))
      -- Factor `tens (id 1) (zSpider 1 2 0)` out to the bottom and `zSpider 1 0 (-π/2)` out to top
      have h_top_bot : CliffordZXEq
          (comp (tens (id 1) (tens cap (id 1)))
            (comp (tens (id 1) (tens (id 1) (zSpider 1 2 0) : ZXDiagram 2 3))
              (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 1) : ZXDiagram 3 3)))
          (comp (tens (id 1) (tens cap (id 1)))
            (comp (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 2) : ZXDiagram 4 4)
              (tens (id 2) (zSpider 1 2 0)))) := by
        refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
        have ha1 : CliffordZXEq (tens (id 1) (tens (id 1) (zSpider 1 2 0) : ZXDiagram 2 3))
            (tens (id 2) (zSpider 1 2 0) : ZXDiagram 3 4) := by
          have hta := CliffordZXEq.tens_assoc (id 1) (id 1) (zSpider 1 2 0)
          have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
            ext i; fin_cases i <;> rfl
          have h112 : finCongr (Nat.add_assoc 1 1 2) = Equiv.refl (Fin 4) := by
            ext i; fin_cases i <;> rfl
          rw [h111, h112] at hta
          exact CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_cong
            (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1)) (CliffordZXEq.refl _))
            (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans hta (CliffordZXEq.comp_id _))))
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong ha1 (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
        refine CliffordZXEq.trans (CliffordZXEq.tens_cong
          (CliffordZXEq.trans (CliffordZXEq.id_comp _)
            (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
          (CliffordZXEq.trans (CliffordZXEq.comp_id _)
            (CliffordZXEq.symm (CliffordZXEq.id_comp _)))) ?_
        exact CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)
      -- Evaluate the middle 4-wire block: wire 0 and wire 3 pass through as `id 1`, while the
      -- inner 2 wires collapse via `zSpider 1 0 (-π/2) ∘ xSpider_bend_two_one`.
      have h_inner : CliffordZXEq
          (comp (tens (id 1) (tens cap (id 1)))
            (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 2) : ZXDiagram 4 4))
          (tens (id 1)
            (tens (comp (zSpider 1 0 (-(π / 2))) (xSpider 2 1 0)) (id 1) : ZXDiagram 3 1) :
              ZXDiagram 4 2) := by
        have htaL : CliffordZXEq (tens (tens (id 1) (xSpider 1 1 (π / 2))) (id 2) : ZXDiagram 4 4)
            (tens (id 1)
              (tens (tens (xSpider 1 1 (π / 2)) (id 1)) (id 1) : ZXDiagram 3 3) :
                ZXDiagram 4 4) := by
          have hta1 := CliffordZXEq.tens_assoc (id 1) (xSpider 1 1 (π / 2)) (id 2)
          have hta2 := CliffordZXEq.tens_assoc (xSpider 1 1 (π / 2)) (id 1) (id 1)
          have h112 : finCongr (Nat.add_assoc 1 1 2) = Equiv.refl (Fin 4) := by
            ext i; fin_cases i <;> rfl
          have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
            ext i; fin_cases i <;> rfl
          rw [h112] at hta1; rw [h111] at hta2
          refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
          refine CliffordZXEq.trans hta1 ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_id _) ?_
          refine CliffordZXEq.tens_cong (CliffordZXEq.refl _) ?_
          exact CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1)))
            (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans hta2 (CliffordZXEq.comp_id _))))
        have hmid_2 : CliffordZXEq
            (comp cap (tens (xSpider 1 1 (π / 2)) (id 1)))
            (comp (zSpider 1 0 (-(π / 2))) (xSpider 2 1 0)) := by
          have hbend := CliffordZXEq.xSpider_bend_two_one
          rw [h10, h02] at hbend
          have hbend' : CliffordZXEq
              (comp (tens (id 1) cap)
                (comp (tens (tens (id 1) (xSpider 2 1 0) : ZXDiagram (1 + 2) (1 + 1)) (id 1) :
                    ZXDiagram (3 + 1) (2 + 1))
                  (tens (tens cup (id 1) : ZXDiagram (0 + 1) (2 + 1)) (id 1) :
                    ZXDiagram (1 + 1) (3 + 1))))
              (xSpider 2 1 0) :=
            CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                  (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                    (CliffordZXEq.symm (CliffordZXEq.comp_id _))))) hbend)
          have htz0 := CliffordZXEq.tens_zero_left cap
          have h00 : finCongr (Nat.zero_add 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
          have h02' : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by
            ext i; fin_cases i <;> rfl
          rw [h00, h02'] at htz0
          have hcap0 : CliffordZXEq cap (tens (id 0) cap) :=
            CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans htz0 (CliffordZXEq.comp_id _)))
          have hta_fx : CliffordZXEq
              (tens (tens (zSpider 1 0 (-(π / 2))) (xSpider 2 1 0)) (id 1))
              (comp (tens (zSpider 1 0 (-(π / 2))) (id 2) : ZXDiagram (1 + 2) (0 + 2))
                (tens (tens (id 1) (xSpider 2 1 0) : ZXDiagram (1 + 2) (1 + 1)) (id 1) :
                  ZXDiagram (3 + 1) (2 + 1))) := by
            have h1 : CliffordZXEq (tens (zSpider 1 0 (-(π / 2))) (xSpider 2 1 0))
                (comp (tens (zSpider 1 0 (-(π / 2))) (id 1)) (tens (id 1) (xSpider 2 1 0))) :=
              CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
                (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)))
            have hta := CliffordZXEq.tens_assoc (zSpider 1 0 (-(π / 2))) (id 1) (id 1)
            have h011 : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
              ext i; fin_cases i <;> rfl
            have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
              ext i; fin_cases i <;> rfl
            rw [h011, h111] at hta
            refine CliffordZXEq.trans (CliffordZXEq.tens_cong h1
              (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
            refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)) ?_
            refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
            exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans hta (CliffordZXEq.trans (CliffordZXEq.comp_id _)
                (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_tens_id 1 1))))
          have htz_eff := CliffordZXEq.tens_zero_right (zSpider 1 0 (-(π / 2)))
          have h00a : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
          have h10a : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
          rw [h00a, h10a] at htz_eff
          have heff0 : CliffordZXEq (tens (zSpider 1 0 (-(π / 2))) (id 0))
              (zSpider 1 0 (-(π / 2))) :=
            CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
              (CliffordZXEq.trans htz_eff (CliffordZXEq.comp_id _))
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong hcap0
            (CliffordZXEq.trans (CliffordZXEq.tens_cong hx'
              (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
              (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
                (CliffordZXEq.comp_cong hta_fx (CliffordZXEq.refl _))))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
          refine CliffordZXEq.trans (CliffordZXEq.comp_cong
            (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _)
                  (CliffordZXEq.comp_id _))
                (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp
                  (zSpider 1 0 (-(π / 2))) (id 1) (id 0) cap)
                  (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _))))))
            (CliffordZXEq.refl _)) ?_
          refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
          exact CliffordZXEq.comp_cong heff0 hbend'
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) htaL) ?_
        refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
        refine CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) ?_
        exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
          (CliffordZXEq.tens_cong hmid_2 (CliffordZXEq.id_comp _))
      have hfc4 : finCongr (by decide : (1 + 1) + (1 + 1) = 1 + (2 + 1)) = Equiv.refl (Fin 4) := by
        ext i; fin_cases i <;> decide
      rw [hfc4]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          hcap') (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _)))
        (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.trans h_top_bot ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      exact CliffordZXEq.comp_cong h_inner (CliffordZXEq.symm (CliffordZXEq.id_comp _))
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hzx_core (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
            (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))))) ?_
    exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_two_all_ones (-(π / 2)))
  exact CliffordZXEq.trans hcz_euler
    (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_two_single (π / 2)))
      hmid_gadget)


end ZXDiagram

end Papers.arxiv_2404_07828
