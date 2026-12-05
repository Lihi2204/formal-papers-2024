module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.ReversibleParity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A.1 Gate-Set Equivalences (arXiv:2405.08136)

This module formalizes the gate-set equivalences in Appendix A.1 of
Glaudell–Ross–van de Wetering–Yeh (arXiv:2405.08136):

* `lem_constructCX`: `{X, CX, CCX, H}` and `{X, CCX, H}` are equivalent up to 1 borrowed ancilla.
* `prop_construct_czerox`: `{X, CCX, H}` and `{X, C_{|0⟩} X, H}` are equivalent up to 1 borrowed
  ancilla, together with the length-7 simulation `classicalRev_sim_cliffordCyclotomic_bound`.
* `lem_sgate`: exact single-qutrit identity `S = T_2^2 H^2 T_2^8 H^2` over `{H, T_2}`.
* `lem_ZCX_CliffT`: ancilla-free representation of `C_{|0⟩} X` over Clifford+`T_2`.
* `prop_kgeq2equiv_zero` & `prop_kgeq2equiv`: for `k ≥ 2`, `G_k` is equivalent to Clifford+`T_k`
  (ancilla-free, and hence also up to a single borrowed ancilla).
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

/-! ### `lem:constructCX` and `prop:construct-czerox` -/

/-- Explicit 6-gate circuit over `{X, CCX}` representing `CX` with 1 borrowed ancilla
(`lem:constructCX`). -/
def cxOverToffoliCircuit : QutritCircuit (2 + 1) :=
  let w2 : Fin 1 ↪ Fin 3 := wire1 (2 : Fin 3)
  let w021 : Fin 3 ↪ Fin 3 := wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)
  [⟨1, gateX, w2⟩, ⟨1, gateX, w2⟩, ⟨3, gateCCX, w021⟩,
   ⟨1, gateX, w2⟩, ⟨3, gateCCX, w021⟩, ⟨3, gateCCX, w021⟩]

/-- `cxOverToffoliCircuit` is over `{X, CCX, H}` and represents `gateCX` with 1 borrowed ancilla. -/
theorem cxOverToffoliCircuit_spec :
    QutritCircuit.IsOver toffoliHadamardGateSet cxOverToffoliCircuit ∧
    CircuitRepresentsBorrowed cxOverToffoliCircuit
      (ofTritMatrix (gateCX : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ)) := by
  constructor
  · rw [QutritCircuit.isOver_iff]
    intro g hg
    simp only [cxOverToffoliCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [PlacedQutritGate.isOver_iff] <;> simp [mem_toffoliHadamardGateSet_iff]
  · rw [circuitRepresentsBorrowed_iff, toTritMatrix_ofTritMatrix, gateCX, placeQutrit_permGate]
    let w2 : Fin 1 ↪ Fin 3 := wire1 (2 : Fin 3)
    let w021 : Fin 3 ↪ Fin 3 := wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)
    let px := liftPerm permX w2
    let pccx := liftPerm permCCX w021
    have hmat : QutritCircuit.matrix cxOverToffoliCircuit =
        (permGate (px * (px * (pccx * (px * (pccx * pccx))))) :
          Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ) := by
      simp only [cxOverToffoliCircuit, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
        PlacedQutritGate.matrix_eq, gateX_eq_permGate, gateCCX_eq_permGate,
        placeQutrit_permGate, Matrix.mul_one]
      simp only [permGate_mul, px, pccx]; rfl
    rw [hmat]; congr 1; apply congrArg permGate
    ext v i
    have hpx : ∀ u : Fin 3 → ZMod 3, px u = ![u 0, u 1, u 2 + 1] := fun u ↦ by
      ext j; fin_cases j
      · exact liftPerm_not_mem permX w2 u fun a ↦ by fin_cases a; decide
      · exact liftPerm_not_mem permX w2 u fun a ↦ by fin_cases a; decide
      · exact congrFun (liftPerm_comp permX w2 u) 0
    have hpccx : ∀ u : Fin 3 → ZMod 3, pccx u = ![u 0, u 1 + u 0 * u 2, u 2] := fun u ↦ by
      ext j; fin_cases j
      · exact congrFun (liftPerm_comp permCCX w021 u) 0
      · exact congrFun (liftPerm_comp permCCX w021 u) 2
      · exact congrFun (liftPerm_comp permCCX w021 u) 1
    have hcx : liftPerm permCX (Fin.castAddEmb 1) v = ![v 0, v 1 + v 0, v 2] := by
      ext j; fin_cases j
      · exact congrFun (liftPerm_comp permCX (Fin.castAddEmb 1) v) 0
      · exact congrFun (liftPerm_comp permCX (Fin.castAddEmb 1) v) 1
      · exact liftPerm_not_mem permCX (Fin.castAddEmb 1) v fun a ↦ by fin_cases a <;> decide
    simp only [Equiv.Perm.mul_apply, hpccx, hpx, hcx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h3 : (3 : ZMod 3) = 0 := by decide
    fin_cases i
    · rfl
    · change v 1 + v 0 * v 2 + v 0 * v 2 + v 0 * (v 2 + 1) = v 1 + v 0
      linear_combination (v 0 * v 2) * h3
    · change v 2 + 1 + 1 + 1 = v 2
      linear_combination h3

/-- Lemma A.2 (`lem:constructCX`): `{X, CX, CCX, H}` and `{X, CCX, H}` are equivalent up to a
single borrowed ancilla. -/
theorem lem_constructCX :
    GateSetEquivBorrowed 1 cxToffoliHadamardGateSet toffoliHadamardGateSet := by
  constructor
  · intro p hp
    rw [mem_cxToffoliHadamardGateSet_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact representsBorrowed_of_mem (by simp [mem_toffoliHadamardGateSet_iff]) 1
    · exact representsBorrowed_iff.mpr
        ⟨cxOverToffoliCircuit, cxOverToffoliCircuit_spec.1, cxOverToffoliCircuit_spec.2⟩
    · exact representsBorrowed_of_mem (by simp [mem_toffoliHadamardGateSet_iff]) 1
    · exact representsBorrowed_of_mem (by simp [mem_toffoliHadamardGateSet_iff]) 1
  · intro p hp
    rw [mem_toffoliHadamardGateSet_iff] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact representsBorrowed_of_mem (by simp [mem_cxToffoliHadamardGateSet_iff]) 1

/-- Explicit 7-gate circuit over `{X, CX, CCX}` (`⊆ G_1`) representing `C_{|0⟩} X` with 1 borrowed
ancilla (`prop:construct-czerox`). -/
def c0xOverG1Circuit : QutritCircuit (2 + 1) :=
  let w1 : Fin 1 ↪ Fin 3 := wire1 (1 : Fin 3)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w021 : Fin 3 ↪ Fin 3 := wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)
  [⟨1, gateX, w1⟩, ⟨3, gateCCX, w021⟩, ⟨3, gateCCX, w021⟩,
   ⟨2, gateCX, w02⟩, ⟨3, gateCCX, w021⟩, ⟨2, gateCX, w02⟩, ⟨2, gateCX, w02⟩]

/-- `c0xOverG1Circuit` is over `{X, CX, CCX, H}` (and hence `G_k`), has length 7, and represents
`gateC0X` with 1 borrowed ancilla. -/
theorem c0xOverG1Circuit_spec :
    QutritCircuit.IsOver cxToffoliHadamardGateSet c0xOverG1Circuit ∧
    CircuitRepresentsBorrowed c0xOverG1Circuit
      (ofTritMatrix (gateC0X : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ)) ∧
    c0xOverG1Circuit.length = 7 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [QutritCircuit.isOver_iff]
    intro g hg
    simp only [c0xOverG1Circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [PlacedQutritGate.isOver_iff] <;> simp [mem_cxToffoliHadamardGateSet_iff]
  · rw [circuitRepresentsBorrowed_iff, toTritMatrix_ofTritMatrix, gateC0X, placeQutrit_permGate]
    let w1 : Fin 1 ↪ Fin 3 := wire1 (1 : Fin 3)
    let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
    let w021 : Fin 3 ↪ Fin 3 := wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)
    let px := liftPerm permX w1
    let pcx := liftPerm permCX w02
    let pccx := liftPerm permCCX w021
    have hmat : QutritCircuit.matrix c0xOverG1Circuit =
        (permGate (px * (pccx * (pccx * (pcx * (pccx * (pcx * pcx)))))) :
          Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ) := by
      simp only [c0xOverG1Circuit, QutritCircuit.matrix_cons, QutritCircuit.matrix_nil,
        PlacedQutritGate.matrix_eq, gateX_eq_permGate, gateCX_eq_permGate, gateCCX_eq_permGate,
        placeQutrit_permGate, Matrix.mul_one]
      simp only [permGate_mul, px, pcx, pccx]; rfl
    rw [hmat]; congr 1; apply congrArg permGate
    ext v i
    have hpx : ∀ u : Fin 3 → ZMod 3, px u = ![u 0, u 1 + 1, u 2] := fun u ↦ by
      ext j; fin_cases j
      · exact liftPerm_not_mem permX w1 u fun a ↦ by fin_cases a; decide
      · exact congrFun (liftPerm_comp permX w1 u) 0
      · exact liftPerm_not_mem permX w1 u fun a ↦ by fin_cases a; decide
    have hpcx : ∀ u : Fin 3 → ZMod 3, pcx u = ![u 0, u 1, u 2 + u 0] := fun u ↦ by
      ext j; fin_cases j
      · exact congrFun (liftPerm_comp permCX w02 u) 0
      · exact liftPerm_not_mem permCX w02 u fun a ↦ by fin_cases a <;> decide
      · exact congrFun (liftPerm_comp permCX w02 u) 1
    have hpccx : ∀ u : Fin 3 → ZMod 3, pccx u = ![u 0, u 1 + u 0 * u 2, u 2] := fun u ↦ by
      ext j; fin_cases j
      · exact congrFun (liftPerm_comp permCCX w021 u) 0
      · exact congrFun (liftPerm_comp permCCX w021 u) 2
      · exact congrFun (liftPerm_comp permCCX w021 u) 1
    have hc0x : liftPerm permC0X (Fin.castAddEmb 1) v =
        ![v 0, v 1 + if v 0 = 0 then 1 else 0, v 2] := by
      ext j; fin_cases j
      · exact congrFun (liftPerm_comp permC0X (Fin.castAddEmb 1) v) 0
      · exact congrFun (liftPerm_comp permC0X (Fin.castAddEmb 1) v) 1
      · exact liftPerm_not_mem permC0X (Fin.castAddEmb 1) v fun a ↦ by fin_cases a <;> decide
    simp only [Equiv.Perm.mul_apply, hpccx, hpcx, hpx, hc0x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h3 : (3 : ZMod 3) = 0 := by decide
    fin_cases i
    · rfl
    · change v 1 + v 0 * (v 2 + v 0 + v 0) + v 0 * (v 2 + v 0 + v 0 + v 0) +
          v 0 * (v 2 + v 0 + v 0 + v 0) + 1 =
        v 1 + if v 0 = 0 then 1 else 0
      have hsq : ∀ a b : ZMod 3,
          a * (b + a + a) + a * (b + a + a + a) + a * (b + a + a + a) + 1 =
            if a = 0 then 1 else 0 := by decide
      linear_combination hsq (v 0) (v 2)
    · change v 2 + v 0 + v 0 + v 0 = v 2
      linear_combination v 0 * h3

/-- Explicit 22-gate circuit over `{X, CCX, H}` representing `C_{|0⟩} X` with 1 borrowed ancilla
(obtained by substituting `cxOverToffoliCircuit` borrowing wire `1` into `c0xOverG1Circuit`). -/
def c0xOverToffoliCircuit : QutritCircuit (2 + 1) :=
  let w1 : Fin 1 ↪ Fin 3 := wire1 (1 : Fin 3)
  let w021 : Fin 3 ↪ Fin 3 := wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)
  let cx02 : QutritCircuit 3 := QutritCircuit.mapWires w021 cxOverToffoliCircuit
  [⟨1, gateX, w1⟩, ⟨3, gateCCX, w021⟩, ⟨3, gateCCX, w021⟩] ++
    cx02 ++ [⟨3, gateCCX, w021⟩] ++ cx02 ++ cx02

/-- Proposition A.3 (`prop:construct-czerox`): `{X, CCX, H}` and `{X, C_{|0⟩} X, H}` are
equivalent up to a single borrowed ancilla. -/
theorem prop_construct_czerox :
    GateSetEquivBorrowed 1 toffoliHadamardGateSet c0xHadamardGateSet := by
  constructor
  · intro p hp
    rw [mem_toffoliHadamardGateSet_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact representsBorrowed_of_mem (by simp [mem_c0xHadamardGateSet_iff]) 1
    · have hsub : classicalRevGateSet ⊆ c0xHadamardGateSet := by
        intro q hq; simp [mem_classicalRevGateSet_iff, mem_c0xHadamardGateSet_iff] at hq ⊢; tauto
      exact ((thm_daryrev_even permCCX sign_permCCX).mono hsub).pad (Nat.zero_le 1)
    · exact representsBorrowed_of_mem (by simp [mem_c0xHadamardGateSet_iff]) 1
  · intro p hp
    rw [mem_c0xHadamardGateSet_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact representsBorrowed_of_mem (by simp [mem_toffoliHadamardGateSet_iff]) 1
    · refine representsBorrowed_iff.mpr ⟨c0xOverToffoliCircuit, ?_, ?_⟩
      · let w021 : Fin 3 ↪ Fin 3 := wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)
        have hcx_over : QutritCircuit.IsOver toffoliHadamardGateSet
            (QutritCircuit.mapWires w021 cxOverToffoliCircuit) :=
          cxOverToffoliCircuit_spec.1.mapWires w021
        have hhead : QutritCircuit.IsOver toffoliHadamardGateSet
            [⟨1, gateX, wire1 (1 : Fin 3)⟩, ⟨3, gateCCX, w021⟩, ⟨3, gateCCX, w021⟩] :=
          QutritCircuit.isOver_iff.mpr fun g hg ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;>
              rw [PlacedQutritGate.isOver_iff] <;> simp [mem_toffoliHadamardGateSet_iff]
        have hmid : QutritCircuit.IsOver toffoliHadamardGateSet [⟨3, gateCCX, w021⟩] :=
          QutritCircuit.isOver_iff.mpr fun g hg ↦ by
            rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
            simp [mem_toffoliHadamardGateSet_iff]
        exact (((hhead.append hcx_over).append hmid).append hcx_over).append hcx_over
      · rw [circuitRepresentsBorrowed_iff]
        let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
        let w021 : Fin 3 ↪ Fin 3 := wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide)
        have hcx02 : QutritCircuit.matrix (QutritCircuit.mapWires w021 cxOverToffoliCircuit) =
            placeQutrit (gateCX : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) w02 := by
          rw [cxOverToffoliCircuit_spec.2.matrix_mapWires w021, toTritMatrix_ofTritMatrix]
          congr 1; ext a; fin_cases a <;> rfl
        have heq : QutritCircuit.matrix c0xOverToffoliCircuit =
            QutritCircuit.matrix c0xOverG1Circuit := by
          dsimp only [c0xOverToffoliCircuit, c0xOverG1Circuit]
          simp only [QutritCircuit.matrix_append, QutritCircuit.matrix_cons,
            QutritCircuit.matrix_nil, PlacedQutritGate.matrix_eq, Matrix.mul_one]
          have hcx02' : QutritCircuit.matrix
              (QutritCircuit.mapWires
                (wire3 (0 : Fin 3) 2 1 (by decide) (by decide) (by decide))
                cxOverToffoliCircuit) =
              placeQutrit (gateCX : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) w02 := hcx02
          rw [hcx02']
          simp only [w02, Matrix.mul_assoc]
        rw [heq]
        exact circuitRepresentsBorrowed_iff.mp c0xOverG1Circuit_spec.2.1
    · exact representsBorrowed_of_mem (by simp [mem_toffoliHadamardGateSet_iff]) 1

/-- Length-bounded simulation of `classicalRevGateSet = {X, C_{|0⟩} X}` over
`cliffordCyclotomicGateSet k` (`k ≥ 1`) with 1 borrowed ancilla and blowup factor `≤ 7`. -/
theorem classicalRev_sim_cliffordCyclotomic_bound (k : ℕ) :
    ∀ p ∈ classicalRevGateSet,
      ∃ C : QutritCircuit (p.1 + 1),
        QutritCircuit.IsOver (cliffordCyclotomicGateSet k) C ∧
        CircuitRepresentsBorrowed C
          (ofTritMatrix (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ)) ∧
        C.length ≤ 7 := by
  have hsub : cxToffoliHadamardGateSet ⊆ cliffordCyclotomicGateSet k := by
    intro q hq
    simp [mem_cxToffoliHadamardGateSet_iff, mem_cliffordCyclotomicGateSet_iff] at hq ⊢; tauto
  intro p hp
  rw [mem_classicalRevGateSet_iff] at hp
  rcases hp with rfl | rfl
  · refine ⟨[⟨1, gateX, Fin.castAddEmb 1⟩],
      QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.mem_singleton.mp hg, PlacedQutritGate.isOver_iff]
        simp [mem_cliffordCyclotomicGateSet_iff],
      circuitRepresentsBorrowed_iff.mpr (by
        rw [QutritCircuit.matrix_singleton, PlacedQutritGate.matrix_eq,
          toTritMatrix_ofTritMatrix]),
      by decide⟩
  · exact ⟨c0xOverG1Circuit, c0xOverG1Circuit_spec.1.mono hsub,
      c0xOverG1Circuit_spec.2.1, by rw [c0xOverG1Circuit_spec.2.2]⟩

/-! ### `lem:sgate`, `lem:ZCX-CliffT`, and `prop:kgeq2equiv` -/

/-- Lemma A.5 (`lem:sgate`): `S = T_2^2 * H^2 * T_2^8 * H^2` (exact identity over `{H, T_2}`). -/
theorem lem_sgate : gateS = gateT 2 ^ 2 * gateH ^ 2 * gateT 2 ^ 8 * gateH ^ 2 := by
  apply Subtype.ext
  have hcast : ∀ (U : QutritGate 1) (m : ℕ),
      ((U ^ m : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
        (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) ^ m := fun U m ↦
    SubmonoidClass.coe_pow U m
  change (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
    ((gateT 2 ^ 2 : QutritGate 1) : Matrix _ _ ℂ) *
    ((gateH ^ 2 : QutritGate 1) : Matrix _ _ ℂ) *
    ((gateT 2 ^ 8 : QutritGate 1) : Matrix _ _ ℂ) *
    ((gateH ^ 2 : QutritGate 1) : Matrix _ _ ℂ)
  rw [hcast gateH 2, gateH_sq]
  have hneg : ∀ (A B : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ),
      A * -(gateP12 : Matrix _ _ ℂ) * B * -(gateP12 : Matrix _ _ ℂ) =
        A * ((gateP12 : Matrix _ _ ℂ) * B * (gateP12 : Matrix _ _ ℂ)) := fun A B ↦ by
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [hneg]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (permP12 y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (permP12 x)]
      · simp only [gateS_apply, gateT_pow_apply, gateP12_eq_permGate, permGate_apply, ↓reduceIte,
          mul_one]
        by_cases hxy : x = y
        · subst hxy
          have h9 : omega 2 ^ 9 = 1 := by simpa using omega_pow_three_pow 2
          have h3 : omega 2 ^ 3 = omega 1 := omega_pow_three (by decide : 2 ≤ 2)
          have hpow : ∀ k : ℕ, omega 2 ^ k = omega 2 ^ (k % 9) := fun k ↦ by
            conv_lhs => rw [← Nat.div_add_mod k 9, pow_add, pow_mul, h9, one_pow, one_mul]
          have hv : ∀ a : ZMod 3,
              (if a = 2 then omega 1 else 1) =
                (omega 2 ^ a.val) ^ 2 * (omega 2 ^ (-a).val) ^ 8 := by
            intro a
            rw [← pow_mul, ← pow_mul, ← pow_add, hpow]
            rcases zmod3_cases a with rfl | rfl | rfl
            · simp only [show (0 : ZMod 3) ≠ 2 by decide, ↓reduceIte, ZMod.val_zero]
              norm_num [show (-(0 : ZMod 3)).val = 0 by decide]
            · simp only [show (1 : ZMod 3) ≠ 2 by decide, ↓reduceIte, ZMod.val_one]
              norm_num [show (-(1 : ZMod 3)).val = 2 by decide]
            · simp only [↓reduceIte]
              rw [show (2 : ZMod 3).val = 2 by decide, show (-(2 : ZMod 3)).val = 1 by decide]
              norm_num; exact h3.symm
          have hself : permP12 (permP12 x) = x := by ext i; fin_cases i; simp [permP12_apply]
          rw [hself]
          simp only [↓reduceIte, one_mul]
          exact hv (x 0)
        · have hne : permP12 x ≠ permP12 y := fun h ↦ hxy (permP12.injective h)
          simp [hxy, hne]
      · intro z _ hz
        have hne : permP12 z ≠ x := fun h ↦
          hz (by rw [← h]; ext i; fin_cases i; simp [permP12_apply])
        simp [gateP12_eq_permGate, permGate_apply, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; simp [gateP12_eq_permGate, permGate_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [gateT_pow_apply, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `T_k ^ (3 ^ (k - 2)) = T_2` for `k ≥ 2`. -/
theorem gateT_pow_eq_gateT_two {k : ℕ} (hk : 2 ≤ k) :
    gateT k ^ (3 ^ (k - 2)) = gateT 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ', pow_mul,
      gateT_pow_three (by omega), ih]

/-- `gateX = H^3 * T_2^3 * H`. -/
theorem gateX_eq_cliffordT2 : gateX = gateH ^ 3 * gateT 2 ^ 3 * gateH := by
  rw [gateT_pow_three (by decide : 1 ≤ 1), gateT_one_eq_gateZ, ← gateH_mul_gateX_mul_gateH_cube]
  have h4 : gateH ^ 4 = 1 := gateH_pow_four
  have h31 : gateH ^ 3 * gateH = 1 := by rw [← pow_succ, h4]
  calc gateX = 1 * gateX * 1 := by rw [one_mul, mul_one]
    _ = (gateH ^ 3 * gateH) * gateX * (gateH ^ 3 * gateH) := by rw [h31]
    _ = gateH ^ 3 * (gateH * gateX * gateH ^ 3) * gateH := by simp only [mul_assoc]

/-- Lemma A.4 (`lem:ZCX-CliffT`): `C_{|0⟩} X` can be represented by an ancilla-free circuit over
`cliffordTGateSet 2 = {H, S, CX, T_2}`. -/
theorem lem_ZCX_CliffT :
    RepresentsBorrowed (cliffordTGateSet 2) 2 0
      (ofTritMatrix (gateC0X : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ)) := by
  let w0 : Fin 1 ↪ Fin 2 := wire1 (0 : Fin 2)
  let w1 : Fin 1 ↪ Fin 2 := wire1 (1 : Fin 2)
  let w01 : Fin 2 ↪ Fin 2 := wire2 (0 : Fin 2) 1 (by decide)
  let w10 : Fin 2 ↪ Fin 2 := wire2 (1 : Fin 2) 0 (by decide)
  let repGate {k : ℕ} (U : QutritGate k) (w : Fin k ↪ Fin 2) (m : ℕ) : QutritCircuit 2 :=
    List.replicate m ⟨k, U, w⟩
  have hrep_mat : ∀ {k : ℕ} (U : QutritGate k) (w : Fin k ↪ Fin 2) (m : ℕ),
      QutritCircuit.matrix (repGate U w m) =
        placeQutrit ((U ^ m : QutritGate k) : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) w := by
    intro k U w m
    induction m with
    | zero => simp [repGate]
    | succ m ih =>
      dsimp only [repGate] at ih ⊢
      rw [List.replicate_succ, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, ih,
        ← placeQutrit_mul, pow_succ']; rfl
  have hrep_over : ∀ {k : ℕ} {U : QutritGate k} {w : Fin k ↪ Fin 2} {m : ℕ},
      (⟨k, U⟩ : Σ j, QutritGate j) ∈ cliffordTGateSet 2 →
      QutritCircuit.IsOver (cliffordTGateSet 2) (repGate U w m) := fun hU ↦
    QutritCircuit.isOver_iff.mpr fun g hg ↦ by
      rw [List.eq_of_mem_replicate hg, PlacedQutritGate.isOver_iff]; exact hU
  let cX0 : QutritCircuit 2 := repGate gateH w0 3 ++ repGate (gateT 2) w0 3 ++ repGate gateH w0 1
  have hcX0_mat : QutritCircuit.matrix cX0 = placeQutrit (gateX : Matrix _ _ ℂ) w0 := by
    simp only [cX0, QutritCircuit.matrix_append, hrep_mat, pow_one, ← placeQutrit_mul]
    rw [gateX_eq_cliffordT2]; rfl
  have hcX0_over : QutritCircuit.IsOver (cliffordTGateSet 2) cX0 :=
    ((hrep_over (by simp [mem_cliffordTGateSet_iff])).append
      (hrep_over (by simp [mem_cliffordTGateSet_iff]))).append
      (hrep_over (by simp [mem_cliffordTGateSet_iff]))
  let cD : QutritCircuit 2 :=
    repGate (gateT 2) w0 7 ++
    (cX0 ++ cX0) ++ repGate (gateT 2) w0 8 ++ cX0 ++
    repGate (gateT 2) w1 1 ++
    repGate gateCX w01 2 ++ repGate (gateT 2) w1 1 ++ repGate gateCX w01 1 ++
    repGate gateCX w10 1 ++ (cX0 ++ cX0) ++ repGate (gateT 2) w0 1 ++
      cX0 ++ repGate (gateT 2) w0 1 ++ repGate gateCX w10 2
  have hcD_over : QutritCircuit.IsOver (cliffordTGateSet 2) cD := by
    have hT : ∀ w m, QutritCircuit.IsOver (cliffordTGateSet 2) (repGate (gateT 2) w m) :=
      fun _ _ ↦ hrep_over (by simp [mem_cliffordTGateSet_iff])
    have hCX : ∀ w m, QutritCircuit.IsOver (cliffordTGateSet 2) (repGate gateCX w m) :=
      fun _ _ ↦ hrep_over (by simp [mem_cliffordTGateSet_iff])
    exact (((((((((((((hT w0 7).append (hcX0_over.append hcX0_over)).append
      (hT w0 8)).append hcX0_over).append (hT w1 1)).append (hCX w01 2)).append
      (hT w1 1)).append (hCX w01 1)).append (hCX w10 1)).append
      (hcX0_over.append hcX0_over)).append (hT w0 1)).append hcX0_over).append
      (hT w0 1)).append (hCX w10 2)
  have hdiag_place : ∀ (w : Fin 1 ↪ Fin 2) (m : ℕ),
      placeQutrit ((gateT 2 ^ m : QutritGate 1) : Matrix _ _ ℂ) w =
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (m * (x (w 0)).val)) := by
    intro w m
    ext x y
    rw [placeQutrit_apply, gateT_pow_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [implies_true, ↓reduceIte, Function.comp_apply, ← pow_mul, mul_comm]
    · simp only [hxy, ↓reduceIte]
      split_ifs with hrest hcomp
      · exfalso; apply hxy; ext i
        by_cases hi : i = w 0
        · subst hi; exact congrFun hcomp 0
        · exact hrest i fun a ↦ by fin_cases a; exact Ne.symm hi
      · rfl
      · rfl
  have hperm_conj_diag : ∀ (σ : Equiv.Perm (Fin 2 → ZMod 3)) (d : (Fin 2 → ZMod 3) → ℂ),
      (permGate σ⁻¹ : Matrix _ _ ℂ) * Matrix.diagonal d * (permGate σ : Matrix _ _ ℂ) =
        Matrix.diagonal (fun x ↦ d (σ x)) := fun σ d ↦ by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
      · simp only [permGate_apply, Matrix.diagonal_apply, ↓reduceIte, mul_one]
        by_cases hxy : x = y
        · subst hxy
          rw [perm_inv_apply_self]
          simp only [↓reduceIte, one_mul]
        · have hne : x ≠ σ⁻¹ (σ y) := by rw [perm_inv_apply_self]; exact hxy
          simp [hxy]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; simp [permGate_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  let pX0 : Equiv.Perm (Fin 2 → ZMod 3) := liftPerm permX w0
  let pCX01 : Equiv.Perm (Fin 2 → ZMod 3) := liftPerm permCX w01
  let pCX10 : Equiv.Perm (Fin 2 → ZMod 3) := liftPerm permCX w10
  have hpX0_inv : pX0 * pX0 = pX0⁻¹ := by
    symm; apply inv_eq_of_mul_eq_one_right
    rw [← liftPerm_mul, ← liftPerm_mul]
    have : permX * (permX * permX) = 1 := by
      rw [← sq, ← pow_succ']
      exact permGate_injective
        (by rw [← permGate_pow, ← gateX_eq_permGate, gateX_pow_three, permGate_one])
    rw [this, liftPerm_one]
  have hpCX01_inv : pCX01 * pCX01 = pCX01⁻¹ := by
    symm; apply inv_eq_of_mul_eq_one_right
    rw [← liftPerm_mul, ← liftPerm_mul]
    have : permCX * (permCX * permCX) = 1 := by
      rw [← sq, ← pow_succ']
      exact permGate_injective
        (by rw [← permGate_pow, ← gateCX_eq_permGate, gateCX_pow_three, permGate_one])
    rw [this, liftPerm_one]
  have hpCX10_inv : pCX10 * pCX10 = pCX10⁻¹ := by
    symm; apply inv_eq_of_mul_eq_one_right
    rw [← liftPerm_mul, ← liftPerm_mul]
    have : permCX * (permCX * permCX) = 1 := by
      rw [← sq, ← pow_succ']
      exact permGate_injective
        (by rw [← permGate_pow, ← gateCX_eq_permGate, gateCX_pow_three, permGate_one])
    rw [this, liftPerm_one]
  have hpX0_eval : ∀ x : Fin 2 → ZMod 3, pX0 x = ![x 0 + 1, x 1] := fun x ↦ by
    ext i; fin_cases i
    · exact congrFun (liftPerm_comp permX w0 x) 0
    · exact liftPerm_not_mem permX w0 x fun a ↦ by fin_cases a; decide
  have hpCX01_eval : ∀ x : Fin 2 → ZMod 3, pCX01 x = ![x 0, x 1 + x 0] := fun x ↦ by
    ext i; fin_cases i
    · exact congrFun (liftPerm_comp permCX w01 x) 0
    · exact congrFun (liftPerm_comp permCX w01 x) 1
  have hpCX10_inv_eval : ∀ x : Fin 2 → ZMod 3, pCX10⁻¹ x = ![x 0 - x 1, x 1] := fun x ↦
    Equiv.Perm.inv_eq_iff_eq.mpr (by
      ext i; fin_cases i
      · have h1 := congrFun (liftPerm_comp permCX w10 ![x 0 - x 1, x 1]) 1
        change pCX10 ![x 0 - x 1, x 1] 0 = (x 0 - x 1) + x 1 at h1
        change x 0 = pCX10 ![x 0 - x 1, x 1] 0
        rw [h1, sub_add_cancel]
      · have h1 := congrFun (liftPerm_comp permCX w10 ![x 0 - x 1, x 1]) 0
        change pCX10 ![x 0 - x 1, x 1] 1 = x 1 at h1
        change x 1 = pCX10 ![x 0 - x 1, x 1] 1
        exact h1.symm)
  have hD_mat : QutritCircuit.matrix cD =
      Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦
        if x 0 = 0 then omega 1 ^ (x 1).val else 1) := by
    have hX0_m : placeQutrit (gateX : Matrix _ _ ℂ) w0 = (permGate pX0 : Matrix _ _ ℂ) :=
      placeQutrit_permGate permX w0
    have hX02_m : (permGate pX0 : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) *
        (permGate pX0 : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) =
        (permGate pX0⁻¹ : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) := by
      change ((permGate pX0 * permGate pX0 : QutritGate 2) :
        Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) = _
      rw [← permGate_mul, hpX0_inv]
    have hCX01_1 : placeQutrit ((gateCX ^ 1 : QutritGate 2) : Matrix _ _ ℂ) w01 =
        (permGate pCX01 : Matrix _ _ ℂ) := by
      rw [pow_one]; exact placeQutrit_permGate permCX w01
    have hCX01_2 : placeQutrit ((gateCX ^ 2 : QutritGate 2) : Matrix _ _ ℂ) w01 =
        (permGate pCX01⁻¹ : Matrix _ _ ℂ) := by
      rw [sq, gateCX_eq_permGate, ← permGate_mul, placeQutrit_permGate, liftPerm_mul, hpCX01_inv]
    have hCX10_1 : placeQutrit ((gateCX ^ 1 : QutritGate 2) : Matrix _ _ ℂ) w10 =
        (permGate pCX10 : Matrix _ _ ℂ) := by
      rw [pow_one]; exact placeQutrit_permGate permCX w10
    have hCX10_2 : placeQutrit ((gateCX ^ 2 : QutritGate 2) : Matrix _ _ ℂ) w10 =
        (permGate pCX10⁻¹ : Matrix _ _ ℂ) := by
      rw [sq, gateCX_eq_permGate, ← permGate_mul, placeQutrit_permGate, liftPerm_mul, hpCX10_inv]
    have hblk2 : (permGate pX0⁻¹ : Matrix _ _ ℂ) *
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (8 * (x (w0 0)).val)) *
        (permGate pX0 : Matrix _ _ ℂ) =
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (8 * (x 0 + 1).val)) := by
      rw [hperm_conj_diag]; congr 1; ext x
      change omega 2 ^ (8 * (pX0 x 0).val) = _; rw [hpX0_eval]; rfl
    have hblk4 : (permGate pCX01⁻¹ : Matrix _ _ ℂ) *
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w1 0)).val)) *
        (permGate pCX01 : Matrix _ _ ℂ) =
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x 1 + x 0).val)) := by
      rw [hperm_conj_diag]; congr 1; ext x
      change omega 2 ^ (1 * (pCX01 x 1).val) = _; rw [hpCX01_eval]; rfl
    have hblk5a : (permGate pX0⁻¹ : Matrix _ _ ℂ) *
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w0 0)).val)) *
        (permGate pX0 : Matrix _ _ ℂ) =
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x 0 + 1).val)) := by
      rw [hperm_conj_diag]; congr 1; ext x
      change omega 2 ^ (1 * (pX0 x 0).val) = _; rw [hpX0_eval]; rfl
    have hblk5 : (permGate pCX10 : Matrix _ _ ℂ) *
        (Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x 0 + 1).val)) *
         Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w0 0)).val))) *
        (permGate pCX10⁻¹ : Matrix _ _ ℂ) =
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦
          omega 2 ^ (1 * (x 0 - x 1 + 1).val) * omega 2 ^ (1 * (x 0 - x 1).val)) := by
      rw [Matrix.diagonal_mul_diagonal]
      have hconj := hperm_conj_diag pCX10⁻¹
        (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x 0 + 1).val) * omega 2 ^ (1 * (x (w0 0)).val))
      rw [inv_inv] at hconj
      rw [hconj]; congr 1; ext x
      change omega 2 ^ (1 * (pCX10⁻¹ x 0 + 1).val) * omega 2 ^ (1 * (pCX10⁻¹ x 0).val) = _
      rw [hpCX10_inv_eval]; rfl
    simp only [cD, QutritCircuit.matrix_append, hrep_mat, hcX0_mat, hdiag_place, hX0_m, hX02_m,
      hCX01_1, hCX01_2, hCX10_1, hCX10_2]
    have hreassoc :
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (7 * (x (w0 0)).val)) *
          (permGate pX0⁻¹ : Matrix _ _ ℂ) *
          Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (8 * (x (w0 0)).val)) *
          (permGate pX0 : Matrix _ _ ℂ) *
          Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w1 0)).val)) *
          (permGate pCX01⁻¹ : Matrix _ _ ℂ) *
          Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w1 0)).val)) *
          (permGate pCX01 : Matrix _ _ ℂ) *
          (permGate pCX10 : Matrix _ _ ℂ) *
          (permGate pX0⁻¹ : Matrix _ _ ℂ) *
          Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w0 0)).val)) *
          (permGate pX0 : Matrix _ _ ℂ) *
          Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w0 0)).val)) *
          (permGate pCX10⁻¹ : Matrix _ _ ℂ) =
        Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (7 * (x (w0 0)).val)) *
          ((permGate pX0⁻¹ : Matrix _ _ ℂ) *
            Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (8 * (x (w0 0)).val)) *
            (permGate pX0 : Matrix _ _ ℂ)) *
          Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w1 0)).val)) *
          ((permGate pCX01⁻¹ : Matrix _ _ ℂ) *
            Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w1 0)).val)) *
            (permGate pCX01 : Matrix _ _ ℂ)) *
          ((permGate pCX10 : Matrix _ _ ℂ) *
            (((permGate pX0⁻¹ : Matrix _ _ ℂ) *
              Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w0 0)).val)) *
              (permGate pX0 : Matrix _ _ ℂ)) *
              Matrix.diagonal (fun x : Fin 2 → ZMod 3 ↦ omega 2 ^ (1 * (x (w0 0)).val))) *
            (permGate pCX10⁻¹ : Matrix _ _ ℂ)) := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, hblk2, hblk4, hblk5a, hblk5]
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1; ext x
    have h9 : omega 2 ^ 9 = 1 := by simpa using omega_pow_three_pow 2
    have h3 : omega 2 ^ 3 = omega 1 := omega_pow_three (by decide : 2 ≤ 2)
    have hpow : ∀ m : ℕ, omega 2 ^ m = omega 2 ^ (m % 9) := fun m ↦ by
      conv_lhs => rw [← Nat.div_add_mod m 9, pow_add, pow_mul, h9, one_pow, one_mul]
    simp only [w0, w1, wire1_apply, ← pow_add, one_mul]
    rw [hpow]
    have hmod : ∀ a b : ZMod 3,
        (7 * a.val + 8 * (a + 1).val + b.val + (b + a).val +
          ((a - b + 1).val + (a - b).val)) % 9 =
          if a = 0 then 3 * b.val else 0 := by decide
    change omega 2 ^ ((7 * (x 0).val + 8 * (x 0 + 1).val + (x 1).val + (x 1 + x 0).val +
        ((x 0 - x 1 + 1).val + (x 0 - x 1).val)) % 9) = _
    rw [hmod (x 0) (x 1)]
    split_ifs
    · rw [pow_mul, h3]
    · rw [pow_zero]
  let cFinal : QutritCircuit 2 := repGate gateH w1 3 ++ cD ++ repGate gateH w1 1
  have hcFinal_over : QutritCircuit.IsOver (cliffordTGateSet 2) cFinal :=
    ((hrep_over (by simp [mem_cliffordTGateSet_iff])).append hcD_over).append
      (hrep_over (by simp [mem_cliffordTGateSet_iff]))
  refine representsBorrowed_iff.mpr ⟨cFinal, hcFinal_over, circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  have h1 : placeQutrit (gateC0X : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) (Fin.castAddEmb 0) =
      (gateC0X : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) := by
    ext x y; rw [placeQutrit_apply]
    have htriv : ∀ i : Fin 2, (∀ a : Fin 2, Fin.castAddEmb 0 a ≠ i) → x i = y i :=
      fun i hi ↦ absurd rfl (hi i)
    split_ifs with hr
    · rfl
    · exact absurd htriv hr
  rw [h1]
  simp only [cFinal, QutritCircuit.matrix_append, hrep_mat, hD_mat, pow_one]
  apply Matrix.ext; intro (x : Fin 2 → ZMod 3) (y : Fin 2 → ZMod 3)
  have hX_from_Z : ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
    have h := congrArg Subtype.val gateX_eq_cliffordT2
    rw [gateT_pow_three (by decide : 1 ≤ 1), gateT_one_eq_gateZ] at h
    exact h.symm
  have hH_inv : ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1 := by
    have := congrArg Subtype.val gateH_pow_four
    rw [pow_succ] at this; exact this
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  have hsum1 : ∀ z : Fin 2 → ZMod 3,
      (∑ u : Fin 2 → ZMod 3,
        placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) w1 x u *
        Matrix.diagonal
          (fun v : Fin 2 → ZMod 3 ↦ if v 0 = 0 then omega 1 ^ (v 1).val else 1) u z) *
      placeQutrit (gateH : Matrix _ _ ℂ) w1 z y =
      placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) w1 x z *
        (if z 0 = 0 then omega 1 ^ (z 1).val else 1) *
        placeQutrit (gateH : Matrix _ _ ℂ) w1 z y := fun z ↦ by
    rw [Finset.sum_eq_single z]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum1]
  by_cases hxy0 : x 0 = y 0
  · have hsum_z : (∑ z : Fin 2 → ZMod 3,
        placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) w1 x z *
          (if z 0 = 0 then omega 1 ^ (z 1).val else 1) *
          placeQutrit (gateH : Matrix _ _ ℂ) w1 z y) =
        ∑ t : Fin 1 → ZMod 3,
          ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) (x ∘ w1) t *
          (if x 0 = 0 then omega 1 ^ (t 0).val else 1) *
          (gateH : Matrix _ _ ℂ) t (y ∘ w1) := by
      let emb : (Fin 1 → ZMod 3) → (Fin 2 → ZMod 3) := fun t ↦ ![x 0, t 0]
      have hinj : Function.Injective emb := fun t₁ t₂ h ↦ by
        ext i; fin_cases i; exact congrFun h 1
      have hsub : (∑ z : Fin 2 → ZMod 3,
          placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) w1 x z *
            (if z 0 = 0 then omega 1 ^ (z 1).val else 1) *
            placeQutrit (gateH : Matrix _ _ ℂ) w1 z y) =
          ∑ z ∈ Finset.univ.image emb,
            placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) w1 x z *
              (if z 0 = 0 then omega 1 ^ (z 1).val else 1) *
              placeQutrit (gateH : Matrix _ _ ℂ) w1 z y := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
        have hne : x 0 ≠ z 0 := fun h ↦
          hz (Finset.mem_image.mpr ⟨fun _ ↦ z 1, Finset.mem_univ _, by
            ext i; fin_cases i
            · exact h
            · rfl⟩)
        rw [placeQutrit_apply]
        have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) → x i = z i := fun h ↦
          hne (h 0 fun a ↦ by fin_cases a; decide)
        simp only [hnot, ↓reduceIte, zero_mul]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hr1 : ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) → x i = emb t i := fun i hi ↦ by
        fin_cases i
        · rfl
        · exact absurd rfl (hi 0)
      have hr2 : ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) → emb t i = y i := fun i hi ↦ by
        fin_cases i
        · exact hxy0
        · exact absurd rfl (hi 0)
      have hcomp : emb t ∘ w1 = t := by ext i; fin_cases i; rfl
      have hA : placeQutrit
            ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
            w1 x (emb t) =
          ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
            (x ∘ w1) t := by
        rw [placeQutrit_apply]; split_ifs; rw [hcomp]
      have hB : placeQutrit (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) w1 (emb t) y =
          (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) t (y ∘ w1) := by
        rw [placeQutrit_apply]; split_ifs; rw [hcomp]
      rw [hA, hB]
      simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h : x 0 = 0 <;> simp [h]
    rw [hsum_z]
    by_cases hx0 : x 0 = 0
    · simp only [hx0, ↓reduceIte]
      have hL : (∑ t : Fin 1 → ZMod 3,
          ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (x ∘ w1) t *
          omega 1 ^ (t 0).val *
          (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) t (y ∘ w1)) =
          (((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
            (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) (x ∘ w1) (y ∘ w1) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply, Finset.sum_eq_single t]
        · simp [gateZ_apply]
        · intro u _ hu; simp [gateZ_apply, hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hX_from_Z, gateX_eq_permGate, gateC0X_eq_permGate, permGate_apply, permGate_apply]
      have hiff : (x ∘ w1 = permX (y ∘ w1)) ↔ x = permC0X y := by
        constructor
        · intro h; ext i; fin_cases i
          · exact hxy0
          · have h1 := congrFun h 0
            change x 1 = y 1 + 1 at h1
            change x 1 = y 1 + if y 0 = 0 then 1 else 0
            rw [← hxy0, hx0]; simp only [↓reduceIte]; exact h1
        · intro h; ext i; fin_cases i
          have h1 := congrFun h 1
          change x 1 = y 1 + if y 0 = 0 then 1 else 0 at h1
          change x 1 = y 1 + 1
          rw [← hxy0, hx0] at h1; simpa using h1
      simp only [hiff]
    · simp only [hx0, ↓reduceIte, mul_one]
      have hL : (∑ t : Fin 1 → ZMod 3,
          ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (x ∘ w1) t *
          (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) t (y ∘ w1)) =
          (((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ))
            (x ∘ w1) (y ∘ w1) := rfl
      rw [hL, hH_inv, Matrix.one_apply, gateC0X, permGate_apply]
      have hiff : (x ∘ w1 = y ∘ w1) ↔ x = permC0X y := by
        constructor
        · intro h; ext i; fin_cases i
          · exact hxy0
          · have h1 := congrFun h 0
            change x 1 = y 1 at h1
            change x 1 = y 1 + if y 0 = 0 then 1 else 0
            rw [← hxy0]; simp only [hx0, ↓reduceIte, add_zero]; exact h1
        · intro h; ext i; fin_cases i
          have h1 := congrFun h 1
          change x 1 = y 1 + if y 0 = 0 then 1 else 0 at h1
          change x 1 = y 1
          rw [← hxy0] at h1; simpa [hx0] using h1
      simp only [hiff]
  · have hzero : ∀ z : Fin 2 → ZMod 3,
        placeQutrit ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ) w1 x z *
          (if z 0 = 0 then omega 1 ^ (z 1).val else 1) *
          placeQutrit (gateH : Matrix _ _ ℂ) w1 z y = 0 := fun z ↦ by
      by_cases hxz : x 0 = z 0
      · have hzy : z 0 ≠ y 0 := fun h ↦ hxy0 (hxz.trans h)
        rw [placeQutrit_apply (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)]
        have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) → z i = y i := fun h ↦
          hzy (h 0 fun a ↦ by fin_cases a; decide)
        simp only [hnot, ↓reduceIte, mul_zero]
      · rw [placeQutrit_apply
          ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)]
        have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, w1 a ≠ i) → x i = z i := fun h ↦
          hxz (h 0 fun a ↦ by fin_cases a; decide)
        simp only [hnot, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_zero (fun z _ ↦ hzero z), gateC0X, permGate_apply]
    have hne : x ≠ permC0X y := fun h ↦ hxy0 (congrFun h 0)
    simp [hne]

/-- Helper: `gateT 2` is representable over `G` with 0 ancillae whenever `gateT k ∈ G` (`k ≥ 2`). -/
private theorem gateT2_rep_zero {G : GateSet} {k : ℕ} (hk : 2 ≤ k)
    (hTk : (⟨1, gateT k⟩ : Σ m, QutritGate m) ∈ G) :
    RepresentsBorrowed G 1 0
      (ofTritMatrix (gateT 2 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)) := by
  let m := 3 ^ (k - 2)
  refine representsBorrowed_iff.mpr
    ⟨List.replicate m ⟨1, gateT k, Fin.castAddEmb 0⟩,
      QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.eq_of_mem_replicate hg, PlacedQutritGate.isOver_iff]; exact hTk,
      circuitRepresentsBorrowed_iff.mpr ?_⟩
  rw [toTritMatrix_ofTritMatrix]
  have hrep : ∀ r : ℕ,
      QutritCircuit.matrix (List.replicate r ⟨1, gateT k, Fin.castAddEmb 0⟩) =
        placeQutrit ((gateT k ^ r : QutritGate 1) : Matrix _ _ ℂ) (Fin.castAddEmb 0) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, ih,
        ← placeQutrit_mul, pow_succ']; rfl
  rw [hrep m, gateT_pow_eq_gateT_two hk]

/-- Strong (ancilla-free) version of Proposition A.6 (`prop:kgeq2equiv`): for all `k ≥ 2`,
`cliffordCyclotomicGateSet k` and `cliffordTGateSet k` are equivalent with 0 ancillae. -/
theorem prop_kgeq2equiv_zero {k : ℕ} (hk : 2 ≤ k) :
    GateSetEquivBorrowed 0 (cliffordCyclotomicGateSet k) (cliffordTGateSet k) := by
  have hCT2_to_CTk : GateSetSimBorrowed 0 (cliffordTGateSet 2) (cliffordTGateSet k) := by
    intro p hp
    rw [mem_cliffordTGateSet_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
    · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
    · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
    · exact gateT2_rep_zero hk (by simp [mem_cliffordTGateSet_iff])
  have hrep_pow : ∀ {G : GateSet} (U : QutritGate 1) (m : ℕ),
      (⟨1, U⟩ : Σ j, QutritGate j) ∈ G →
      RepresentsBorrowed G 1 0 (ofTritMatrix ((U ^ m : QutritGate 1) : Matrix _ _ ℂ)) := by
    intro G U m hU
    refine representsBorrowed_iff.mpr
      ⟨List.replicate m ⟨1, U, Fin.castAddEmb 0⟩,
        QutritCircuit.isOver_iff.mpr fun g hg ↦ by
          rw [List.eq_of_mem_replicate hg, PlacedQutritGate.isOver_iff]; exact hU,
        circuitRepresentsBorrowed_iff.mpr ?_⟩
    rw [toTritMatrix_ofTritMatrix]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, QutritCircuit.matrix_cons, PlacedQutritGate.matrix_eq, ih,
        ← placeQutrit_mul, pow_succ']; rfl
  have hrep_mul : ∀ {G : GateSet} {n : ℕ} {U V : QutritGate n},
      RepresentsBorrowed G n 0 (ofTritMatrix (U : Matrix _ _ ℂ)) →
      RepresentsBorrowed G n 0 (ofTritMatrix (V : Matrix _ _ ℂ)) →
      RepresentsBorrowed G n 0 (ofTritMatrix ((U * V : QutritGate n) : Matrix _ _ ℂ)) := by
    intro G n U V hU hV
    obtain ⟨Cu, hCu_o, hCu_r⟩ := representsBorrowed_iff.mp hU
    obtain ⟨Cv, hCv_o, hCv_r⟩ := representsBorrowed_iff.mp hV
    refine representsBorrowed_iff.mpr ⟨Cu ++ Cv, hCu_o.append hCv_o, ?_⟩
    have := hCu_r.mul hCv_r
    rwa [← ofTritMatrix_mul] at this
  constructor
  · intro p hp
    rw [mem_cliffordCyclotomicGateSet_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · have hH : RepresentsBorrowed (cliffordTGateSet k) 1 0
          (ofTritMatrix (gateH : Matrix _ _ ℂ)) :=
        representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
      have hH3 : RepresentsBorrowed (cliffordTGateSet k) 1 0
          (ofTritMatrix ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ)) :=
        hrep_pow gateH 3 (by simp [mem_cliffordTGateSet_iff])
      have hT2 : RepresentsBorrowed (cliffordTGateSet k) 1 0
          (ofTritMatrix (gateT 2 : Matrix _ _ ℂ)) :=
        gateT2_rep_zero hk (by simp [mem_cliffordTGateSet_iff])
      have hT2_3 : RepresentsBorrowed (cliffordTGateSet k) 1 0
          (ofTritMatrix ((gateT 2 ^ 3 : QutritGate 1) : Matrix _ _ ℂ)) := by
        rw [show gateT 2 ^ 3 = gateT 2 * gateT 2 * gateT 2 by rw [pow_succ, sq]]
        exact hrep_mul (hrep_mul hT2 hT2) hT2
      rw [gateX_eq_cliffordT2]
      exact hrep_mul (hrep_mul hH3 hT2_3) hH
    · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
    · have hX_CT2 : RepresentsBorrowed (cliffordTGateSet 2) 1 0
          (ofTritMatrix (gateX : Matrix _ _ ℂ)) := by
        have hH : RepresentsBorrowed (cliffordTGateSet 2) 1 0
            (ofTritMatrix (gateH : Matrix _ _ ℂ)) :=
          representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
        have hH3 : RepresentsBorrowed (cliffordTGateSet 2) 1 0
            (ofTritMatrix ((gateH ^ 3 : QutritGate 1) : Matrix _ _ ℂ)) :=
          hrep_pow gateH 3 (by simp [mem_cliffordTGateSet_iff])
        have hT3 : RepresentsBorrowed (cliffordTGateSet 2) 1 0
            (ofTritMatrix ((gateT 2 ^ 3 : QutritGate 1) : Matrix _ _ ℂ)) :=
          hrep_pow (gateT 2) 3 (by simp [mem_cliffordTGateSet_iff])
        rw [gateX_eq_cliffordT2]
        exact hrep_mul (hrep_mul hH3 hT3) hH
      have hrev_CT2 : GateSetSimBorrowed 0 classicalRevGateSet (cliffordTGateSet 2) := by
        intro q hq
        rw [mem_classicalRevGateSet_iff] at hq
        rcases hq with rfl | rfl
        · exact hX_CT2
        · exact lem_ZCX_CliffT
      obtain ⟨C1, hC1_o, hC1_r⟩ := representsBorrowed_iff.mp (thm_daryrev_even permCCX sign_permCCX)
      have hCCX_CT2 : RepresentsBorrowed (cliffordTGateSet 2) 3 0
          (ofTritMatrix (gateCCX : Matrix _ _ ℂ)) := by
        have hcomp := compile_circuit_borrowed hrev_CT2 C1 hC1_o
        have hm := circuitRepresentsBorrowed_iff.mp hC1_r
        rw [toTritMatrix_ofTritMatrix, placeQutrit_permGate] at hm
        have h1 : liftPerm permCCX (Fin.castAddEmb 0) = permCCX := by
          ext x i; exact congrFun (liftPerm_comp permCCX (Fin.castAddEmb 0) x) i
        rw [h1] at hm
        rwa [hm] at hcomp
      obtain ⟨C2, hC2_o, hC2_r⟩ := representsBorrowed_iff.mp hCCX_CT2
      have hcomp := compile_circuit_borrowed hCT2_to_CTk C2 hC2_o
      have hm := circuitRepresentsBorrowed_iff.mp hC2_r
      rw [toTritMatrix_ofTritMatrix, gateCCX_eq_permGate, placeQutrit_permGate] at hm
      have h1 : liftPerm permCCX (Fin.castAddEmb 0) = permCCX := by
        ext x i; exact congrFun (liftPerm_comp permCCX (Fin.castAddEmb 0) x) i
      rw [h1] at hm
      rwa [hm] at hcomp
    · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
    · exact representsBorrowed_of_mem (by simp [mem_cliffordTGateSet_iff]) 0
  · intro p hp
    rw [mem_cliffordTGateSet_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact representsBorrowed_of_mem (by simp [mem_cliffordCyclotomicGateSet_iff]) 0
    · have hH2 : RepresentsBorrowed (cliffordCyclotomicGateSet k) 1 0
          (ofTritMatrix ((gateH ^ 2 : QutritGate 1) : Matrix _ _ ℂ)) :=
        hrep_pow gateH 2 (by simp [mem_cliffordCyclotomicGateSet_iff])
      have hT2 : RepresentsBorrowed (cliffordCyclotomicGateSet k) 1 0
          (ofTritMatrix (gateT 2 : Matrix _ _ ℂ)) :=
        gateT2_rep_zero hk (by simp [mem_cliffordCyclotomicGateSet_iff])
      have hT2_2 : RepresentsBorrowed (cliffordCyclotomicGateSet k) 1 0
          (ofTritMatrix ((gateT 2 ^ 2 : QutritGate 1) : Matrix _ _ ℂ)) := by
        rw [sq]; exact hrep_mul hT2 hT2
      have hT2_4 : RepresentsBorrowed (cliffordCyclotomicGateSet k) 1 0
          (ofTritMatrix ((gateT 2 ^ 4 : QutritGate 1) : Matrix _ _ ℂ)) := by
        rw [show gateT 2 ^ 4 = gateT 2 ^ 2 * gateT 2 ^ 2 by rw [← pow_add]]
        exact hrep_mul hT2_2 hT2_2
      have hT2_8 : RepresentsBorrowed (cliffordCyclotomicGateSet k) 1 0
          (ofTritMatrix ((gateT 2 ^ 8 : QutritGate 1) : Matrix _ _ ℂ)) := by
        rw [show gateT 2 ^ 8 = gateT 2 ^ 4 * gateT 2 ^ 4 by rw [← pow_add]]
        exact hrep_mul hT2_4 hT2_4
      rw [lem_sgate]
      exact hrep_mul (hrep_mul (hrep_mul hT2_2 hH2) hT2_8) hH2
    · exact representsBorrowed_of_mem (by simp [mem_cliffordCyclotomicGateSet_iff]) 0
    · exact representsBorrowed_of_mem (by simp [mem_cliffordCyclotomicGateSet_iff]) 0

/-- Proposition A.6 (`prop:kgeq2equiv`): when `k ≥ 2`, the Clifford-cyclotomic gate set `G_k` is
equivalent to the Clifford+`T_k` gate set up to a single borrowed ancilla. -/
theorem prop_kgeq2equiv {k : ℕ} (hk : 2 ≤ k) :
    GateSetEquivBorrowed 1 (cliffordCyclotomicGateSet k) (cliffordTGateSet k) :=
  ⟨fun p hp ↦ ((prop_kgeq2equiv_zero hk).1 p hp).pad (Nat.zero_le 1),
   fun p hp ↦ ((prop_kgeq2equiv_zero hk).2 p hp).pad (Nat.zero_le 1)⟩

end

end Papers.arxiv_2405_08136
