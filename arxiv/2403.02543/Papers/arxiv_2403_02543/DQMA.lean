module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.DQMALower
public import Papers.arxiv_2403_02543.DQMASim
public import Papers.arxiv_2403_02543.DQPQPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2403_02543.FlowTheoryRobust
import Papers.arxiv_2403_02543.Juggle
import Papers.arxiv_2403_02543.JuggleCore

/-!
# Headline Theorems `DQMA = NEXP`, `DQP/qpoly = ALL`, and `DQPVerifier` Non-Vacuity

Assembles the main hidden-variable complexity-class theorems of Section 4:

* `Papers.arxiv_2403_02543.thm_dqma_eq_nexp`: `DQMA_std = NEXP encBits`, combining
  `DQMA_subset_NEXP` and `NEXP_subset_DQMA`.
* `Papers.arxiv_2403_02543.thm_dqp_qpoly_eq_all`: `DQPQPoly_std = ALL` (re-exported from
  `DQPQPoly`).
* `Papers.arxiv_2403_02543.dqpVerifier_nonvacuity`: unconditional non-degenerate witness
  inhabiting `DQPVerifier`, `IsValidHiddenVariableTheory`, and `DQMA_std`.

## Main results

* `Papers.arxiv_2403_02543.thm_dqma_eq_nexp`: `DQMA = NEXP`.
* `Papers.arxiv_2403_02543.thm_dqp_qpoly_eq_all`: `DQP/qpoly = ALL`.
* `Papers.arxiv_2403_02543.dqpVerifier_nonvacuity`: non-vacuity witness for `DQPVerifier`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped BigOperators

/-- **Theorem `thm:dqma=nexp`**: `DQMA = NEXP` (with standard completeness `2 / 3` and
soundness `1 / 3`). -/
theorem thm_dqma_eq_nexp : DQMA_std = NEXP encBits :=
  Set.Subset.antisymm DQMA_subset_NEXP NEXP_subset_DQMA

/-- Unconditional non-degenerate witness showing that `IsValidHiddenVariableTheory`,
`DQPVerifier`, and `DQMA_std` are non-vacuously inhabited on a genuine non-trivial language
(`{x | x.getD 0 false = true}`) with a non-zero witness register, non-empty gate list, valid
hidden-variable theory `T_flow`, and separated acceptance probabilities `1` (yes-instance) vs.
`0` (no-instance) under every valid hidden-variable theory `T`. -/
theorem dqpVerifier_nonvacuity :
    (∃ T : HiddenVariableTheory, IsValidHiddenVariableTheory T) ∧
    ∃ V : DQPVerifier,
      V.witnessLength 1 = 1 ∧
      V.gates [true] ≠ [] ∧
      ∀ T : HiddenVariableTheory, IsValidHiddenVariableTheory T →
        (∃ φ : Qubits (V.witnessLength 1), ‖φ‖ = 1 ∧ V.acceptProb T [true] φ = 1) ∧
        (∀ φ : Qubits (V.witnessLength 1), ‖φ‖ = 1 → V.acceptProb T [false] φ = 0) := by
  refine ⟨⟨T_flow, isValidHiddenVariableTheory_T_flow⟩, ?_⟩
  let acceptHead : List Bool × List (List Bool) → Bool := fun p => p.1.getD 0 false
  have hacc_pt : ComputableInPolyTime acceptHead (encPair encBits (encList encBits)) encBool :=
    listGetDWithInput (bitsToList.comp (fst encBits (encList encBits))) (const 0) false
  let V : DQPVerifier :=
    { witnessLength := fun _ => 1
      ancillaLength := fun _ => 1
      gates := fun _ => [.cnot 0 1]
      accept := acceptHead
      computableInPolyTime_witnessLength := const 1
      computableInPolyTime_ancillaLength := const 1
      computableInPolyTime_gates := const [DQPGate.cnot 0 1]
      computableInPolyTime_accept := hacc_pt
      wellFormed := fun _ g hg => by
        obtain rfl := List.mem_singleton.mp hg
        exact ⟨by omega, by omega, by omega⟩ }
  refine ⟨V, rfl, by simp [V], fun T ⟨hM, _, _⟩ => ⟨?_, ?_⟩⟩
  · let φ₀ : Qubits 1 := ket (fun _ => false)
    have hφ₀ : ‖φ₀‖ = 1 := norm_ket _
    refine ⟨φ₀, hφ₀, ?_⟩
    refine (DQPVerifier.acceptProb_eq V T [true] φ₀).trans ?_
    simp only [V, acceptHead, List.getD_cons_zero, ↓reduceIte]
    have hψ : ‖witnessInitState (anc := 1) φ₀‖ = 1 := by rw [norm_witnessInitState, hφ₀]
    let ts : Fin 1 → ℕ := fun _ => 0
    have hsum := sum_hiddenVariableHistoryProb_checkpoint_event hM (1 + 1) [.cnot 0 1] hψ ts
      (fun _ _ _ => le_rfl) (by simp [ts]) (fun v : Fin 1 → Fin (2 ^ (1 + 1)) => v 0 ∈ Finset.univ)
    have h1 := sum_checkpointProb_start_in T (1 + 1) [.cnot 0 1] hψ 0 ts Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true] at hsum h1
    rw [hsum, h1]
    simp only [ts, stateAt_zero]
    have heq : (∑ u : Fin (2 ^ (1 + 1)),
        ‖(witnessInitState (anc := 1) φ₀).ofLp ((BitString.equivFin (1 + 1)).symm u)‖ ^ 2) =
        ∑ z : Fin (1 + 1) → Bool, ‖(witnessInitState (anc := 1) φ₀).ofLp z‖ ^ 2 :=
      Fintype.sum_equiv (BitString.equivFin (1 + 1)).symm _ _ fun _ => rfl
    rw [heq, ← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  · intro φ _
    refine (DQPVerifier.acceptProb_eq V T [false] φ).trans ?_
    simp [V, acceptHead]

end Papers.arxiv_2403_02543
