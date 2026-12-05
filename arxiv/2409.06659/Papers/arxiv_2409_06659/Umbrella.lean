module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06659.Defs
public import Papers.arxiv_2409_06659.PauliReduction
public import Papers.arxiv_2409_06659.StabilizerTheory
public import Papers.arxiv_2409_06659.StabilizerRenyi
public import Papers.arxiv_2409_06659.StabilizerRenyiBounds
public import Papers.arxiv_2409_06659.AmortizedMagic
public import Papers.arxiv_2409_06659.TGate
public import Papers.arxiv_2409_06659.CCZGate
public import Papers.arxiv_2409_06659.TCountBounds
public import Papers.arxiv_2409_06659.Counterexamples
public import Papers.arxiv_2409_06659.RobustnessOfMagic
public import Papers.arxiv_2409_06659.StabilizerExtent
public import Papers.arxiv_2409_06659.StabilizerExtentT
public import Papers.arxiv_2409_06659.QFTBounds
public import Papers.arxiv_2409_06659.QFT4Bounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Amortized Stabilizer Rényi Entropy of Quantum Dynamics (`arXiv:2409.06659`)

Formalization of *"Amortized Stabilizer Rényi Entropy of Quantum Dynamics"* by Chengkai Zhu,
Yu-Ao Chen, Zhiping Liu, Zhan Yu, Zanqiu Shen, and Xin Wang (`arXiv:2409.06659`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical quantum
carriers from `Cslib.Quantum` (`Gate`, `Qubits`, `pureState`, `maxEntangled`, `pauliString`,
`place`, `Gate.hadamard`, `Gate.phaseT`, `Gate.cnot`) and `CslibFrontier` (`Cslib.Quantum.qft`).

## Main results

* **Amortized magic & Appendix A properties** (`AmortizedMagic.lean`):
  `MagicMeasure`, `amortizedMagic`, `strictAmortizedMagic`, `amortizedMagic_eq_zero_iff`
  (Faithfulness), `amortizedMagic_mul_le` (`lem:subadd_comp`), `amortizedMagic_clifford_mul` &
  `amortizedMagic_mul_clifford` (`lem:inv_clif`), `amortizedMagic_tensor_le`, Case-1 disproof
  `lem_equal_dim_literal_swapped_false` and sharp repair `lem_equal_dim_repaired` of Lemma
  `lem:equal_dim`, and Proposition `prop:SMA_meqn` (`strictAmortizedSRE_eq_iSup_2n`,
  `strictAmortizedSRE_attained`).
* **Exact amortized 2-SRE of `T` and `CCZ`** (`TGate.lean`, `CCZGate.lean`):
  Theorem `thm:amor_magic_T` (`thm_amor_magic_T`: `M_2^A(T) = 2 - log_2 3`), Appendix C
  Lemmas `lem:P4>=0` and `lem:IZgeXY` (`lem_P4_posSemidef_plus`, `lem_IZgeXY`), Appendix D
  Lemmas `lem:P4096>=0` and `lem:IZgeXY4096` (`lem_P4096_posSemidef`, `lem_IZgeXY4096`), and
  Appendix D Theorem (`thm_amor_magic_CCZ`: `M_2^A(CCZ) = 5 - log_2 11`).
* **`T`-count lower bounds & concrete gates** (`TCountBounds.lean`, `QFTBounds.lean`,
  `QFT4Bounds.lean`): Theorem `thm:Tcount_lowbound` (`thm_Tcount_lowbound`), Corollary
  `cor:M2U_Tlowerbound` (`cor_M2U_Tlowerbound`, `cor_M2U_Tlowerbound_natCeil`),
  `tCount_cczGate_ge_four`, `tCount_ccRzGate_ge_four`, `tCount_qft3_ge_six`, and
  `tCount_qft4_ge_eight`.
* **Counterexamples** (`Counterexamples.lean`, `StabilizerRenyiBounds.lean`):
  `nonstabilizingPower_not_subadditive` (`main.tex:627`), `ancilla_necessary_sqrtT_H_sqrtT`
  (`main.tex:574`), and `stabilizerRenyiEntropy_two_sqrtT_magic_boost` (`main.tex:570`).
* **Appendix B: Amortized log RoM & log stabilizer extent** (`RobustnessOfMagic.lean`,
  `StabilizerExtent.lean`, `StabilizerExtentT.lean`): Proposition `pro:str_amo_log_RoM`
  (`pro_str_amo_log_RoM`), Proposition `pro:str_amo_stab_extent` (`pro_str_amo_stab_extent`),
  Case-1 disproof `amortizedLogExtent_phaseT_ne_sq_sec`, and repaired `T`-gate Lemma
  `amortizedLogExtent_phaseT_eq` (`main.tex:928-930`).
-/

public section

namespace Papers.arxiv_2409_06659

open Cslib.Quantum

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for `MagicMeasure`, `amortizedMagic`, `thm_amor_magic_T`, and
`thm_Tcount_lowbound_decomp` on a non-stabilizer 1-qubit state `T|+⟩` and non-Clifford gate
`H * T * H` with exact `T`-count decomposition of length `1`. -/
theorem nonvacuity_magicMeasure_and_tCountDecomp :
    ∃ (M : MagicMeasure) (U : Gate 1) (k : ℕ),
      0 < M.val (actGate Gate.phaseT plusState) ∧
      U ∉ CliffordGroup 1 ∧
      HasTCountDecomp U k ∧
      k = 1 ∧
      amortizedMagic M U = ENNReal.ofReal (2 - Real.logb 2 3) := by
  let M : MagicMeasure := sreMagicMeasure (α := 2) (by norm_num)
  let U : Gate 1 := Gate.hadamard * Gate.phaseT * Gate.hadamard
  have hnot_stab : ¬IsStabilizerState (actGate Gate.phaseT plusState) := by
    intro hstab
    have h0 : stabilizerRenyiEntropy 2 (actGate Gate.phaseT plusState) = 0 :=
      (stabilizerRenyiEntropy_eq_zero_iff (α := 2) (by norm_num) _).mpr hstab
    rw [stabilizerRenyiEntropy_two_phaseT_plusState] at h0
    linarith [two_sub_logb_two_three_pos]
  have hT_pos : 0 < M.val (actGate Gate.phaseT plusState) := by
    have hne : M.val (actGate Gate.phaseT plusState) ≠ 0 := fun h0 =>
      hnot_stab ((M.eq_zero_iff _).mp h0)
    exact lt_of_le_of_ne (M.nonneg _) hne.symm
  have hU_not_clif : U ∉ CliffordGroup 1 := by
    intro hU
    apply phaseT_not_mem_cliffordGroup
    have hH : Gate.hadamard ∈ CliffordGroup 1 := hadamard_mem_cliffordGroup
    have hT : Gate.phaseT = Gate.hadamard⁻¹ * U * Gate.hadamard⁻¹ := by
      simp only [U]; group
    rw [hT]
    exact mul_mem (mul_mem (inv_mem hH) hU) (inv_mem hH)
  have hdecomp : HasTCountDecomp U 1 :=
    hasTCountDecomp_mul_clifford
      (hasTCountDecomp_clifford_mul hadamard_mem_cliffordGroup hasTCountDecomp_phaseT)
      hadamard_mem_cliffordGroup
  have hamor : amortizedMagic M U = ENNReal.ofReal (2 - Real.logb 2 3) := by
    have hinv : amortizedMagic M U = amortizedMagic M Gate.phaseT :=
      amortizedMagic_clifford_mul_clifford M hadamard_mem_cliffordGroup
        hadamard_mem_cliffordGroup Gate.phaseT
    rw [hinv, ← ofReal_amortizedSRE_eq_amortizedMagic (α := 2) (by norm_num) Gate.phaseT,
      thm_amor_magic_T]
  exact ⟨M, U, 1, hT_pos, hU_not_clif, hdecomp, rfl, hamor⟩

/-- Non-vacuity witness for Appendix B magic measures (`logRoMMagicMeasure`,
`logExtentMagicMeasure`) and stabilizer decompositions (`IsStabProjDecomp`, `IsStabVecDecomp`)
on the non-stabilizer 1-qubit state `T|+⟩`. -/
theorem nonvacuity_appendixB_measures_and_decomps :
    0 < logRoMMagicMeasure.val (actGate Gate.phaseT plusState) ∧
    0 < logExtentMagicMeasure.val (actGate Gate.phaseT plusState) ∧
    (∃ k q s, IsStabProjDecomp (pureState (actGate Gate.phaseT plusState).vec) k q s) ∧
    (∃ k c s, IsStabVecDecomp (actGate Gate.phaseT plusState).vec k c s) := by
  have hnot_stab : ¬IsStabilizerState (actGate Gate.phaseT plusState) := by
    intro hstab
    have h0 : stabilizerRenyiEntropy 2 (actGate Gate.phaseT plusState) = 0 :=
      (stabilizerRenyiEntropy_eq_zero_iff (α := 2) (by norm_num) _).mpr hstab
    rw [stabilizerRenyiEntropy_two_phaseT_plusState] at h0
    linarith [two_sub_logb_two_three_pos]
  have hrom_pos : 0 < logRoMMagicMeasure.val (actGate Gate.phaseT plusState) := by
    have hne : logRoMMagicMeasure.val (actGate Gate.phaseT plusState) ≠ 0 := by
      intro h0
      exact hnot_stab ((logRoMMagicMeasure.eq_zero_iff _).mp h0)
    exact lt_of_le_of_ne (logRoMMagicMeasure.nonneg _) hne.symm
  have hext_pos : 0 < logExtentMagicMeasure.val (actGate Gate.phaseT plusState) := by
    have hne : logExtentMagicMeasure.val (actGate Gate.phaseT plusState) ≠ 0 := by
      intro h0
      exact hnot_stab ((logExtentMagicMeasure.eq_zero_iff _).mp h0)
    exact lt_of_le_of_ne (logExtentMagicMeasure.nonneg _) hne.symm
  exact ⟨hrom_pos, hext_pos,
    exists_pureState_stab_decomp (actGate Gate.phaseT plusState),
    exists_pureState_vec_stab_decomp (actGate Gate.phaseT plusState)⟩

end Papers.arxiv_2409_06659
