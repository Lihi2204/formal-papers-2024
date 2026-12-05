module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.AC0Fourier
public import Papers.arxiv_2411_00946.BQOperator
public import Papers.arxiv_2411_00946.BQOracleContainment
public import Papers.arxiv_2411_00946.BernsteinVazirani
public import Papers.arxiv_2411_00946.BiasDistribution
public import Papers.arxiv_2411_00946.CircuitCombinators
public import Papers.arxiv_2411_00946.CircuitIteration
public import Papers.arxiv_2411_00946.ClassContainments
public import Papers.arxiv_2411_00946.ClassicalToQuantumQuery
public import Papers.arxiv_2411_00946.ComplexityClasses
public import Papers.arxiv_2411_00946.DualOracleCircuit
public import Papers.arxiv_2411_00946.Forrelation
public import Papers.arxiv_2411_00946.ForrelationCircuit
public import Papers.arxiv_2411_00946.ForrelationDist
public import Papers.arxiv_2411_00946.HastadPCP
public import Papers.arxiv_2411_00946.Multilinear
public import Papers.arxiv_2411_00946.Operators
public import Papers.arxiv_2411_00946.OracleBBBV
public import Papers.arxiv_2411_00946.OracleSepLogQuery
public import Papers.arxiv_2411_00946.OracleSepQCMA
public import Papers.arxiv_2411_00946.OracleSepQCMAAvoid
public import Papers.arxiv_2411_00946.OracleSepQCMAHelper
public import Papers.arxiv_2411_00946.OracleSepQCMAVerifier
public import Papers.arxiv_2411_00946.OracleSimulation
public import Papers.arxiv_2411_00946.PCPWithBQP
public import Papers.arxiv_2411_00946.QCPCPEquiv
public import Papers.arxiv_2411_00946.QCPCPMux
public import Papers.arxiv_2411_00946.QCPCPPolynomial
public import Papers.arxiv_2411_00946.QCPCPReduction
public import Papers.arxiv_2411_00946.QCPCPSampler
public import Papers.arxiv_2411_00946.QCPCPToPCPWithBQP
public import Papers.arxiv_2411_00946.QuantumCircuitModel
public import Papers.arxiv_2411_00946.RoundedMLPTP
public import Papers.arxiv_2411_00946.SparseProofCompile

import Mathlib.Tactic.NormNum

/-!
# Classical Versus Quantum Queries in Quantum PCPs with Classical Proofs (`arXiv:2411.00946`)

Umbrella export for the complete formalization of Harry Buhrman, François Le Gall, and Jordi
Weggemans, *"Classical versus quantum queries in quantum PCPs with classical proofs"*
(`arXiv:2411.00946`, `CC BY 4.0`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) across 34 submodules in `Papers/arxiv_2411_00946/`.

## Main results

* `Papers.arxiv_2411_00946.thm_1_ext` (`thm:1_ext`): constant-query collapse
  `QCPCP_{Q, c, s}[q] ⊆ QCPCP_{1 - δ, 1 / 2 + δ}[3] ⊆ BQ · NP` for `1 / poly(n)` promise gaps.
* `Papers.arxiv_2411_00946.prop_alt_charac` (`prop:alt_charac`):
  `QCPCP_Q[O(1)] = PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`.
* `Papers.arxiv_2411_00946.cor_QCPCP_ULB` (`cor:QCPCP_ULB`):
  `PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP} ⊆ QCPCP[O(1)] ⊆ BQP^{PCP_{2/3, 1/3}[O(log n), O(1)]}`.
* `Papers.arxiv_2411_00946.lem_forr` (`lem:forr`): explicit Raz–Tal Forrelation distribution
  separating `O(log^9 N)`-query quantum algorithms from quasipolynomial-size `AC⁰` circuits.
* `Papers.arxiv_2411_00946.prop_OracleSep` (`prop:OracleSep`): oracle `O` with
  `QCMA^O ⊄ BQP^{NP^O}`.
* `Papers.arxiv_2411_00946.thm_2_ext` (`thm:2_ext`): for every constant `q`, an oracle `O` with
  `QCPCP[q]^O ⊆ QCPCP_Q[q]^O ⊂ QCMA^O`.
* `Papers.arxiv_2411_00946.cor_QCIP_oracle` (`cor:QCIP_oracle`): for every `k ≥ 1`, an oracle `O`
  with `QCIP[k]^O ⊄ (BQ · NP^O)^O` and `QCIP[k]^O ⊄ (BQ · NP)^O`.
* `Papers.arxiv_2411_00946.thm_3_ext` (`thm:3_ext`): for every `c > 0`, an oracle `O` with
  `QCPCP[⌈log₂(n+1)⌉^c]^O ⊂ QCPCP_Q[⌈log₂(n+1)⌉^c]^O`.
-/

public section

namespace Papers.arxiv_2411_00946

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate joint instantiation of `thm_1_ext` (`q = 2`, `c = 2/3`, `s = 1/3`, `δ = 1/8`). -/
theorem witness_thm_1_ext_nonvacuous :
    QCPCP_Q (fun _ => 2) (fun _ => 2 / 3) (fun _ => 1 / 3) ⊆
      QCPCP (fun _ => 3) (fun _ => 1 - 1 / 8) (fun _ => 1 / 2 + 1 / 8) ∧
    QCPCP (fun _ => 3) (fun _ => 1 - 1 / 8) (fun _ => 1 / 2 + 1 / 8) ⊆
      BQOp (promiseClass (NP encBits)) :=
  thm_1_ext 2 (g := fun _ => 2) (mNum := fun _ => 1) (mDen := fun _ => 2)
    (.const 2) (fun _ => by omega) (.const 1) (.const 2) (fun _ => by omega)
    (fun _ => by norm_num) (fun _ => by norm_num) (δ := 1 / 8) (by norm_num) (by norm_num)

/-- Concrete non-degenerate YES and NO instances of `MLPTP` (`numVars = 2`, `gridDenom = 4`,
polynomial `P(y₀, y₁) = (2 y₀ + 2 y₁ - y₀ y₁) / 4` attaining maximum `3 / 4`). -/
theorem witness_MLPTP_yes_and_no :
    ({ numVars := 2, gridDenom := 4,
       terms := [([0], 2), ([1], 2), ([0, 1], -1)], thresholdNum := 3 } : MLPTPInstance) ∈ MLPTP ∧
    ({ numVars := 2, gridDenom := 4,
       terms := [([0], 2), ([1], 2), ([0, 1], -1)], thresholdNum := 4 } : MLPTPInstance) ∉
      MLPTP := by
  constructor
  · rw [mem_MLPTP_iff]
    refine ⟨by decide, [true, true], rfl, ?_⟩
    simp only [MLPTPInstance.evalReal_eq_div, MLPTPInstance.evalNum_eq_sum]
    norm_num
  · rw [mem_MLPTP_iff]
    rintro ⟨_, y, hlen, hge⟩
    rcases y with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp_all
    cases b0 <;> cases b1 <;>
      simp only [MLPTPInstance.evalReal_eq_div, MLPTPInstance.evalNum_eq_sum] at hge <;>
      norm_num at hge

/-- Concrete non-degenerate `NonAdaptiveQCPCPVerifier` querying 3 distinct proof indices
`[0, 1, 2]` with the Forrelation quantum circuit family. -/
theorem witness_nonAdaptiveQCPCPVerifier_nonvacuous :
    ∃ V : NonAdaptiveQCPCPVerifier (fun _ => 4) (fun _ => 3),
      V.decodeIndices ([true, false], [false, true]) = [0, 1, 2] :=
  ⟨{ sampler := qcmaForrVerifier
     sampler_proofFree := isProofFree_qcmaForrVerifier
     decodeIndices := fun _ => [0, 1, 2]
     computableInPolyTime_decodeIndices := .const [0, 1, 2]
     indices_length_le := fun _ _ => le_rfl
     verifier := qcmaForrVerifier
     verifier_proofFree := isProofFree_qcmaForrVerifier
     verifier_outLen_pos := outLen_pos_qcmaForrVerifier }, rfl⟩

/-- Non-degenerate instantiations of `lem_forr`, `thm_2_ext`, `cor_QCIP_oracle`, and `thm_3_ext`
at concrete non-trivial parameters (`N = 2^200`, `q = 2`, `k = 2`, `c = 2`). -/
theorem witness_oracle_and_forrelation_nonvacuous :
    (2 * forrNumBlocks (Nat.log 2 (2 ^ forrMinLogN)) ≤
      2 ^ 51 * (Nat.log 2 (2 ^ forrMinLogN) + 2) ^ 9) ∧
    (∃ O : Set (List Bool),
      QCPCP_O (fun _ => 2) O ⊆ QCPCP_Q_O (fun _ => 2) O ∧
      QCPCP_Q_O (fun _ => 2) O ⊂ QCMA_O O) ∧
    (∃ O : Set (List Bool),
      ¬ (QCIPWithOracle (fun _ => 2 / 3) (fun _ => 1 / 3) 2 O ⊆
          BQOpWithOracle O (promiseClass (NPWithOracle O encBits))) ∧
      ¬ (QCIPWithOracle (fun _ => 2 / 3) (fun _ => 1 / 3) 2 O ⊆
          BQOpWithOracle O (promiseClass (NP encBits)))) ∧
    (∃ O : Set (List Bool),
      QCPCP_O (fun n => (Nat.clog 2 (n + 1)) ^ 2) O ⊂
        QCPCP_Q_O (fun n => (Nat.clog 2 (n + 1)) ^ 2) O) :=
  ⟨(lem_forr (le_rfl : 2 ^ forrMinLogN ≤ 2 ^ forrMinLogN)).1,
    thm_2_ext 2, cor_QCIP_oracle (k := 2) (by omega), thm_3_ext (c := 2) (by omega)⟩

end Papers.arxiv_2411_00946
