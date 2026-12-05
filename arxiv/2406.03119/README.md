# Automated Verification of Silq Quantum Programs using SMT Solvers

Lean 4 (`v4.36.0`) formalization of the formal syntax, operational semantics, specification logic, SMT verification obligations, quantum-algorithm case studies, and oracle-space combinatorics of Marco Lewis, Paolo Zuliani, and Sadegh Soudjani, *Automated Verification of Silq Quantum Programs using SMT Solvers* (`arXiv:2406.03119`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `CslibFrontier`.

## Source & Attribution

- **Title**: *Automated Verification of Silq Quantum Programs using SMT Solvers*
- **Author(s)**: Marco Lewis, Paolo Zuliani, Sadegh Soudjani
- **Copyright**: Copyright © 2024 Marco Lewis, Paolo Zuliani, Sadegh Soudjani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03119 (`arXiv:2406.03119`); DOI: https://doi.org/10.1109/QSW62656.2024.00027
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes every mathematical definition, formal specification construct, verification condition, algorithmic correctness claim, and combinatorial oracle count in the compiled source `main.tex` (`arXiv:2406.03119`), while leaving the Python/`z3py` software prototype (`main.tex:654-656`) and empirical wall-clock/memory benchmark measurements in Table I (`main.tex:771-813`) outside formal proof scope.

All quantum states, unitaries, Hadamard transforms, Bell states, balanced Boolean functions, and quantifier-free non-linear real arithmetic (`QF_NRA`) formulas are built directly on upstream `CslibFrontier` and `Mathlib` carriers:
- `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.place`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.ofInvolutive` (`CslibFrontier.Computability.Circuit.Quantum.Basic`, `CslibFrontier.Foundations.Quantum.Measurement`)
- `Cslib.Quantum.bell` (`CslibFrontier.Foundations.Quantum.Bell`)
- `Cslib.Quantum.hadamardTransform`, `Cslib.Quantum.bernsteinVazirani`, `Cslib.Quantum.bernsteinVaziraniInit`, `Cslib.Quantum.run_bernsteinVazirani_apply` (`CslibFrontier.Foundations.Quantum.HadamardTransform`, `CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa`)
- `Cslib.BitString.equivFin`, `Cslib.BitString.signVal`, `Cslib.BitString.IsBalanced`, `Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct` (`CslibFrontier.Foundations.Data.BitString.*`, `CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles`)
- `Cslib.Logic.RealArithmetic.Term`, `Cslib.Logic.RealArithmetic.Formula`, `Cslib.Logic.RealArithmetic.Formula.solutionSet` (`CslibFrontier.Logics.RealArithmetic.Basic`)

## Module Map & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2406_03119` | Module |
| :--- | :--- | :--- |
| Def. 1 (`main.tex:242-271`), `Silq-Hybrid` grammar & classical return rule | `VarKind`, `SilqExpr`, `SilqExpr.ClassicalReturns`, `SilqExpr.classicalReturns_iff_forall_mem_returnVars`, `SilqExpr.HasQuantumCond` | `SilqHybrid` |
| Fig. 2 & Fig. 6(a) (`main.tex:294-317, 678-691`), `Silq-Hybrid` programs | `SilqProgram`, `dj2SilqProgram`, `ghz2SilqProgram`, `dj2SilqProgram_wellFormed`, `ghz2SilqProgram_wellFormed` | `SilqHybrid` |
| Defs. 2–3 (`main.tex:388-403`), registers & SSA memories | `Register`, `Register.bumpVersion`, `Memory`, `Memory.empty`, `Memory.update`, `Memory.bump`, `Memory.erase`, `Memory.IsConsistent`, `Memory.VersionLe` | `QRAM` |
| Defs. 4–6 (`main.tex:407-445`), `OP`, `QINST`, `CINST` | `OpInst`, `ControlOp`, `ControlOp.eval`, `QInst`, `CInst` | `QRAM` |
| Controls & QRAM program model (`main.tex:446-469`) | `QRAMTuple`, `QRAMProgram`, `QRAMTuple.IsWellFormed`, `controlledUnitary`, `controlledPhase`, `QRAMStep`, `QRAMExec`, `QRAMExec.norm_eq_one` | `QRAM` |
| Sec. 4.2.1–4.2.2 (`main.tex:487-510`), `SilSpeq` types & expressions | `SilSpeqType`, `SilSpeqArith`, `SilSpeqArith.eval`, `SilSpeqArith.sumRange`, `SilSpeqLogic`, `SilSpeqLogic.eval` | `SilSpeq` |
| Sec. 4.2.3 (`main.tex:512-531`), measurement flags `rand`, `cert`, `whp(x)` | `MeasFlag`, `MeasFlag.Satisfies`, `MeasFlag.satisfies_cert_iff_exists_phase`, `MeasFlag.satisfies_cert_iff_whp_one`, `MeasFlag.unique_of_satisfies_whp_gt_half`, `MeasFlag.card_satisfies_whp_half_le_two` | `SilSpeq` |
| Fig. 5 (`main.tex:566-614`), `SilSpeq` examples | `SilSpeqSpec`, `unfairCoinSpec`, `multiple5Spec`, `always1Spec`, `unfairCoin_witness`, `multiple5_witness`, `always1_witness` | `SilSpeq` |
| Sec. 5.1 (`main.tex:623-639`), real/imag splitting & `QF_NRA` encoding | `complexStateEquiv`, `bornProb_eq_re_im`, `mulVec_encodeComplexState`, `isRealState_unitaryEquiv`, `invSqrtTwoFormula`, `mem_solutionSet_invSqrtTwoFormula`, `randFormula`, `certFormula`, `whpRatFormula` | `SMTEncoding` |
| Sec. 5.2, Eq. (2) (`main.tex:641-649`), SMT refutation & non-vacuity | `smt_refutation_iff`, `smt_verified_nonvacuous_iff`, `formula_refutation_iff`, `formula_verified_nonvacuous_iff`, `QRAMVerified`, `qramVerified_iff_smt` | `SMTEncoding` |
| Sec. 6.1, Fig. 6 (`main.tex:664-712`), GHZ state & QRAM/SMT verification | `ghzState`, `norm_ghzState`, `ghzState_two_eq_bell`, `ghz_circuit_eq_ghzState`, `ghzQRAMProgram`, `ghzQRAMProgram_wellFormed`, `ghzQRAMProgram_verified`, `ghz2QRAMProgram_verified`, `ghz2_qfnra_verified` | `GHZ` |
| Example 1 (`main.tex:470-480`), 2-qubit Deutsch–Jozsa QRAM model | `hadamardLayer`, `djFinalState`, `djFinalState_eq_cslib_bernsteinVazirani`, `djQRAMProgram`, `djQRAMProgram_wellFormed`, `dj2QRAMProgram_example1_registers`, `controlOp_eval_oracle_eq_one` | `OracleAlgorithms`, `QRAM` |
| Sec. 6.2, Fig. 7 (`main.tex:714-742`), Deutsch–Jozsa verification | `IsConstant`, `isConstant_iff_sum_toNat`, `isBalanced_iff_sum_toNat`, `djSpec`, `dj2SilSpeqPreLogic_eval_iff`, `djQRAMProgram_verified`, `dj2QRAMProgram_verified`, `djSpec_balanced_witness` | `OracleAlgorithms` |
| Sec. 6.3, Fig. 8 (`main.tex:744-769`), Bernstein–Vazirani verification | `bvFinalState_eq_ket`, `bvSpec`, `bvQRAMProgram_verified`, `bv2QRAMProgram_verified`, `bv2_qfnra_verified` | `OracleAlgorithms` |
| Sec. 6.4 (`main.tex:820-822`), oracle space cardinalities | `card_bvOracles`, `card_djOracles`, `card_bvOracles_lt_card_djOracles` | `OracleAlgorithms` |

## Formalization Notes

1. **Non-strict threshold semantics for `whp(x)` (`main.tex:528-529`, `arXiv:2406.03119`):**
   Section 4.2.3 introduces `whp(x)` in prose as considering measurement outcomes occurring with probability *greater than* `x` (`main.tex:528`), and immediately writes `cert = whp(1)` (`main.tex:529`). Later examples also rely on boundary attainment: Figure 5(a) describes `unfair_coin[whp(0.75)]` as "at least 75%" (`main.tex:579`), and Section 6.1 verifies the GHZ state (whose outcomes each have probability exactly `1/2`) using `ghz[whp(0.5)]` (`main.tex:671, 699`). Under a strict inequality `x < |ψ_b|²` (`MeasFlag.SatisfiesStrict`), no unit state satisfies `whp(1)` and no GHZ outcome satisfies `whp(0.5)`. We formalize both the strict-inequality counterexamples (`Papers.arxiv_2406_03119.MeasFlag.not_satisfiesStrict_whp_one` and `Papers.arxiv_2406_03119.not_satisfiesStrict_whp_half_ghz`) and the non-strict semantics `0 < |ψ_b|² ∧ x ≤ |ψ_b|²` (`MeasFlag.Satisfies`), under which `cert = whp(1)` holds identically (`Papers.arxiv_2406_03119.MeasFlag.satisfies_cert_iff_whp_one`) and both Figure 5(a) and Figure 6(b) verify.

2. **Phase-gate notation in Example 1 (`main.tex:475` vs. `main.tex:305`, `arXiv:2406.03119`):**
   Example 1 writes the third QRAM tuple's quantum operation as `QOP(π I ⊗ I, x)` under control `f(x) == 1`, corresponding to `if f(x) { phase(pi); }` in Figure 2 (`main.tex:305`). Interpreted literally as the scalar multiple `π • I`, the operator is not unitary (`Papers.arxiv_2406_03119.pi_smul_one_not_mem_unitaryGroup`); interpreted as the global phase gate `e^{iπ} • I = -I` (`globalPhase Real.pi`), it is unitary (`Papers.arxiv_2406_03119.exp_pi_mul_I_smul_one_mem_unitaryGroup`) and its `f`-controlled action produces the exact `(-1)^{f(x)}` phase oracle (`Papers.arxiv_2406_03119.controlledPhase_pi_eval_apply`).

3. **Natural-number variable type in `SilSpeq` (`main.tex:492` vs. `main.tex:726`, `arXiv:2406.03119`):**
   Section 4.2.1 gives the BNF `<type> ::= {0,1}^n | <type> → <type>`, while Figure 7 declares `define y : N` for the oracle sum `SUM[x](f)`. `SilSpeqType` includes the constructor `SilSpeqType.nat` alongside `bitVec n` and `arrow` so Figure 7 is well-typed without narrowing the syntax.
