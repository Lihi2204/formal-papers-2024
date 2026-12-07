# PDQMA = DQMA = NEXP: QMA With Hidden Variables and Non-collapsing Measurements

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *PDQMA = DQMA = NEXP: QMA With Hidden Variables and Non-collapsing
Measurements* (`arXiv:2403.02543`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom or
megatheorem axioms. All 17 compiled definitions, lemmas, facts, and theorems of
`main.tex` are formalized faithfully, including complete
unconditional proofs of the multivariate low-degree test (`lemma:ldt`), two-query PCP
characterization of `NEXP` (`mipnexp`, with a verified source note and sharp repairs for
small soundness), `PDQMA = NEXP` (`thm:pdqma=nexp`), Aaronson's flow hidden-variable theory
satisfying marginalization, indifference, and robustness, the original and generalized juggle
subroutines (`lemma:original-juggle`, `lemma:generalized-juggle`, with a verified source note
and sharp `3`-wise independent repair for `fact:one-collision`), `DQMA = NEXP`
(`thm:dqma=nexp`), and `DQP/qpoly = ALL` (`thm:dqp/qpoly=all`).

## Source & Attribution

- **Title**: *PDQMA = DQMA = NEXP: QMA With Hidden Variables and Non-collapsing Measurements*
- **Author(s)**: Scott Aaronson, Sabee Grewal, Vishnu Iyer, Simon C. Marshall, Ronak Ramachandran
- **Copyright**: Copyright © 2024 Scott Aaronson, Sabee Grewal, Vishnu Iyer, Simon C. Marshall, Ronak Ramachandran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02543 (`arXiv:2403.02543v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

All declarations live in `namespace Papers.arxiv_2403_02543` and are exported through the
umbrella module `Papers/arxiv_2403_02543.lean`, building directly on canonical `Mathlib`,
`Cslib`, and `CslibFrontier` carriers (`Qubits`, `Gate`, `GateCode`, `IsClassical`, `NEXP`,
`ComputableInPolyTime`, `IsKWiseIndependentHash`, `multilinearExtension`, `MvPolynomial`,
`ZMod`, `Matrix`, `EuclideanSpace`):

- **Core definitions (`Defs.lean`)**: `PCPAlphaVerifier`, `PCPAlpha`, `PCPAlphaPoly`,
  `PDQPGate`, `PDQPVerifier`, `PDQMA`, `PDQMA_std`, `HiddenVariableTheory`,
  `MarginalizationAxiom`, `IndifferenceAxiom`, `RobustnessAxiom`,
  `IsValidHiddenVariableTheory`, `DQPGate`, `hiddenVariableHistoryProb`, `DQPVerifier`,
  `DQMA`, `DQMA_std`, `DQPQPoly`, `DQPQPoly_std`, `ALL`, `PairwiseIndependentHash`.
- **Multivariate low-degree test (`LineError.lean`, `LowDegreeBivariate.lean`,
  `PlaneGeometry.lean`, `PlaneSelfCorrect.lean`, `SliceAgreement.lean`,
  `LowDegreeTest.lean`)**: self-contained unconditional proof of the Friedl–Sudan lines-point
  low-degree test (`lemma_ldt` with explicit constant `C = 30000`).
- **Two-query PCP for `NEXP` (`PCPBounds.lean`, `PCPAlgebra.lean`, `PCPOuterCodec.lean`,
  `PCPOuterCore.lean`, `PCPOuterSound.lean`, `PCPNEXPOuter.lean`, `PCPHadamardCodec.lean`,
  `PCPHadamard.lean`, `PCPNEXP.lean`)**: unconditional proof of `NEXP = PCP_{1, s}[poly(n), 2]`
  both over `Fin 8` at constant soundness `s₀ < 1` (`mipnexp_fin8`) and for any constant
  `s ∈ (0, 1)` over a constant alphabet `Fin K` (`mipnexp_const_alphabet`), plus the public
  disproof of the literal `s < 1 / 64` `Fin 8` statement (`mipnexp_disproof_small_soundness`,
  `mipnexp_ne_of_lt_inv_64`).
- **`PDQMA = NEXP` (`PDQMACompiler.lean`, `PDQMASimCore.lean`, `PDQMASimPoly.lean`,
  `PDQMASim.lean`, `FiniteFieldInterp.lean`, `ReversibleClean.lean`, `AffineCubeLDT.lean`,
  `AffineCubeRREF.lean`, `AffineCubeInterpPoly.lean`, `PDQMAProtocol.lean`, `PDQMAFiber.lean`,
  `PDQMALowerCore.lean`, `PDQMAComplete.lean`, `PDQMA.lean`)**: explicit Bennett clean
  reversible compiler, algebraic affine-cube low-degree self-correction, upper bound
  `PDQMA_subset_NEXP`, lower bound `NEXP_subset_PDQMA`, headline `thm_pdqma_eq_nexp`, and
  unconditional witness `pdqpVerifier_nonvacuity`.
- **Flow hidden-variable theory & `DQMA ⊆ NEXP` (`FlowTheoryCore.lean`,
  `FlowTheoryRobust.lean`, `FlowTheory.lean`, `DQMASimCore.lean`, `DQMASimMarkov.lean`,
  `DQMASimPoly.lean`, `DQMASimProof.lean`, `DQMASim.lean`)**: complete construction of
  Aaronson's minimum-`L²` flow hidden-variable theory `T_flow` satisfying all three axioms
  (`isValidHiddenVariableTheory_T_flow`), KKT duality, and `DQMA_subset_NEXP`.
- **Hashing & Juggle subroutines (`HashCollision.lean`, `GFHash.lean`, `JuggleCore.lean`,
  `JuggleMix.lean`, `JuggleEscape.lean`, `JuggleHashCore.lean`, `JuggleHash.lean`,
  `JuggleHashEscape.lean`, `Juggle.lean`, `JuggleEscapeSweep.lean`)**: `ZMod 11` pairwise
  counterexample (`fact_one_collision_disproof`), `3`-wise unique-collision repair
  (`fact_one_collision_threeWise`, `unique_pair_collision_threeWise`), explicit polynomial-time
  `3`-wise independent hashing over `GF(2^{2 · 3^r})`, and both juggle subroutines
  (`lemma_original_juggle`, `lemma_generalized_juggle`).
- **`DQMA = NEXP` & `DQP/qpoly = ALL` (`DQMALowerCore.lean`, `DQMALowerState.lean`,
  `DQMALowerComplete.lean`, `DQMALower.lean`, `DQPQPolyCore.lean`, `DQPQPoly.lean`,
  `DQMA.lean`)**: `NEXP_subset_DQMA`, `thm_dqma_eq_nexp`, `thm_dqp_qpoly_eq_all`, and
  unconditional witness `dqpVerifier_nonvacuity`.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma `lemma:ldt` (`main.tex:252-261`) | `Papers.arxiv_2403_02543.lemma_ldt` | Source quantifies over `n`, `d`, finite field `F_q` with `q > C d`, `f : F_q^n → F_q`, degree-`≤ d` line polynomials `G = {g_ℓ}`, and `0 < δ < 0.01` with line-point error `≤ δ`. Lean matches 1:1 with explicit `1 ≤ n` (tacit for non-empty affine lines) and `[Field F] [Fintype F] [DecidableEq F]`. | Source asserts existence of an `n`-variate degree-`≤ d` polynomial `h` with `Pr[f(z) ≠ h(z)] ≤ 4 δ`. Lean matches 1:1 via `MvPolynomial (Fin n) F`, `h.totalDegree ≤ d`, and `pointError f (eval · h) ≤ 4 * δ` with explicit `C = 30000`. | Canonical `MvPolynomial`, `Polynomial`, `Finset`, `affineLines`, `IsPolyOnLine`, `pointError`. | Standard Lean axioms only; no invented hypotheses; denominator `|F| > 0` and `|affineLines| > 0` guarded by `1 ≤ n` and `[Field F]`. | `FAITHFUL` |
| Definition `def:pdqma` (`main.tex:277-285`) | `Papers.arxiv_2403_02543.PDQPVerifier`, `Papers.arxiv_2403_02543.PDQMA`, `Papers.arxiv_2403_02543.PDQMA_std` | Two-phase `P`-uniform verifier (`CNOT`, `π/8` single-qubit rotations, computational-basis measurements) on `|φ⟩|0^{p(n)}⟩` followed by `q(n)` independent non-collapsing samples passed to a `P`-time classical algorithm `A`; completeness `≥ c`, soundness `≤ s`. | Defines `PDQMA c s` (`PDQMA_std = PDQMA (2/3) (1/3)`) as languages over `List Bool` decided by a `PDQPVerifier`. | Canonical `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `ComputableInPolyTime`, `PDQPGate`, `witnessInitState`. | Non-vacuously inhabited on a genuine non-trivial language by `pdqpVerifier_nonvacuity` with separated acceptance probabilities `1` vs `0`. | `FAITHFUL` |
| Definition `def:pcp` (`main.tex:296-302`) | `Papers.arxiv_2403_02543.PCPAlphaVerifier`, `Papers.arxiv_2403_02543.PCPAlpha`, `Papers.arxiv_2403_02543.PCPAlphaPoly` | `P`-time verifier using `r(n)` random bits and `q(n)` oracle queries over alphabet `Σ` with completeness `≥ c` and soundness `≤ s`. | Defines `PCPAlpha c s r q` and polynomial-randomness `PCPAlphaPoly c s q`. | Canonical `ComputableInPolyTime`, `encFin`, `encBits`, `acceptCount`, `acceptProb`. | Exact normalization `acceptCount / 2 ^ coins` (`2 ^ coins > 0`); zero totalization issues. | `FAITHFUL` |
| Theorem `mipnexp` (`main.tex:309-311`) | `Papers.arxiv_2403_02543.mipnexp_disproof_small_soundness`, `Papers.arxiv_2403_02543.mipnexp_ne_of_lt_inv_64`, `Papers.arxiv_2403_02543.mipnexp_fin8`, `Papers.arxiv_2403_02543.mipnexp_const_alphabet` | Source states `PCP_{1,s}[poly(n), 2]_Σ = NEXP` for `|Σ| = 8` and every `s ∈ (0, 1)`. Lean disproves this for `s < 1/64` (`PCP_{1,s}[poly(n), 2]_{Fin 8} ⊆ coNP`) and proves both sharp repairs: `Fin 8` at `s₀ = 1 - 1/5120000`, and every `s ∈ (0, 1)` over a constant `Fin K`. | Disproof establishes `PCPAlphaPoly 1 s 2 (encFin 8) encBits ≠ NEXP encBits` for `s < 1/64`; repairs establish exact equality with `NEXP encBits` and power all downstream proofs unconditionally. | Canonical `Cslib.Complexity.NEXP`, `coNP`, `PCPAlphaPoly`, `encFin`, `encBits`. | Disproof proved strictly under standard Lean axioms using the nondeterministic time hierarchy (`not_NEXP_subset_NP`); both sharp repairs proved unconditionally. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem `thm:pdqma=nexp` (`main.tex:332-334`) | `Papers.arxiv_2403_02543.thm_pdqma_eq_nexp` | No extra hypotheses; standard `PDQMA_std` (`c = 2/3`, `s = 1/3`) and `NEXP encBits`. | `PDQMA_std = NEXP encBits`, combining `PDQMA_subset_NEXP` and `NEXP_subset_PDQMA`. | `PDQMA_std`, `Cslib.Complexity.NEXP`, `encBits`, `PDQPVerifier`. | Standard Lean axioms only; non-vacuity proved by `pdqpVerifier_nonvacuity`; wired directly to `LowDegreeTest`, `PCPNEXP`, and `PDQMAProtocol`. | `FAITHFUL` |
| Definition Hidden-variable theory (`main.tex:497-499`) | `Papers.arxiv_2403_02543.HiddenVariableTheory`, `Papers.arxiv_2403_02543.IsDensityMatrix`, `Papers.arxiv_2403_02543.IsRowStochastic` | Family `{S_d}_{d ∈ ℕ}` mapping `d × d` density matrices and unitaries to `d × d` row-stochastic matrices. | Structure `HiddenVariableTheory` with `S : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℝ` and `rowStochastic` proof field. | Canonical `Matrix`, `unitaryGroup`, `Matrix.PosSemidef`, `Matrix.trace`. | Non-vacuously inhabited by `T_flow` (`isValidHiddenVariableTheory_T_flow`). | `FAITHFUL` |
| Definition `def:marg-axiom` (`main.tex:509-514`) | `Papers.arxiv_2403_02543.MarginalizationAxiom` | For every `d`, density matrix `ρ`, unitary `U`, and basis state `j`, `∑_i S(ρ, U)_{i,j} ρ_{i,i} = (U ρ U†)_{j,j}`. | Exact Lean `Prop` over `IsDensityMatrix ρ` and `U : unitaryGroup (Fin d) ℂ` using real parts of diagonal entries. | `HiddenVariableTheory`, `IsDensityMatrix`, `unitaryGroup`. | Diagonal entries of PSD matrices are real and nonnegative (`density_diag_nonneg`); satisfied by `T_flow` (`marginalization_T_flow`). | `FAITHFUL` |
| Definition `def:indiff-axiom` (`main.tex:518-521`) | `Papers.arxiv_2403_02543.IsMatrixBlock`, `Papers.arxiv_2403_02543.IndifferenceAxiom` | If `B` is a block of `U` (no off-block nonzero entries), then `S(ρ, U)_{i,j} = 0` whenever `i ∈ B, j ∉ B`, and `S(ρ, U)` on `B × B` depends only on the normalized block restriction of `ρ` and `U`. | Exact Lean `Prop` matching both block-invariance and block-locality (`IndifferenceAxiom`). | `HiddenVariableTheory`, `IsDensityMatrix`, `IsMatrixBlock`, `unitaryGroup`. | Matches `main.tex:518-521` with positive-mass guard `0 < ∑ i ∈ B, (ρ i i).re`; satisfied by `T_flow` (`indifference_T_flow`). | `FAITHFUL` |
| Definition `def:robust-axiom` (`main.tex:527-534`) | `Papers.arxiv_2403_02543.RobustnessAxiom`, `Papers.arxiv_2403_02543.IsValidHiddenVariableTheory` | Exists polynomial `p` such that `‖ρ - ρ̃‖_max ≤ 1/p(d, 1/ε)` and `‖U - Ũ‖_max ≤ 1/p(d, 1/ε)` imply `∑_{i,j} |P_{ij} - P̃_{ij}| ≤ ε` for the joint distributions `P_{ij} = ρ_{ii} S(ρ,U)_{ij}`. | Exact Lean `Prop` with explicit polynomial bound `c * (d + 1)^k * (1/ε)^k` and `maxEntryNorm`; `IsValidHiddenVariableTheory` conjoins all three axioms. | `HiddenVariableTheory.jointProb`, `maxEntryNorm`, `IsDensityMatrix`. | Satisfied by `T_flow` (`robustness_T_flow`, `isValidHiddenVariableTheory_T_flow`) via `L²` metric-projection perturbation bounds. | `FAITHFUL` |
| Definition `def:hidden-variable-history` (`main.tex:540-547`) | `Papers.arxiv_2403_02543.hiddenVariableHistoryProb` | Given `|ψ_init⟩` and gates `U_1, …, U_T`, defines probability of history `(v_0, …, v_T)` as `|⟨v_0|ψ_init⟩|^2 ∏_{t=0}^{T-1} S(ρ_t, U_{t+1})_{v_t, v_{t+1}}`. | Exact real-valued function `hiddenVariableHistoryProb T m gs ψ₀ h` using `pureDensity (stateAt m gs ψ₀ t)` and `(gs[t]).unitary m`. | `HiddenVariableTheory`, `pureDensity`, `stateAt`, `DQPGate.unitary`. | Nonnegative (`hiddenVariableHistoryProb_nonneg`) and sums to `1` over all histories via `sum_hiddenVariableHistoryProb_checkpoint_event`. | `FAITHFUL` |
| Definition `DQMA(c,s)` (`main.tex:551-560`) | `Papers.arxiv_2403_02543.DQPVerifier`, `Papers.arxiv_2403_02543.DQMA`, `Papers.arxiv_2403_02543.DQMA_std`, `Papers.arxiv_2403_02543.DQPQPoly`, `Papers.arxiv_2403_02543.DQPQPoly_std` | `P`-uniform verifier over a universal gate set (`X`, `H`, `T`, `CNOT`, `Toffoli`) applied to `|φ⟩|0^{p(n)}⟩`, with a deterministic `P`-time classical decider reading one hidden-variable history; completeness `≥ c` and soundness `≤ s` universally over all valid hidden-variable theories `T`. | Defines `DQPVerifier`, `DQMA c s` (`DQMA_std = DQMA (2/3) (1/3)`), and advice class `DQPQPoly c s` (`DQPQPoly_std = DQPQPoly (2/3) (1/3)`). | `DQPGate`, `ComputableInPolyTime`, `IsValidHiddenVariableTheory`, `hiddenVariableHistoryProb`. | Non-vacuously inhabited on a genuine non-trivial language by `dqpVerifier_nonvacuity` (with `T_flow`, `witnessLength 1 = 1`, non-empty gates, and `1` vs `0` acceptance separation). | `FAITHFUL` |
| Lemma `lemma:original-juggle` (`main.tex:569-573`) | `Papers.arxiv_2403_02543.lemma_original_juggle` | Given an `ℓ`-qubit state `(|a⟩ ± |b⟩) / √2` with `a ≠ b`, a `P`-uniform `DQP` circuit and classical extractor recover `{a, b}` with probability `≥ 1 - e^{-ℓ}` under every valid `T`. | Exact Lean theorem quantifying universally over `T`, `IsValidHiddenVariableTheory T`, `ℓ`, `a ≠ b`, and `σ ∈ {1, -1}` with exact `1 - Real.exp (-ℓ)` bound. | `DQPGate`, `ComputableInPolyTime`, `IsValidHiddenVariableTheory`, `hiddenVariableHistoryProb`, `hadamardRound`. | Standard Lean axioms only; `0` ancillas; uses Markov hitting bound from `JuggleMix`. | `FAITHFUL` |
| Definition Pairwise independent hash family (`main.tex:578-583`) | `Papers.arxiv_2403_02543.PairwiseIndependentHash` | Family `H = {h : {0,1}^ℓ → R}` with uniform pairs on distinct inputs `x ≠ y`. | `abbrev PairwiseIndependentHash := Cslib.Probability.IsPairwiseIndependentHash`. | Canonical `Cslib.Probability.IsPairwiseIndependentHash` from `CslibFrontier`. | Reuses canonical upstream definition directly; non-vacuously inhabited by `counterexampleHash_pairwiseIndependent`. | `FAITHFUL` |
| Fact `fact:one-collision` (`main.tex:585-589`) | `Papers.arxiv_2403_02543.fact_one_collision_disproof`, `Papers.arxiv_2403_02543.fact_one_collision_threeWise`, `Papers.arxiv_2403_02543.unique_pair_collision_threeWise` | Source assumes pairwise independence and `2|S| - 4 ≤ |R| ≤ 3|S| - 3`. Lean disproves the pairwise statement (`|S| = 5`, `R = ZMod 11`, exact unique-collision probability `0`) and proves the sharp `3`-wise independent version (`|S| ≥ 2`, `1 ≤ |R|`, `2|S| - 4 ≤ |R| ≤ 3|S| - 3`). | Disproof proves exact density `0 < 1/6`; repair proves density `≥ 1/6` (and per-pair isolated collision bound `(1/|R|)(1 - (|S|-2)/|R|)`) via Bonferroni inclusion-exclusion. | Canonical `Cslib.Probability.IsKWiseIndependentHash`, `Finset.dens`, `ZMod 11`. | Both disproof and `3`-wise repair proved strictly under standard Lean axioms; explicit P-time `3`-wise family over `GF(2^{2 · 3^r})` constructed in `GFHash.lean`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma `lemma:generalized-juggle` (`main.tex:608-615`) | `Papers.arxiv_2403_02543.lemma_generalized_juggle` | Given `ℓ`-qubit uniform superposition over unknown nonempty `S ⊆ {0,1}^ℓ` with `|S| ≤ M(ℓ) = poly(ℓ)`, a `P`-uniform `DQP` circuit and classical extractor recover `S` with probability `≥ 1 - e^{-ℓ}` under every valid `T`. | Exact Lean theorem parameterized by any P-time computable `M : ℕ → ℕ` (`1 ≤ M ℓ`), quantifying universally over valid `T`, `ℓ`, and nonempty `S` with `|S| ≤ M ℓ`. | `DQPGate`, `ComputableInPolyTime`, `IsValidHiddenVariableTheory`, `hashJuggleStep`, `gfHash3`. | Uses the explicit `3`-wise independent hash family (`GFHash.lean`) and clean reversible hash compiler (`JuggleHashCore.lean`) under standard Lean axioms. | `FAITHFUL` |
| Theorem `thm:dqma=nexp` (`main.tex:641-643`) | `Papers.arxiv_2403_02543.thm_dqma_eq_nexp` | No extra hypotheses; standard `DQMA_std` (`c = 2/3`, `s = 1/3`) and `NEXP encBits`. | `DQMA_std = NEXP encBits`, combining `DQMA_subset_NEXP` and `NEXP_subset_DQMA`. | `DQMA_std`, `Cslib.Complexity.NEXP`, `encBits`, `DQPVerifier`, `IsValidHiddenVariableTheory`. | Standard Lean axioms only; non-vacuity proved by `dqpVerifier_nonvacuity`; `DQMA_subset_NEXP` uses `T_flow` and `NEXP_subset_DQMA` uses hash-assisted juggling and phase-agnostic escape sweeps. | `FAITHFUL` |
| Theorem `thm:dqp/qpoly=all` (`main.tex:664-666`) | `Papers.arxiv_2403_02543.thm_dqp_qpoly_eq_all` | No extra hypotheses; standard `DQPQPoly_std` (`c = 2/3`, `s = 1/3`) and `ALL = Set.univ`. | `DQPQPoly_std = ALL` (every decision language `L ⊆ {0, 1}^*` is decided by a P-uniform `DQPVerifier` with polynomial-size quantum advice under every valid `T`). | `DQPQPoly_std`, `ALL`, `multilinearExtension`, `allVerifier`, `allAdvice`, `hashJuggleStep`. | Standard Lean axioms only; handles both `n = 0` and `n ≥ 1` uniformly via projective-line extrapolation (`neg_sum_line_eval_eq`). | `FAITHFUL` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2403.02543`), two
compiled statements required sharp repairs, each documented below with a compiling disproof
under standard Lean axioms and a verified repair powering all downstream theorems:

1. **Theorem `mipnexp` (`main.tex:309–311`, `arXiv:2403.02543`) — soundness threshold for a
   fixed size-`8` alphabet**:
   - *Observation*: Theorem `mipnexp` states that for a fixed size-`8` alphabet `Σ` and *any*
     constant `s ∈ (0, 1)`, `PCP_{1, s}[poly(n), 2]_Σ = NEXP`. However, for any 2-query PCP
     over an alphabet of size `K` with perfect completeness `c = 1` and soundness `s < 1 / K²`,
     a uniformly random assignment to the two queried positions already satisfies the verifier
     with probability at least `1 / K² > s` whenever every random string admits some accepting
     pair of answers. Hence a language is in `PCP_{1, s}[poly(n), 2]_{Fin K}` for `s < 1 / K²`
     only if it lies in `coNP` (check whether some random string has no accepting answer pair).
     For `K = 8`, this gives `PCP_{1, s}[poly(n), 2]_{Fin 8} ⊆ coNP` for all `s < 1 / 64`,
     which strictly separates the class from `NEXP` by the nondeterministic time hierarchy.
   - *Disproof*: `Papers.arxiv_2403_02543.PCPAlphaPoly_subset_coNP_of_lt`,
     `Papers.arxiv_2403_02543.mipnexp_disproof_small_soundness`, and
     `Papers.arxiv_2403_02543.mipnexp_ne_of_lt_inv_64` (`PCPBounds.lean`) prove unconditionally
     under standard Lean axioms that `PCPAlphaPoly 1 s 2 (encFin 8) encBits ≠ NEXP encBits` for
     every `s < 1 / 64`.
   - *Sharp repairs*: `PCPNEXP.lean` proves both intended statements unconditionally:
     - `Papers.arxiv_2403_02543.mipnexp_fin8`: over the fixed size-`8` alphabet `Fin 8`, there
       exists a constant `s₀ < 1` (`s₀ = 1 - 1 / 5120000`) such that for every `s ∈ [s₀, 1)`,
       `PCPAlphaPoly 1 s 2 (encFin 8) encBits = NEXP encBits`.
     - `Papers.arxiv_2403_02543.mipnexp_const_alphabet`: for every constant `s ∈ (0, 1)`,
       there exists a constant alphabet size `K ≥ 2` (obtained by parallel repetition) such that
       `PCPAlphaPoly 1 s 2 (encFin K) encBits = NEXP encBits`.
     As noted right after Theorem `mipnexp` in `main.tex:313`, the proofs of `PDQMA = NEXP` and
     `DQMA = NEXP` only require a constant-size alphabet with constant soundness `s < 1` (and
     work directly from `mipnexp_const_alphabet` or `mipnexp_fin8`).

2. **Fact `fact:one-collision` (`main.tex:585–589`, `arXiv:2403.02543`) — pairwise vs. `3`-wise
   independence for unique hash collisions**:
   - *Observation*: Fact `fact:one-collision` states that for a *pairwise* independent hash
     family `H = {h : {0, 1}^ℓ → R}` with `2 |S| - 4 ≤ |R| ≤ 3 |S| - 3`, a fixed `x ∈ S`
     collides with exactly one other `y ∈ S` with probability at least `1 / 6`. The proof at
     `main.tex:590–604` writes this probability as `((|S| - 1) / |R|) (1 - 1 / |R|)^{|S| - 2}`,
     which implicitly assumes mutual independence among collision events `{h(x) = h(y)}`. Under
     pairwise independence alone, the affine family `h_{(a, b)}(z) = a z + b` over `ZMod 11`
     on a `5`-element subset `S ⊆ {0, 1}^3` satisfies `6 = 2 |S| - 4 ≤ 11 ≤ 12 = 3 |S| - 3`,
     yet every `a ≠ 0` is injective (producing `0` collisions) while `a = 0` is constant
     (producing `4` collisions), giving exact unique-collision probability `0`.
   - *Disproof*: `Papers.arxiv_2403_02543.fact_one_collision_disproof` (`HashCollision.lean`)
     verifies pairwise independence (`counterexampleHash_pairwiseIndependent`), cardinality
     bounds (`card_counterexampleSet`, `counterexampleElem_mem`), and exact unique-collision
     density `0` under standard Lean axioms.
   - *Sharp repair*: Replacing pairwise independence by `3`-wise independence yields the exact
     Bonferroni inclusion-exclusion bound `((|S| - 1) / |R|) (1 - (|S| - 2) / |R|) ≥ 1 / 6`
     (`Papers.arxiv_2403_02543.fact_one_collision_threeWise`) and the per-pair isolated
     collision lower bound `(1 / |R|) (1 - (|S| - 2) / |R|)`
     (`Papers.arxiv_2403_02543.unique_pair_collision_threeWise`). Moreover, `GFHash.lean`
     constructs an explicit polynomial-time computable `3`-wise independent hash family
     `gfHash3` over `GF(2^{2 · 3^r}) = 𝔽₂[X] / (X^{2 · 3^r} + X^{3^r} + 1)` with power-of-two
     seed and output sizes, allowing `lemma_generalized_juggle`, `thm_dqma_eq_nexp`, and
     `thm_dqp_qpoly_eq_all` to be proved in full generality.
