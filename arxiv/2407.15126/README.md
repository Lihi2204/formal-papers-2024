# Quantum Truncated Differential and Boomerang Attack

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Huiqin Xie and Li Yang, *Quantum Truncated Differential and Boomerang Attack* (`arXiv:2407.15126`). All definitions, algorithms, theorems, complexity formulas, and concrete non-vacuity witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Quantum Truncated Differential and Boomerang Attack*
- **Author(s)**: Huiqin Xie, Li Yang
- **Copyright**: Copyright © 2024 Huiqin Xie, Li Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15126 (`arXiv:2407.15126v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Reused Upstream Carriers

All paper declarations live in `namespace Papers.arxiv_2407_15126` and build directly on upstream `Cslib` and `CslibFrontier` mathematical carriers:

- **Bit strings & Boolean functions**: `Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.BitString.fstBits`, `Cslib.BitString.sndBits`, `Cslib.BitString.signVal`, and `Cslib.BitString.dotProduct_eq_parityOn`.
- **Walsh–Hadamard analysis**: `Cslib.BitString.fourierCoeff`, `Cslib.BitString.sum_fourierCoeff_sq_signVal`, `Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul`, and `Cslib.BitString.fourierCoeff_comp_add`.
- **Truncated differences**: `Cslib.BitString.PartialAssignment` (`none` for `*`, `some b` for predicted bit `b`), `PartialAssignment.Agrees`, `PartialAssignment.support`, `PartialAssignment.free`, and `PartialAssignment.card_filter_outside_eq`.
- **Quantum circuits, oracles & measurement**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.hadamardTransform`, `Cslib.Quantum.xorQuery`, and `Cslib.Quantum.measure`.
- **Discrete probability**: `PMF`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl`, `Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le`, `Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul`, and `Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le`.

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2407_15126/Defs.lean` | Boolean maps `𝒞_{u,v}`, iterated ciphers `Enc_k^r`, component functions `Enc^t[j]`, differential probabilities, complete differentials `D_f^0, D_f^1, D_f`, `γ_f < 1`, Walsh transform `S_f`, Parseval and autocorrelation–Walsh identities, truncated differences `Ω_b` (`\|Ω_b\| = 2^{n-d}`). |
| `Papers/arxiv_2407_15126/BernsteinVazirani.lean` | Quantum oracles `U_f` and `U_{Enc^r}`, BV quantum states `\|ψ₀⟩`–`\|ψ₃⟩` (Eq. (1)), concrete `(2n+1)`-Hadamard BV circuit (`bvCircuit_eval`), measurement distribution `S_f(y)^2`, autocorrelation–Walsh bridge `Pr[Δx·u = i] = boolDiffProb f Δx i`, Algorithm 1, **Theorem 1**, and **Theorem 2**. |
| `Papers/arxiv_2407_15126/TruncatedDifferential.lean` | Signal-to-noise ratio `α = L/2^d` and `S/N ≥ 2^d σ > 1`, Algorithm 2 (`alg2SamplesPMF`, `ValidAlg2Output`, `alg2PMF`), multi-component union bound (Eq. (3)–(4)), key-averaging Markov lemma, **Theorem 3** (`theorem_3_simultaneous` and `theorem_3` with exact bound `> 1 - n exp(-n)`), and Algorithm 2 gate/qubit/linear-system complexity. |
| `Papers/arxiv_2407_15126/Boomerang.lean` | Right quadruples `IsRightQuadruple`, middle-state cancellation (`boomerang_middle_cancellation`) and sharpness witness (`boomerang_middle_cancellation_counterexample`), random-permutation baseline `2^{-d}`, **Algorithm 3** single-split (`alg3_split_soundness`) and full `r`-round soundness (`alg3_soundness`), and Algorithm 3 gate/qubit complexity. |
| `Papers/arxiv_2407_15126/Witnesses.lean` | Concrete non-degenerate intended-domain witnesses (`bent2`, `nonlinearCipher2`, `witness_theorems_1_and_2`, `witness_snr_theorem_3_and_alg3`, `witness_right_quadruple`) and sharpness witness `theorem_1_universal_quantifier_counterexample`. |
| `Papers/arxiv_2407_15126.lean` | Root entry point re-exporting all modules. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 Differential probability & `D_f^0, D_f^1, D_f` (`main.tex:128-151`) | `iteratedEnc`, `diffProb`, `boolDiffProb`, `completeDiffSet`, `completeDiff`, `mem_completeDiffSet_iff_boolDiffProb_eq_one` |
| §2.2 Quantum oracles `U_f`, `U_{Enc^r}` (`main.tex:154-164`) | `oracleUnitary`, `oracleUnitary_ket`, `cipherOracleUnitary`, `cipherOracleUnitary_ket` |
| §2.3 BV states, Eq. (1), `S_f`, circuit complexity (`main.tex:176-205`) | `walshTransform`, `walshTransform_eq_sum`, `bvStep1_apply`, `bvStep2_apply`, `bvStep3_apply`, `bvStep3_linear`, `bvCircuit`, `bvCircuit_eval`, `bvMeasurePMF_apply_toReal`, `bvGateCount`, `bvQubitCount` |
| §2.3 Algorithm 1 & `γ_f < 1` (`main.tex:215-244`) | `alg1SamplesPMF`, `alg1SolSet`, `alg1Outputs`, `maxNonCompleteDiffProb`, `maxNonCompleteDiffProb_lt_one`, `alg1_mem_solSet_prob` |
| §2.3 Theorem 1 (`main.tex:245-249`) | `theorem_1`, `theorem_1_of_alg1Outputs` |
| §2.3 Theorem 2 (`main.tex:251-255`) | `theorem_2`, `theorem_2_and_alg1Outputs` |
| §3 Truncated differences & SNR (`main.tex:264-289`, `363-366`) | `TruncatedDiff`, `matchingSet`, `card_matchingSet`, `truncDiffProb`, `exactTruncDiffProb`, `avgCountPerPair_eq`, `snr_ge_two_pow_mul`, `snr_gt_one` |
| §3.1 Algorithm 2 (`main.tex:310-359`) | `cipherComponent`, `alg2SamplesPMF`, `alg2SolSet`, `alg2SolUnion`, `disjoint_alg2SolSet`, `ValidAlg2Output`, `alg2Postprocess`, `alg2PMF` |
| §3.2 Theorem 3 & proof steps Eq. (3)–(4) (`main.tex:372-421`) | `multiComponent_diffProb_gt`, `expect_key_exactTruncDiffProb_eq`, `markov_good_keys`, `theorem_3_simultaneous`, `theorem_3` |
| §3.2 Algorithm 2 complexity (`main.tex:425-439`) | `alg2GateCount_eq`, `alg2QubitCount_eq`, `alg2LinearSystemCount` |
| §4 Right quadruples & boomerang cancellation (`main.tex:449-453`) | `IsRightQuadruple`, `boomerang_middle_cancellation`, `boomerang_middle_cancellation_counterexample`, `boomerang_random_perm_prob` |
| §4 Algorithm 3 & soundness (`main.tex:455-478`) | `BoomerangDistinguisher`, `key_intersection_proportion`, `alg3SplitPMF`, `alg3_split_soundness`, `alg3PMF`, `alg3_soundness` |
| §4 Algorithm 3 complexity (`main.tex:480-489`) | `alg3GateCount_eq`, `alg3QubitCount_eq` |

## Formalization Notes

1. **Quantification in Theorem 1 and union bound in Theorem 3 (`main.tex:245-249`, `main.tex:379-421`, `arXiv:2407.15126`)**:
   - Theorem 1 (`main.tex:245-249`) holds unconditionally in its standard pointwise soundness reading (`Papers.arxiv_2407_15126.theorem_1`): for any fixed `Δx ∈ 𝔽₂^n`, `i ∈ 𝔽₂`, `q ≥ 1`, and `0 < ε < 1`, `Pr[Δx ∈ Z^i → 1 - boolDiffProb f Δx i < ε] > 1 - exp(-2 q ε^2)`. Placing a universal quantifier `∀ Δx ∈ Z^i` inside the probability without an extra union-bound factor does not hold in general; `Papers.arxiv_2407_15126.theorem_1_universal_quantifier_counterexample` exhibits this on the 2-bit bent function `bent2` at `q = 1, ε = 1/3`, where the universally quantified event has probability `0 < 1 - exp(-2/9)`.
   - In the proof of Theorem 3 (`main.tex:379-421`), the output vector `a` is selected from the random solution sets `Z_j` produced by Algorithm 2 rather than fixed in advance. Nevertheless, because `q(n) = τ(n)^2 n^3 / (2 (1 - σ)^2)` grows cubically in `n` and the Step 14 filter enforces `2^d σ > 1`, the exact Bernoulli tail `(1 - ε)^q + ε^q` beats a full union bound over all `n (2^n - 1)` pairs `(j, a)` (`Papers.arxiv_2407_15126.alg2_union_tail_lt_exp_neg`). Consequently, Theorem 3 holds literally with the paper's exact probability lower bound `1 - n exp(-n)` for every `n ≥ 1`, `m : ℕ`, `0 < σ < 1`, and `τ > 0`, both simultaneously over all valid outputs (`theorem_3_simultaneous`) and on the concrete randomized Algorithm 2 distribution (`theorem_3`).
2. **Coordinate coverage in boomerang middle-state cancellation (`main.tex:451`, `arXiv:2407.15126`)**:
   - Section 4 (`main.tex:451`) states that if `Enc_k^{t₁}(P) ⊕ Enc_k^{t₁}(P') ~ Δ̄y`, `Enc_k^{t₁}(P) ⊕ Enc_k^{t₁}(Q) ~ ∇̄y`, and `Enc_k^{t₁}(P') ⊕ Enc_k^{t₁}(Q') ~ ∇̄y`, then `Enc_k^{t₁}(Q) ⊕ Enc_k^{t₁}(Q') ~ Δ̄y`. This holds whenever every coordinate predicted by `Δ̄y` is also predicted by `∇̄y` (`Δy.support ⊆ Γy.support`, e.g., whenever `∇̄y` is a complete difference), as proved in `Papers.arxiv_2407_15126.boomerang_middle_cancellation`.
   - When `∇̄y` leaves a coordinate predicted by `Δ̄y` unpredicted (`*`), the conclusion need not hold, as shown by the compiling `n = 1` counterexample `Papers.arxiv_2407_15126.boomerang_middle_cancellation_counterexample`.
3. **Minor notation clarifications**:
   - In `main.tex:198`, the codomain of the Walsh transform `S_f` is written `𝔽₂`, while the defining formula (`main.tex:199`) and Parseval sum (`main.tex:203`) are real-valued; `walshTransform` maps into `ℝ`.
   - In `main.tex:365`, `N/S` denotes `S/N`; in `main.tex:477`, the Step 4 single-cipher key proportion is `1 - 1/τ(n)` (yielding `1 - 2/τ(n)` after intersecting the Step 3 and Step 4 key subsets, `key_intersection_proportion`); and in `main.tex:480`, the loop index ranges over `t₁ = 1, …, r` matching Algorithm 3 (`main.tex:466`) and the gate-count sum (`main.tex:482-485`).
