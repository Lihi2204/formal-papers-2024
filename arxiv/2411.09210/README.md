# Classical Verification of Quantum Learning Advantages with Noises (`arXiv:2411.09210`)

Lean 4 (`v4.36.0`) formalization of Yinghao Ma, Jiaxi Su, and Dong-Ling Deng,
*"Classical Verification of Quantum Learning Advantages with Noises"* (`arXiv:2411.09210`).

Every compiled mathematical definition, equation, theorem, and corollary in
`main.tex` is formalized and proved with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Classical Verification of Quantum Learning Advantages with Noises*
- **Author(s)**: Yinghao Ma, Jiaxi Su, Dong-Ling Deng
- **Copyright**: Copyright © 2024 Yinghao Ma, Jiaxi Su, Dong-Ling Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09210 (`arXiv:2411.09210`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All declarations live in `namespace Papers.arxiv_2411_09210` and build directly on canonical
upstream definitions from `Mathlib`, `Cslib` (`Cslib.BitString`, `Cslib.Algorithms.Lean.TimeM`),
and `CslibFrontier` (`Cslib.BooleanAnalysis`, `Cslib.Quantum`, `Cslib.Probability.PMF`,
`CslibFrontier.Probability.Concentration`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2411_09210` | Description |
| :--- | :--- | :--- |
| Eq. (1) (`main.tex:139-142`) | `quantumExampleState`, `norm_quantumExampleState`, `quantumExampleState_measure_eq_randomExample` | Quantum example state `\|ψ_f⟩ = 2^{-n/2} ∑_x \|x, f(x)⟩` and reduction to classical random examples upon computational-basis measurement. |
| Eq. (2) (`main.tex:145-149`) | `qfsCircuit`, `qfsCircuit_length`, `qfs_output_state`, `qfs_measure_last_true_prob`, `qfs_measure_cond_last_true`, `qfs_measure_last_false` | Hadamard QFS circuit `H^{⊗(n+1)} \|ψ_f⟩`, `Pr[y = 1] = 1/2`, and post-measurement conditional distribution `p₀(s) = ĝ(s)²` (collapse to `\|0⟩` on `y = 0`). |
| Eq. (3) (`main.tex:154-156`) | `bitFlipNoiseDist`, `bitFlipNoiseDist_apply_toReal` | Independent bit-flip measurement noise channel `p_η(s) = ∑_{s'} η^{d_H(s,s')} (1 - η)^{n - d_H(s,s')} p₀(s')`. |
| Lemma S3 (`main.tex:170`) | `pairMismatchProb_le_eta`, `nearestMatchPMF_ne_le` | Pairwise Hamming mismatch probability upper bound `≤ η` and nearest-neighbor mis-assignment bound `≤ \|L'\| · η`. |
| Theorem 1 (`\label{T noise1}`, `main.tex:159-171`) | `noisy_qfs_error_rectification`, `errorRectSampleCount_le`, `errorRectRunM_time_le`, `errorRectPeakSpace_le` | Classical error-rectification algorithm finding `L` with `\|L\| ≤ ⌊2 / θ⌋` and `H = {s \| p₀(s) ≥ θ} ⊆ L` with probability `≥ 1 - δ` for `η ≤ θ / 10`, using `k = O(log(n / δ) / θ²)` noisy samples, `Õ(n² log(n / δ) / θ³)` time, and `O(n log(n / δ) / θ²)` space. |
| Corollary 1 (`\label{T noise2}`, `main.tex:180-195`) | `noisy_qfs_fourier_estimation`, `fourierEstQfsSamples_le`, `fourierEstClassicalSamples_le`, `fourierEstRunM_time_le`, `fourierEstPeakSpace_le` | Succinct Fourier estimator `g̃` with `‖g̃‖₀ ≤ ⌊2 / ε²⌋` and `‖ĝ - g̃‖_∞ ≤ ε` with probability `≥ 1 - δ` for `η ≤ ε² / 10`, using `k = O(log(n / δ) / ε⁴)` noisy QFS samples, `k' = O(log(1 / (ε δ)) / ε²)` classical random examples, `Õ(n² log(n / δ) / ε⁶)` time, and `O(n log(n / δ) / ε⁴)` space. |
| Eqs. (5)–(6) & depolarizing extension (`main.tex:197-202`) | `depolarizingChannel`, `depolarizingChannel_hadamard_comp`, `depolarizedQfs_cond_last_true`, `depolarizing_qfs_error_rectification` | Single-qubit depolarizing channel `Λ_dep(ρ) = (1 - η_dep) ρ + η_dep (I / 2)` before and after Hadamard gates reduces to effective bit-flip noise with `η_eff = η_dep - η_dep² / 2` and `p_{0,eff}(s) = (1 - η_eff) p₀(s) + η_eff δ_{s,0}`, enabling the same error rectification. |
| Theorem 2 (`\label{T pac}`, `main.tex:207-217`) | `noisy_agnostic_parity_learning` | Noisy quantum `1`-agnostic parity learning outputting `s₀` with `L_f(s₀ · x) ≤ min_s L_f(s · x) + ε` with probability `≥ 1 - δ` for `η ≤ ε² / 10`, with the same sample, time, and space complexities as Corollary 1. |
| Theorem 3 (`\label{Thm-IntProof}`, `main.tex:227-245`) | `interactive_proof_agnostic_parity`, `interactive_proof_agnostic_parity_efficient`, `parityVerifier_soundness`, `parseval_verification_gap`, `verifierStep2Samples_le`, `verifierStep3Samples_le` | One-round classical-quantum interactive proof protocol `(V, P)` for `1`-agnostic parity learning of `τ`-Fourier-granular functions: completeness `≥ 1 - δ` (both literal `η ≤ ε² / 10` and efficient Theorem-1 prover for `η ≤ τ² / 10`) and unconditional soundness `≤ δ / 3 ≤ δ` against all computationally unbounded provers `P'`. |
| Step-3 counterexample & joint witnesses | `step3_argmax_on_L_counterexample`, `nonvacuity_and2_granular`, `nonvacuity_joint_theorems_instantiation` | Compiling counterexample to restricting Step 3's argmax to `L`, plus unconditional non-degenerate joint witnesses on the 2-bit AND function. |

## Modules

- `Papers/arxiv_2411_09210.lean`: Root umbrella module re-exporting all submodules below.
- `Papers/arxiv_2411_09210/Defs.lean`: Boolean Fourier analysis (`fourierHat`, Parseval), parity loss, bit-flip noise channel (Eq. (3)), heavy sets, `τ`-granularity (`IsFourierGranular`), and prefix marginals.
- `Papers/arxiv_2411_09210/QuantumQFS.lean`: Quantum example state (Eq. (1)), Hadamard QFS circuit (Eq. (2)), computational-basis measurement laws, and depolarizing-channel reduction (Eqs. (5)–(6)).
- `Papers/arxiv_2411_09210/Concentration.lean`: Pairwise Hamming mismatch bound (Lemma S3), nearest-neighbor matching PMF, Bernoulli Chernoff tails, and empirical Fourier Hoeffding bound.
- `Papers/arxiv_2411_09210/ErrorRectAlgo.lean`: Iterative prefix-extension error-rectification PMF (`errorRectificationPMF`), explicit sample count bound, and computable `TimeM` implementation with formal time and space complexity bounds.
- `Papers/arxiv_2411_09210/ErrorRectEvents.lean`: Inductive good-event probability bounds (`GoodS`, `GoodG2`, `GoodG3`) for Theorem 1.
- `Papers/arxiv_2411_09210/ErrorRectification.lean`: Proof of Theorem 1 (`noisy_qfs_error_rectification`).
- `Papers/arxiv_2411_09210/AgnosticParity.lean`: Proofs of Corollary 1 (`noisy_qfs_fourier_estimation`), depolarizing-noise error rectification (`depolarizing_qfs_error_rectification`), and Theorem 2 (`noisy_agnostic_parity_learning`).
- `Papers/arxiv_2411_09210/InteractiveProof.lean`: Proof of Theorem 3 (`interactive_proof_agnostic_parity`, `interactive_proof_agnostic_parity_efficient`, `parityVerifier_soundness`), verifier sample bounds, Step-3 counterexample (`step3_argmax_on_L_counterexample`), and joint non-vacuity witnesses.

## Formalization Notes

1. **Global maximization in Step 3 of Theorem 3 (`main.tex:241`, `arXiv:2411.09210`)**:
   In the proof sketch of Theorem 3 (`main.tex:241`), Step 3 selects `s₀ = argmax_{s ∈ L} g̃(s)`
   over the candidate set `L` (also writing `g̃` where Step 3 defines `g̃'`). Restricting the
   maximum strictly to `s ∈ L` fails whenever every nonzero Fourier coefficient of `f` is negative,
   because any `s ∉ L` has `ĝ(s) = 0`, giving strictly better loss `1 / 2` than every `s ∈ L` with
   `ĝ(s) < 0`. This is formalized as a compiling counterexample under standard Lean axioms in
   `Papers.arxiv_2411_09210.step3_argmax_on_L_counterexample` (`n = 1`, `f(x) = true`,
   `ĝ(0) = -1`, `ĝ(1) = 0`, `τ = 1`, `ε = 1/4`, `L = H = {0}`): `f` is `1`-granular and `L = H`
   passes Step 2 with exact Parseval sum `1`, yet `optParityLoss f = 1/2` while every `s₀ ∈ L` has
   loss `1 > 1/2 + 1/4`. Extending `g̃'` by `0` outside `L` and maximizing globally over `{0, 1}ⁿ`
   via `argmaxSuccinct` (matching Theorem 2) preserves efficiency (at most one element outside `L`
   need be compared against `0`) and completes the proof of Theorem 3.

2. **Noise-threshold parameter regimes in Theorem 3 (`main.tex:230,239`, `arXiv:2411.09210`)**:
   Step 1 of the proof (`main.tex:239`) invokes Theorem 1 with threshold `θ = τ²`, which requires
   bit-flip noise strength `η ≤ τ² / 10`. This efficient Theorem-1 prover is formalized directly in
   `Papers.arxiv_2411_09210.interactive_proof_agnostic_parity_efficient` and covers the
   `η ≤ ε² / 10` threshold whenever `ε ≤ τ`. To additionally satisfy the literal statement of
   Theorem 3 (`main.tex:227-234`) with no extra relation between `τ` and `ε`,
   `Papers.arxiv_2411_09210.interactive_proof_agnostic_parity` uses the efficient Theorem-1 prover
   whenever `η ≤ τ² / 10` and falls back to unbiased noise deconvolution on noisy QFS samples
   (`deconvProverPMF`) in the complementary regime `τ² / 10 < η ≤ ε² / 10 < 1 / 2`, while keeping
   the exact efficient one-round classical verifier `parityVerifierPMF` unchanged.
