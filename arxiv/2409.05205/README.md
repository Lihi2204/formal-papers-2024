# Formalization of *Efficient Homomorphically Encrypted Convolutional Neural Network Without Rotation*

## Source & Attribution

- **Title**: *Efficient Homomorphically Encrypted Convolutional Neural Network Without Rotation*
- **Author(s)**: Sajjad Akherati, Xinmiao Zhang
- **Copyright**: Copyright © 2024 Sajjad Akherati, Xinmiao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05205 (`arXiv:2409.05205`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, polynomial packing schemes, server-client
homomorphic evaluation algorithms, complexity counts, ReLU Garbled Circuit masking protocol,
Ring-LWE / Module-LWE security analysis, and noise variance bounds of Sajjad Akherati and
Xinmiao Zhang, *Efficient Homomorphically Encrypted Convolutional Neural Network Without
Rotation* (`arXiv:2409.05205`, Sections II–IV.A). Every theorem is proved unconditionally in
Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s, using canonical upstream carriers from `Mathlib`, `TauCeti`, `Cslib`, and
`CslibFrontier` (`Cslib.Negacyclic`, `Cslib.Crypto.negacyclicEquiv`, `Cslib.Crypto.ModuleLWE`,
`Cslib.Probability.PMF.uniformOfFintype`, `TauCeti.Neuromanifold.reluActivation`,
`Mathlib.Data.Matrix.Mul`, and `Mathlib.Probability.Moments.Variance`).

Empirical benchmark measurements in Section IV (CIFAR-10/100 accuracy, wall-clock latency
simulations, and Table II/IV timing comparisons) are experimental evaluations rather than
mathematical theorems and are outside formalization scope; the exact algebraic slot, bandwidth,
and row-block counts underlying Tables I and III are formalized.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2409_05205.lean](Papers/arxiv_2409_05205/) | Public re-export umbrella for `Papers.arxiv_2409_05205` |
| [Defs.lean](Papers/arxiv_2409_05205/Defs.lean) | Negacyclic monomials `X^e mod (X^N + 1)` over `Cslib.Negacyclic R N` bridged to `AdjoinRoot (X^N + 1)`, algebraic CKKS operations, 2D CNN convolution & FC operators, and ReLU equivalence |
| [ConvLayer.lean](Papers/arxiv_2409_05205/ConvLayer.lean) | ConvFHE and proposed shifted filter packings (`eq:i_batch`, `eq:k_batch`, `eq:k_batch_new`), zero-collision slot extraction, exact extracted-slot count `N * c_o / c_i`, and Algorithm 1 (`alg:proposed_ext`) |
| [FcLayer.lean](Papers/arxiv_2409_05205/FcLayer.lean) | Theorem 1 (`thm:fc for sparse`) in `Cslib.Negacyclic` and `AdjoinRoot`, zero-padding and row-block extensions, Algorithm 2 (`alg:proposed_fc`), and ReLU-GC additive secret sharing |
| [SecurityNoise.lean](Papers/arxiv_2409_05205/SecurityNoise.lean) | Rank-1 `Cslib.Crypto.ModuleLWE` security correspondence and invertible scaling equivalence, CKKS ternary moments, `v * s * e_Δ` variance identity `h * (N / 2) * Δ^2 * σ^2`, factor-of-2 reduction vs. rotation noise, and concrete non-vacuity witnesses |

## Correspondence to `main.tex`

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2409_05205` |
| :--- | :--- |
| Section II.A, Eqs. (1)–(2) (`main.tex:101-130`) | `CkksPublicKey`, `CkksCiphertext`, `ckksKeyGen`, `ckksEncrypt`, `ckksDecryptInner`, `ckksAdd`, `ckksMulPlain`, `ckksDecryptInner_encrypt`, `ckksDecryptInner_add`, `ckksDecryptInner_mulPlain`, `ckksSplitDecrypt_eq` |
| Section II.B, Eqs. (3)–(4) & ReLU (`main.tex:136-152`) | `sisoConv`, `batchConv`, `fcEval`, `reluSignFormula`, `reluSignFormula_eq_max`, `reluSignFormula_eq_reluActivation` |
| Section II.C, Eqs. (5)–(6) (`main.tex:191-196`) | `convSisoInputPoly`, `convSisoFilterPoly`, `convStridedInputPoly`, `convStridedFilterPoly`, `convBatchInputPoly`, `convBatchFilterPoly`, `coeffs_convSisoInputPoly_mul_filterPoly`, `coeffs_convStridedInputPoly_mul_filterPoly`, `coeffs_convBatchInputPoly_mul_filterPoly` |
| Section III.A, Eq. (7)–(9) (`main.tex:247, 255-263`) | `ckksEncryptC1_mul_plain`, `convProposedFilterPoly`, `convProposedFilterPoly_eq_monomial_mul`, `convServerEvalChannel_proposed_eq`, `coeffs_convBatchInputPoly_mul_proposedFilterPoly` |
| Section III.A, Algorithm 1 (`alg:proposed_ext`, `main.tex:209-242`) & Table I (`main.tex:410`) | `convInitServerPoly`, `convServerEvalChannel`, `convClientEvalChannel`, `convExtractSlots`, `convNoisePoly`, `convProtocolRun`, `convSlot_injective`, `card_convValidSlots`, `convProtocolRun_slot`, `convProtocolRun_recovers_batchConv` |
| Section III.B, Eqs. (10)–(12) & Theorem 1 (`thm:fc for sparse`, `main.tex:285-308`) | `coeffs_mul_eq_sub_sum`, `fcInputPoly`, `fcWeightPoly`, `fcBiasPoly`, `coeffs_fcInputPoly_mul_weightPoly`, `theorem_fc_for_sparse`, `theorem_fc_for_sparse_adjoinRoot` |
| Section III.B, zero-padding & row-block decomposition (`main.tex:279, 612`, Table III) | `fcPadInput`, `fcPadWeight`, `fcPadBias`, `theorem_fc_zero_padded`, `fcRowBlockCount`, `fcRowBlockCount_mul_ge`, `theorem_fc_row_block_decomposition` |
| Section III.B, Algorithm 2 (`alg:proposed_fc`, `main.tex:309-345`) | `fcInitServerPoly`, `fcServerEval`, `fcClientEval`, `fcNoisePoly`, `fcProtocolRun`, `fcProtocolRun_eq`, `fcProtocolRun_recovers_fcEval`, `fcProtocolRun_first_no_only` |
| Section III.C, ReLU-GC additive secret sharing (`main.tex:356-360`) | `reluGcProtocolStep`, `reluGcProtocolStep_eq_encrypt_relu`, `additiveMask_uniform_of_uniform` |
| Section III.D, Security analysis (`sec:security_analysis`, `main.tex:380`) | `convInitServerPoly_eq_moduleLWE_sample`, `fcInitServerPoly_eq_moduleLWE_sample`, `ckksKeyGen_b_eq_moduleLWE_sample`, `moduleLWE_sample_scale`, `moduleLWE_advantage_scale_unit`, `serverInit_indistinguishable_of_decisionModuleLWE` |
| Section III.D, Noise variance analysis (`sec:security_analysis`, `main.tex:111, 382-384`) | `sum_sq_rotMatrix_row`, `ckksTernaryMeasure`, `integral_id_ckksTernaryMeasure`, `variance_id_ckksTernaryMeasure`, `variance_proposed_c1_noise_eq`, `variance_proposed_c1_noise_le`, `variance_original_rotation_noise_eq`, `variance_proposed_le_half_original`, `variance_combined_r_noise_le` |
| Non-vacuity witnesses | `conv_protocol_nonvacuity_witness`, `fc_protocol_nonvacuity_witness`, `noise_variance_nonvacuity_witness` |

## Formalization Notes

1. **Upper summation limit in `eq:i(x) formula` (`main.tex:285`, `arXiv:2409.05205`)**:
   Equation (10) (`main.tex:285`) writes $i(X) = \sum_{l=0}^{N-1} I_l X^{l n_o}$, whereas the FC
   input vector $I$ has length $n_i$ (not $N = n_i n_o$) and the proof of Theorem 1
   (`main.tex:299-305`) uses indices $0 \le l < n_i$. We define `fcInputPoly` over `l : Fin n_i`
   and prove `theorem_fc_for_sparse` and `theorem_fc_for_sparse_adjoinRoot` unconditionally over
   any commutative ring. The compiling witness
   `Papers.arxiv_2409_05205.fc_literal_N_summation_counterexample` verifies that literally
   summing up to $N - 1$ on an arbitrary length-$N$ vector wraps $X^{n_i n_o} = X^N = -1$ into the
   degree-$0$ coefficient and invalidates Theorem 1.

2. **Explicit scaling factor $\Delta$ in ConvFHE packing (`main.tex:191`, `arXiv:2409.05205`)**:
   In `main.tex:191`, $f^{(m,n)}(X)$ includes the scaling factor $\Delta$ on the filter weights,
   and the text notes that the $(k h_i + l)$-th coefficient of $i^{(m)}(X) \cdot f^{(m,n)}(X)$
   recovers the convolution result (before CKKS rescaling/decoding by $\Delta^{-1}$). Our
   theorems (`coeffs_convSisoInputPoly_mul_filterPoly`,
   `coeffs_convBatchInputPoly_mul_filterPoly`,
   `coeffs_convBatchInputPoly_mul_proposedFilterPoly`, and `convProtocolRun_recovers_batchConv`)
   retain the exact algebraic scalar factor `Δ` (and `Δ_in * Δ` when the input is also scaled by
   `Δ_in`), recovering the unscaled convolution when `Δ = 1` or after division by `Δ`.

3. **Combined noise variance and $h N \gg 1$ approximation (`main.tex:248, 382`, `arXiv:2409.05205`)**:
   Section III.D (`main.tex:382`) proves that each coefficient of $v(X) s(X) e_\Delta^{(n)}(X)$
   has variance at most $h \frac{N}{2} \Delta^2 \sigma^2$, which we formalize with both exact
   equality (`variance_proposed_c1_noise_eq`) and upper bound (`variance_proposed_c1_noise_le`)
   under the CKKS ternary distribution (`ckksTernaryMeasure`, mean $0$, variance $1/2$). When
   combining an uncorrelated $c_0^r$ noise of variance $\Delta^2 \sigma^2$ with the $c_1^r$ noise,
   the exact combined bound is $(1 + h \frac{N}{2}) \Delta^2 \sigma^2$
   (`variance_combined_r_noise_le`), which asymptotically matches $h \frac{N}{2} \Delta^2 \sigma^2$
   when $h N \gg 1$ and remains at most $h N \Delta^2 \sigma^2$ whenever $h N \ge 2$. (This exact
   variance calculation in `main.tex:382` also supersedes the heuristic remark in `main.tex:248`
   that $v(X) e_\Delta^{(n)}(X)$ has the same variance as $e_\Delta^{(n)}(X)$.)

4. **Public-key error term in ReLU-GC re-encryption (`main.tex:360`, `arXiv:2409.05205`)**:
   In `main.tex:360`, the re-encryption formula omits the small public-key noise term $v(X) e(X)$
   arising from $b(X) = -a(X)s(X) + e(X)$. Our `reluGcProtocolStep_eq_encrypt_relu` retains the
   full CKKS `ckksEncryptC0` encryption with $b(X) = -a(X)s(X) + e(X)$, showing that server-side
   subtraction of $\phi_2(X)$ still recovers the exact fresh $c_0$-encryption of $\mathrm{ReLU}(r)$.
