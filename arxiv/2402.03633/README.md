# Lossy Cryptography from Code-Based Assumptions (`arXiv:2402.03633`)

Lean 4 (`v4.36.0`) formalization of *Lossy Cryptography from Code-Based Assumptions* by Quang Dao
and Aayush Jain (`arXiv:2402.03633v1`, https://arxiv.org/abs/2402.03633v1). All declarations live in
`namespace Papers.arxiv_2402_03633` and are verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom or `megatheorem` axioms, while
computational LPN and Dense-Sparse LPN hardness assumptions are passed as explicit `Prop` binders
matching Section 4 of the paper.

## Source & Attribution

- **Title**: *Lossy Cryptography from Code-Based Assumptions*
- **Author(s)**: Quang Dao, Aayush Jain
- **Copyright**: Copyright © 2024 Quang Dao, Aayush Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03633v1 (`arXiv:2402.03633v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - Cryptographic security reductions (`Papers.arxiv_2402_03633.isDSLPNPolyHard_of_denseSparseIndistinguishable_and_lpn`, `Papers.arxiv_2402_03633.crhfConstruction_isCRHF`, `Papers.arxiv_2402_03633.aboltdfConstruction_isABOLTDF`, `Papers.arxiv_2402_03633.ltdfConstruction_isLTDF`) take non-uniform De Morgan circuit hardness predicates (`Papers.arxiv_2402_03633.IsLPNPolyHard`, `Papers.arxiv_2402_03633.IsDenseSparseIndistinguishable`, `Papers.arxiv_2402_03633.IsDSLPNPolyHard`) as explicit `Prop` hypotheses matching Definitions 3.7, 4.1, 4.6, 4.7 and Assumption 2.1 of the source paper.

## Module Architecture & Main Results

- `Papers/arxiv-2402.03633/Defs.lean`: Core definitions for non-uniform polynomial-size De Morgan Boolean circuit indistinguishability (`Papers.arxiv_2402_03633.CircuitIndistinguishable`), finite-field Bernoulli distributions and linear-form bias (`Papers.arxiv_2402_03633.fieldBernoulliPMF`, `Papers.arxiv_2402_03633.vecBernoulliPMF`, `Papers.arxiv_2402_03633.vectorBias`, Definition 3.1), Hamming spheres and regular Hamming balls (`Papers.arxiv_2402_03633.hammingSphereZero`, `Papers.arxiv_2402_03633.hammingBallLe`, `Papers.arxiv_2402_03633.regularHammingBall`), the binary gadget matrix and block sparsification (`Papers.arxiv_2402_03633.gadgetMatrix`, `Papers.arxiv_2402_03633.sparsify`, Definition 3.6 & Section 5.1), standard and Dense-Sparse LPN (`Papers.arxiv_2402_03633.IsLPNPolyHard`, `Papers.arxiv_2402_03633.IsGoodSparseDist`, `Papers.arxiv_2402_03633.IsDenseSparseIndistinguishable`, `Papers.arxiv_2402_03633.IsDSLPNPolyHard`, Definitions 3.7, 4.2, 4.6, 4.7), CRHF families (`Papers.arxiv_2402_03633.CRHFFamily`, `Papers.arxiv_2402_03633.IsCRHF`, Definition 5.1), ABO-LTDF and LTDF families (`Papers.arxiv_2402_03633.ABOLTDFFamily`, `Papers.arxiv_2402_03633.IsABOLTDF`, `Papers.arxiv_2402_03633.IsLTDF`, Definitions 6.1 & 1.2), and security against linear tests (`Papers.arxiv_2402_03633.IsLinearTestSecure`, Definition 7.1).
- `Papers/arxiv-2402.03633/CircuitBridge.lean`: Algebraic-to-Boolean circuit simulation bridge (`Papers.arxiv_2402_03633.boolean_simulatesWithCost_fullTwo`, `Papers.arxiv_2402_03633.complexity_boolean_of_fullTwo_zmod2`) and the `ℓ`-sample matrix LPN hybrid reduction from 1-sample LPN (`Papers.arxiv_2402_03633.matrixLpn_indistinguishable_of_isLPNPolyHard`).
- `Papers/arxiv-2402.03633/Preliminaries.lean`: Bernoulli bias (`Papers.arxiv_2402_03633.vecBernoulli_dotProduct_zero_prob`, `Papers.arxiv_2402_03633.vectorBias_vecBernoulliPMF`, Lemma 3.2), piling-up bounds (`Papers.arxiv_2402_03633.pilingUp_eq`, `Papers.arxiv_2402_03633.pilingUp_le_mul`, `Papers.arxiv_2402_03633.pilingUp_lt_mul`, `Papers.arxiv_2402_03633.pilingUp_lt_half_sub_rpow`, Lemma 3.3), multiplicative and entropic Chernoff bounds via `Cslib.Probability.PMF` (`Papers.arxiv_2402_03633.chernoff_multiplicative_le`, `Papers.arxiv_2402_03633.chernoff_entropic_le`, Lemma 3.4), binomial and Hamming-ball estimates (`Papers.arxiv_2402_03633.binomial_approx_bounds`, `Papers.arxiv_2402_03633.hammingBallLe_card_in_Ioo`, `Papers.arxiv_2402_03633.card_regularHammingBall_lt_hammingSphereZero`, Equation (1) & Lemma 3.5), gadget inner-product identities and circuit complexity (`Papers.arxiv_2402_03633.dotProduct_eq_transpose_gadgetMatrix_sparsify`, `Papers.arxiv_2402_03633.complexity_sparsifyInto_le`, Equations (2)–(3)), binary entropy bounds (`Papers.arxiv_2402_03633.binEntropyBase2_mem_Ioo`, Lemma 3.9), random Gilbert–Varshamov bounds (`Papers.arxiv_2402_03633.gilbertVarshamov_random_generator`, `Papers.arxiv_2402_03633.gilbertVarshamov_random_parityCheck`, Lemma 3.10), and asymptotically good binary linear codes with polynomial-size De Morgan circuit decoders (`Papers.arxiv_2402_03633.exists_asymptoticallyGood_binary_linear_codes`, Lemma 3.11; proved unconditionally in the paper's non-uniform circuit model via Sipser–Spielman expander codes and flip decoding in `PaperLib.InformationTheory.Coding.ExpanderCircuitDecoder`, whereas Justesen's 1972 concatenated code additionally achieves uniform polynomial-time construction).
- `Papers/arxiv-2402.03633/Assumption.lean`: Good sparse matrix distributions (`Papers.arxiv_2402_03633.ak19_exists_goodSparseMatrixDist`, `Papers.arxiv_2402_03633.ak19_exists_goodSparseDist`, Theorem 4.5; proved unconditionally in the paper's non-uniform circuit-sampling model by combining the Lemma 7.2 2-core existence bound `large_dual_distance_upper` with randomized adjacent-swap row/column-permutation circuits, whereas Applebaum–Kachlon FOCS 2019 additionally achieves uniform polynomial-time sampling), hybrid reduction proving Dense-Sparse Indistinguishability + standard LPN implies Dense-Sparse LPN (`Papers.arxiv_2402_03633.isDSLPNPolyHard_of_denseSparseIndistinguishable_and_lpn`, Assumption 2.1 / Section 4.2), compression-regime sample threshold (`Papers.arxiv_2402_03633.compression_regime_inequality`, Lemma 4.8 & Equation (4)), AK19 compression-regime parameter overlap (`Papers.arxiv_2402_03633.ak19_compression_regime_overlap`), and concrete `k = 6` introductory parameters (`Papers.arxiv_2402_03633.intro_concrete_params_k6`).
- `Papers/arxiv-2402.03633/CRHFDefs.lean`, `Papers/arxiv-2402.03633/CRHF.lean`, and `Papers/arxiv-2402.03633/CRHFInstantiation.lean`: Full-row-rank matrix product closeness (`Papers.arxiv_2402_03633.map_uniform_matrix_mul_of_left_injective`, `Papers.arxiv_2402_03633.dist_uniform_matrix_mul_le`), explicit hash construction (`Papers.arxiv_2402_03633.CRHFParams`, `Papers.arxiv_2402_03633.crhfConstruction`, Figure 2), proof that Dense-Sparse LPN implies collision-resistant hashing (`Papers.arxiv_2402_03633.crhfConstruction_isCRHF`, Theorem 5.2 / Theorem 1.1), and unconditional AK19 parameter instantiation (`Papers.arxiv_2402_03633.exists_crhfParams_ak19`).
- `Papers/arxiv-2402.03633/LTDF.lean` and `Papers/arxiv-2402.03633/LTDFInstantiation.lean`: Explicit $\mathbb{F}_2$-linear full-rank difference matrices over $\mathbb{F}_{2^L}$, LPN noise-sum bound (`Papers.arxiv_2402_03633.ltdf_single_noise_bound`, `Papers.arxiv_2402_03633.ltdf_noise_bound`, Lemma 6.2), ABO-LTDF construction and security/invertibility/lossiness theorem (`Papers.arxiv_2402_03633.LTDFParams`, `Papers.arxiv_2402_03633.aboltdfConstruction`, `Papers.arxiv_2402_03633.aboltdfConstruction_isABOLTDF`, Theorem 6.3 & Figure 3), two-branch LTDF corollary (`Papers.arxiv_2402_03633.ltdfFromABO`, `Papers.arxiv_2402_03633.ltdfConstruction_isLTDF`, Theorem 1.2), and unconditional parameter instantiation for any lossiness factor $\Gamma > 1$ (`Papers.arxiv_2402_03633.exists_ltdfParams_ak19_justesen`).
- `Papers/arxiv-2402.03633/SparseDualDistUpper.lean`, `Papers/arxiv-2402.03633/SparseDualDistLower.lean`, and `Papers/arxiv-2402.03633/Cryptanalysis.lean`: Unconditional linear-test security from dual distance (`Papers.arxiv_2402_03633.vectorBias_lpnTargetDist_le_of_hasDualDistanceAtLeast`, `Papers.arxiv_2402_03633.isLinearTestSecure_of_dualDistance`), random $k$-sparse dual distance upper and lower bounds (`Papers.arxiv_2402_03633.large_dual_distance_upper`, `Papers.arxiv_2402_03633.large_dual_distance_lower`, Lemma 7.2), submatrix column concentration (`Papers.arxiv_2402_03633.sparseLpnAttack_high_prob`, Lemma 7.4), polynomial-size De Morgan circuit distinguisher via `Cslib.LinearAlgebra.firstFlags` and `Cslib.LinearAlgebra.kernelVec` (`Papers.arxiv_2402_03633.sparseLpnAttackDistinguisher`, `Papers.arxiv_2402_03633.complexity_sparseLpnAttackDistinguisher_le`, `Papers.arxiv_2402_03633.sparseLpn_broken_in_compression_regime`, Theorem 7.3 & Figure 4), $(d - 1)$-wise column independence of $T M$ (`Papers.arxiv_2402_03633.denseSparse_submatrix_uniform_of_dualDistance`), and square invertible mask zero-equation probability (`Papers.arxiv_2402_03633.square_mask_zero_equations_prob`, Section 7.2).

### Shared `PaperLib`, `Cslib`, and `CslibFrontier` Reuse

- `PaperLib.InformationTheory.Coding.BoundedDistanceDecoder`: `PaperLib.InformationTheory.IsBoundedDistanceDecoder`, `PaperLib.InformationTheory.HasPolyCircuitDecoder`, `PaperLib.InformationTheory.IsBoundedDistanceDecoder.two_mul_floor_lt_hammingMinDist`, `PaperLib.InformationTheory.exists_hasPolyCircuitDecoder_three`, and `PaperLib.InformationTheory.not_isBoundedDistanceDecoder_half_of_two_le`.
- `PaperLib.InformationTheory.Coding.ExpanderCircuitDecoder`: `PaperLib.InformationTheory.exists_asymptotically_good_binary_code_circuit`, `PaperLib.InformationTheory.exists_asymptotically_good_binary_code_minDist`, `PaperLib.InformationTheory.exists_rate_third_circuitDecoder_one`, and `PaperLib.InformationTheory.not_exists_family_boundedDistanceDecoder_of_half_le`.
- `PaperLib.InformationTheory.Coding.SparseDualDistance`: `PaperLib.InformationTheory.IsColumnKSparse`, `PaperLib.InformationTheory.HasDualDistanceAtLeast`, `PaperLib.InformationTheory.IsCircuitSampleableMatrixDist`, `PaperLib.InformationTheory.hasDualDistanceAtLeast_iff_linearIndependent_cols`, `PaperLib.InformationTheory.prob_random_parityCheck_not_hasDualDistanceAtLeast_le`, and `PaperLib.InformationTheory.prob_random_generator_minWeight_lt_le`.
- `Cslib` & `CslibFrontier`: `Cslib.Bipartite.IsVertexExpander`, `Cslib.BitString.ExpanderCode.code`, `Cslib.BitString.ExpanderCode.decode`, `Cslib.Circuits.complexity`, `Cslib.Circuits.Boolean.interpretation`, `Cslib.Circuits.Synthesis` (`selected`, `sum`, `exists_exists_mem`, `full_dot`, `full_chain`, `full_firstFlags`, `full_kernelVec`, `full_vecMulSolve`), `Cslib.LinearAlgebra.kernelVec`, `Cslib.LinearAlgebra.vecMulSolve`, `Cslib.Crypto.Negligible`, `Cslib.Crypto.Game.advantage`, `Cslib.Probability.statDist`, `Cslib.Probability.PMF.measure_sum_ge_le_of_indep`, and `Cslib.Nat.Choose.sum_choose_le_mul_two_pow_binaryEntropy`.

## Formalization Notes

All items below record minor boundary or constant adjustments observed in the compiled TeX of
`arXiv:2402.03633`, each accompanied by a public witness theorem proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) together with the corresponding sharp statement used
downstream:

1. **Lemma 3.3 (`lem:piling-up`, `3-preliminaries.tex:26-29`, `arXiv:2402.03633v1`)**: For i.i.d.
   $e_1, \dots, e_\ell \sim \mathrm{Ber}(\varepsilon)$ with $\varepsilon \in (0, 1)$,
   $\Pr[\sum_{i=1}^\ell e_i = 1] = \frac{1 - (1 - 2\varepsilon)^\ell}{2}$
   (`Papers.arxiv_2402_03633.pilingUp_eq`). At $\ell = 1$ the upper bound $\ell \varepsilon =
   \varepsilon$ holds with equality rather than strict inequality
   (`Papers.arxiv_2402_03633.pilingUp_counterexample_ell_one`), and at $\ell = 1, \varepsilon =
   \frac{1}{2} \in (0, 1)$ we have $\Pr[e_1 = 1] = \frac{1}{2} > \frac{3}{8} = \frac{1}{2} -
   2^{-4 \varepsilon \ell - 1}$ (`Papers.arxiv_2402_03633.pilingUp_counterexample_eps_half`).
   We formalize the universal non-strict bound $\le \ell \varepsilon$ for all $\ell \in \mathbb{N},
   \varepsilon \in [0, 1]$ (`Papers.arxiv_2402_03633.pilingUp_le_mul`), the strict bound
   $< \ell \varepsilon$ for $\ell \ge 2, \varepsilon \in (0, 1)$
   (`Papers.arxiv_2402_03633.pilingUp_lt_mul`), and the strict bound
   $< \frac{1}{2} - 2^{-4\varepsilon\ell - 1}$ for $\ell \ge 1, \varepsilon \in (0, 1/4)$
   (`Papers.arxiv_2402_03633.pilingUp_lt_half_sub_rpow`).
2. **Lemma 3.4 (`lem:chernoff-bound`, `3-preliminaries.tex:34-37`, `arXiv:2402.03633v1`)**: For
   unrestricted $\kappa > 1$, the multiplicative upper-tail exponent $-2 \kappa^2 \varepsilon n$
   printed in the preprint omits the $(2 + \kappa)$ denominator (at $n = 1, \varepsilon = 1/10,
   \kappa = 5$, $\Pr[X_1 > (1 + \kappa)\varepsilon n] = \Pr[X_1 > 3/5] = 1/10 > e^{-5} =
   e^{-2\kappa^2\varepsilon n}$, proved in
   `Papers.arxiv_2402_03633.chernoff_literal_counterexample`). Both the standard multiplicative
   bound $\exp(-\kappa^2 \varepsilon n / (2 + \kappa))$
   (`Papers.arxiv_2402_03633.chernoff_multiplicative_le`) and the entropic Chernoff tail
   $\exp(\mu(\kappa - (1 + \kappa)\ln(1 + \kappa)))$
   (`Papers.arxiv_2402_03633.chernoff_entropic_le`, used in Section 6) are proved in full.
3. **Lemma 3.5 (`lem:hamming-ball-sizes`, `3-preliminaries.tex:55-58`, `arXiv:2402.03633v1`)**: At
   $w = 1 < n / 3$ (e.g. $n = 4, w = 1$), the regular Hamming ball $\mathcal{B}_{\mathrm{reg}}(4, 1)$
   coincides with the sphere $\mathcal{B}_=(4, 1)$ of cardinality $4$, giving equality
   $|\mathcal{B}_{\mathrm{reg}}(4, 1)| = |\mathcal{B}_=(4, 1)| = 4$ rather than strict inequality
   (`Papers.arxiv_2402_03633.hamming_ball_sizes_counterexample_w_one`). We prove exact cardinalities
   `Papers.arxiv_2402_03633.card_regularHammingBall_eq_pow`, strict regular-vs-sphere inequality
   $|\mathcal{B}_{\mathrm{reg}}(w b, w)| < |\mathcal{B}_=(w b, w)|$ for all $w \ge 2, b \ge 2$
   (`Papers.arxiv_2402_03633.card_regularHammingBall_lt_hammingSphereZero`), and full Hamming-ball
   sandwich bounds (`Papers.arxiv_2402_03633.hammingBallLe_card_in_Ioo`,
   `Papers.arxiv_2402_03633.card_hammingBallLe_lt_two_rpow`).
4. **Theorem 4.5 (`thm:ak19-dist`, `4-assumption.tex:53-55`, `arXiv:2402.03633v1`)**: At the
   literal value $\gamma = k - 4c$ printed in `4-assumption.tex:54`, the dual-distance exponent
   $\delta = \frac{k - 4c - \gamma}{k - \gamma - 4}$ equals $0$
   (`Papers.arxiv_2402_03633.ak19_exponent_eq_zero_at_boundary`), giving constant rather than
   $\omega(1)$ dual distance. Consistent with Section 2.2 (`2-techover.tex:201`),
   `Papers.arxiv_2402_03633.ak19_exists_goodSparseMatrixDist` and
   `Papers.arxiv_2402_03633.ak19_exists_goodSparseDist` use the open interval
   $0 < \gamma < k - 4c$, yielding $\delta \in (0, 1)$.
5. **Figure 3 & Lemma 6.2 (`fig:LTDF`, `lem:ltdf-noise-bound`, `6-LTDF.tex:52,61,65,82-100`, `arXiv:2402.03633v1`)**:
   - *Sign of $D'$*: In the ABO-LTDF construction parameters with $1 < \Gamma < D$ and
     $1 / D + 1 / D' = 1 / \Gamma$ (`6-LTDF.tex:120`), solving for $D'$ yields
     $D' = \Gamma D / (D - \Gamma) > 0$, whereas the printed sign $\Gamma D / (\Gamma - D)$ is
     negative (`Papers.arxiv_2402_03633.ltdf_dPrime_sign_note`); `exists_ltdfParams_ak19_justesen`
     and `aboltdfConstruction_isABOLTDF` use $D' = \Gamma D / (D - \Gamma)$.
   - *Entropic-Chernoff tail condition*: In `fig:LTDF` and `lem:ltdf-noise-bound`, the preprint's
     condition $\alpha^2 / (\alpha + 1) > \rho_{\mathcal{C}} / \gamma$ relies on the
     $-2\kappa^2\varepsilon n$ bound from `lem:chernoff-bound`. In `LTDFParams`, this is replaced by
     the sound entropic-Chernoff hypothesis `hNoise_tail`:
     $\exp\left(\frac{\gamma \ell}{\alpha + 1}(\alpha - (1 + \alpha)\ln(1 + \alpha))\right) \le
     2^{-2 t s}$, which is satisfied unconditionally in `exists_ltdfParams_ak19_justesen` by setting
     $\alpha = \exp(1 + 2 \ln 2 / \gamma)$.
   - *Non-transposed gadget matrix*: `fig:LTDF` (`6-LTDF.tex:61,65`) writes
     $\mathbf{C}^\top \cdot \mathbf{H}_{\tau} \cdot \mathbf{G}_{m,t}^\top$ (and `6-LTDF.tex:120`
     writes $\mathbf{G}_{m,t}^\top \cdot \mathrm{spfy}_{m,t}(\mathbf{x}) = \mathbf{x}$), whereas
     `eq:gadget-inversion` (`3-preliminaries.tex:76`) has $\mathbf{G}_{m,t} \cdot
     \mathrm{spfy}_{m,t}(\mathbf{x}) = \mathbf{x}$ for $\mathbf{G}_{m,t} \in \mathbb{F}_2^{(t s)
     \times m}$. Accordingly, `ltdfBranchMatrix` uses the non-transposed `gadgetMatrixInto` so
     dimensions match $\ell \times m$ and `gadgetMatrixInto_mulVec_sparsifyInto` applies directly.
6. **Lemma 7.2 (`lem:large-dual-distance`, `7-cryptanalysis.tex:49-54`, `arXiv:2402.03633v1`)**: Under
   the upper bound $m = O(n^{1 + (k/2 - 1)(1 - \delta)})$ alone (which permits $m = 1$), a single
   nonzero $k$-sparse column has minimum nonzero kernel weight $\infty > d$, so the failure
   probability vanishes (`Papers.arxiv_2402_03633.large_dual_distance_zero_at_m_one`). Matching
   Section 2.2 (`2-techover.tex:195`), the upper bound $O((k / n^\delta)^{k - 2})$ holds for all
   $m \le C_m n^{1 + (k/2 - 1)(1 - \delta)}$ (`Papers.arxiv_2402_03633.large_dual_distance_upper`)
   and the matching lower bound $\Omega((k / n^\delta)^{k - 2})$ holds for
   $m \ge c_m n^{1 + (k/2 - 1)(1 - \delta)}$ (`Papers.arxiv_2402_03633.large_dual_distance_lower`).
   Both `large_dual_distance_upper` and `large_dual_distance_lower` are specialized to any constant
   $k \ge 3$ (the paper's primary parameter regime).
