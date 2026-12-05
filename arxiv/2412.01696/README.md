# Sample-Efficient Estimation of Nonlinear Quantum State Functions (`arXiv:2412.01696`)

Lean 4 (`v4.36.0`) formalization of Hongshun Yao, Yingjian Liu, Tengxiang Lin, and Xin Wang,
*Sample-Efficient Estimation of Nonlinear Quantum State Functions* (`arXiv:2412.01696`).

All definitions, valid theorems, valid explicit-$\ell_1$ application guarantees, and formal
disproofs of the two refuted asymptotic sample-complexity claims (Propositions 2 and 3) are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Sample-Efficient Estimation of Nonlinear Quantum State Functions*
- **Author(s)**: Hongshun Yao, Yingjian Liu, Tengxiang Lin, Xin Wang
- **Copyright**: Copyright © 2024 Hongshun Yao, Yingjian Liu, Tengxiang Lin, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01696 (`arXiv:2412.01696`, pinned to `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two asymptotic sample-complexity claims in Section 3 of `arXiv:2412.01696` do not hold under the
stated hypotheses (even allowing arbitrary polynomial degree, arbitrary state-preparation unitaries
covering both Algorithm 1 and the Appendix A variant, arbitrary rotation angles, arbitrary classical
post-processing, and optimal state recycling). Both claims are formally refuted under standard Lean
axioms alongside all sound definitions, equations, truncation bounds, and explicit-$\ell_1$ QSF
guarantees:

- **Proposition 2 (Section 3.1, `main.tex:659-661`, `arXiv:2412.01696`)** — von Neumann
  entropy sample complexity $\tilde{\mathcal{O}}(1/(\varepsilon^2\kappa))$: refuted by
  `Papers.arxiv_2412_01696.refute_proposition_entropy_sample_complexity` (via
  `Papers.arxiv_2412_01696.entropy_qsf_universal_copy_lower_bound`, proving an
  $\Omega(1/\kappa^2)$ lower bound on both measurement rounds and expected recycled copies) and
  `Papers.arxiv_2412_01696.entropy_taylor_qsf_exponential_lower_bound` (proving $M \ge
  \frac{3}{52}((2^N - 1)/N)^2$ for Eq. (5)), with standing-hypothesis non-vacuity witness
  `Papers.arxiv_2412_01696.proposition_entropy_standing_witness`.
  Downstream results not formalized (depend on refuted Proposition 2): None (Proposition 2 is a
  leaf application in Section 3.1).
- **Proposition 3 (Section 3.2, `main.tex:715-717`, `arXiv:2412.01696`)** — quantum state fidelity
  sample complexity $\tilde{\mathcal{O}}(1/(\varepsilon^2\kappa))$: refuted by
  `Papers.arxiv_2412_01696.refute_proposition_fidelity_sample_complexity` (via
  `Papers.arxiv_2412_01696.fidelity_qsf_universal_copy_lower_bound`, proving an
  $\Omega(1/\kappa^2)$ lower bound on measurement rounds and copies), with standing-hypothesis
  non-vacuity witness `Papers.arxiv_2412_01696.proposition_fidelity_standing_witness`.
  Downstream results not formalized (depend on refuted Proposition 3): None (Proposition 3 is a
  leaf application in Section 3.2).

## Formalization Notes

1. **Proposition 2 (Section 3.1, `main.tex:659-670`, `arXiv:2412.01696`):**
   - In the proof of Theorem 1 (`main.tex:564`), the coefficient $\ell_1$-norm
     $\gamma = \sum_{j=1}^n |\alpha_j|$ is treated as a constant when writing the copy complexity
     as $\mathcal{O}(n/\varepsilon^2)$. In Section 3.1 (`main.tex:667-669`), however, the
     truncated Taylor polynomial $S_N(\rho) = \sum_{j=0}^N \alpha_j \mathrm{Tr}(\rho^{j+1})$ has
     degree $N = \Theta(\frac{1}{\kappa}\ln\frac{2}{\varepsilon\kappa})$ and higher coefficients
     $\alpha_j = (-1)^j \frac{1}{j}\binom{N}{j}$ (`entropyTaylorCoeff_succ`), whose $\ell_1$-norm
     satisfies $\gamma_N \ge (2^N - 1)/N$ (`coeffL1Norm_entropyTaylorCoeff_ge`). Applying Hoeffding
     with explicit $\gamma_N$ yields a valid QSF estimation theorem
     (`entropy_qsf_estimate_explicit_gamma`) with $M = \lceil \frac{8\gamma_N^2}{\varepsilon^2}
     \ln\frac{2}{\delta} \rceil$, and `entropy_taylor_qsf_exponential_lower_bound` proves that
     Algorithm 1 on $S_N$ indeed requires $M \ge \frac{3}{52}\gamma_N^2$ rounds even on 3-level
     states with exact minimal nonzero eigenvalue $\kappa = 1/4$.
   - More fundamentally, the obstruction is not specific to the Taylor series $S_N$: for any
     integer $r \ge 16$ ($\kappa = 1/r$), comparing two explicit diagonal states $\rho_1, \rho_2$
     on `Fin r` both having exact minimal nonzero eigenvalue $\kappa$ yields
     $\mathcal{S}(\rho_1) - \mathcal{S}(\rho_2) \ge 3/8$ while every power trace $\mathrm{Tr}(\rho^m)$
     ($m \ge 2$) is at most $2\kappa$. By a variance-aware $\chi^2$ / Le Cam argument
     (`pauliX_leCam_variance_lower_bound`), any QSF circuit $(n, V, \theta)$ and any classical
     post-processing estimator requires both $M \ge \frac{15}{208\kappa^2}$ measurement rounds and
     $\ge \frac{15}{104\kappa^2}$ expected copies even under optimal state recycling
     (`entropy_qsf_universal_copy_lower_bound`, `refute_proposition_entropy_sample_complexity`).
2. **Proposition 3 (Section 3.2, `main.tex:715-721`, `arXiv:2412.01696`):**
   - The alternating-product cyclic permutation identity Eq. (6)
     (`trace_cyclicPermMatrix_mul_altTensorPower`), spectral root-fidelity identity
     (`rootFidelity_eq_sum_sqrt_eigenvalues`), degree-$N$ polynomial approximation
     $|p_N(\rho,\sigma) - \sqrt{F(\rho,\sigma)}| \le \varepsilon/4$
     (`abs_fidelityPoly_sub_rootFidelity_le`), and explicit-$\gamma_N^2$ QSF estimation guarantee
     with $[0, 1]$-clamped squaring (`fidelity_qsf_estimate_explicit_gamma`, where clamping avoids
     any overshoot when $\hat{f}_N > 1$ at `main.tex:720`) are all formally verified.
   - However, the claimed $\tilde{\mathcal{O}}(1/(\varepsilon^2\kappa))$ sample complexity does
     not hold for any QSF polynomial. For every $r \ge 8$ ($\kappa = 1/(4r^2)$), comparing two
     explicit diagonal pairs $(\rho_1, \rho_1)$ and $(\rho_2, \sigma_2)$ on `Fin (2 * r + 1)` both
     having exact minimal nonzero eigenvalue $\kappa$ of $\sqrt{\rho}\sigma\sqrt{\rho}$, exact
     matched first-order overlap $\mathrm{Tr}(\rho_1\rho_1) = \mathrm{Tr}(\rho_2\sigma_2) = 1/(2r)$,
     higher power traces $\le \kappa$, and fidelity gap $> 7/8$, Le Cam's bound forces
     $M \ge \frac{3}{13\kappa^2}$ rounds for every bivariate QSF circuit $(n, V, \theta)$ and every
     classical estimator (`fidelity_qsf_universal_copy_lower_bound`,
     `refute_proposition_fidelity_sample_complexity`).
3. **Explicit coefficient-norm dependence in Theorem 1 and Proposition S1 (`main.tex:564`, `840`):**
   - Theorem 1 (`theorem_polynomial_transform_general`, `theorem_polynomial_transform_general_bigO`)
     and Proposition S1 (`proposition_variant_circuit`, `proposition_variant_circuit_bigO`) are
     proved both in their exact explicit-$\gamma$ / explicit-$\gamma_{\max}$ forms and in their
     $\mathcal{O}(n/\varepsilon^2)$ / $\mathcal{O}(n^3/\varepsilon^2)$ forms for bounded coefficient
     norms (matching the constant-omission convention noted at `main.tex:564`). For completeness,
     `theorem1_gamma_dependence_necessary` confirms that the $\gamma^2$ factor cannot be dropped
     uniformly in $\alpha$ even at $n = 2, d = 2$.
4. **Algorithm 2 termination cap (`main.tex:933`, `962-963`):**
   - In `EigenvalueFiltering.lean`, Algorithm 2 is modeled with both the paper's early-exit test
     $\epsilon \le o_\beta \le 1 - \epsilon$ and a logarithmic iteration budget
     $T \ge \log_2(1/\delta')$ (`alg2Run`, `alg2_correctness`), ensuring unconditional termination
     within $(\lambda_{\max} - \delta', \lambda_{\max} + \delta')$ even if a sharp threshold
     oracle jumps across $[\epsilon, 1 - \epsilon]$.

## Formalized Results & Source Mapping

All Lean declarations below live in the `Papers.arxiv_2412_01696` namespace (under
`Papers/arxiv_2412_01696/`).

| Source Item (`main.tex`) | Module | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Cyclic permutation trace trick (`main.tex:548-557`) | `QSF` | `trace_cyclicPermMatrix_mul_tensorProd`, `trace_cyclicPermMatrix_mul_tensorPower`, `trace_tensorPower_mul_cyclicPermMatrix_conjTranspose` | Proved |
| Circuit unitarity & $\prod C^k\text{-}U_k = \bigoplus U_k$ (`main.tex:548`) | `QSF` | `qsfCircuitUnitary_mem_unitaryGroup`, `list_prod_qsfSingleCtrlUnitary` | Proved |
| Output state Eq. (2) & Pauli-$X$ expectation Eq. (3) (`main.tex:552-561`) | `QSF` | `generalQsfOutput_apply`, `qsf_pauliX_expectation_angles`, `qsf_pauliX_expectation` | Proved |
| **Theorem 1** (Section 2.1, `main.tex:536-538`, Alg. 1) | `QSF`, `LowerBounds` | `theorem_polynomial_transform_general`, `theorem_polynomial_transform_general_bigO`, `theorem_polynomial_transform_general_witness`, `theorem1_gamma_dependence_necessary` | Proved |
| **Remark 1** (`main.tex:568-569`) | `QSF` | `remark1_polyStateOp_expectation` | Proved |
| Post-measurement state Eq. (4) & State Recycling (`main.tex:575-580`) | `QSF` | `qsfUnnormPostState_eq`, `qsf_prob_outcome_A`, `trace_qsfUnnormPostState`, `partialTracePrefix_qsfUnnormPostState` | Proved |
| **Proposition S1** & Eqs. (S1)–(S2) (Appendix A.1, `main.tex:825-842`) | `Variant` | `walshHadamard_col_zero`, `uniformStatePrepUnitary_col_zero`, `variantQsf_pauliX_expectation`, `proposition_variant_circuit`, `proposition_variant_circuit_bigO`, `proposition_variant_circuit_witness` | Proved |
| Eq. (5) Taylor series, Hockey-Stick closed form & truncation bound (`main.tex:664-669`) | `Entropy` | `entropyTaylorPoly_eq_sum_sub_pow`, `entropyTaylorCoeff_succ`, `coeffL1Norm_entropyTaylorCoeff_ge`, `abs_entropyTaylorPoly_sub_vonNeumannEntropy_le`, `entropy_qsf_estimate_explicit_gamma` | Proved |
| **Proposition 2** (Section 3.1, `main.tex:659-661`) | `Entropy` | `refute_proposition_entropy_sample_complexity`, `entropy_qsf_universal_copy_lower_bound`, `entropy_taylor_qsf_exponential_lower_bound`, `proposition_entropy_standing_witness` | Refuted |
| Eq. (6) alternating trace trick, spectral fidelity & polynomial approx. (`main.tex:706-721`) | `Fidelity` | `trace_cyclicPermMatrix_mul_altTensorPower`, `bivariateQsf_pauliX_expectation_re`, `rootFidelity_eq_sum_sqrt_eigenvalues`, `trace_pow_mul_eq_trace_pow_fidelityGramMatrix`, `abs_fidelityPoly_sub_rootFidelity_le`, `fidelity_qsf_estimate_explicit_gamma` | Proved |
| **Proposition 3** (Section 3.2, `main.tex:715-717`) | `Fidelity` | `refute_proposition_fidelity_sample_complexity`, `fidelity_qsf_universal_copy_lower_bound`, `proposition_fidelity_standing_witness` | Refuted |
| Appendix A.3, Eq. (S5) & **Algorithm 2** (`main.tex:914-964`) | `EigenvalueFiltering` | `polyStateFn_eq_sum_eigenvalues`, `sum_stepFn_eigenvalues_eq_zero_iff`, `one_le_sum_stepFn_eigenvalues_of_lt`, `alg2_correctness`, `alg2_qsf_step_oracle_guarantee`, `alg2_correctness_witness` | Proved |

## Upstream Carriers Reused

- `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceLeft`, `partialTraceRight`, `IsDensityMatrix.conj_unitary`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap` (`Cslib.Quantum.rootFidelity`)
- `CslibFrontier.Foundations.Quantum.Pauli` (`Cslib.Quantum.pauliX`, `pauliX_isHermitian`, `pauliX_mul_self`)
- `CslibFrontier.Foundations.Quantum.POVM` & `POVM.Density` (`Cslib.Quantum.POVM`, `POVM.ofObservable`, `POVM.measureDensity`)
- `CslibFrontier.Probability.Product`, `Concentration`, `PMF.Event` (`Cslib.Probability.PMF.pi`, `PMF.pi_abs_sum_div_sub_sum_mul_ge_le`)
- `TauCeti.Analysis.Matrix.Entropy`, `Spectrum`, `FunctionalCalculus` (`Matrix.vonNeumannEntropy`, `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`, `Matrix.IsHermitian.trace_cfc`)
- `Mathlib` (`Matrix.unitaryGroup`, `Matrix.PosSemidef`, `CFC.sqrt`, `Real.hasSum_pow_div_log_of_abs_lt_one`, `monotoneOn_of_deriv_nonneg`)

## Verification

Build and audit this package from the workspace root with explicit targets:

```bash
lake build
lake exe module-system Papers.arxiv_2412_01696
lake exe axioms --module Papers.arxiv_2412_01696
lake exe runLinter --no-build
```
