# HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient Private Inference

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, packing algebra, probabilistic truncation analysis, and communication-cost optimization in `arXiv:2401.15970`. All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_15970`.

## Source & Attribution

- **Title**: *HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient Private Inference*
- **Author(s)**: Tianshi Xu, Meng Li, Runsheng Wang
- **Copyright**: Copyright © 2024 Tianshi Xu, Meng Li, Runsheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15970 (`arXiv:2401.15970v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

This formalization covers all mathematical definitions, algebraic packing identities, cryptographic sharing/blinding guarantees, probabilistic variance and error analyses, communication-complexity comparisons, and discrete optimization formulations in the compiled paper (`main.tex`, Sections 2–4, Section 5.3, and Appendix B). Empirical C++/PyTorch benchmarks, LAN/WAN latency measurements, ResNet/MobileNet accuracy curves (Section 5, Appendices C–G), and dataset-calibrated Strategy 3 overflow profiles (`main.tex:773-779`) are experimental evaluations outside formal proof scope.

Upstream declarations reused directly from `CslibFrontier` and `Mathlib`:
- `Cslib.ProbComp.sampleAdditiveShares`, `sum_sampleAdditiveShares`, `eval_restrict_sampleAdditiveShares`, `eq_eval_sampleAdditiveShares_of_sum_of_map_init` (`CslibFrontier.Languages.Probabilistic.Sharing`)
- `Cslib.Probability.PMF.pi`, `toMeasure_pi` (`CslibFrontier.Probability.Product`)
- `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge` (`CslibFrontier.Probability.Concentration`)
- `Cslib.Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype` (`CslibFrontier.Probability.PMF.UniformBridge`)
- `Nat.ceilDiv_le_iff`, `Nat.le_ceilDiv_mul` (`CslibFrontier.Foundations.Data.Nat.CeilDiv`)
- `ProbabilityTheory.variance_sum_pi`, `ProbabilityTheory.variance_eq_sub` (`Mathlib.Probability.Moments.Variance`)
- `Polynomial.modByMonic`, `Polynomial.coeff_mul` (`Mathlib.Algebra.Polynomial.Div`, `Mathlib.Algebra.Polynomial.Coeff`)

## Module Map & Paper Correspondence

| Module | Source Reference (`main.tex`) | Key Formalized Results |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2401_15970/Defs.lean) | Table 1 (`L228-237`), §2.2 (`L330`) | `ConvDims`, `HEParams`, `BitWidths`, `conv1D`, `conv2D`, `encode1DInput`, `encode1DKernel`, `encodeConvInput`, `encodeConvFilter`, `convOutputIndex`, `flat3D_injective`, `convOutputIndex_lt` |
| [Protocol.lean](Papers/arxiv_2401_15970/Protocol.lean) | §2.1–2.2 (`L259-260`, `L316-330`), §4.3 (`L807`) | `sampleTensorShares`, `sum_sampleTensorShares`, `singlePartyShare_uniform`, `twoPartyLinearLayer_correct`, `twoPartyLinearLayer_dist_eq_sampleAdditiveShares`, `twoPartyLinearLayer_clientView_uniform`, `coeff_encode1DInput_mul_encode1DKernel`, `coeff_encodeConvInput_mul_encodeConvFilter`, `coeff_modByMonic_X_pow_add_one`, `coeff_negacyclic_conv2D` |
| [Packing.lean](Papers/arxiv_2401_15970/Packing.lean) | §4.2 (`L632-676`, `L693-714`, `L753-771`), Table 3 | `withinChannel_sum_eq`, `withinChannel_exact_recovery`, `withinChannel_negacyclic_conv1x1`, `withinChannel_kernelSize_gt_one_obstruction`, `crossChannel_mul_eq`, `crossChannel_exact_recovery`, `crossChannel_signed_recovery`, `crossChannel_negacyclic_conv2D`, `strategy1_accum_bound`, `strategy2_l1_bound`, `strategy2_accum_bound`, `strategy2_accum_bound_strict`, `strategy2_le_strategy1`, `withinChannel_exact_of_strategy2` |
| [OutputOpt.lean](Papers/arxiv_2401_15970/OutputOpt.lean) | §4.2 (`L726-746`), App. B (`L999-1006`) | `phase_eq_phase_truncate_add_truncError`, `decrypt_eq_of_small_noise`, `decrypt_truncate_eq`, `decrypt_truncate_rounding_nonadditive_counterexample`, `variance_truncInnerProd_discrete_eq`, `variance_truncInnerProd_le_paper`, `continuous_uniform_truncDot_variance_eq`, `truncInnerProd_hoeffding_bound`, `cheetahTailFactor_ne_two_pow`, `appendixB_floor_params_violate_strict_bound`, `appendixB_floor_params_counterexample_N4096`, `appendixB_ceil_params_satisfy_strict_bound`, `rshift_sub_exact_nonneg`, `rshift_sub_exact_neg`, `rshift_sub_error_le_one`, `lsb_error_prob_uniform_eq`, `lsb_error_prob_log2_formula` |
| [Tiling.lean](Papers/arxiv_2401_15970/Tiling.lean) | Table 2 (`L363`), Obs. 3 (`L523-525`), Table 3 (`L690-697`), §4.3 Eq. (1) (`L796-811`), §5.3 (`L960`) | `cheetah_output_gt_input`, `packedInputComm_le_cheetah`, `packedInputComm_half_of_dvd`, `withinOutputComm_le_cross`, `withinOutputComm_lt_cross`, `crossOutputComm_le_cheetah`, `withinOutputComm_half_of_dvd`, `withinPlusOutputComm_le_within`, `crossPlusOutputComm_le_cross`, `withinPlus_sub_crossPlus_eq`, `crossPlus_le_withinPlus_of_two_le_C`, `discardA_ge_discardB`, `mem_feasibleTilings_iff`, `card_feasibleTilings_le_sq`, `card_feasibleTilings_le_real_sq`, `optimalTiling_feasible`, `optimalTiling_isMin`, `maxTile_minimizes_tilingComm`, `maxTile_minimizes_tilingCommOpt`, `tilingComm_le_cheetah_of_dvd`, `nonvacuity_table3_conv_setting` |

## Formalization Notes

1. **Appendix B truncation-parameter bound (`main.tex:1003`, `arXiv:2401.15970`)**:
   Appendix B states the constraint $(7\sqrt{2N/9}\cdot 2^{l_a} + 2^{l_b}) P/Q < 2^{p/2}$ and selects $l_b = l' + \frac{p}{2} - 1$ and $l_a = l' + \frac{p}{2} - 1 - \lfloor \log_2(7\sqrt{2N/9}) \rfloor$ with $l' = \lfloor \log_2(Q/P) \rceil$. Because $\sigma = \lfloor \log_2 \alpha \rfloor \le \log_2 \alpha$ implies $\alpha / 2^{\sigma} \ge 1$ for $\alpha = 7\sqrt{2N/9}$, the literal floor formula yields $(\alpha \cdot 2^{l_a} + 2^{l_b}) P/Q \ge 2^{p/2}$ whenever $Q/P \le 2^{l'}$ (in particular for every power-of-two ratio $Q/P = 2^{l'}$). This is proved in `Papers.arxiv_2401_15970.appendixB_floor_params_violate_strict_bound` and instantiated at the paper's benchmark degree $N = 4096$ ($P = 2^{16}$, $Q = 2^{48}$) in `Papers.arxiv_2401_15970.appendixB_floor_params_counterexample_N4096`. Replacing $\lfloor \log_2(\cdot) \rfloor$ with $\lceil \log_2(\cdot) \rceil$ (`sigmaCeil`) and requiring $2^{l'} \le Q/P$ repairs the strict inequality unconditionally for all $N \ge 1$ and $P, Q > 0$ (`Papers.arxiv_2401_15970.appendixB_ceil_params_satisfy_strict_bound`), since $7\sqrt{2N/9}$ is never an integer power of $2$ (`Papers.arxiv_2401_15970.cheetahTailFactor_ne_two_pow`).

2. **Appendix B truncated-decryption rounding identity (`main.tex:1003`, `arXiv:2401.15970`)**:
   Appendix B writes the intermediate identity $\lfloor (m_e - e_L) P / Q \rceil = m - \lfloor e_L P / Q \rceil + \lfloor e P / Q \rceil$. Since nearest-integer rounding is not additive, the left- and right-hand sides can differ by $1$ when $e \neq 0$ even if $\lfloor e P / Q \rceil = 0$ (`Papers.arxiv_2401_15970.decrypt_truncate_rounding_nonadditive_counterexample`). The exact identity formalized and used downstream is $\lfloor (m_e - e_L) P / Q \rceil = m + \lfloor (e - e_L) P / Q \rceil$ (`Papers.arxiv_2401_15970.decrypt_truncate_eq`).

3. **Discrete vs. continuous uniform variance and finite-`N` tail bound (`main.tex:1003`, `arXiv:2401.15970`)**:
   For $s_i \sim \mathrm{Unif}(\{-1, 0, 1\})$, the paper's variance expression $\frac{2N}{9}(2^{l_a})^2$ holds identically for continuous uniform $(a_L)_i \sim \mathrm{Unif}([0, 2^{l_a}))$ (`Papers.arxiv_2401_15970.continuous_uniform_truncDot_variance_eq`), while for discrete integer remainders $(a_L)_i \sim \mathrm{Unif}(\{0, \dots, 2^{l_a} - 1\})$ the exact variance is $\frac{N(2^{l_a} - 1)(2 \cdot 2^{l_a} - 1)}{9} \le \frac{2N}{9}(2^{l_a})^2$ (`Papers.arxiv_2401_15970.variance_truncInnerProd_discrete_eq`, `variance_truncInnerProd_le_paper`). Rather than relying on a Gaussian approximation for $7\sqrt{\mathrm{Var}}$, `Papers.arxiv_2401_15970.truncInnerProd_hoeffding_bound` establishes an unconditional finite-$N$ Hoeffding tail bound.

4. **Literal Equation (1) tiling monotonicity (`main.tex:798`, `main.tex:805-809`, `arXiv:2401.15970`)**:
   Under the literal objective $\lceil C / C_x \rceil N q + (\lceil K / C_w \rceil N + H W K) q$ and constraints $C_x H W \le N$, $C_x = k C_w$ ($k \in \mathbb{Z}^+$), the objective is antitone in both $C_x$ and $C_w$, so the maximal feasible tile $(M, M)$ with $M = \lfloor N / (H W) \rfloor$ (`k = 1`) attains the global minimum (`Papers.arxiv_2401_15970.maxTile_minimizes_tilingComm`). We also formalize the general $O((N/(HW))^2)$ finite search space (`feasibleTilings`) and prove global optimality of exhaustive search (`optimalTiling_isMin`) for arbitrary layer-wise cost functions.
