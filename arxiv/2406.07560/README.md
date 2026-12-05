# Formalization of *An Effective Approach to Scramble Multiple Diagnostic Imageries Using Chaos-Based Cryptography* (`arXiv:2406.07560`)

## Source & Attribution

- **Title**: *An Effective Approach to Scramble Multiple Diagnostic Imageries Using Chaos-Based Cryptography*
- **Author(s)**: Dr Chandra Sekhar Sanaboina, Tejaswini Yadla
- **Copyright**: Copyright © 2024 Dr Chandra Sekhar Sanaboina, Tejaswini Yadla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07560 (`arXiv:2406.07560`); DOI: https://doi.org/10.47164/ijngc.v13i4.867
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source paper (`arXiv:2406.07560`, staged in `paper.md`) is an applied medical-image cryptography study that proposes two 2D discrete dynamical recurrences (Section 3.1, Eqs. (1)–(2)), a two-round split-confusion-diffusion image encryption/decryption algorithm (Section 3.2, Algorithms 1–2, Eqs. (3)–(8)), and empirical histogram/MSE/PSNR evaluations on medical images (Section 4, Table 1), without formal mathematical proofs in the manuscript.

This Lean 4 formalization encodes all mathematical definitions and constructions from Sections 3–4 on canonical `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` carriers, and establishes rigorous dynamical-systems, cryptographic, and metric theorems proved solely under standard Lean axioms. Empirical Python/Colab simulations, bifurcation/Lyapunov plots (Figures 4–6), and Table 1 numerical measurements on external medical scans are out of scope for formal proof.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2406_07560/ChaoticMaps.lean` | Eqs. (1)–(2) 2D maps, exact Fréchet derivatives & Jacobians, global bounds for Eq. (1), complete fixed-point classifications & instability proofs, invariant escape-cone divergence of literal Eq. (2) at the published Section 4 parameters, and sequential 1D quartic reduction. |
| `Papers/arxiv_2406_07560/Cipher.lean` | 8-bit `D × H × W` image carriers (`BitVec 8`), Eq. (3) byte quantization, pigeonhole theorem for literal Eq. (3)+Eq. (5), split-diffuse-permute-swap-repermute encryption/decryption (Algorithms 1–2, Eqs. (4)–(8)), upstream `Cslib.Crypto.Cipher` & `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` instantiations, exact ciphertext uniformity & zero one-time semantic-security advantage under uniform keys, permutation histogram invariance, fixed-key Hamming-distance preservation, and Algorithm 2 Step 5 analysis. |
| `Papers/arxiv_2406_07560/Metrics.lean` | Section 4.2 `MSE` and `PSNR` definitions, nonnegativity, symmetry, identity of indiscernibles, `255²` 8-bit upper bound, permutation invariance, Cauchy–Schwarz RMSE triangle inequality, lossless decryption recovery (`mseGray = 0`), and strict antitonicity of `PSNR` on `(0, ∞)`. |
| `Papers/arxiv_2406_07560.lean` | Root umbrella re-exporting all three modules in `namespace Papers.arxiv_2406_07560`. |

## Summary of Formalized Results

| Source Location (`paper.md`) | Lean Declaration (`Papers.arxiv_2406_07560.*`) | Statement Summary |
| :--- | :--- | :--- |
| Section 3.1, Eq. (1) (lines 77–78) | `map1`, `map1Jacobian`, `hasFDerivAt_map1`, `map1Jacobian_det`, `map1Jacobian_trace` | First 2D chaotic map `(sin x + cos y, y - r * tanh x)` and its exact Fréchet derivative, Jacobian determinant, and trace. |
| Section 3.1, Eq. (1) (lines 77–78) | `abs_fst_iterate_map1_le_two`, `abs_snd_map1_sub_lt` | Global `x`-strip bound `|xₙ| ≤ 2` (`n ≥ 1`) and strict `y`-step bound `|y_{n+1} - y_n| < |r|` (`r ≠ 0`). |
| Section 3.1, Eq. (1) & §4 (lines 77–78, 184) | `map1_fixedPoint_iff`, `map1_fixedPoint_unstable`, `chaoticMaps_nonvacuity_witness` | Complete fixed-point classification `(0, (2k+1)π/2)` (`r ≠ 0`) and universal linear instability of every fixed point for all `r > 0` (witnessed at `r = 17`). |
| Section 3.1, Eq. (2) (lines 79–80) | `map2`, `map2Jacobian`, `hasFDerivAt_map2`, `map2Jacobian_det`, `map2Jacobian_trace` | Second 2D chaotic map `(x + y² - a * r, b * x²)` and its exact Fréchet derivative, Jacobian determinant, and trace. |
| Section 3.1, Eq. (2) (lines 79–80) | `map2_no_fixedPoint_of_mul_neg`, `map2_fixedPoint_unique_of_mul_zero`, `map2_fixedPoint_iff_of_pos`, `map2_pos_fixedPoint_unstable` | Complete real fixed-point classification across all parameter signs and saddle instability of the positive fixed point. |
| Section 3.1 Eq. (2) & §4 (lines 79–80, 185, 198) | `map2_escape_trap_iterate`, `map2_escape_tendsto_atTop`, `map2_paper_params_diverges`, `map2Seq_fst_iterate` | Invariant escape-cone divergence theorem, proof of divergence to `+∞` at `(a, b, r, x₀, y₀) = (0.5, 0.3, 2.35, 0.1, 0.1)`, and 1D quartic reduction for sequential updates. |
| Section 3.2, Alg. 1 Step 4 / Eq. (3) (lines 117–122) | `quantizeByte`, `quantizeByte_toNat_lt`, `quantizeByte_toNat_eq` | Byte quantization `mod (round (10¹² z), 256)` into `BitVec 8`. |
| Section 3.2, Alg. 1 Steps 4 & 6 / Eqs. (3), (5) (lines 117–136) | `not_injective_byteKeystream`, `literal_eq5_not_bijective`, `literal_eq5_obstruction_witness` | Pigeonhole proof that literal mod-256 indexing cannot define a bijection on half-images of length `m > 256`. |
| Section 3.2, Algs. 1–2 / Eqs. (4)–(8) (lines 98–179) | `flattenSplitEquiv`, `SchemeKey`, `encrypt`, `decrypt`, `decrypt_encrypt`, `encrypt_decrypt`, `encrypt_bijective`, `toCslibCipher`, `toCslibCipher_correct` | Canonical image splitting/reshaping, two-round split-diffuse-permute-swap-repermute cipher, exact round-trip invertibility, and `Cslib.Crypto.Cipher.Correct`. |
| Section 3.2 & Section 4.1 (lines 98–179, 201–212) | `toEncScheme`, `ciphertextDist_eq_uniform`, `toEncScheme_perfectlySecret`, `advantage_oneTimeExperiment_eq_zero` | Upstream `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` instantiation proving exact uniform ciphertext distribution, `PerfectlySecret`, and zero one-time semantic-security advantage under uniform keys. |
| Section 3.2 & Section 4.1 (lines 104, 201–212) | `pixelHistogram`, `sum_pixelHistogram`, `pixelHistogram_comp_equiv`, `hammingDist`, `hammingDist_encrypt` | Exact pixel-histogram invariance under coordinate permutations and exact fixed-key pixel Hamming-distance preservation of Algorithm 1. |
| Section 3.2, Alg. 2 Step 5 (line 174) | `decryptWithStep5ExtraXor`, `decryptWithStep5ExtraXor_zero`, `decryptWithStep5ExtraXor_ne_of_extra_ne_zero`, `cipher_nonvacuity_witness` | Proof that a zero Step-5 mask recovers `decrypt` whereas any non-zero extra XOR mask prevents plaintext recovery. |
| Section 4.2, MSE & PSNR (lines 220–228) | `mse`, `mseGray`, `mse_nonneg`, `mse_comm`, `mse_self`, `mse_eq_zero_iff`, `mseGray_eq_zero_iff`, `mseGray_le_sq_max`, `mse_perm_invariant`, `rmse_triangle`, `mseGray_decrypt_encrypt`, `psnr`, `psnr_at_max_mse`, `psnr_nonneg`, `psnr_strictAntiOn`, `psnr_eq_sub`, `metrics_nonvacuity_witness` | Complete metric properties of MSE, Cauchy–Schwarz RMSE triangle inequality, lossless recovery (`mseGray = 0`), and strict antitonicity of PSNR on `(0, ∞)`. |

## Formalization Notes

During formalization of `arXiv:2406.07560` (`paper.md`), three mathematical clarifications and discrepancies in the printed equations were identified and formally verified under standard Lean axioms:

1. **Simultaneous vs. sequential dynamics of Eq. (2) at the published simulation parameters (`paper.md`, lines 79–80, 185, 198):**
   Eq. (2) is written as the simultaneous recurrence $y_{n+1} = b x_n^2$, $x_{n+1} = x_n + y_n^2 - a r$, and Section 4 reports simulating it with $a = 0.5$, $b = 0.3$, $r = 2.35$, and $x_0 = y_0 = 0.1$ for $n = 1000$ iterations. Under the literal simultaneous update (`Papers.arxiv_2406_07560.map2`), `Papers.arxiv_2406_07560.map2_paper_params_diverges` proves that the 5th iterate already satisfies $x_5 \ge 7$ and $y_5 \ge 7/5$, entering an invariant escape cone (`map2_escape_trap_iterate`, `map2_escape_tendsto_atTop`) from which both $x_n$ and $y_n$ diverge strictly to $+\infty$. Under sequential (Gauss–Seidel) evaluation where $y_{n+1}$ is substituted immediately into $x_{n+1}$ (`map2Seq`), `map2Seq_fst_iterate` shows that the system decouples into the 1D quartic iteration $x_{n+1} = x_n + b^2 x_n^4 - a r$.

2. **Mod-256 byte quantization in Eq. (3) vs. permutation indexing in Eq. (5) (`paper.md`, lines 117–136):**
   Algorithm 1 Step 4 (Eq. (3)) maps chaotic values into $\{0, \dots, 255\}$ (`quantizeByte`), while Step 6 (Eq. (5)) writes $p_i = D_i(K_i)$ as a permutation of a half-image vector of length $m = (D \cdot H \cdot W) / 2$ without specifying a sorting or ranking rule to produce a bijection on $\mathrm{Fin}\, m$. By the pigeonhole principle (`not_injective_byteKeystream`, `literal_eq5_not_bijective`, witnessed at $m = 257$ in `literal_eq5_obstruction_witness`), raw mod-256 indexing can never be bijective whenever $m > 256$. In the formalized cipher (`SchemeKey`, `encrypt`, `decrypt`), each permutation stage is therefore modeled by a genuine bijection in `Equiv.Perm (Fin m)`, preserving the manuscript's intended confusion-diffusion structure and exact invertibility.

3. **Algorithm 2 Step 5 symmetry and Algorithm 1 fixed-key Hamming-distance preservation (`paper.md`, lines 104, 148, 174):**
   Section 3.2 (line 148) states that decryption is the exact inverse of encryption, whereas Algorithm 2 Step 5 (line 174) prints an extra XOR-scrambling step with no counterpart in Algorithm 1. `decryptWithStep5ExtraXor_ne_of_extra_ne_zero` proves that any non-zero extra XOR mask inserted at that stage prevents recovery of every plaintext image, whereas the exact reverse composition (`decrypt`) satisfies `decrypt_encrypt` and `toCslibCipher_correct`. Furthermore, although the prose at line 104 discusses ciphertext-pixel chaining so that a one-pixel change affects all subsequent pixels, Algorithm 1's actual equations (Eqs. (4)–(5)) apply only pointwise XOR and coordinate permutations without ciphertext feedback; `hammingDist_encrypt` proves that under any fixed key, Algorithm 1 preserves pixel Hamming distance exactly (so a single-pixel plaintext change alters strictly one ciphertext pixel).

## Upstream Declarations Reused

- `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist` (`Cslib.Crypto.Protocols.PerfectSecrecy.*`)
- `Cslib.Probability.PMF.uniformOfFintype_map_equiv`, `uniformOfFintype_prod` (`Cslib.Probability.PMF`)
- `Cslib.Crypto.Cipher`, `Cipher.ofPure`, `Cipher.ofPure_correct`, `Cipher.oneTimeExperiment`, `Cipher.advantage_oneTimeExperiment_eq_zero_of_perfectlySecret`, `Cslib.ProbComp.uniform`, `Cslib.ProbComp.eval_uniform` (`CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect`, `CslibFrontier.Languages.Probabilistic.Basic`)
- `Real.hasDerivAt_tanh`, `Real.tanh_strictMono` (`TauCeti.Analysis.SpecialFunctions.Hyperbolic`)
- `Mathlib` real trigonometry, Fréchet derivatives, `Matrix.det`/`trace`, `Equiv.Perm`, `finProdFinEquiv`, `finSumFinEquiv`, `Real.logb`, and Cauchy–Schwarz (`Real.sum_mul_le_sqrt_mul_sqrt`).
