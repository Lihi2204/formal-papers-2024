# Salsa Fresca: Angular Embeddings and Pre-Training for ML Attacks on Learning With Errors (`arXiv:2402.01082`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, algebraic and geometric
properties, statistical recovery criteria, and experimental prime moduli in *Salsa Fresca: Angular
Embeddings and Pre-Training for ML Attacks on Learning With Errors* (`arXiv:2402.01082`).

## Source & Attribution

- **Title**: *Salsa Fresca: Angular Embeddings and Pre-Training for ML Attacks on Learning With Errors*
- **Author(s)**: Samuel Stevens, Emily Wenger, Cathy Li, Niklas Nolte, Eshika Saxena, François Charton, Kristin Lauter
- **Copyright**: Copyright © 2024 Samuel Stevens, Emily Wenger, Cathy Li, Niklas Nolte, Eshika Saxena, François Charton, Kristin Lauter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01082 (`arXiv:2402.01082v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2402.01082` is primarily an empirical ICML 2024 study containing no numbered theorem
environments; experimental CPU/GPU runtimes, neural-network training curves, and empirical
secret-recovery benchmark tables (Sections 3, 4.3, 5.1, 5.2 and Appendices D–F) are outside the
scope of formal proof. This package formalizes, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), all formalizable mathematical definitions, algebraic and
geometric properties, statistical recovery criteria, `NoMod` wrap-around characterizations, sample
count bounds, and prime modulus verifications appearing in the compiled manuscript (`main.tex`):

1. **LWE formulation and sparse secrets** (Section 1, Eq. `(1)`, `main.tex:146-158`):
   `lweSample` bridged to `Cslib.Crypto.LWE.publicMatrix` and `Cslib.Crypto.LWE.augmentedMatrix`,
   binary and ternary secret predicates with Mathlib's `hammingNorm`, support-restricted scalar
   products, and exact secret cardinalities $\binom{n}{h}$ and $\binom{n}{h} 2^h$.
2. **Dual lattice-reduction preprocessing** (Section 2.1, `main.tex:247-255`; Section 3,
   `main.tex:372-379`; Section 5, `main.tex:553-557`):
   the block identity $[C \mid R] \Lambda = [\omega R \mid RA + qC]$, LWE secret preservation
   across arbitrary secrets, Frobenius-norm tradeoff controlled by $\omega$, $L_1$/$L_2$ error
   amplification bounds, scale invariance of $\rho = \sigma(M)/\sigma(A)$, zero distinguisher
   advantage under uniform noise via `Cslib.Crypto.LWE.advantage_uniform_error_eq_zero` and
   `Cslib.Crypto.PrimeLWE.uniform_bind_publicMatrix`, and reduced-matrix sample-count bounds.
3. **Angular embedding geometry and $L_2$ decoding** (Section 4.2, `main.tex:416-435`;
   Appendix F, `main.tex:1121`):
   unit-circle embedding $\phi_q(a) = (\sin(2\pi a/q), \cos(2\pi a/q)) \in \mathbb{R}^2$,
   $q$-periodicity, injectivity, exact chord length $\|\phi_q(a) - \phi_q(b)\| =
   2\sin(\pi \cdot d_{\mathrm{Lee}}(a, b)/q)$ via `ZMod.valMinAbs`, translation invariance,
   order-isomorphism with Lee distance, nearest-neighbor symmetry of $0$ with $\{1, q - 1\}$,
   spectral SVD characterization showing any injective linear projection $W_e : \mathbb{R}^2 \to
   \mathbb{R}^d$ embeds $S^1$ as an ellipse with orthonormal principal axes and bi-Lipschitz
   distortion bounds, inner-product characterization of $L_2$ decoding, bias–variance decomposition
   of expected squared $L_2$ loss, and exact Bayes-optimal noiseless recovery under symmetric
   modular noise.
4. **Secret recovery distinguishers, residual variance, `NoMod`, and Appendix B moduli**
   (Section 2.2, `main.tex:270-284`; Appendix B, `main.tex:743`; Appendix F, `main.tex:1116`):
   single-bit and ternary two-bit distinguisher equivalences, recovery of ternary secrets up to
   global sign $\pm \mathbf{s}$, exact uniformity on $\mathbb{Z}_q$ for wrong-secret residuals
   over prime $q$, exact mean $0$ and variance $(q^2 - 1)/12$ (hence standard deviation
   $< q / \sqrt{12}$) of centered uniform residues for odd $q$, the exact `NoMod` zero-wrap-around
   equivalence, and Lucas/Pratt primality proofs for $q_{512} = 2199023255531$,
   $q_{768} = 34088624597$, and $q_{1024} = 607817174438671$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2402_01082` | Top-level public re-export umbrella. |
| `Papers.arxiv_2402_01082.Defs` | Core definitions (`lweSample`, `IsBinarySecret`, `IsTernarySecret`, `secretSupport`, `reductionLatticeMatrix`, `reductionFactor`, `angularAngle`, `angularEmbed`, `angularLinearEmbed`, `angularL2Loss`, `angularL2SqLoss`, `leeDist`, `noModResidual`, `IsNoModPair`, `noModProportion`, `modulus512`, `modulus768`, `modulus1024`). |
| `Papers.arxiv_2402_01082.Preprocessing` | Sparse secret dot-product reductions and counts, lattice block-matrix identity, secret preservation, Frobenius tradeoff, error amplification bounds, `Cslib.Crypto.LWE` / `PrimeLWE` uniform-noise bridges, and sample-count bounds. |
| `Papers.arxiv_2402_01082.AngularEmbedding` | Unit-circle geometry, chord-length and Lee-distance isometry, nearest-neighbor symmetry, elliptic image under injective linear projection `W_e`, `L₂` decoding, and Bayes-optimal symmetric-noise recovery. |
| `Papers.arxiv_2402_01082.RecoveryAndNoMod` | Single-bit and ternary two-bit distinguishers, sign-pair recovery, wrong-secret residual uniformity, centered uniform variance `(q² - 1)/12`, `NoMod` wrap-around equivalence, and primality proofs for Appendix B moduli. |

## Source Correspondence

| Source location (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2402_01082` |
| :--- | :--- |
| Eq. `(1)` (`main.tex:152-155`) | `lweSample`, `lweSample_eq_publicMatrix_col0`, `publicMatrix_eq_augmentedMatrix_lweSample` |
| §1 Sparse secrets (`main.tex:158`) | `IsBinarySecret`, `IsTernarySecret`, `dotProduct_binary_eq_sum_support`, `dotProduct_ternary_eq_sub_sum`, `ncard_binarySecrets_hammingNorm`, `ncard_ternarySecrets_hammingNorm`, `sparse_secrets_nondegenerate_witness` |
| §2.1 Block matrix `Λ` & `ρ` (`main.tex:247-255`) | `reductionLatticeMatrix`, `rowBlockConcat_mul_reductionLatticeMatrix`, `reduced_lweSample_eq`, `frobeniusNormSq_reducedBlock`, `abs_reducedError_le_l1`, `sq_reducedError_le_l2`, `reductionFactor_smul_invariant` |
| §2.1 Uniform-noise barrier (`main.tex:254`) | `lwe_advantage_zero_of_uniform_error`, `primeLWE_publicMatrix_uniform_of_uniform_error` |
| §2.2 Distinguishers (`main.tex:270-278`) | `singleBitDistinguisher_diff`, `singleBitDistinguisher_eq_iff`, `ternaryTwoBitDistinguisher_diff`, `ternaryTwoBitDistinguisher_eq_iff`, `ternary_secret_recovered_up_to_sign` |
| §2.2 Residual test (`main.tex:280`) | `residual_of_correct_secret`, `residual_uniform_of_wrong_secret`, `centered_uniform_mean_zero`, `centered_uniform_variance` |
| §4.2 Angular embedding (`main.tex:427-434`, `1121`) | `angularEmbed`, `norm_angularEmbed`, `angularEmbed_intCast_periodic`, `angularEmbed_injective`, `dist_angularEmbed_eq`, `dist_angularEmbed_le_iff_leeDist_le`, `dist_angularEmbed_zero_one_eq_neg_one`, `angularEmbed_nearest_neighbors_zero` |
| §4.2 Elliptic linear image (`main.tex:432`) | `linearImage_unitCircle_isEllipse`, `angularLinearEmbed_bilipschitz` |
| §4.2 `L₂` loss & recovery (`main.tex:433-434`) | `angularL2Loss_le_iff_inner_ge`, `expected_angularL2SqLoss_eq`, `expected_angularEmbed_symmetric_noise`, `bayesOptimal_decodes_noiseless_target`, `angularEmbedding_nondegenerate_witness` |
| §5 Sample-count bounds (`main.tex:553-557`) | `reducedMatrixCount_bounds_nat`, `reducedMatrixCount_bounds_real` |
| App. B Prime moduli (`main.tex:743`) | `modulus512`, `modulus768`, `modulus1024`, `prime_modulus512`, `prime_modulus768`, `prime_modulus1024` |
| §2.2 & App. F `NoMod` (`main.tex:283, 1116`) | `noModResidual`, `IsNoModPair`, `noModProportion`, `noModProportion_mem_Icc`, `noMod_iff_zero_wraparound`, `noMod_boundary_with_error_witness`, `recovery_and_noMod_nondegenerate_witness` |

## Formalization Notes

- **Boundary behavior of `NoMod` with nonzero error (`main.tex:283` vs. `main.tex:1116`, `arXiv:2402.01082`)**:
  Section 2.2 (`main.tex:283`) informally describes `NoMod` as the proportion of scalar products
  `a ⬝ᵥ s` remaining in `(-q/2, q/2)` without a modulo operation, whereas Appendix F
  (`main.tex:1116`) gives the exact operational definition: compute `x = Ra ⬝ᵥ s - Rb` (using
  centered representatives in `(-q/2, q/2)`) and test `|x| < q/2`. Theorem
  `Papers.arxiv_2402_01082.noMod_iff_zero_wraparound` proves that whenever the centered error
  satisfies `2 * |e| < q`, the Appendix F test `2 * |x| < q` is equivalent to zero modular
  wrap-around of the noisy sum `a ⬝ᵥ s + e` (rather than of `a ⬝ᵥ s` alone). Theorem
  `Papers.arxiv_2402_01082.noMod_boundary_with_error_witness` exhibits a concrete instance
  (`q = 5`, `a = ![2]`, `s = ![1]`, `e = 1`) where `a ⬝ᵥ s = 2` lies inside `(-5/2, 5/2)` yet
  `a ⬝ᵥ s + e = 3 ≡ -2 (mod 5)` wraps around and fails `IsNoModPair`.
- **Uniform residual standard deviation (`main.tex:280`, `arXiv:2402.01082`)**:
  Section 2.2 (`main.tex:280`) quotes the continuous-uniform approximation `q / √12` for the
  standard deviation of residuals modulo `q`. For discrete centered uniform residues on `ZMod q`
  with odd `q`, theorem `Papers.arxiv_2402_01082.centered_uniform_variance` proves the exact
  discrete variance `(q² - 1) / 12` and strict bound `√((q² - 1) / 12) < q / √12`.
