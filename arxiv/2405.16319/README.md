# The Complete Pick Property for Pairs of Kernels and Shimorin's Factorization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Scott McCullough and Georgios Tsikalas, *"The complete Pick property for pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`).

## Source & Attribution

- **Title**: *The complete Pick property for pairs of kernels and Shimorin's factorization*
- **Author(s)**: Scott McCullough, Georgios Tsikalas
- **Copyright**: Copyright © 2025 Scott McCullough, Georgios Tsikalas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16319 (`arXiv:2405.16319v3`, compiled source `arXiv:2405.16319v3`); DOI: https://doi.org/10.1112/jlms.70325; Journal of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every theorem in the 28 leaf modules under `Papers/arxiv_2405_16319/` is proved completely (`0` `sorry`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or unproved hypotheses.
- **Namespace**: All paper-specific declarations live strictly inside `namespace Papers.arxiv_2405_16319`.
- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, examples, and remark-level claims from `The_complete_Pick_property_for_pairs_of_kernels_and_Shimorins_factorization.tex` (`arXiv:2405.16319v3`) are formalized, including:
  - Introduction headline results,
  - Preliminaries and necessary conditions,
  - Shimorin and strong Shimorin certificates,
  - Complete Carathéodory interpolation and the master certificate,
  - Main diagonal holomorphic characterization and minimality,
  - Bergman-like product and ball characterizations, cubic counterexample, and non-diagonal Bergman certificates,
  - Univariate iterated-quotient reformulation and maximal disc / maximal balanced domain theorems,
  - Section 10 minimal pre-certificate proofs (`Question 10.5 (q:475)`–`Question 10.6 (q:6)` in `Bergman/Counterexamples.lean`). Open questions posed without proof in Section 10 (`Question 10.1 (q1)`–`Question 10.10 (num)`) are not claims of the paper and are not asserted as theorems.
- **Source discrepancies**: Three minor source discrepancies in `arXiv:2405.16319v3` (`Definition 2.14 (CCdef)` line 723, `Corollary 6.5 (canoncorol)` line 2257, and `Remark 8.12 (verygen)` line 2830) are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Shimorin and strong Shimorin certificates, multi-index boxes, co-invariant sets, diagonal holomorphic kernels, complete Carathéodory pairs, formal certificates, master certificate `masterCertCoeff` / `masterCertKernel`, Bergman and regular holomorphic kernels |
| `HolomorphicDomains.lean` | Convergence and sub-unit domains (`diagUnitDomain`), zero-free diagonal series, holomorphic domain containment |
| `NecessaryConditions.lean` | Necessary positivity conditions for complete Pick pairs, Schur-complement preservation, multiplier-invariant subspace quotients |
| `Certificates/Basic.lean` | Fundamental properties of Shimorin and strong Shimorin certificates and rescaling |
| `Certificates/Holomorphic.lean` | Holomorphic certificate factorization and maximal domain bounds |
| `Caratheodory/Fourier.lean` | Discrete Fourier analysis on polydiscs and literal-positivity counterexample `errata_ccdef_literal_positivity_counterexample` |
| `Caratheodory/FeatureSpace.lean` | Feature-space representation of Carathéodory block matrices |
| `Caratheodory/Equivalence.lean` | Equivalence of function-theoretic and matrix complete Carathéodory interpolation (`isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory`) and coefficient dominance `kc ≤ ℓc` |
| `Caratheodory/OneStep.lean` | One-step Parrott extension criterion for Carathéodory block matrices |
| `Caratheodory/MasterCert.lean` | Construction, positivity, and uniqueness of the master certificate (`masterCertCoeff`) and formal Shimorin characterization |
| `Bergman/NonDiagonal.lean` | Rank-one non-diagonal certificates for `bergmanKernel`, mutual non-inclusion with `(1 / √2)𝔻`, non-complete-Pick property on every disc, and non-existence of a minimum strong Shimorin certificate |
| `Bergman/Counterexamples.lean` | Non-diagonal Bergman counterexample `funnyS` and minimal pre-certificates for `bergmanKernel` (Section 10) |
| `Bergman/MaxDiscPrelim.lean` | Iterated right limits, iterated Schur complements, and power-series coefficient identities for the maximal disc theorem |
| `Bergman/MaxDisc.lean` | Maximal disc theorem `r ≤ 1 / √2` for general holomorphic complete Pick pairs `(bergmanKernel, ℓ)` |
| `Sufficiency/OnePoint.lean` | One-point Pick extension via Parrott's lemma |
| `Sufficiency/Leech.lean` | Leech's factorization theorem for strong Shimorin certificates |
| `Sufficiency/GeneralSufficiency.lean` | General sufficiency theorem: every pair with a Shimorin certificate is a complete Pick pair |
| `DirectPassage/GradedLex.lean` | Graded-lexicographic well-order and finite-order co-invariant truncations |
| `DirectPassage/Projections.lean` | Finite-rank orthogonal projections onto truncated monomial spans |
| `DirectPassage/PolynomialMultipliers.lean` | Polynomial multiplier adjoints, compression norm bounds, and scalar monomial multiplier norm equality |
| `DirectPassage/Passage.lean` | Direct passage from complete Pick pairs to complete Carathéodory pairs |
| `Reformulation/CoeffIdentity.lean` | Univariate coefficient identities and iterated Schur sub-sequence kernels |
| `Reformulation/IteratedQuotients.lean` | Iterated-quotient characterization on the disc |
| `Characterization/Domains.lean` | Maximal domain chain and convergence/sub-unit domain inclusions for diagonal holomorphic pairs |
| `Characterization/BergmanLike.lean` | Product and ball Bergman-like kernels, explicit master certificates, row-multiplier defect kernels, and the cubic counterexample kernel |
| `Characterization/DiagonalPairs.lean` | Main characterization theorems and minimality of the master certificate (`Corollary 6.5 (canoncorol)` disproof and sharp repair) |
| `Characterization/Examples.lean` | Concrete product and ball Bergman-like characterizations, cubic counterexample, and diagonal Schur-tail equivalence |
| `Characterization/MaximalDomains.lean` | Multivariate maximal balanced domain and unbalanced closure-noncontainment theorems for general holomorphic Bergman-like complete Pick pairs |

## Formalization Notes

This file records mathematical discrepancies found in the compiled source `The_complete_Pick_property_for_pairs_of_kernels_and_Shimorins_factorization.tex` (`arXiv:2405.16319v3`, Scott McCullough and Georgios Tsikalas, *"The complete Pick property for pairs of kernels and Shimorins' factorization"*), together with the formal counterexamples and sharp repairs proved under standard Lean axioms in `namespace Papers.arxiv_2405_16319`.

### 1. Definition 2.14 (`CCdef`, line 723): "positivity" vs. contractivity of the Carathéodory block matrix

- **Compiled location**: `The_complete_Pick_property_for_pairs_of_kernels_and_Shimorins_factorization.tex`, Definition 2.14 (`CCdef`), line 723.
- **Discrepancy**: Line 723 states *"the positivity of the block upper-triangular matrix $C$ indexed by $F \times F$"*, whereas the intended condition—stated explicitly in the Introduction (line 328) and used in Proposition 2.15 (`d:ccp`, lines 744 and 769–777)—is **contractivity** of $C$ ($\|C\| \le 1$, equivalently $I - C^* C \succeq 0$). A non-diagonal upper-triangular matrix cannot be positive semidefinite, and even for $F = \{0\}$ with $J = 1$ on the Szegő kernel, positivity of $C$ is neither necessary nor sufficient for contractive extension.
- **Counterexample**: `Papers.arxiv_2405_16319.errata_ccdef_literal_positivity_counterexample` (`Caratheodory/Fourier.lean`) constructs concrete scalar data on the normalized one-variable Szegő kernel over $\mathbb{D}$ with $F = \{0\}$ and $J = 1$ where $C \succeq 0$ fails to yield a contractive multiplier (take $c_0 = 2$) and where a contractive multiplier exists while $C \succeq 0$ fails (take $c_0 = -1$).
- **Repair**: Formalized with the intended contractivity condition $I - C^* C \succeq 0$ in `Papers.arxiv_2405_16319.IsCompleteCaratheodoryPair` and `Papers.arxiv_2405_16319.HasMatrixCompleteCaratheodory` (`Defs.lean`), with full equivalence proved in `Papers.arxiv_2405_16319.isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory` (`Caratheodory/Equivalence.lean`).

### 2. Corollary 6.5 (`canoncorol`, lines 2251–2259): omitted diagonal-holomorphy hypothesis on $\tilde{s}$

- **Compiled location**: `The_complete_Pick_property_for_pairs_of_kernels_and_Shimorins_factorization.tex`, Corollary 6.5 (`canoncorol`), line 2257.
- **Discrepancy**: The explanatory paragraph immediately preceding Corollary 6.5 (`canoncorol`, lines 2248–2249) states that $s(z, w) = (1 - \vartheta(z \bar{w}))^{-1}$ is minimum among **diagonal holomorphic** strong Shimorin certificates for $(k, \ell)$, and explicitly remarks that minimality does not survive when non-diagonal certificates are allowed. However, the formal statement of Corollary 6.5 (`canoncorol`) at line 2257 omits the hypothesis that $\tilde{s}$ is diagonal holomorphic, asserting the factorization $\tilde{s} = s g$ with $g \succeq 0$ for *every* strong Shimorin certificate $\tilde{s}$ of $(k, \ell, \Omega)$.
- **Counterexample**: `Papers.arxiv_2405_16319.not_canoncorol_unrestricted` and `Papers.arxiv_2405_16319.exists_nonDiag_strongShimorinCertificate_not_div_masterCertKernel` (`Characterization/DiagonalPairs.lean`, building on `Bergman/NonDiagonal.lean`) refute the unrestricted statement using the normalized Bergman kernel $k(z, w) = (1 - z \bar{w})^{-2}$ and $\ell(z, w) = (1 - 9 z \bar{w})^{-1}$ on $\Omega = (1/3)\mathbb{D} \subseteq \Omega_\vartheta^1 = (1/\sqrt{2})\mathbb{D}$, where the paper's own non-diagonal strong Shimorin certificates for $(\mathfrak{b}, \ell)$ fail to be divisible by $s(z, w) = (1 - 2 z \bar{w})^{-1}$.
- **Repair**: Adding the intended hypothesis `IsDiagHolomorphicKernelOn Ω sTilde sc` recovers the full conclusion; proved in `Papers.arxiv_2405_16319.exists_posSemidef_mul_masterCertKernel_of_isDiagHolomorphic_strongShimorinCertificate` (`Characterization/DiagonalPairs.lean`).

### 3. Remark 8.12 (`verygen`, lines 2828–2832): $\Omega_\vartheta$ vs. $\Omega_\vartheta^1$

- **Compiled location**: `The_complete_Pick_property_for_pairs_of_kernels_and_Shimorins_factorization.tex`, Remark 8.12 (`verygen`), line 2830.
- **Discrepancy**: Line 2830 asserts that for a holomorphic complete Pick pair $(b, \ell, \Omega)$ where $b$ is a product or ball Bergman-like kernel from Examples 6.6 (`finallyanex`) and 6.8 (`finallyanex2`), *"$\Omega$ does not properly contain the Reinhardt domain $\Omega_\vartheta$"*, where $\Omega_\vartheta$ denotes the domain of convergence of the power series $\vartheta$ (`Complex.diagConvDomain`). For both product Bergman-like kernels (`prodBergmanKernel p`) and ball Bergman-like kernels (`ballBergmanKernel g α`), the master certificate $\vartheta$ is a linear polynomial, so $\Omega_\vartheta = \mathbb{C}^{\mathsf{g}}$; no subset $\Omega \subseteq \mathbb{C}^{\mathsf{g}}$ can properly contain $\mathbb{C}^{\mathsf{g}}$, making the literal statement vacuous.
- **Witness**: `Papers.arxiv_2405_16319.diagConvDomain_masterCertCoeff_prodBergmanCoeff_eq_univ` and `Papers.arxiv_2405_16319.diagConvDomain_masterCertCoeff_ballBergmanCoeff_eq_univ` (`Characterization/MaximalDomains.lean`) prove that `Complex.diagConvDomain (masterCertCoeff ...) = Set.univ` in both families.
- **Repair**: The intended Reinhardt domain is the sub-unit domain $\Omega_\vartheta^1 = \{z \in \Omega_\vartheta : \vartheta(|z|^2) < 1\}$ (`diagUnitDomain (masterCertCoeff ...)`). For any open connected balanced domain $\Omega$ contained in $\mathbb{D}^{\mathsf{g}}$ (resp. $\mathbb{B}_{\mathsf{g}}$) and any nonzero holomorphic kernel $\ell$ on $\Omega$, the sharp inclusion $\Omega \subseteq \Omega_\vartheta^1$ is proved in `Papers.arxiv_2405_16319.subset_diagUnitDomain_of_isCompletePickPair_prodBergman_holomorphic` and `Papers.arxiv_2405_16319.subset_diagUnitDomain_of_isCompletePickPair_ballBergman_holomorphic`; without assuming balancedness ($\mathsf{g} \ge 1$), `not_closure_diagUnitDomain_subset_of_isCompletePickPair_prodBergman_holomorphic` and `not_closure_diagUnitDomain_subset_of_isCompletePickPair_ballBergman_holomorphic` prove that $\Omega$ cannot contain $\overline{\Omega_\vartheta^1}$ (`Characterization/MaximalDomains.lean`).
