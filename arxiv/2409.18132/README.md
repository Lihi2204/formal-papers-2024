# Decomposition of One-Layer Neural Networks via the Infinite Sum of Reproducing Kernel Banach Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Decomposition of one-layer neural networks via the infinite sum of reproducing kernel Banach spaces*
- **Author(s)**: Seungcheol Shin, Myungjoo Kang
- **Copyright**: Copyright © 2025 Seungcheol Shin, Myungjoo Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18132 (`arXiv:2409.18132v2`, `2025-04-01` preprint); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, remarks, and commutative diagram of `arXiv:2409.18132` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or unproved conjecture hypotheses:

- **Reproducing kernel Banach spaces (RKBSs) and infinite $\ell^p$-sums (§3.1, §3.2, §3.5)**: evaluation functionals, product-topology comparison and Closed Graph norm equivalence on function subspaces, RKBS triples $(\Psi, \psi, A)$, the Combettes–Salzo / Bartolucci et al. feature-space characterization theorem, and the infinite $\ell^p$-sum $\sum_{i \in I}^p \mathcal{B}_i$ of RKBSs for conjugate exponents $1 \le p < \infty$.
- **Compatibility with direct sums of feature spaces (§4.1, §4.2)**: coordinatewise quotient projections and isometric isomorphisms on $\ell^p$-direct sums of Banach spaces, bidirectional compatibility between $\sum_{i \in I}^p \mathcal{B}_i$ and RKBS triples over $\bigoplus_{i \in I}^p \Psi_i$ together with the commutative factorization $A = \mathcal{S} \circ \widetilde{(\hat{A}_i)} \circ \widetilde{(\pi_i)}$, and pullback invariance under linear isometric isomorphisms of feature spaces.
- **Integral RKBS, $p$-norm RKBS, and decomposition of one-layer neural networks (§3.3, §3.4, §4.2, §5.1)**: finite Dirac integral representations of one-layer neural networks, the integral RKBS $\mathcal{F}_\sigma(\mathcal{X}, \Omega)$ over Radon signed measures $\mathcal{M}(\Omega)$, compactness of $A : \mathcal{M}(\Omega) \to C(\mathcal{X})$ and properness $\mathcal{F}_\sigma(\mathcal{X}, \Omega) \subsetneq C(\mathcal{X})$ on infinite compact metric spaces, $p$-norm RKBSs $\mathcal{L}_\sigma^p(\pi)$ (including the $p = 2$ RKHS structure and reproducing kernel, contractive exponent inclusions, and separability), the exact Banach-space decomposition $\mathcal{F}_\sigma(\mathcal{X}, \Omega) \equiv \sum_{i \in I} \mathcal{L}_\sigma^1(\mu_i)$ over any maximal mutually singular family $\{\mu_i\}_{i \in I} \subset P(\Omega)$, multiple-kernel RKHS inclusions, and Tietze parameter-space extensions into $\mathcal{F}_\sigma(\mathcal{X}, \Omega \times [0, 1])$.
- **Predual weak\* optimization, reformulation scheme, and sparse representer theorem (§5.2–§5.4)**: measurable, continuous, and $P$-integrable Nemitski losses, conditional disintegration of the $L$-risk, isometric predual duality $(\mathcal{G}_\sigma(\Omega, \mathcal{X}))^* \cong \mathcal{F}_\sigma(\mathcal{X}, \Omega)$ with signed product-measure pairing, existence of general regularized risk minimizers via Banach–Alaoglu weak\* sequential compactness and Fatou's lemma, feature-space and $\ell^p$-direct-sum optimization reformulations, and the sparse finite-Dirac representer theorem together with the five-step discretization chain into $\sum_{j=1}^K \mathcal{L}_\sigma^1(\delta_{w_j})$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Contents |
| :--- | :--- | :--- |
| §2 Preliminaries | `PaperLib.Analysis.Normed.Lp.Dual`, `PaperLib.MeasureTheory.Measure.SignedRieszMarkov`, `PaperLib.MeasureTheory.Measure.MutuallySingularFamily`, `Papers/arxiv_2409_18132/IntegralRKBS.lean` | $\ell^p$-direct-sum duality $\Phi$, compact Riesz–Markov–Kakutani isomorphism $\Lambda$, $L^p$–$L^q$ duality $\Xi$, maximal mutually singular families, and the $\ell^1$-direct-sum decomposition $\Theta : \bigoplus_{i \in I}^1 L^1(\mu_i) \cong \mathcal{M}(\Omega)$ |
| §3.1, §3.2, §3.5 | `Papers/arxiv_2409_18132/RKBS.lean` | `evalLinear`, `RKBS`, Closed Graph norm equivalence, `RKBSTriple`, RKBS characterization theorem, `sumRKBS` / `sumRKBSOne`, feature-map $\ell^q$ condition |
| §3.3, §3.4, §4.2 (separability), §5.2 | `Papers/arxiv_2409_18132/IntegralRKBS.lean` | `oneLayerNet`, `integralRKBS`, compactness of `integralOperatorCLM`, `pNormRKBS` / `pNormRKBSTwo` RKHS kernel & separability, predual `integralRKBSPredual` & `integralRKBSPredualEquiv`, `exists_general_solution_integralRKBS` |
| §4.1, §4.2 (pullback) | `Papers/arxiv_2409_18132/Compatibility.lean` | `directSumQuotientCLM`, `directSumCongrEquiv`, `directSumApplyCLM`, bidirectional compatibility & Figure 1 diagram, `RKBSTriple.pullbackIso` |
| §4.2 (decomposition), §5.1 | `Papers/arxiv_2409_18132/Decomposition.lean` | `integralRKBS_eq_sumRKBSOne_pNormRKBSOne`, `finiteSumPNormRKBSTwo` sum-kernel & inclusion, `extendedActivation` (Tietze) & parameter-extension inclusion, union identity |
| §5.2 (risk), §5.3 (isometry), §5.4 (measure representer) | `Papers/arxiv_2409_18132/Risk.lean` | `IsLossFunction`, `lRisk`, `condDistrib` disintegration, `empiricalLRisk`, `IsNemitskiLoss`, `radonSignedMeasureProd` Fubini, isometric infimum invariance, `exists_sparse_dirac_minimizer_radonSignedMeasure` |
| §5.3, §5.4 | `Papers/arxiv_2409_18132/Representer.lean` | Feature-space and direct-sum optimization reformulations, `exists_sparse_representer_integralRKBS`, `representer_five_step_chain` |
| Umbrella | `Papers/arxiv_2409_18132.lean` | Re-exports all modules of `Papers.arxiv_2409_18132` |
