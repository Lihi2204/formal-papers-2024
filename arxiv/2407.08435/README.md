# Non-isometric Translation and Modulation Invariant Hilbert Spaces (`arXiv:2407.08435v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, constructions, lemmas, propositions, and theorems in
P. K. Ratnakumar, Joachim Toft, and Jasson Vindas, *Non-isometric translation and modulation
invariant Hilbert spaces* (`arXiv:2407.08435v3`, *Journal of Mathematical Analysis and
Applications*, 2025).

## Source & Attribution

- **Title**: *Non-isometric translation and modulation invariant Hilbert spaces*
- **Author(s)**: P.K. Ratnakumar, Joachim Toft, Jasson Vindas
- **Copyright**: Copyright © 2025 P.K. Ratnakumar, Joachim Toft, Jasson Vindas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08435 (`arXiv:2407.08435v3`); DOI: https://doi.org/10.1016/j.jmaa.2025.129530; Journal of Mathematical Analysis and Applications (Rank #118)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, and intermediate characterization in `arXiv:2407.08435v3`
(Sections 0–3) is formalized and proven unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Module Map

All declarations live inside `namespace Papers.arxiv_2407_08435`:

1. [`PhaseSpaceOperators.lean`](Papers/arxiv_2407_08435/PhaseSpaceOperators.lean) — Time-frequency shift operators
   $f \mapsto e^{i\langle\cdot,\xi\rangle} f(\cdot - x)$ on $\mathscr{S}(\mathbf{R}^d)$,
   $\mathscr{S}'(\mathbf{R}^d)$, $\mathscr{D}'(\mathbf{R}^d)$, and $L^2(\mathbf{R}^d)$,
   Feichtinger's algebra $S_0(\mathbf{R}^d) = M^{1,1}(\mathbf{R}^d)$, and **Lemma 1.1**
   (`nonGaussAssump_of_continuous_tempered`).
2. [`PhaseSpaceContinuity.lean`](Papers/arxiv_2407_08435/PhaseSpaceContinuity.lean) — Weyl–Heisenberg cocycle laws,
   continuity on $\mathscr{S}(\mathbf{R}^d)$, weak continuity, and Pettis strong measurability of
   $(x, \xi) \mapsto e^{i\langle\cdot,\xi\rangle} f(\cdot - x)$ on a continuously embedded
   Hilbert space $\mathcal{H} \hookrightarrow \mathscr{S}'(\mathbf{R}^d)$.
3. [`NormAveraging.lean`](Papers/arxiv_2407_08435/NormAveraging.lean) — Cube-averaged sesquilinear forms over
   $[-R, R]^{2d}$, Cantor diagonal extraction, exact translation-modulation invariance of the
   limiting norm (`avgNorm_tfShift`), and **Lemma 1.3** (`AveragedHilbert`, `convEquivHilbNorm`).
4. [`PilipovicSpaces.lean`](Papers/arxiv_2407_08435/PilipovicSpaces.lean) — Multi-index Hermite expansions, the Pilipović
   test function space $\mathcal{H}_\flat(\mathbf{R}^d)$, its ultradistribution dual
   $\mathcal{H}_\flat'(\mathbf{R}^d)$, and **Lemma 2.1**
   (`nonGaussAssump_of_continuous_pilipovicDual`).
5. [`GelfandShilovEmbeddings.lean`](Papers/arxiv_2407_08435/GelfandShilovEmbeddings.lean) — The Gel'fand–Shilov space
   $\Sigma_1(\mathbf{R}^d)$, coordinate-derivative growth bounds, its dual
   $\Sigma_1'(\mathbf{R}^d)$, and the continuous topological vector space embedding chain
   $\mathcal{H}_\flat(\mathbf{R}^d) \hookrightarrow \Sigma_1(\mathbf{R}^d) \hookrightarrow
   \mathscr{S}(\mathbf{R}^d) \hookrightarrow \mathscr{S}'(\mathbf{R}^d) \hookrightarrow
   \Sigma_1'(\mathbf{R}^d) \hookrightarrow \mathcal{H}_\flat'(\mathbf{R}^d)$.
6. [`BargmannTransform.lean`](Papers/arxiv_2407_08435/BargmannTransform.lean) — Multi-dimensional Hermite generating
   function, the Bargmann kernel $\mathfrak{A}_d(z, y) \in \mathcal{H}_\flat(\mathbf{R}^d)$, and
   entirety of the Bargmann transform $\mathfrak{V}_d: \mathcal{H}_\flat'(\mathbf{R}^d) \to
   A(\mathbf{C}^d)$.
7. [`BargmannImages.lean`](Papers/arxiv_2407_08435/BargmannImages.lean) — Multivariable Cauchy estimates on polydiscs
   and Bargmann transform image characterizations on $\mathcal{H}_\flat'(\mathbf{R}^d)$
   (`bargmannTransformPilipovicDualCLE`) and $\Sigma_1'(\mathbf{R}^d)$
   (`bargmannTransform_mem_sigmaOneDual_iff`).
8. [`BargmannSeparability.lean`](Papers/arxiv_2407_08435/BargmannSeparability.lean) — Bargmann–Fock Hilbert space
   $A^2(\mathbf{C}^d)$ (`BargmannFockSpace`), reproducing kernel (**Remark 2.3**,
   `fockReproducingKernelFock`), isometric isomorphism $L^2(\mathbf{R}^d) \simeq A^2(\mathbf{C}^d)$,
   Weyl map intertwining, **Proposition 2.2** (`separableSpace_of_continuous_pilipovicDual`),
   and **Proposition 1.2** (`separableSpace_of_continuous_tempered`).
9. [`BargmannIsometry.lean`](Papers/arxiv_2407_08435/BargmannIsometry.lean) — Reproducing kernel evaluation on
   $\mathcal{H} \hookrightarrow \mathscr{S}'(\mathbf{R}^d)$, **Theorem 0.2**
   (`isometric_tfShift_hilbert_iso_lpTwo`), **Theorem 0.1**
   (`isometric_tfShift_hilbert_iso_lpTwo_of_mem_feichtinger`), and **Theorem 0.3**
   (`nonIsometric_tfShift_hilbert_iso_lpTwo`).
10. [`TopSpacesInvariance.lean`](Papers/arxiv_2407_08435/TopSpacesInvariance.lean) — **Proposition 3.2**
    (`tfShift_homeomorph_topSpaces`), establishing that each time-frequency shift is a linear
    homeomorphism on $\mathcal{H}_\flat(\mathbf{R}^d)$, $\Sigma_1(\mathbf{R}^d)$,
    $\mathscr{S}(\mathbf{R}^d)$, $\mathscr{S}'(\mathbf{R}^d)$, $\Sigma_1'(\mathbf{R}^d)$,
    $\mathcal{H}_\flat'(\mathbf{R}^d)$, and $\mathscr{D}'(\mathbf{R}^d)$.
11. [`QuasiBanachEmbeddings.lean`](Papers/arxiv_2407_08435/QuasiBanachEmbeddings.lean) — **Proposition 3.3**
    (`transModInvQuasiNormed_embeddings`, `transModInvQuasiBanach_embeddings`), **Remark 3.4**
    (`bargmannTransform_sup_est`), and the $\mathcal{H}_\flat'(\mathbf{R}^d)$ branch of
    **Theorem 3.1** (`nonIsometric_tfShift_hilbert_iso_lpTwo_of_pilipovicDual`).
12. [`DistributionExtensions.lean`](Papers/arxiv_2407_08435/DistributionExtensions.lean) — Fréchet and barrelled
    structure of $\mathscr{D}_K(\mathbf{R}^d)$, smooth $\mathbf{Z}^d$-periodic partition of
    unity, tempered extension of translation-invariant distributions
    (`continuous_tempered_of_translationInvariant_distribution`), and the
    $\mathscr{D}'(\mathbf{R}^d)$ branch of **Theorem 3.1**
    (`nonIsometric_tfShift_hilbert_iso_lpTwo_of_distribution`).

## Source-to-Lean Theorem Index

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 0.1 (`Thm:InvHilbertSpaces0`) | `isometric_tfShift_hilbert_iso_lpTwo_of_mem_feichtinger` | `BargmannIsometry.lean` |
| Theorem 0.2 (`Thm:InvHilbertSpaces1`) | `isometric_tfShift_hilbert_iso_lpTwo` | `BargmannIsometry.lean` |
| Theorem 0.3 (`Thm:InvHilbertSpaces2`) | `nonIsometric_tfShift_hilbert_iso_lpTwo` | `BargmannIsometry.lean` |
| Lemma 1.1 (`Lemma:NonGaussAssump`) | `nonGaussAssump_of_continuous_tempered` | `PhaseSpaceOperators.lean` |
| Proposition 1.2 (`Prop:Separability`) | `separableSpace_of_continuous_tempered` | `BargmannSeparability.lean` |
| Lemma 1.3 (`Lemma:ConvEquivHilbNorm`) | `AveragedHilbert`, `equivAveragedHilbert`, `convEquivHilbNorm` | `NormAveraging.lean` |
| Lemma 2.1 (`Lemma:NonGaussAssump2`) | `nonGaussAssump_of_continuous_pilipovicDual` | `PilipovicSpaces.lean` |
| Proposition 2.2 (`Prop:Separability2`) | `separableSpace_of_continuous_pilipovicDual` | `BargmannSeparability.lean` |
| Remark 2.3 (`Eq:BargmannRepKernel`) | `BargmannFockSpace`, `fockReproducingKernelFock`, `fockEval_bargmannTransformLp` | `BargmannSeparability.lean` |
| Theorem 3.1 (`Thm:InvHilbertSpaces3`) | `nonIsometric_tfShift_hilbert_iso_lpTwo_of_pilipovicDual`, `nonIsometric_tfShift_hilbert_iso_lpTwo_of_distribution` | `QuasiBanachEmbeddings.lean`, `DistributionExtensions.lean` |
| Proposition 3.2 (`Prop:TranslModTopSpaces`) | `tfShift_homeomorph_topSpaces` | `TopSpacesInvariance.lean` |
| Proposition 3.3 (`Prop:TransModInvQBanachSp`) | `transModInvQuasiNormed_embeddings`, `transModInvQuasiBanach_embeddings` | `QuasiBanachEmbeddings.lean` |
| Remark 3.4 (`Eq:AnalFuncSupEst`) | `bargmannTransform_sup_est` | `QuasiBanachEmbeddings.lean` |
