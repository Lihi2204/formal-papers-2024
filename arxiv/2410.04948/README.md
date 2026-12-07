# A lonely weak tile (`arXiv:2410.04948`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A lonely weak tile* by Gergely Kiss, Itay Londner, Máté Matolcsi, and
Gábor Somlai (`arXiv:2410.04948`, submitted 2024-10-07).

## Summary

The paper answers a question raised by Kolountzakis, Lev, and Matolcsi by constructing a bounded
measurable set $C \subset \mathbb{R}^5$ of positive finite Lebesgue measure (a finite union of unit
cubes, which may be taken half-open, open, or closed) that weakly tiles its complement $C^c$ (in
fact, positive-definitely tiles $\mathbb{R}^5$), yet is neither a translational tile nor a spectral
set.

Every definition, recalled prerequisite (`[kms]`, `[nontilep]`, `[tnos]`, `[kang]`, `[tao]`),
intermediate lemma, finite-group construction, discrete $\mathbb{Z}^5$ lift, and Euclidean
$\mathbb{R}^5$ lift in the compiled paper is formally proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
One minor repairable discrepancy in the paper's formula for the lifted positive-definite tiling
weight at `main.tex:405` is documented with formal counterexamples and a Fejér-tapered repair in
[Formalization Notes](#formalization-notes). The passing remark in Section 2 (`main.tex:180`) noting that techniques
of Greenfeld and Kolountzakis (`[gk]`) can be applied to make a higher-dimensional example
connected is bibliographic commentary rather than a theorem proved in this paper.

## Module Structure

All declarations live in `namespace Papers.arxiv_2410_04948` and are re-exported by
[`Papers/arxiv_2410_04948.lean`](Papers/arxiv_2410_04948/):

- [`Defs.lean`](Papers/arxiv_2410_04948/Defs.lean): Section 2 and Section 3.1 definitions on finite abelian groups
  (`IsTile`, `IsSpectral`, `WeaklyTiles`, `WeaklyTilesComplement`, Definition 3.1 `PdTilesWeakly`),
  together with proofs that every tile (`IsTile.pdTilesWeakly`) and every spectral set
  (`IsSpectral.pdTilesWeakly`) pd-tiles the group (`[kms]`) and hence weakly tiles its complement
  (`PdTilesWeakly.weaklyTilesComplement`).
- [`ShiftedProduct.lean`](Papers/arxiv_2410_04948/ShiftedProduct.lean): Product-group tensor functions $u \otimes v$,
  shifted product sets $P_t$ (Eq. (1)), Lemma 3.2 (`not_isTile_shiftedProduct`), Lemma 3.3
  (`pdTilesWeakly_shiftedProduct`), and the Fourier factorization Eq. (4)
  (`fourierTransform_shiftedProduct`).
- [`CyclotomicLinearIndependence.lean`](Papers/arxiv_2410_04948/CyclotomicLinearIndependence.lean): Irreducibility of
  $\Phi_q$ over $\mathbb{Q}(\omega_{6p})$ and the equal-coefficients criterion (`[kang]`) for
  vanishing linear combinations of $q$-th roots of unity with coefficients in
  $\mathbb{Q}(\omega_{6p})$.
- [`SpectralNonTile.lean`](Papers/arxiv_2410_04948/SpectralNonTile.lean): Explicit Ferguson–Sothanaphan spectral non-tile
  $B \subset H = \mathbb{Z}_p^4$ of cardinality $2p$ for every odd prime $p$ (`[nontilep]`).
- [`NonSpectralTile.lean`](Papers/arxiv_2410_04948/NonSpectralTile.lean): Explicit Kolountzakis–Matolcsi non-spectral tile
  $A \subset G = \mathbb{Z}_6^5 \times \mathbb{Z}_q$ for every prime $q \ge 120$ (`[tnos]`).
- [`FourierZeros.lean`](Papers/arxiv_2410_04948/FourierZeros.lean): Basis-shifted mapping $t$ (Eq. (3)),
  Fourier formula Eq. (5) (`main.tex:279`, `fourierTransform_lonelySet_eq`), and Lemma 3.4
  (`fourierTransform_lonelySet_ne_zero`).
- [`LonelyWeakTile.lean`](Papers/arxiv_2410_04948/LonelyWeakTile.lean): Non-orthogonality graph $\Gamma$
  (`nonOrthogGraph`), Lemma 3.5 (`not_isSpectral_lonelySet`), and the finite-group lonely weak tile
  theorems (`lonelyWeakTile_finite`, `exists_lonelyWeakTile_finite`).
- [`DiscreteLift.lean`](Papers/arxiv_2410_04948/DiscreteLift.lean): Chinese Remainder Theorem isomorphism
  $G \times H \cong \mathbb{Z}_{6p}^4 \times \mathbb{Z}_{6q}$ (`groupEAddEquiv`), periodic box
  lifting $P(k) = P + T(k) \subset \mathbb{Z}^d$, elementary proofs of the `[tao]`/`[tnos]`
  discrete non-tiling and non-spectrality lifts, and the Fejér-tapered positive-definite periodic
  weight (`fejerPeriodicWeight`).
- [`EuclideanLift.lean`](Papers/arxiv_2410_04948/EuclideanLift.lean): Unit-cube unions (`cubeUnion`, `openCubeUnion`,
  `closedCubeUnion`) on `EuclideanSpace ℝ (Fin d)` and continuous non-tiling and non-spectrality
  lifts (`isTileZ_of_isTranslationalTile_cubeUnion`, `isSpectralZ_of_isSpectralSet_cubeUnion`)
  using the canonical `MeasureTheory.IsTranslationalTile` and `MeasureTheory.IsSpectralSet`
  predicates.
- [`EuclideanWeakTiling.lean`](Papers/arxiv_2410_04948/EuclideanWeakTiling.lean): Locally finite Borel weak tiling
  (`WeaklyTilesR`, `WeaklyTilesComplementR`) and positive-definite tiling (`PdTilesR`) on
  $\mathbb{R}^d$, discrete atomic lattice measures (`atomicMeasureZ`), positive-definiteness
  transfer, origin-mass deletion (`PdTilesR.weaklyTilesComplementR`), and a.e. invariance.
- [`MainResults.lean`](Papers/arxiv_2410_04948/MainResults.lean): Headline $\mathbb{Z}^5$ and $\mathbb{R}^5$ lonely weak
  tile theorems (`lonelyWeakTile_Z5`, `lonelyWeakTile_R5`), concrete non-vacuity instantiations
  (`exists_lonelyWeakTile_Z5`, `exists_lonelyWeakTile_R5`,
  `exists_lonelyWeakTile_R5_open_and_closed`), and the `main.tex:405` erratum disproofs
  (`not_isPositiveDefiniteZ_boxPeriodicWeight_of_ne_univ`,
  `not_isPositiveDefiniteZ_boxPeriodicWeight_lonelySet`).

## Source & Attribution

- **Title**: *A lonely weak tile*
- **Author(s)**: Gergely Kiss, Itay Londner, Máté Matolcsi, Gábor Somlai
- **Copyright**: Copyright © 2024 Gergely Kiss, Itay Londner, Máté Matolcsi, Gábor Somlai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04948v2 (`arXiv:2410.04948v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### 1. Positive definiteness of the box-cut periodic weight $w(k)$ (`main.tex:405`, `main.tex:409`)

- **Location**: Section 3, `main.tex`, lines 404–405 and 409
  (`arXiv:2410.04948`).
- **Compiled statement**: Given a pd-tiling $1_{P_t} * w = 1_{\mathbb{Z}_{6p}^4 \times
  \mathbb{Z}_{6q}}$, the paper identifies $w$ with a nonnegative function supported on the discrete
  box $\{0, 1, \dots, 6p-1\}^4 \times \{0, 1, \dots, 6q-1\}$, sets
  $w(k) = w * 1_{(6pk\mathbb{Z})^4 \times (6qk\mathbb{Z})}$, and states that
  "$1_{P(k)} * w(k) = 1_{\mathbb{Z}^5}$ is a pd-tiling of $\mathbb{Z}^5$" (and similarly that
  $C(k) * w(k) = 1_{\mathbb{R}^5}$ is a pd-tiling of $\mathbb{R}^5$).
- **Discrepancy**: The box-cut weight $w(k)$ (`boxPeriodicWeight`) is indeed nonnegative, satisfies
  $w(k)(0) = 1$, and satisfies $1_{P(k)} * w(k) = 1_{\mathbb{Z}^5}$
  (`sum_liftedFinset_boxPeriodicWeight`), so deleting the unit mass at the origin still yields a
  valid weak tiling of $P(k)^c$ and $C(k)^c$ (`weaklyTilesComplementZ_liftedSet_of_pdTilesWeakly`,
  `weaklyTilesComplementR_cubeUnion_of_weaklyTilesComplementZ`). However, for every $k \ge 2$, the
  weight $w(k)$ is **not positive definite** on $\mathbb{Z}^5$: because $P_t$ is a proper subset of
  $\mathbb{Z}_{6p}^4 \times \mathbb{Z}_{6q}$, any pd-tiling weight $w$ must satisfy $w(g) > 0$ at
  some nonzero $g$, and then $w(k)$ takes the positive value $w(g)$ at the box representative $z_1$
  of $g$ while vanishing at $-z_1$ (since $(-z_{1, j}) \bmod k N_j = k N_j - z_{1, j} \ge N_j$
  whenever $z_{1, j} > 0$ and $k \ge 2$), violating Hermitian symmetry $w(k)(-z) = w(k)(z)$ and
  hence Bochner positive definiteness.
- **Formalized counterexamples** (proved under standard Lean axioms):
  - `Papers.arxiv_2410_04948.not_isPositiveDefiniteZ_boxPeriodicWeight_two`
    (`DiscreteLift.lean`): concrete $d = 1$, $N = (2)$, $k = 2$, $w \equiv 1$ counterexample.
  - `Papers.arxiv_2410_04948.not_isPositiveDefiniteZ_boxPeriodicWeight_of_ne_univ`
    (`MainResults.lean`): general disproof for every proper subset $P_G \subsetneq
    \prod_j \mathbb{Z}_{N_j}$, every pd-tiling weight $w_G$, and every $k \ge 2$.
  - `Papers.arxiv_2410_04948.not_isPositiveDefiniteZ_boxPeriodicWeight_lonelySet`
    (`MainResults.lean`): direct specialization to the paper's exact lonely weak tile $P_t$ for all
    primes $p > 3$, $q > 6p^4$, every basis $v$ of $\mathbb{Z}_p^4$, every pd-tiling weight $w_G$
    of $P_t$, and every $k \ge 2$.
- **Repair**: Replace the box-cut indicator by the coordinatewise periodic Fejér tent kernel
  $\Lambda_{N, k}(z) = \frac{1}{N}\sum_{a=0}^{N-1} 1_{[0, N)}((a + z) \bmod kN)$ (`fejerTent`) and
  define $w_{\mathrm{pd}}(k)(z) = w_G(\mathrm{proj}(z)) \prod_{j=1}^5 \Lambda_{N_j, k}(z_j)$
  (`fejerPeriodicWeight`). Because each $\Lambda_{N_j, k}$ is the normalized autocorrelation of the
  box indicator on $\mathbb{Z}_{k N_j}$, the repaired weight $w_{\mathrm{pd}}(k)$ is nonnegative,
  equals $1$ at $0$, satisfies $1_{P(k)} * w_{\mathrm{pd}}(k) = 1_{\mathbb{Z}^5}$
  (`sum_liftedFinset_fejerPeriodicWeight`), and is genuinely positive definite on $\mathbb{Z}^5$
  (`isPositiveDefiniteZ_fejerPeriodicWeight`), inducing a locally finite positive-definite Borel
  tiling measure on $\mathbb{R}^5$ (`isPositiveDefiniteMeasureR_atomicMeasureZ`,
  `pdTilesR_cubeUnion_of_pdTilesZ`) whose origin-deleted restriction weakly tiles $C(k)^c$
  (`PdTilesR.weaklyTilesComplementR`). All main conclusions of the paper in $\mathbb{Z}^5$ and
  $\mathbb{R}^5$ therefore hold verbatim (`lonelyWeakTile_Z5`, `lonelyWeakTile_R5`).
