# The RQR Algorithm (`arXiv:2411.17671`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the rational QR (RQR) pole-swapping eigenvalue algorithm introduced by
Daan Camps, Thomas Mach, Raf Vandebril, and David S. Watkins in *The RQR algorithm*
(`arXiv:2411.17671`).

## Source & Attribution

- **Title**: *The RQR algorithm*
- **Author(s)**: Daan Camps, Thomas Mach, Raf Vandebril, David S. Watkins
- **Copyright**: Copyright © 2025 Daan Camps, Thomas Mach, Raf Vandebril, David S. Watkins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17671 (`arXiv:2411.17671v2`, 2025-04-28; `arXiv math.NA (2025)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2411_17671` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and
zero open-conjecture assumptions.

- **Formalized mathematical content (Sections 1–4 and deterministic test matrices of Section 5)**:
  exact-arithmetic theory of linear matrix pencils and generalized eigenvalues, reduction of the
  standard eigenvalue problem $A - \lambda I$ to unitary Hessenberg pencils $A - \lambda U$,
  subdiagonal poles and the $(n - 1) \times (n - 1)$ upper-triangular pole pencil
  $A_\pi - \lambda B_\pi$, compact $2n - 2$-parameter descending core-chain storage
  $U = U_1 U_2 \cdots U_{n-1}$ and constructive unitary Hessenberg factorization, right-to-left and
  left-to-right $3 \times 3$ and chain-level unitary turnovers, magnitude-dispatched Type II
  adjacent pole-swapping moves ($|\lambda_1| \ge |\lambda_2|$ `Z`-first and
  $|\lambda_1| < |\lambda_2|$ `Q`-first), top and bottom Type I pole-insertion moves with core
  fusion, Rayleigh-quotient and Wilkinson shifts and poles, downward and upward pole-chasing
  cascades, multishift top pole insertion, single-shift and iterated RQR/RQZ steps, pole-queue
  evolution and exact-shift bottom deflation, Section 4 reduction of infinite-pole RQZ/QZ steps on
  $A - \lambda I$ to Francis's QR unitary similarity contrasted with strict non-diagonal departure
  under finite bottom pole insertion, and concrete instantiations on the Section 5 upper Hessenberg
  family $a_{ij} = i + j$ ($i \le j + 1$).
- **Out-of-scope empirical benchmarks (Section 5)**:
  Fortran (`ZLAHPS` vs. `ZLAHQR`) execution-time measurements, floating-point roundoff and
  backward-error statistics, randomly generated Gaussian Hessenberg experiments, and Matrix Market
  benchmark tables (`Figure 5.1`, `Tables 5.1–5.2`) are empirical computer experiments rather than
  formal theorems.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2411_17671` and are exported through
`Papers/arxiv_2411_17671.lean`:

| Module | Source correspondence (`rqr.tex`) | Mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_17671/CoreBlock.lean` | Section 2 (lines 185–252) | Planar $2 \times 2$ `coreBlock` and embedded `coreMatrix` unitary transformations, `liftTop`/`liftBot` block embeddings, non-overlapping core commutation, single-bulge Hessenberg bounds, and `RCLike` coordinate elimination primitives (`hypotNorm`, `elimLeftBottom`, `elimLeftTop`, `elimRightLeft`, `elimRightRight`). |
| `Papers/arxiv_2411_17671/CoreChain.lean` | Section 2 (eqs. `(2.1)`, `(2.3)`, lines 185–268, 504–544) | Compact descending core chains (`DescendingCores`), unitary group membership, determinant $1$, upper Hessenberg structure, closed-form entry extraction, constructive converse factorization (`DescendingCores.ofUnitaryHessenberg`), $3 \times 3$ and chain turnovers (`turnoverRL`, `turnoverLR`, `applyRightCore`, `applyLeftCore`), and boundary fusions (`fuseTop`, `fuseBottom`). |
| `Papers/arxiv_2411_17671/Pencils.lean` | Sections 1–5 (lines 119–180, 563–568, 598–608, 633) | Pencils (`evalPencil`), finite and homogeneous generalized eigenvalues, strict and unitary equivalence (`AreEquivPencils`, `AreUnitarilyEquiv`), Hessenberg / Hessenberg-triangular / unitary Hessenberg pencils, finite and projective poles (`subdiagPole`, `projPole`), pole submatrices (`poleMatrix`) and pole-pencil eigenvalue equivalence, diagonal structure and normalization of upper-triangular unitary matrices, bottom deflation, and `watkinsTestMatrix`. |
| `Papers/arxiv_2411_17671/TypeOneAndShifts.lean` | Section 2 (lines 502–544), Section 3 (lines 548–562), Section 4 (lines 598–614) | Top and bottom Type I pole-insertion moves (`typeOneTop`, `typeOneBottomHomog`, `typeOneBottom`, `typeOneBottomInf`), Rayleigh shifts and poles (`rayleighShift`, `rayleighPole`), $2 \times 2$ corner subpencils (`topLeft2x2`, `botRight2x2`), quadratic pencil eigenvalues (`pencil2x2Eigenvalues`), and Wilkinson shifts and poles (`wilkinsonShift`, `wilkinsonPole`). |
| `Papers/arxiv_2411_17671/TypeTwoSwap.lean` | Section 2 (eqs. `(2.2)–(2.3)`, lines 202–501) | Local $2 \times 2$ pole subpencil (`poleSubblock`), general $2 \times 2$ upper-triangular pencil swap (`upperTriangular_pencil_swap`), `Z`-first ($|\lambda_1| \ge |\lambda_2|$) and `Q`-first ($|\lambda_1| < |\lambda_2|$) turnover pole swaps (`typeTwoSwapZFirst`, `typeTwoSwapQFirst`), bulge cancellation, and unified magnitude-dispatched `typeTwoSwap`. |
| `Papers/arxiv_2411_17671/PoleChase.lean` | Section 3 (lines 555–585) | Cyclic chase permutations (`chasePolePerm`), downward and upward Type II pole-chasing cascades (`chasePoleSteps`, `chasePoleDown`, `chasePoleUpSteps`), lower-right $m \times m$ submatrices (`botRightSubmatrix`), and inductive multishift top pole insertion (`insertTopPoles`). |
| `Papers/arxiv_2411_17671/Algorithm.lean` | Section 3 (lines 545–595), Section 4 (lines 596–614), Section 5 (line 633) | Single-shift RQR and infinite-pole RQZ/QZ steps (`rqrHomogStep`, `rqrStep`, `rqzInfStep`, `rqrRayleighStep`, `rqrWilkinsonStep`) and sequences (`rqrSeq`, `rqzInfSeq`, `rqrIterate`), spectral conservation, Francis first-column proportionality, pole-queue evolution (`rqrStep_pole_evolution`), exact-shift deflation dichotomy (`rqrStep_dichotomy`), reduction of `rqzInfStep` to Francis QR similarity vs. strict non-diagonal departure of `rqrStep`, and `watkinsTestMatrix` instantiations. |
