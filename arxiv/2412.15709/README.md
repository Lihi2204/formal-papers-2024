# Optimal dual pairs of frames for erasures (`arXiv:2412.15709`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

Routine explicit hypotheses in the Lean formalization (such as `0 < N`, `m ≤ N`, `finrank ℂ H < N`, or existence of a `1`-optimal dual pair with constant off-diagonal real overlap matching the preprint's standing assumptions `1 ≤ m ≤ N` and explicit existence conditions) are handled directly in theorem signatures without constituting mathematical discrepancies in the compiled source (`main.tex`, lines 1–620).

## Source & Attribution

- **Title**: *Optimal dual pairs of frames for erasures*
- **Author(s)**: S. Arati, P. Devaraj, Shankhadeep Mondal
- **Copyright**: Copyright © 2024 S. Arati, P. Devaraj, Shankhadeep Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15709 (`arXiv:2412.15709v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of the compiled content (Sections 1–6) of S. Arati, P. Devaraj, and Shankhadeep Mondal, *Optimal dual pairs of frames for erasures* (`arXiv:2412.15709`, verified under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

All paper-specific definitions, theorems, and concrete witnesses live inside `namespace Papers.arxiv_2412_15709` over an arbitrary finite-dimensional complex Hilbert space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]`), using Mathlib inner-product conventions (`⟪x, y⟫_ℂ` conjugate-linear in `x` and linear in `y`, corresponding to `\langle y, x \rangle` in the preprint). Uncompiled draft lines appearing after `\end{document}` in `main.tex` are excluded.

## Module Structure

| Section | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `Papers/arxiv_2412_15709/Basic.lean` | `IsEquiangular`, `IsDualPair`, canonical-dual null parameterization, trace and double-sum identities, `IsOneUniform`, `IsTwoUniform`, `erasureSubsets`, `erasureErrorOp`, `frobeniusNorm`, `spectralRadiusReal`, `numRadius`, unitary and invertible invariance, Casazza–Leon existence (`exists_equalNormParsevalFrame`), single- and two-erasure norm/radius evaluations |
| Section 3 (Frobenius norm) | `Papers/arxiv_2412_15709/Frobenius.lean` | `frobMaxError`, `frobOptInf`, `FrobOptimalDualPairs`, stabilization `FrobOptimalDualPairs H N N = FrobOptimalDualPairs H N (N - 1)`, `1`-erasure characterization (`mem_frobOptimalOne_iff`), equal-norm tight frame characterization and uniqueness, combinatorial averaging bound, compactness nonemptiness (`frobOptimalDualPairs_nonempty`), multi-erasure characterization (`frobOptInf_eq_and_mem_iff_of_exists_const_re`), all-`m` tight-frame TFAE with equiangularity, and unitary invariance |
| Section 4 (Spectral radius) | `Papers/arxiv_2412_15709/Spectral.lean` | `specMaxError`, `specOptInf`, `SpecOptimalDualPairs`, explicit `1`- and `(n+1, n)` `2`-optimal dual pairs, `1`-erasure characterization (`mem_specOptimalOne_iff_isOneUniform`), `2`-erasure evaluation and characterization (`mem_specOptimalTwo_iff_isTwoUniform`), `N = n` universal optimality (`mem_specOptimalTwo_of_finrank_eq`), equiangular canonical Parseval equivalence, `(n+1, n)` existence, and `(T, (T^*)^{-1})` invariance |
| Section 5 (Numerical radius) | `Papers/arxiv_2412_15709/NumericalRadius.lean` | `numMaxError`, `numOptInf`, `NumOptimalDualPairs`, `1`-erasure characterization (`mem_numOptimalOne_iff`), `1`-uniformity, concrete `3`-vector non-converse frame in `ℂ²` (`example5point2Frame`, `example5point2Dual`), canonical-dual uniqueness (`eq_canonicalDual_of_mem_numOptimalOne`), and unitary invariance |
| Section 6 (Relations) | `Papers/arxiv_2412_15709/Relations.lean` | `FrobOptimalDualPairs H N 1 = NumOptimalDualPairs H N 1 ⊆ SpecOptimalDualPairs H N 1`, strict inclusion witnesses via `example5point2Frame`, tight-frame canonical-dual equivalence (`canonicalDual_mem_optimalOne_tfae_of_isTight`), and concrete `(3, 2)` complex equiangular Parseval frame witnesses (`mercedesBenzComplex`) |
| Umbrella | `Papers/arxiv_2412_15709.lean` | Public re-export of all paper modules |
| Formalization Notes | `## Formalization Notes` | Formalization notes record |

## Verification

Verified with:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2412_15709'`
- `lake exe axioms --module 'Papers.arxiv_2412_15709'`
