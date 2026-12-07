# Inhomogeneous Khintchine–Groshev Theorem Without Monotonicity (`arXiv:2411.07932`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Seongmin Kim, *Inhomogeneous Khintchine–Groshev theorem without monotonicity* (`KG.tex`). All definitions, lemmas, propositions, and theorems in `KG.tex` (including both proofs of Theorem 2) are proved without `sorry` and without additional axioms beyond the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

Minor typographical notes in `KG.tex` (`arXiv:2411.07932`) that do not affect any formal statement or proof:
- Line 93 (Section 1.2 prose): writes $\gcd(\mathbf{a},b) = \gcd(a_1, \cdots, a_n, b) = 1$ with $a_n$ in place of $a_m$ (since $\mathbf{a} \in \mathbb{Z}^m$ has $m$ coordinates, as stated in Definition 1 and Section 4.1).
- Line 347 (Section 3.2, proof of the unlabelled Lemma): writes $N_{\mathbf{Z}}$ with an uppercase subscript in place of $N_{\mathbf{z}}$.
- Line 381 (Section 4.1 prose): writes $(A''_{n,m}(\mathbf{q}, \psi(|\mathbf{q}|)))_{\mathbf{q} \in \mathbb{Z}^m \setminus \{\mathbf{0}\}}$ with $\mathbb{Z}^m$ in place of $\mathbb{Z}^n$ (Theorem 5 states $\mathbf{q} \in \mathbb{Z}^n \setminus \{\mathbf{0}\}$).

## Source & Attribution

- **Title**: *Inhomogeneous Khintchine–Groshev theorem without monotonicity*
- **Author(s)**: Seongmin Kim
- **Copyright**: Copyright © 2025 Seongmin Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07932 (`arXiv:2411.07932v2`); DOI: https://doi.org/10.1112/blms.70114; *Bulletin of the London Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

### Supporting Library Modules (`PaperLib/`)

General metric Diophantine approximation and toral dynamics foundations used by this formalization:

- `PaperLib/NumberTheory/DiophantineApproximation/Metric/TorusLinearForm.lean`
  - Unit cube `DiophantineApproximation.unitCube`, torus quotient `DiophantineApproximation.toUnitAddTorus`, integer sup-norm shells `Int.shellFinset`, parallelism `Int.AreParallel`, Sprindžuk Chap. 1 Lemmas 8–9 (`DiophantineApproximation.measurePreserving_torusLinearForm`, `DiophantineApproximation.measurePreserving_prod_torusLinearForm`), arithmetic divisor/totient/sigma bounds, lattice counting `Int.card_lattice_mem_openBox_sub_le`, and Gallagher's overlap lemma (`[Gal65, Lemma 1]`, stated as Lemma 9 of `KG.tex`: `DiophantineApproximation.tsum_volume_openCube_inter_add_int_le` and `DiophantineApproximation.tsum_volume_real_openCube_inter_add_int_le`).
- `PaperLib/NumberTheory/DiophantineApproximation/Metric/QuasiIndependence.lean`
  - Shell-indexed quasi-independence on average (`ProbabilityTheory.IsShellQuasiIndepOnAverage`), shell Kochen–Stone inequality (`ProbabilityTheory.limsup_shellCorrelationRatio_le_measureReal_shellLimsup`), abstract Allen–Ramírez full-measure criterion (`ProbabilityTheory.measure_shellLimsup_eq_of_local_lower_bound_subset`), and dyadic inner covering (`MeasureTheory.exists_finset_disjoint_openBalls_subset_of_isOpen`).
- `PaperLib/NumberTheory/DiophantineApproximation/Metric/Inhomogeneous.lean`
  - Canonical inhomogeneous target and approximable sets `DiophantineApproximation.inhomLinearFormSet`, `DiophantineApproximation.inhomApproximableSetMultivariate`, `DiophantineApproximation.inhomApproximableSet`, Cassels–Beresnevich–Velani dilation invariance (`DiophantineApproximation.inhomApproximableSetMultivariate_mul_ae_eq`), the predicate `DiophantineApproximation.InhomogeneousKhintchineGroshevAt`, the open Allen–Ramírez conjecture `DiophantineApproximation.AllenRamirezInhomogeneousKGConjecture` (Conjecture 1 `[AR22]` in `KG.tex`), and truncation reductions.
- `PaperLib/Dynamics/ToralMixing/KatznelsonDiophantine.lean`
  - Spectral criterion for ergodicity of toral endomorphisms (`UnitAddTorus.ergodic_matrixEndomorphism_iff_no_periodic_dual`).

### Paper Modules (`Papers/arxiv-2411.07932/`)

All paper declarations live inside `namespace Papers.arxiv_2411_07932` across six submodules re-exported by `Papers.arxiv_2411_07932` (`Papers/arxiv-2411.07932.lean`):

1. `Preliminaries.lean` (Section 2): `coprimeCoordCond`, `coprimeTargetSet` (Definition 1), one-row reductions (Lemmas 4–5), Möbius volume formula (Lemma 1), cumulative shell comparability (Lemma 2), non-parallel and one-dimensional overlap bounds (Lemmas 3 and 6).
2. `ZeroOneLaw.lean` (Section 4.2): reduced rational-vector normalization `exists_reduced_rat_vec`, ergodicity `ergodic_scalar_matrixEndomorphism`, and rational-shift zero–one law (Theorem 6).
3. `LocalInheritance.lean` (Section 3.2): local open-ball and open-set lower bounds (Lemma 8, unlabelled in Section 3.2) and moving-target full measure from QIA (Theorem 4).
4. `TwoByOne.lean` (Section 3.1): Dirichlet approximation pairs (equations (1)–(2)), strong one-dimensional disjointness (Lemma 7), and $(2, 1)$ QIA (Theorem 3).
5. `RationalShift.lean` (Section 4.1): rational-shift target sets `rationalTargetSet`, one-row overlap bound (Lemma 10), and `2 ≤ n * m` QIA (Theorem 5).
6. `MainTheorems.lean` (Sections 1, 3.2, 4.1, 4.2): Theorem 1, Theorem 2 (via both Local Inheritance and the Zero–One Law, plus the `(1, 2)` specialization), and concrete non-monotonic witnesses.
