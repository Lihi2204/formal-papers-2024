# Formalization of *On Hamiltonian Structures of Partial Difference Equations* (`arXiv:2404.02055v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhonglun Cao, *On Hamiltonian Structures of Partial Difference Equations* (`arXiv:2404.02055v1`, `main2.tex`), placed in `namespace Papers.arxiv_2404_02055` and exported via [`Papers/arxiv-2404.02055.lean`](Papers/arxiv_2404_02055/).

## Source & Attribution

- **Title**: *On Hamiltonian Structures of Partial Difference Equations*
- **Author(s)**: Zhonglun Cao
- **Copyright**: Copyright © 2024 Zhonglun Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02055 (`arXiv:2404.02055v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All sections of `main2.tex` (Sections 2–5, including shift operators, difference ideals, Hamiltonian and bihamiltonian structures, locally-finite cluster quivers, Somos-4, log-canonical fraction-field Poisson brackets, Theorem 3.1, Theorem 3.2, Okubo's first and second discrete KdV quivers, Theorems 4.1–4.2, the Hirota–Miwa equation and construction Principles 1–2, Example 5.1 discrete Boussinesq, and Example 5.2 `(2, 1, 0)`-reduction) are formalized on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Discrepancy repair and Boussinesq tri-Hamiltonian classification**: The literal mutation-compatibility indices at `main2.tex:1089-1090` are refuted by a valid Hamiltonian structure and sharply repaired in [`DiscreteBoussinesq.lean`](Papers/arxiv_2404_02055/DiscreteBoussinesq.lean) (see [Formalization Notes](#formalization-notes)), and the downstream classification proves the full 3-parameter tri-Hamiltonian structure for Eq. (21) (`Papers.arxiv_2404_02055.isHamiltonianStructure2D_boussinesq_iff`, `Papers.arxiv_2404_02055.isTrihamiltonianStructure2D_boussinesq`), resolving the remark at `main2.tex:1104`.

## Module Map

- [`Papers/arxiv-2404.02055.lean`](Papers/arxiv_2404_02055/): root module re-exporting all nine submodules.
- [`ShiftOperators.lean`](Papers/arxiv_2404_02055/ShiftOperators.lean): Section 2 lattice shift equivalences (`shiftCoord`, `shiftLattice`), polynomial shift automorphisms (`shiftAlgEquiv`, `shift2DAlgEquiv`, `shift3DAlgEquiv`), and translation-invariant difference ideals (`IsTranslationInvariantIdeal`, `diffEqIdeal`, `diffEqIdeal2D`).
- [`DifferenceHamiltonian.lean`](Papers/arxiv_2404_02055/DifferenceHamiltonian.lean): Section 2 translation-invariant Poisson brackets (`IsTranslationInvariantBracket`), Hamiltonian/bihamiltonian/tri-Hamiltonian structures (`IsHamiltonianStructure`, `IsBihamiltonianStructure`, `IsTrihamiltonianStructure2D`), generator criteria (`isHamiltonianStructure_iff_generators`), and log-canonical brackets (`logCanonicalBracket`, `isPoissonBracket_logCanonicalBracket`).
- [`ClusterQuivers.lean`](Papers/arxiv_2404_02055/ClusterQuivers.lean): Subsection 3.1 locally-finite skew-symmetric exchange matrices, loopless 2-cycle-free multi-quivers (`IsClusterQuiver`), bijection and mutation equivalence with `TauCeti.matrixMutation` (`quiverToMatrix_quiverMutation`), locally-finite cluster seeds/algebras (`lfSeedMutate`, `lfClusterVariables`, `lfClusterAlgebra`), positivity at `1`, and the Somos-4 example (`somos4Matrix`, `somos4Seq_recurrence`, `somos4Seq_mem_clusterAlgebra`).
- [`ClusterPoisson.lean`](Papers/arxiv_2404_02055/ClusterPoisson.lean): Subsection 3.2 log-canonical Poisson brackets on `FractionRing (MvPolynomial I ℚ)` (`logCanonicalFractionBracket`), mutation compatibility (`IsMutationCompatible`), Theorem 3.1 (`isMutationCompatible_logCanonicalFractionBracket_iff`, `logCanonicalFractionBracket_mutated_eq_matrixPoissonMutation`), induced matrix `matrixPoissonMutation`, and Theorem 3.2 (`thm_poisson_along_mutation_of_mul_eq_zero`, `hasPoissonStructureAlongMutation_threeBlock`).
- [`DiscreteKdVQuiver.lean`](Papers/arxiv_2404_02055/DiscreteKdVQuiver.lean): Subsection 4.1 discrete KdV equation (`discreteKdVEq`), Okubo's 3-periodic quiver (`dkdvMatrix1`), non-existence of a row-finite left inverse (`dkdvMatrix1_no_left_inverse`), single and composite mutations (`dkdv1MutateMod0_shift`, `dkdv1MutateMod2_shift`), and the 4-periodic second quiver (`dkdvMatrix2`) with `(2, -1)` reduction to Somos-4 (`dkdvMatrix2_somos4_reduction`).
- [`DiscreteKdVPoisson.lean`](Papers/arxiv_2404_02055/DiscreteKdVPoisson.lean): Subsection 4.2 Inoue–Nakanishi $3 \times 3$ block parametrization (`thm_inoue_iff`), compatibility relations (`equ_pb01_pb02_iff_zeroProduct`, `satisfiesKdVRelations_of_hamiltonian`), Theorem 4.2 classification and bihamiltonian pencil (`isHamiltonianStructure2D_discreteKdV_iff`, `isBihamiltonianStructure2D_discreteKdV`), `dkdvMatrix2` compatibility (`zeroProductLeft_dkdvPoissonCoeff_dkdvMatrix2`), and constant-biderivation counterexample (`not_isHamiltonianStructure2D_constBiderivation_discreteKdV`).
- [`HirotaMiwa.lean`](Papers/arxiv_2404_02055/HirotaMiwa.lean): Sections 4–5 Hirota–Miwa equation (`hirotaMiwaEq`), Principles 1 and 2 (`HasPrinciple1Forward`, `HasPrinciple1Backward`—used conditionally in `principle1_backward_exchange`, `slabMutate`, `IsPeriodicSlabQuiver`), reusable slab builder (`slabQuiverOf`), the two 3D Hirota–Miwa quivers (`hmQuiver1`, `hmQuiver2`), and `(1, 1, 0)` reductions to `dkdvMatrix1` and `dkdvMatrix2`.
- [`DiscreteBoussinesq.lean`](Papers/arxiv_2404_02055/DiscreteBoussinesq.lean): Section 5 Example 5.1 3D quiver (`bsqQuiver3D`), `(1, 1, 1)` reduction to `boussinesqEq` and `bsqMatrix1D`, exact equivalence with `main2.tex:1080-1083`, non-existence of a row-finite left inverse (`bsqMatrix1D_no_left_inverse`), erratum disproof and sharp repair (`bsqErr_refutes_L1089`, `bsqErr_refutes_L1090`, `bsqErr1D_sharp_L1089`, `bsqErr1D_sharp_L1090`), full 3-parameter classification (`isHamiltonianStructure2D_boussinesq_iff`), and tri-Hamiltonian structure (`isTrihamiltonianStructure2D_boussinesq`).
- [`Reduction210.lean`](Papers/arxiv_2404_02055/Reduction210.lean): Section 5 Example 5.2 3D quiver (`red210Quiver3D`), `(2, 1, 0)` reduction to `red210Eq` and 5-periodic `red210Matrix`, non-existence of a left inverse (`red210Matrix_no_left_inverse`), odd piecewise-linear classification (`red210PiecewiseF`, `isHamiltonianStructure2D_red210_iff`), and tri-Hamiltonian structure (`isTrihamiltonianStructure2D_red210`).

## Source Notes (Diagram and Typographical Conventions)

- `main2.tex:417, 424` (Eq. (9)): the prose at `L417` writes the mutating hyperplane as `l + m + n = -1`, whereas the `(1, 1, 0)`-invariant quiver drawn in Eq. (9) has mutating hyperplane `l - m + n = -1` (agreeing at `m = 0`), and cell `(2, 3)` at `L424` prints `\tau^2_0_{-1}` where `\tau^2_0_{-2}` is meant.
- `main2.tex:565, 612` (second Hirota–Miwa TikZ): `L565` repeats arrow `(0, 0, 0) → (0, 0, 1)` (already at `L540`), and `L612` draws `(3, 0, -1) → (2, 1, -1)` opposite to the slab pattern `(2, 1, -1) → (3, 0, -1)`.
- `main2.tex:1057-1058, 1083` (discrete Boussinesq): the 2D TikZ at `L1057-1058` draws two vertical arrows reversed relative to the `(1, 1, 1)`-reduction and `L1081-1082`, and `L1083` negates column `4k + 3` of `bsqMatrix1D` (which leaves the linear system `PB = O` unchanged).
- `main2.tex:1152, 1184, 1251, 1288-1291, 1316` (`(2, 1, 0)` reduction): `L1152` and `L1251` repeat already-drawn arrows (`L1132` and `L1240`), `L1184` draws `(3, 0, -1) → (2, 1, -1)` reversed, `L1288-1291` negate columns `5k, ..., 5k + 3` of `red210Matrix` (leaving `PB = O` unchanged), and `L1316` prints Eq. (21) where Eq. (22) is intended.

## Formalization Notes

This file records verified source-level discrepancies in Zhonglun Cao, *On Hamiltonian Structures of Partial Difference Equations* (`arXiv:2404.02055v1`, `main2.tex`), together with Lean 4 counterexamples, sharp repairs, and downstream proofs in `namespace Papers.arxiv_2404_02055` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Index shift in the discrete Boussinesq compatibility equations (`main2.tex:1089-1090`, Example 5.1)

In Example 5.1 (`main2.tex:1087-1093`, `arXiv:2404.02055v1`), a Hamiltonian structure $P = (p_{ij})$ of the discrete Boussinesq equation Eq. (21) is stated to satisfy:

- `main2.tex:1089`: $p_{i,4k-3} + p_{i,4k-1} - p_{i,4k} = p_{i-1,4k-1}$ for $i \equiv 1, 2, 3 \pmod 4$,
- `main2.tex:1090`: $p_{i,4k} + p_{i,4k+2} - p_{i,4k-1} = p_{i+1,4k}$ for $i \equiv 0, 1, 2 \pmod 4$.

Under the `(1, 1, 1)`-reduction coordinate map `Papers.arxiv_2404_02055.bsqToLattice` ($x_{4k+r} \mapsto \sigma_{k+r}^{-k}$), mutating at vertex $4k$ and shifting by $(-1, 0)$ yields index $4k - 5$ rather than $4k - 1$ on the right of `main2.tex:1089`, and mutating at vertex $4k - 1$ and shifting by $(+1, 0)$ yields index $4k + 4$ rather than $4k$ on the right of `main2.tex:1090`.

- **Standing-hypothesis witness (valid Hamiltonian structure)**: `Papers.arxiv_2404_02055.bsqErrCoeff` ($p(u, v) = u.2 - v.2$, pulled back to 1D coordinates as `Papers.arxiv_2404_02055.bsqErr1D`) defines a translation-invariant log-canonical Hamiltonian structure of `boussinesqSystem` (`Papers.arxiv_2404_02055.isHamiltonianStructure2D_bsqErrCoeff`), satisfies $P B = O$ (`Papers.arxiv_2404_02055.bsqErr1D_mul_bsqMatrix1D_eq_zero`), and satisfies the diagonal shift identity `main2.tex:1091` (`Papers.arxiv_2404_02055.bsqErr1D_diag_shift`).
- **Disproof theorems** (standard Lean axioms):
  - `Papers.arxiv_2404_02055.bsqErr_refutes_L1089` refutes literal `main2.tex:1089` at $(i, k) = (1, 0)$ ($-2 \neq -1$).
  - `Papers.arxiv_2404_02055.bsqErr_refutes_L1090` refutes literal `main2.tex:1090` at $(i, k) = (0, 0)$ ($1 \neq 0$).
- **Sharp repair (Case 1)**: Replacing `4k - 1` by `4k - 5` on the right of `main2.tex:1089` and `4k` by `4k + 4` on the right of `main2.tex:1090` yields exact identities satisfied by `bsqErr1D` (`Papers.arxiv_2404_02055.bsqErr1D_sharp_L1089`, `Papers.arxiv_2404_02055.bsqErr1D_sharp_L1090`).
- **Downstream formalization and resolution of `main2.tex:1104`**: Using the difference-ideal criterion (`IsHamiltonianStructure2D ℚ boussinesqSystem`), [`DiscreteBoussinesq.lean`](Papers/arxiv_2404_02055/DiscreteBoussinesq.lean) proves the complete 3-parameter classification (`Papers.arxiv_2404_02055.isHamiltonianStructure2D_boussinesq_iff`) and linearly independent tri-Hamiltonian structure (`Papers.arxiv_2404_02055.isTrihamiltonianStructure2D_boussinesq`, `Papers.arxiv_2404_02055.bsqBrackets_linearIndependent`), resolving the remark at `main2.tex:1104` (where the literal `4k - 1`/`4k` mismatch had collapsed the linear parameters $c_1, c_2$ to $c_1 = c_2 = a_0$ and the piecewise-linear direction `bsqBracket3` was missed).
