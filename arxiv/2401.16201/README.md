# On Invariant subspace for hyponormal operators (`arXiv:2401.16201`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Junfeng Liu, *On Invariant subspace for hyponormal operators* (`arXiv:2401.16201`, 2024).

## Overview & Scope

All mathematical definitions, preliminary operator-class hierarchies, counterexamples, and spectral-theoretic analyses in `main.tex` are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Preliminary Operator Hierarchy (`Papers/arxiv_2401_16201/Defs.lean`)**:
   - Closed invariant subspaces (`IsInvariantSubspace`), hyperinvariant subspaces (`IsHyperinvariantSubspace`), `M`-hyponormality (`IsMHyponormal`, uniform adjoint bound across all scalar shifts `T - c I`), and upper-triangular block operators (`IsUpperTriangularBlockOp`) on `n`-fold Hilbert direct sums `PiLp 2 Hᵢ`.
   - Every operator with a nontrivial hyperinvariant subspace has a nontrivial invariant subspace (`HasNontrivialHyperinvariantSubspace.hasNontrivialInvariantSubspace`), whereas scalar multiples of the identity on spaces admitting a nontrivial subspace have no nontrivial hyperinvariant subspace (`not_hasNontrivialHyperinvariantSubspace_smul_one`).
   - Every normal operator is hyponormal, every subnormal operator is hyponormal, and every hyponormal operator is `M`-hyponormal (`isHyponormal_of_isStarNormal`, `isMHyponormal_of_isStarNormal`, `isMHyponormal_of_isSubnormal`, `ContinuousLinearMap.IsHyponormal.isMHyponormal`).
   - Formal statements of Theorem 3.8 and Corollary 3.12 from Mecheri (2022) (`MecheriTheorem38Claim`, `MecheriCorollary312Claim`) together with the abstract conditional implications for hyponormal and subnormal operators (`MecheriCorollary312Claim.hyponormal_hasNontrivialInvariantSubspace`, `MecheriCorollary312Claim.subnormal_hasNontrivialHyperinvariantSubspace`).

2. **Error 1, Counterexample 1, and Note 1 (`Papers/arxiv_2401_16201/Counterexample1.lean`)**:
   - On `H = ℓ² ⊕ ⋯ ⊕ ℓ²` (`DirectSumSeqL2 n`, `n ≥ 2`), constructs the rank-one coordinate projection `N` (`rankOneCoord0Op n`) and the non-scalar upper-triangular block-diagonal operator `T` (`counterexample1Op n hn`) with corner diagonal blocks `T₁₁ = Tₙₙ = diag(0, 2, 0, ...)` (`diagTwoCoord1Op`).
   - Proves parts (a)–(e): `N` is self-adjoint and normal (`isStarNormal_rankOneCoord0Op`) with spectrum `σ(N) = {0, 1}` (`spectrum_rankOneCoord0Op`); `T₁₁` and `Tₙₙ` are normal, hyponormal, and `M`-hyponormal (`isMHyponormal_diagTwoCoord1Op`) with spectrum `{0, 2}` (`spectrum_diagTwoCoord1Op`); and `T * N = 0 = N * T` (`commute_counterexample1Op_rankOneCoord0Op`).
   - Proves Error 1 and Note 1: for the Borel partition `{B₁, B₂} = {{0}, {2}}` of `σ(T₁₁)`, `B₂ = {2}` is disjoint from `σ(N)` (`counterexample1_borel_partition_not_subset`), and extending the spectral projection measure `E` of `N` to Borel subsets of `ℂ` yields `E({2}) = 0` and `E({2})H = {0}` (`rankOneSpectralProj_singleton_two_eq_zero`, `range_rankOneSpectralProj_singleton_two`).

3. **Queries 1, Counterexample 2, and Normal Single-Point Spectrum Theorem (`Papers/arxiv_2401_16201/Counterexample2.lean`)**:
   - Proves `σ(α I) = {α}` on any nontrivial complex Banach space (`spectrum_smul_one_eq_singleton`).
   - Constructs Counterexample 2 on `ℓ²`: the nilpotent rank-one shift `T₁₁(x₁, x₂, ...) = (0, x₁, 0, ...)` (`nilpotentShift01Op`), proving `σ(T₁₁) = {0}` (`spectrum_nilpotentShift01Op`), `T₁₁` is not a scalar multiple of the identity (`not_isScalarOperator_nilpotentShift01Op`), and `T₁₁` is not `M`-hyponormal (`not_isMHyponormal_nilpotentShift01Op`).
   - Proves the positive converse for normal operators on complex Hilbert spaces: if `A` is normal and `σ(A) = {α}`, then `A = α I` (`eq_smul_one_of_isStarNormal_of_spectrum_eq_singleton`).

## Module Map

- `Papers/arxiv_2401_16201.lean` — Root import module for `Papers.arxiv_2401_16201`.
- `Papers/arxiv_2401_16201/Defs.lean` — Subspace and operator-class definitions, Mecheri (2022) claims, and preliminary hierarchy theorems.
- `Papers/arxiv_2401_16201/Counterexample1.lean` — Error 1, Counterexample 1 (parts (a)–(e)), and Note 1.
- `Papers/arxiv_2401_16201/Counterexample2.lean` — Queries 1, Counterexample 2, and normal single-point spectrum theorem.
- `## Formalization Notes` — Formalization notes report (`None.`).

## Source & Attribution

- **Title**: *On Invariant subspace for hyponormal operators*
- **Author(s)**: Junfeng Liu
- **Copyright**: Copyright © 2024 Junfeng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16201 (`arXiv:2401.16201v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
