# `arXiv:2411.15141` — Comparability of Metrics and Norms in terms of Basis of Exponential Vector Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Comparability of Metrics and Norms in terms of Basis of Exponential Vector Space* (`arXiv:2411.15141`, `main.tex`) strictly inside `namespace Papers.arxiv_2411_15141` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Comparability of Metrics and Norms in terms of Basis of Exponential Vector Space*
- **Author(s)**: Dhruba Prakash Biswas, Priti Sharma, Sandip Jana, Jens Schwaiger
- **Copyright**: Copyright © 2024 Dhruba Prakash Biswas, Priti Sharma, Sandip Jana, Jens Schwaiger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15141 (`arXiv:2411.15141v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Sections covered**: All definitions, examples, lemmas, propositions, theorems, remarks, and corollaries in Sections 1–6 of `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Section 4 edge-case notes (repaired)**: Two Section 4 claims omit the non-degeneracy guard `X \ X₀ ≠ ∅` (`(nonPrimitiveSet X).Nonempty`): Theorem 4.8 (`main.tex:487`, uncountability of bases for a topological evs) and the second sentence of Remark 4.15 (`main.tex:519`). Both literal unguarded statements fail on `ℝ` with equality order (`X = X₀`), where `∅` is the unique basis. Counterexamples are proved in `Papers/arxiv_2411_15141/Errata.lean`, and the sharp repaired statements appear in `Papers/arxiv_2411_15141/OrderlyBasis.lean`. See [Formalization Notes](#formalization-notes) for details.
- **Corollary 6.9 (`main.tex:892`) and supplementary Hahn–Banach results**: The paper states Corollary 6.9 conditionally under the explicit hypothesis *"provided `Q(𝒩(𝒳))` generates `𝒩(𝒳) \ {O}`"* (`evsNonPrimitiveDim_normOrZero_ge_of_isGenerator_feasibleSet`), without stating or proving whether `Q(𝒩(𝒳))` can generate `𝒩(𝒳) \ {O}` in infinite dimension. As supplementary formalization theorems proved via Hahn–Banach in `Papers/arxiv_2411_15141/NormComparability.lean`, `feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional` and `not_exists_isEVSBasis_normOrZero_of_not_finiteDimensional` show unconditionally that `Q(𝒩(𝒳)) = ∅` and `𝒩(𝒳) \ {O}` has no basis for every infinite-dimensional linear space `𝒳`, so the generating premise of Corollary 6.9 is vacuously false in infinite dimension.

## Module Map

- `Papers/arxiv_2411_15141.lean`: root export module importing all submodules below.
- `Papers/arxiv_2411_15141/Defs.lean`: closed partial orders (`orderClosedTopology_iff_disjoint_up_down`, Theorem 1.3), `ExponentialVectorSpace`, `TopologicalEVS`, `SubEVS`, `EVSOrderHom`, `EVSOrderIso`, `EVSTopOrderIso`, `primitiveSpace`, `primitiveSet`, `IsSinglePrimitive`, `IsZeroPrimitive`, `IsAdditivePrimitive`, `IsBalancedElem`/`IsHomogeneousElem`/`IsConvexElem`, `testingSet`, `IsGenerator`, `OrderlyDependent`, `OrderlyIndependent`, `IsEVSBasis`, `feasibleSet`, `comparingSpectrum`, and `comparingFun`.
- `Papers/arxiv_2411_15141/MetricNormCarriers.lean`: `MetricOrZero X` ($\mathcal{D}(\mathbf{X})$) and `NormOrZero 𝕜 X` ($\mathcal{N}(\mathcal{X})$) carriers, algebraic/order/topological/uniform structures, boundedness, `pairSpread`, and bridges to `MetricSpace`, `NormedAddCommGroup`, `NormedSpace`, and induced topologies.
- `Papers/arxiv_2411_15141/EVSProperties.lean`: `[0, ∞) × V` (`NNRealProdVec`, Example 1.6), Vietoris hyperspace `NonemptyCompacts V` (Example 1.7), invariance of evs properties under order-isomorphisms (Definitions 2.2–2.11), and the homogeneous non-balanced subevs counterexample `symmetricZeroCompacts`.
- `Papers/arxiv_2411_15141/MetricNormEVS.lean`: evs and topological evs structures on `NormOrZero` (Example 2.12) and `MetricOrZero` (Theorems 3.1–3.3), uncountability of `MetricOrZero X`, incompleteness of `MetricOrZero (ℝ × ℝ)` (Example 3.4), and the canonical topological order-embedding `ψ : 𝒩(𝒳) → 𝒟(𝒳)` (Theorem 3.5, Lemmas 3.7–3.8, Theorem 3.9).
- `Papers/arxiv_2411_15141/OrderlyBasis.lean`: Section 4 evs basis theory (Proposition 4.2, Theorem 4.8 `topologicalEVS_no_basis_or_uncountable_bases`, minimal-generator characterization Theorem 4.9, maximal orderly independent sets Result 4.10 and counterexample `HalfPlaneCone`, basis equicardinality Theorem 4.11, `evsNonPrimitiveDim`, Result 4.13, Remark 4.15, Lemma 4.16, Theorems 4.17–4.18, and `FeasibleNoBasisEVS`).
- `Papers/arxiv_2411_15141/ComparingFunction.lean`: Section 5 comparing spectrum and comparing function theory (Proposition 5.2, Proposition 5.4, Theorem 5.6, explicit infimum formula on `MetricOrZero` Theorem 5.7, bi-Lipschitz topological/completeness equivalence Remark 5.8, discrete/usual metrics on `ℝ`, and truncated metric `ρ_min` Result 5.9).
- `Papers/arxiv_2411_15141/MetricComparability.lean`: Section 4 metric comparability theorems (`ρ_b` and `ρ_min` via Theorem 4.21, Result 4.22, Lemma 4.24, Theorem 4.25, no-shrinking vs shrinking-metric dichotomy Theorems 4.26 and 4.28, Lemma 4.29, Theorem 4.30, Theorem 4.31, counterexample metric `κ` on `[-1, 1]` Example 4.33, and Theorem 4.36).
- `Papers/arxiv_2411_15141/NormComparability.lean`: Section 6 norm comparability theorems (Theorem 6.1, finite-dimensional singleton basis Theorem 6.2, `TotallyNonEquivalent`, Theorem 6.4, Corollary 6.6, Lemma 6.7, Theorem 6.8, and Corollaries 6.9–6.10), together with supplementary Hahn–Banach proofs of `Q(𝒩(𝒳)) = ∅` and basis nonexistence in infinite dimension.
- `Papers/arxiv_2411_15141/Errata.lean`: formal disproofs and counterexamples (`EqOrderReal`) for the two `X = X₀` omissions in Section 4 (Theorem 4.8 and Remark 4.15), plus intended-domain non-vacuity witnesses.

## Formalization Notes

The following two claims in `main.tex` (`arXiv:2411.15141`, *Comparability of Metrics and Norms in terms of Basis of Exponential Vector Space*) omit the standing non-degeneracy condition $X \setminus X_0 \neq \emptyset$ (`(nonPrimitiveSet X).Nonempty`), making their literal unguarded statements false when $X = X_0$.

### 1. Theorem 4.8 — Uncountability of bases in a topological exponential vector space (`main.tex:487`)

- **Literal statement (`main.tex:487–489`, `arXiv:2411.15141`, Theorem 4.8)**: *"For a topological evs $X$, $X\smallsetminus X_0$ either has no basis or has uncountably many bases."*
- **Issue**: When $X = X_0$ (for example, $X = \mathbb{R}$ with the usual addition, scalar multiplication, Euclidean topology, and discrete equality order $x \le y \iff x = y$), $X$ is a topological exponential vector space with $X \setminus X_0 = \emptyset$. By definition, $B = \emptyset$ is the unique basis of $\emptyset$, so $\{B \mid B \text{ is a basis of } X \setminus X_0\} = \{\emptyset\}$ has cardinality $1$ — neither empty nor uncountable.
- **Disproof & repair**:
  - Counterexample and literal disproof: `Papers.arxiv_2411_15141.exists_topologicalEVS_unique_basis` and `Papers.arxiv_2411_15141.not_topologicalEVS_no_basis_or_uncountable_all` in `Papers/arxiv_2411_15141/Errata.lean` (under standard Lean axioms).
  - Sharp repair: `Papers.arxiv_2411_15141.topologicalEVS_no_basis_or_uncountable_bases` in `Papers/arxiv_2411_15141/OrderlyBasis.lean`, which adds the explicit hypothesis `(nonPrimitiveSet X).Nonempty`.

### 2. Remark 4.15 — Empty feasible set and nonexistence of a basis (`main.tex:519`)

- **Literal statement (`main.tex:518–520`, `arXiv:2411.15141`, Remark 4.15)**: *"If for an evs $X$, $Q(X)=\emptyset$, then $X\smallsetminus X_{0}$ does not have a basis."*
- **Issue**: On the same degenerate space $X = X_0$, the feasible set satisfies $Q(X) \subseteq X \setminus X_0 = \emptyset$, so $Q(X) = \emptyset$, yet $B = \emptyset$ is still a basis of $X \setminus X_0 = \emptyset$.
- **Disproof & repair**:
  - Counterexample and literal disproof: `Papers.arxiv_2411_15141.exists_feasibleSet_empty_with_isEVSBasis` and `Papers.arxiv_2411_15141.not_feasibleSet_empty_implies_no_basis_all` in `Papers/arxiv_2411_15141/Errata.lean` (under standard Lean axioms).
  - Sharp repair: `Papers.arxiv_2411_15141.feasibleSet_eq_empty_not_isEVSBasis` in `Papers/arxiv_2411_15141/OrderlyBasis.lean`, which adds `(nonPrimitiveSet X).Nonempty`.

### Additional edge-case notes

- Routine tacit non-triviality/nonzero guards (`Nontrivial X`, `d ≠ 0`, `f ≠ 0`) in Sections 3–6 are supplied directly in the Lean formalization.
- Corollary 6.9 (`main.tex:892`) already includes the explicit guard *"provided $Q(\mathcal{N}(\mathcal{X}))$ generates $\mathcal{N}(\mathcal{X})\smallsetminus\{O\}$"*, so it is true as stated (`evsNonPrimitiveDim_normOrZero_ge_of_isGenerator_feasibleSet`). As supplementary formalization theorems not in `main.tex`, `feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional` and `not_exists_isEVSBasis_normOrZero_of_not_finiteDimensional` in `Papers/arxiv_2411_15141/NormComparability.lean` prove via Hahn–Banach that $Q(\mathcal{N}(\mathcal{X})) = \emptyset$ and $\mathcal{N}(\mathcal{X}) \setminus \{O\}$ has no basis whenever $\mathcal{X}$ is infinite-dimensional, showing that the proviso of Corollary 6.9 cannot hold in infinite dimension.
