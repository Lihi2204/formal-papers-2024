# Towards an Approximation Theory of Observable Operator Models (`arXiv:2404.12070`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Towards an Approximation Theory of Observable Operator Models* by Wojciech Anyszka (`arXiv:2404.12070`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Towards an Approximation Theory of Observable Operator Models*
- **Author(s)**: Wojciech Anyszka
- **Copyright**: Copyright © 2024 Wojciech Anyszka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12070 (`arXiv:2404.12070v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, and corollaries of the preprint (Sections 2–5 and Appendix A) are formalized unconditionally under standard Lean axioms, with zero custom axioms and zero external megatheorems. All paper-specific declarations reside in `namespace Papers.arxiv_2404_12070`:

- **Section 2 — Stochastic Processes (`Papers/arxiv_2404_12070/Basic.lean`)**:
  Discrete-time stationary stochastic processes `(X_t)_{t ∈ ℤ}` on a probability space `(Ω, P)` taking values in a countable observation space `O` (`IsStationaryProcess`), finite-word events (`wordEvent`), translation-invariant word probabilities (`wordProb`), normalization over words of length `k` (`tsum_wordProb_length`), conditional word probabilities (`condWordProb`), and chain-rule identities (`IsStationaryProcess.wordProb_append_eq_condWordProb_mul`).
- **Section 3 — Abstract OOMs (`Papers/arxiv_2404_12070/Basic.lean`)**:
  Future distribution functions `g_{ā} : O^* → ℝ` (`futureDist`), the space of future distributions `G` (`FutureDistSpace`), existence of a word-indexed Hamel basis `Λ ⊆ O^*` (`exists_word_basis`), observable operators `t_a : G →ₗ[ℝ] G` (`obsOp`, `obsOpWord`) together with independence of the Hamel-basis choice (`obsOp_eq_constr`, `obsOp_basis_independent`), evaluation functional `σ` (`evalEmpty`), process dimension (`processDim`, `IsFiniteDimensionalProcess`), and the fundamental theorem of OOMs (`fundamental_theorem_oom`, `fundamental_theorem_oom_fin`).
- **Section 4 — The Inner Product Construction (`Papers/arxiv_2404_12070/InnerProduct.lean`)**:
  Infinite observation paths `F = (ℕ → O)`, cylinder sets `E(b̄)` (`cylinderSet`), the Boolean algebra `E` of homogeneous cylinder unions (`cylinderAlgebra`, `isBooleanSetAlgebra_cylinderAlgebra`), the nested/disjoint partition refinement lemma (`nested_partition_refinement`), finite cylinder pre-measures `μ̄_{ā}` (`cylinderPremeasure`, `isFinitePremeasure_cylinderPremeasure`), unique finite Hahn–Kolmogorov measure extensions `μ_{ā}` on `σ(E)` (`cylinderMeasure`, `existsUnique_cylinderMeasure`), majorization of `μ_{ā}` by `(1 / P(ā)) μ_ε` (`cylinderMeasure_majorizedBy`), Radon–Nikodym densities `γ(g_{ā})` in `L^∞(μ_ε)` and `L^q(μ_ε)` (`futureDensity`, `memLp_top_futureDensity`, `memLp_futureDensity`), the basis-independent injective linear embedding `φ : G →ₗ[ℝ] L^2(μ_ε)` (`futureEmbedding`, `futureEmbedding_basis_independent`, `injective_futureEmbedding`), and the induced inner product structure on `G` (`futureInner`, `futureInnerCore`, `FutureDistL2`).
- **Section 5 — Approximation Theory & Completeness Obstruction (`Papers/arxiv_2404_12070/Approximation.lean`, `Papers/arxiv_2404_12070/Completeness.lean`)**:
  Almost-everywhere density computation `γ(g)(b̃) = lim_{k → ∞} g(b̃^k) / g_ε(b̃^k)` (`approx_futureRep_ae`), limit-of-sums inner product computation (`approx_futureInner_tendsto`), observable-operator inner product formula (`approx_futureInner_futureDistVec`), shift evaluation lemma `(t_a g)(w̄) = g(a w̄)` (`obsOp_apply`), `2`-norm continuity and operator norm bound `‖t_a‖ ≤ 1` (`continuous_obsOpL2`, `opNorm_obsOpL2CLM_le_one`), supremum-norm continuity and operator norm bound `‖t_a‖_∞ ≤ 1` (`FutureDistSup`, `continuous_obsOpSup`, `opNorm_obsOpSupCLM_le_one`), the Baire-category theorem characterizing completeness of `(G, ‖·‖)` for any norm on `G` by finite-dimensionality (`completeSpace_ofCore_iff_finiteDimensional`, `completeSpace_iff_isFiniteDimensionalProcess_of_linearEquiv`), and the Hilbert-space characterization corollary (`completeSpace_futureDistL2_iff`). In addition to proving the conditional statements under the paper's explicit density-ratio limit assumption (`HasDensityRatioLimit`), `Approximation.lean` proves unconditionally via Lévy's upward martingale theorem (`hasDensityRatioLimit_of_stationary`) that `HasDensityRatioLimit` holds for every stationary countable-observation process, and instantiates all results on both a `2`-dimensional stationary alternating process (`altBinaryProcess`) and an infinite-dimensional stationary geometric process (`geomProcess`, dimension `ℵ₀`).
- **Appendix A — Mathematical Background (`Papers/arxiv_2404_12070/Appendix.lean`)**:
  Boolean set algebras (`IsBooleanSetAlgebra`), pre-measures (`IsPremeasure`, `IsFinitePremeasure`, `IsSigmaFinitePremeasure`), uniqueness of generated `σ`-algebras (`existsUnique_measurableSpace_generateFrom`), the Hahn–Kolmogorov extension theorem (`hahnKolmogorov_extension`, `hahnKolmogorov_finite_extension`), and the finite majorization Radon–Nikodym theorem (`radonNikodym_majorization`).

## Module Layout

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_12070.lean` | Umbrella | Top-level re-export of all formalization modules |
| `Papers/arxiv_2404_12070/Appendix.lean` | Appendix A | Boolean set algebras, pre-measures, Hahn–Kolmogorov extension, majorized Radon–Nikodym |
| `Papers/arxiv_2404_12070/Basic.lean` | Sections 2–3 | Stationary discrete-time processes, word probabilities, abstract OOMs, fundamental theorem |
| `Papers/arxiv_2404_12070/InnerProduct.lean` | Section 4 | Cylinder algebra, partition lemma, cylinder measures, `L^2(μ_ε)` embedding, inner product on `G` |
| `Papers/arxiv_2404_12070/Approximation.lean` | Section 5 | Density and inner product limit formulas, `2`-norm continuity, Hilbert space characterization |
| `Papers/arxiv_2404_12070/Completeness.lean` | Section 5 | Shift identity, supremum-norm continuity, Baire completeness theorem, stationary process witnesses |
