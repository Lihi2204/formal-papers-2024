# Fekete's Lemma in Banach Spaces (`arXiv:2411.17380v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aleksei Kulikov and Feng Shao, *Fekete's lemma in Banach spaces* (`arXiv:2411.17380v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fekete's lemma in Banach spaces*
- **Author(s)**: Aleksei Kulikov, Feng Shao
- **Copyright**: Copyright © 2024 Aleksei Kulikov, Feng Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17380 (`arXiv:2411.17380v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every numbered definition, lemma, proposition, theorem, corollary, and counterexample in Sections 1–5 of `arXiv:2411.17380v1`. Section 3's open question regarding superlinear de Bruijn–Erdős cones in uniformly convex Banach spaces is stated as an open problem in the source preprint and is not a theorem.

## Module Map

- **`PaperLib.Analysis.Subadditive.DeBruijnErdos`**: Reusable paper-independent library module formalizing cone-restricted de Bruijn–Erdős subadditivity (`a (n + m) ≤ a n + a m` for `n / 2 ≤ m ≤ 2 * n`), dyadic peel reductions, and real/`EReal` convergence of `a n / n`.
- **`Papers.arxiv_2411_17380.MainTheorem`**: Sections 1–2 and Section 5 subset uniform convexity (`IsUniformConvexSet`), unit-sphere characterizations of `StrictConvexSpace` and `UniformConvexSpace`, Petrov's geometric contraction lemma, bounded-ratio Cauchy estimates, and Theorem 1 (`exists_tendsto_inv_smul_of_norm_add_le`: convergence of `(n : ℝ)⁻¹ • v n` in uniformly convex Banach spaces).
- **`Papers.arxiv_2411_17380.DeBruijnErdosExtension`**: Section 3 Proposition 2 (`exists_tendsto_inv_smul_of_norm_add_le_of_finrank_eq_one` for 1-dimensional real normed spaces) and the planar Euclidean spiral counterexample (`exists_euclidean_fin_two_deBruijnErdos_counterexample` in `EuclideanSpace ℝ (Fin 2)`).
- **`Papers.arxiv_2411_17380.NecessarySufficient`**: Section 1 Corollary 1 (`strictConvexSpace_iff_forall_fekete_of_finiteDimensional`) and non-convex counterexample (`exists_norm_add_eq_not_tendsto_of_not_strictConvexSpace`), together with Section 5 Corollary 2 (`exists_tendsto_inv_smul_of_zero_or_isUniformConvexSet`), Proposition 3 (`isUniformConvexSet_of_seqCompact`), Corollary 3 (`exists_tail_isUniformConvexSet_of_tendsto_ne_zero`, `isUniformConvexSet_unit_of_tendsto_ne_zero`), and Theorem 2 (`tendsto_inv_smul_iff_isUniformConvexSet`).
- **`Papers.arxiv_2411_17380.StrictlyConvexCounterexample`**: Section 4 strictly convex Banach counterexample (`strictly_convex_banach_space_fekete_counterexample` on `ℓ¹(ℕ)` with a weighted `ℓ²(ℕ)` norm perturbation) and incomplete uniformly convex counterexample (`incomplete_uniformly_convex_fekete_counterexample` on the eventually-zero subspace of `ℓ²(ℕ)`).
- **`Papers.arxiv_2411_17380.NonUniformlyConvexExample`**: Section 4 non-uniformly convex Banach space of Dongyi Wei (`NonUniformlyConvexFeketeSpace`, the `ℓ²`-sum of two-dimensional `ℓ^{k+2}` blocks), proving failure of uniform convexity (`not_uniformConvexSpace_nonUniformlyConvexFeketeSpace`) while Fekete's lemma still holds (`nonUniformly_convex_banach_space_fekete_holds`).
- **`Papers.arxiv_2411_17380`** (`Papers/arxiv_2411_17380.lean`): Root umbrella module re-exporting all five paper modules.
