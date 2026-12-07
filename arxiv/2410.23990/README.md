# Sparse Approximation in Lattices and Semigroups (`arXiv:2410.23990v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sparse Approximation in Lattices and Semigroups* (`arXiv:2410.23990v3`).

## Source & Attribution

- **Title**: *Sparse Approximation in Lattices and Semigroups*
- **Author(s)**: Stefan Kuhlmann, Timm Oertel, Robert Weismantel
- **Copyright**: Copyright © 2026 Stefan Kuhlmann, Timm Oertel, Robert Weismantel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23990 (`arXiv:2410.23990v3`); DOI: https://doi.org/10.1007/s10107-026-02340-6; Mathematical Programming
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Correspondence

All definitions, lemmas, propositions, theorems, corollaries, and examples from `sparse_approximation2.tex` (Sections 1–7 and Appendix A) are formalized inside `namespace Papers.arxiv_2410_23990` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conditional conjecture assumptions.

## Formalization Notes

Two local Case-1 statement discrepancies in `sparse_approximation2.tex` (`arXiv:2410.23990v3`) are repaired in the formalized statements and accompanied by public standard-Lean-axioms counterexample theorems in `namespace Papers.arxiv_2410_23990`; all downstream results hold under the repaired statements:

1. **Empty subset case in Example 2 (`\label{ex_lattice_exponential_behavior}`, `sparse_approximation2.tex:227–267`)**
   - **Discrepancy**: Lines `234–236` state for every subset $I \subseteq [n]$ that $\gcd(\{q_i : i \in I\}) = \prod_{i \in [n] \setminus I} p_i$, that $\det(\mathbf{D}_I \mathbb{Z}^{|I|+m-1}) = \prod_{i \in [n] \setminus I} p_i$, and that $\{(\prod_{i \in [n] \setminus I} p_i)\mathbf{e}_1, \mathbf{e}_2, \ldots, \mathbf{e}_m\}$ is a basis of $\mathbf{D}_I \mathbb{Z}^{|I|+m-1}$. When $I = \emptyset$, $\gcd(\emptyset) = 0 \neq \prod_{i \in [n]} p_i$, $\mathbf{D}_\emptyset \in \mathbb{Z}^{m \times (m-1)}$ does not have full row rank, and the stated vectors do not generate $\mathbf{D}_\emptyset \mathbb{Z}^{m-1}$.
   - **Formal counterexample**: `Papers.arxiv_2410_23990.ex_lattice_exponential_behavior_empty_counterexample` (`Papers/arxiv_2410_23990/LatticeExamples.lean`) refutes the literal $I = \emptyset$ claims on $m = 2$, $n = 2$, $p = (2, 3)$ under standard Lean axioms.
   - **Repair**: `gcd_ex2Q`, `range_mulVecLin_ex2Submatrix`, `hasFullRowRank_ex2Submatrix`, and `latticeDet_ex2Submatrix` include the nonemptiness hypothesis `(hI : I.Nonempty)`. Since $|\hat{I}| = k - (m - 1) \ge 1$ in `ex_lattice_exponential_behavior`, the main exponential approximation formula holds unconditionally under `(hm : 0 < m)` and `(hn : 0 < n)`.
   - **Notation note**: Lines `259, 264` write $\mathrm{app}_{\mathbb{Z}^n, k, \|\cdot\|_\infty}(\mathbf{A})$ where the ambient matrix $\mathbf{A} \in \mathbb{Z}^{m \times (m+n-1)}$ acts on $\mathbb{Z}^{m+n-1}$ (as written on lines `232, 237, 254`); `ex_lattice_exponential_behavior` uses the matching dimension `n + (m - 1)`.

2. **Cone subscript in Corollary 2 (`\label{cor_semigroup_approx_to_exact}`, `sparse_approximation2.tex:425–445`)**
   - **Discrepancy**: Line `427` literally states $\mathbf{a}_i \in \mathrm{pos}\{\mathbf{a}_1, \ldots, \mathbf{a}_n\}$ for all $i \in [n]$, which holds tautologically for every matrix $\mathbf{A}$ and falsifies the conclusion: for $m = 1$, $n = 2$, $\mathbf{A} = (1, -2)$, $\mathbf{A}$ has full row rank, $\mathbf{B} = (1)$ is invertible, $\mu = 2$, and $2 \ge 1 + \log_2(2 \cdot 2^0 \cdot 1^1) = 2$, yet $\mathrm{app}_{1}(\mathbf{A}) = 1 \neq 0$.
   - **Formal counterexample**: `Papers.arxiv_2410_23990.cor_semigroup_approx_to_exact_literal_counterexample` (`Papers/arxiv_2410_23990/SemigroupGeneral.lean`) verifies every literal hypothesis of line `427` and proves `appSemigroup _ 1 A = 1 ≠ 0` under standard Lean axioms.
   - **Repair**: Following the section's simplicial-cone setting (`.tex:374, 448`), `cor_semigroup_approx_to_exact` uses the intended hypothesis $\mathbf{a}_i \in \mathrm{pos}\{\mathbf{a}_1, \ldots, \mathbf{a}_m\}$ (`leadingSubmatrix hmn A`), under which the exactness threshold holds unconditionally.
   - **Notation note**: Lines `435, 441` in the proof of Corollary 2 write $\cap \mathbb{Z}^n$ in place of $\cap \mathbb{Z}^m$ for intersections with $P(\mathbf{B}) \subseteq \mathbb{R}^m$.

Canonical shared carriers reused from upstream libraries:
- `Mathlib`: `Matrix`, `PointedCone.hull ℝ`, `gauge`, `IsAntichain`, `Asymptotics.IsBigO` (`=O[Filter.atTop]`), `Asymptotics.IsTheta` (`=Θ[Filter.atTop]`), `Submodule`.
- `TauCeti`: `Matrix.IsHermiteNormalForm`, `Matrix.hermiteBasis` (`TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence`).
- `PaperLib`: `PointedCone.exists_linearIndependent_pos_sum_of_mem_hull` (`PaperLib.AlgebraicGeometry.Real.ConicCaratheodory`), `Matrix.intLatticeSubgroup`, `Matrix.index_intLatticeSubgroup`, `Matrix.natCard_quotient_intLatticeSubgroup` (`PaperLib.LinearAlgebra.Matrix.IntegerLattice`).

## Module Map & Source Correspondence

| Module | Source Section / Labels | Main Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2410_23990.Defs` | Sec. 1, Sec. 3, Sec. 4 (`def_small_delta`) | `intLattice`, `intSemigroup`, `realSemigroup1D`, `HasFullRowRank`, `minInvertibleSubdet`, `supportCard`, `appAt`, `app`, `submatrixAppAt`, `submatrixApp`, `linfNorm`, `parallelepiped`, `parallelepipedNorm`, `app1D`, `app1DBasis`, `leadingSubmatrix`, `colMaxNorm`, `appSemigroup`, `appBasis`, `appBasis_le_half` |
| `Papers.arxiv_2410_23990.Continuous` | Sec. 1 (continuous remarks, $k \ge m$ vs $k < m$) | `nonnegRealSet`, `app_realMatrix_eq_zero_of_le`, `app_real_eq_zero_of_le`, `app_nonnegRealMatrix_eq_zero_of_le`, `app_nonnegReal_eq_zero_of_le`, `tendsto_appAt_{realMatrix,nonnegRealMatrix,real,nonnegReal,intLattice,intSemigroup}_of_lt`, `not_bddAbove_app_{realMatrix,nonnegRealMatrix,real,nonnegReal,intLattice,intSemigroup}_of_lt`, `continuous_section1_witness` |
| `Papers.arxiv_2410_23990.Lattices` | Sec. 1.2, Sec. 2 (`lemma_lattice_covering`, `thm_lattice_main`, Example 1) | `latticeDet`, `lemma_lattice_covering`, `lemma_lattice_covering_int`, `lemma_lattice_covering_inf`, `exists_submatrix_lattice_approx_with_basis`, `thm_lattice_main`, `cor_lattice_exact_submatrix`, `cor_lattice_exact`, `ex1Matrix`, `minInvertibleSubdet_ex1Matrix`, `app_ex1Matrix`, `ex1Matrix_tight`, `thm_lattice_main_and_exact_witness` |
| `Papers.arxiv_2410_23990.LatticeExamples` | Sec. 2 (`ex_lattice_exponential_behavior`) | `ex2Q`, `ex2Matrix`, `gcd_ex2Q`, `ex2Submatrix`, `ex2SubmatrixBasis`, `latticeDet_ex2Submatrix`, `intLattice_ex2Matrix`, `hasFullRowRank_ex2Matrix`, `ex2Ihat`, `ex2Submatrix_ihat_covering`, `ex_lattice_exponential_behavior`, `ex_lattice_exponential_behavior_floor`, `minInvertibleSubdet_ex2Matrix`, `ex_lattice_exponential_behavior_empty_counterexample`, `ex_lattice_exponential_behavior_witness` |
| `Papers.arxiv_2410_23990.PosSpansSemigroup` | Sec. 2 (`cor_pos_spans_space`) | `hasFullRowRank_of_hull_realCol_eq_top`, `cor_pos_spans_space`, `cor_pos_spans_space_witness` |
| `Papers.arxiv_2410_23990.SylvesterKnapsack` | Sec. 3, Appendix A (`thm_kk_variant`) | `sylvesterT`, `sylvesterPhi`, `sylvesterBound`, `IsKnapsackFeasible`, `IsKnapsackOptimal`, `knapsack_aux_bound`, `exists_isKnapsackOptimal`, `thm_kk_variant`, `thm_kk_variant_witness` |
| `Papers.arxiv_2410_23990.Semigroup1D` | Sec. 3, Sec. 6 (`thm_semigroup_m_1_n-1`, `thm_semigroup_knapsack`, `thm_semigroup_approx_2`) | `thm_semigroup_m_1_n_sub_one`, `thm_semigroup_knapsack`, `cor_semigroup_m_1_k_1`, `app1DBasisAt_two_le`, `thm_semigroup_approx_2`, `semigroup_1D_joint_witness` |
| `Papers.arxiv_2410_23990.Combinatorics` | Sec. 5 (`lemma_semigroup_partial_order`), Sec. 7 (`lemma_semigroup_lower_bound`) | `gridPoset`, `maxAntichainCard`, `card_antichain_gridPoset_le`, `antichainSlice`, `maxAntichainCard_isTheta`, `lemma_semigroup_partial_order`, `lemma_semigroup_lower_bound`, `lemma_semigroup_lower_bound_witness` |
| `Papers.arxiv_2410_23990.LowerBounds` | Sec. 3, Sec. 4, Sec. 7 (`prop_semigroup_lower_bound_m_1_n-1`, `prop_semigroup_lower_bound_m_1_n_2`, `prop_semigroup_lower_bound_general`) | `prop_semigroup_lower_bound_m_1_n_sub_one`, `prop_semigroup_lower_bound_m_1_n_2`, `prop_semigroup_lower_bound_general`, `prop_semigroup_lower_bound_general_sqrt` |
| `Papers.arxiv_2410_23990.SemigroupGeneral` | Sec. 4, Sec. 5 (`lemma_general_semigroup_small_vectors`, `thm_semigroup_approx_n-1`, `thm_semigroup_general_bound`, `cor_semigroup_approx_to_exact`) | `smallSemigroupSet`, `lemma_general_semigroup_small_vectors`, `thm_semigroup_approx_n_sub_one`, `thm_semigroup_general_bound`, `two_div_two_rpow_inv_sub_one_le`, `two_div_two_rpow_inv_sub_one_isBigO`, `cor_semigroup_approx_to_exact`, `cor_semigroup_approx_to_exact_literal_counterexample` |
| `Papers.arxiv_2410_23990.SemigroupGeneralExamples` | Sec. 4 (Example 3, joint witness) | `ex3Matrix`, `ex3Target`, `ex3Matrix_not_mem_cone`, `ex3Matrix_colMaxNorm`, `ex3_bound_eval`, `ex3_lower_bound`, `ex3_bound_le_appBasis`, `semigroup_general_joint_witness` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2410_23990'
```
