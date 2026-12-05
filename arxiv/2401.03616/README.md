# Formalization of *An improved Quantum Max Cut approximation via matching* (`arXiv:2401.03616`)

## Source & Attribution

- **Title**: *An improved Quantum Max Cut approximation via matching*
- **Author(s)**: Eunou Lee, Ojas Parekh
- **Copyright**: Copyright © 2024 Eunou Lee, Ojas Parekh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03616 (`arXiv:2401.03616v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, corollaries, theorems, and remarks in the compiled manuscript of Eunou Lee and Ojas Parekh, *An improved Quantum Max Cut approximation via Maximum Matching* (`arXiv:2401.03616v1`, `main.tex`, lines 1–458). Every result — including Edmonds' matching polytope theorem, bipartite fractional matching integrality, the Briët–Oliveira–Vallentin rank-3 Gaussian rounding formula, monogamy of entanglement on stars and triangles, entanglement convexgamy on 2 edges, the `0.595` general-graph approximation ratio, and the `0.606` bipartite-graph approximation ratio — is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live in `namespace Papers.arxiv_2401_03616` and are exported via `Papers/arxiv_2401_03616.lean`.

## Main Results

The table below maps every compiled definition, algorithm, lemma, corollary, theorem, and remark in `main.tex` to its Lean 4 declaration(s) in `namespace Papers.arxiv_2401_03616`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| QMC Hamiltonian (`main.tex:72-76`, `368-369`) | `qmcEdgeH`, `qmcSym2H`, `qmcHamiltonian`, `qmcEnergy`, `qmcMaxEnergy` | `Defs.lean` |
| Definition 1: Level-`k` Quantum Lasserre SDP (`main.tex:90-101`, Eq. (S)) | `PauliLe`, `LasserreVec`, `IsLiteralLasserreFeasible`, `IsLasserreFeasible`, `exists_lasserre_of_densityMatrix`, `exists_optimal_lasserre`, `qmcMaxEnergy_le_optimal_sdpObj` | `Defs.lean` |
| Definition 2: Quantum/classical optimization algorithm `(P, V)` (`main.tex:121-131`) | `AlgorithmMode`, `IsValidWitness`, `QuantumOptMaximizes`, `quantumOptMaximizes_nonvacuity` | `Algorithm.lean` |
| Definition 3: SDP solution values `g_{ij}, h_{ij}, h⁺_{ij}, ν` (`main.tex:148-159`) | `sdpG`, `sdpH`, `sdpHPos`, `sdpGEdge`, `sdpHEdge`, `sdpHPosEdge`, `sdpObj`, `gpVec` | `Defs.lean` |
| Lemma 1: Monogamy of entanglement on a star (`main.tex:161-170`, Eq. (1)) | `star_monogamy`, `star_monogamy_pos` | `Monogamy.lean` |
| Algorithm 1: Approximation algorithm for QMC (`main.tex:200-218`) | `step1ProductState`, `productDensityMatrix_eq_noncommProd`, `matchingDensityMatrix`, `matchingDensityMatrix_eq_noncommProd`, `algorithmOutputState`, `isDensityMatrix_algorithmOutputState` | `Algorithm.lean` |
| Lemma 2: Monogamy of entanglement on a triangle (`main.tex:234-240`, Eqs. (2)–(3)) | `triangle_monogamy_linear`, `triangle_monogamy_quadratic` | `Monogamy.lean` |
| Lemma 3: Entanglement convexgamy on 2 edges (`main.tex:254-266`) | `convexgamyRegion`, `convex_convexgamyRegion`, `convexgamy_two_edges_general`, `convexgamy_two_edges`, `convexgamy_ellipse_tangency` | `Monogamy.lean` |
| Theorem 1: Edmonds' LP for Maximum Weight Matching (`main.tex:319-327`, LP (M) / Eqs. (4)–(6)) | `IsEdgeMatching`, `matchingWeight`, `maxMatchingWeight`, `IsMatchingLPFeasible`, `edmonds_matching_lp_le`, `edmonds_matching_lp_eq_sSup` | `MatchingPolytope.lean` |
| Lemma 4: `4/5` matching LP approximation (`main.tex:330-346`) | `matching_approx_four_fifths` | `MatchingPolytope.lean` |
| Corollary 1: Triangle positive-part bound (`main.tex:350-358`, Eq. (7)) | `triangle_bound` | `Monogamy.lean` |
| Rank-3 Gaussian rounding (`main.tex:373-387`, Eq. (8)) | `f3`, `bov14_expected_dot_eq_f3`, `qmcEdgeEnergy_productDensityMatrix`, `expected_qmcEnergy_step1ProductState` | `GaussianRounding.lean`, `Algorithm.lean` |
| Matching state energy bound (`main.tex:389-404`, Eq. (9)) | `qmcEdgeEnergy_matchingDensityMatrix`, `qmcEnergy_matchingDensityMatrix_eq`, `qmcEnergy_matchingDensityMatrix_ge` | `Algorithm.lean` |
| Theorem 2 (Main): `0.595`-approximation (`main.tex:362-428`) | `approx_ratio_pointwise_595`, `main_theorem_sdp`, `main_theorem`, `exists_densityMatrix_approx_595`, `main_theorem_nonvacuity` | `GaussianRounding.lean`, `Algorithm.lean` |
| Remark 1: Bipartite `0.606`-approximation (`main.tex:430-432`) | `bipartite_fractionalMatching_le_maxMatchingWeight`, `approx_ratio_pointwise_606`, `qmcEnergy_matchingDensityMatrix_ge_bipartite`, `bipartite_approx_ratio_sdp`, `bipartite_approx_ratio`, `bipartite_approx_ratio_nonvacuity` | `MatchingPolytope.lean`, `GaussianRounding.lean`, `Algorithm.lean` |

## Module Overview

- `Papers/arxiv_2401_03616/Defs.lean`: Core definitions for `n`-qubit Pauli strings and matrices, the Quantum Max Cut Hamiltonian, the level-`k` Quantum Lasserre SDP hierarchy, Gharibian–Parekh vectors, SDP compactness, existence of optimal SDP solutions, and relaxation soundness.
- `Papers/arxiv_2401_03616/Monogamy.lean`: Star monogamy, triangle linear and quadratic monogamy, Corollary 1, entanglement convexgamy (convexity, containment, and ellipse tangency), and the sign-consistency counterexample for the literal SDP formulation.
- `Papers/arxiv_2401_03616/MGraphPolytope.lean`: Multigraph perfect-matching polytope infrastructure, odd-cut contraction, and convex-hull gluing.
- `Papers/arxiv_2401_03616/PerfectMatchingPolytope.lean`: Inductive proof of Edmonds' perfect matching polytope characterization and Birkhoff–von Neumann / bipartite fractional perfect matching integrality.
- `Papers/arxiv_2401_03616/MatchingPolytope.lean`: General matching polytope reduction from perfect matchings (Theorem 1), bipartite fractional matching integrality, and the `4/5` scaling lemma (Lemma 4).
- `Papers/arxiv_2401_03616/GaussianRounding.lean`: Hypergeometric series `f₃`, counterexample to the printed `c = 2` parameter, Schwinger-parameter proof of BOV14 Lemma 2.1 for `m = 3`, cubic upper bounds on `f₃`, and the `0.595` and `0.606` pointwise inequalities.
- `Papers/arxiv_2401_03616/Algorithm.lean`: Bloch product state `ρ₁`, singlet matching state `ρ₂`, Algorithm 1 output state `σ`, expected energy analyses, the `0.595` main theorem, the `0.606` bipartite bound, Definition 2 on `Cslib.Quantum.UniformVerifierFamily`, and unconditional joint non-vacuity witnesses.

## Upstream Declarations Used

- **Cslib**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.norm_ket`.
- **CslibFrontier**: `Cslib.Quantum.UniformVerifierFamily`, `Cslib.Quantum.UniformVerifierFamily.ofCircuitFamily`, `Cslib.Quantum.UniformVerifierFamily.acceptProb`, `Cslib.Quantum.UniformVerifierFamily.acceptProb_ofCircuitFamily`, `Cslib.Complexity.exists_uniformCircuitFamily`, `Turing.MultiTapeTM.encBool`, `Turing.MultiTapeTM.ComputableInPolyTime.id'`.
- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsBipartite`, `Sym2`, `Matrix.PosSemidef`, `Matrix.IsHermitian`, `EuclideanSpace`, `ProbabilityTheory.gaussianReal`, `MeasureTheory.Measure.pi`, `Real.Gamma`, `Convex`, `convexHull`, `Polynomial`.

## Formalization Notes

During formalization of `arXiv:2401.03616v1`, we noted two minor omissions/typographical discrepancies in the compiled source manuscript (`main.tex`), as well as two standard implicit conventions made explicit in the Lean statements. In all cases the intended mathematical formulation is unambiguous and all downstream theorems hold as stated:

1. **Sign-consistency constraint in Definition 1 (`main.tex:90-101`, Eq. (S)):**
   The displayed level-`k` Quantum Lasserre SDP constraints in `main.tex:96-99` (`Papers.arxiv_2401_03616.IsLiteralLasserreFeasible`) require `v(P₁) · v(Q₁) = v(P₂) · v(Q₂)` whenever `P₁ Q₁ = P₂ Q₂` and `v(P) · v(Q) = 0` whenever `P Q + Q P = 0`, omitting the companion sign-consistency relation `v(P₁) · v(Q₁) = -v(P₂) · v(Q₂)` whenever `P₁ Q₁ = -P₂ Q₂` (for example `X_i X_j · Y_i Y_j = -Z_i Z_j`, which arises from `X Y = i Z` on two distinct qubits). Without this sign relation, the literal constraints alone do not imply nonnegativity `g_{ij} ≥ 0`, quadratic triangle monogamy (Lemma 2, Eq. (3)), or entanglement convexgamy (Lemma 3): `Papers.arxiv_2401_03616.literalLasserre_triangle_monogamy_counterexample` (in `Monogamy.lean`, proved unconditionally under standard Lean axioms) constructs a feasible solution to `IsLiteralLasserreFeasible` on `Fin 3` with `g_{01} = -1/2`, `g_{12} = 1/4`, and `g_{02} = 1/4` (sum `0`), which violates `g_{01} ≥ 0`, quadratic triangle monogamy (Eq. (3)), and entanglement convexgamy (Lemma 3). Restoring the standard quantum Lasserre sign-consistency constraint `mul_neg_eq` (which is automatically satisfied by every quantum state via `Papers.arxiv_2401_03616.exists_lasserre_of_densityMatrix`) gives `Papers.arxiv_2401_03616.IsLasserreFeasible`, under which star monogamy, triangle monogamy, convexgamy, Corollary 1, and both approximation ratio theorems hold unconditionally.

2. **Hypergeometric denominator parameter in `f₃(x)` (`main.tex:385`, proof of Theorem 2):**
   In recalling Lemma 2.1 of Briët–Oliveira–Vallentin [BOV14] for 3-dimensional Gaussian rounding (`m = 3`), the displayed formula at `main.tex:385` prints the lower parameter of `₂F₁` as `2` (`₂F₁(1/2, 1/2; 2; x²)`) rather than `m/2 + 1 = 5/2` (`₂F₁(1/2, 1/2; 5/2; x²)`). With lower parameter `2` (`Papers.arxiv_2401_03616.f3Typo`), the value at `x = 1` strictly exceeds `1`, as proved unconditionally in `Papers.arxiv_2401_03616.f3Typo_one_gt_one` (`GaussianRounding.lean`), which cannot equal the expected inner product `𝔼[u_i · u_j]` of unit vectors. With the true BOV14 parameter `5/2` (`Papers.arxiv_2401_03616.f3`), `Papers.arxiv_2401_03616.bov14_expected_dot_eq_f3` proves the exact identity `𝔼[u_i · u_j] = f₃(v_i · v_j)` unconditionally under standard Lean axioms, and the numerical optimization yields the stated `0.595` (at `p = 0.674`) and `0.606` (at `p = 0.744`) approximation ratios.

3. **Clarified implicit conventions in the Lean statements:**
   - *Distinct vertices in Lemma 2 and Corollary 1:* In `main.tex`, Lemma 2 (Eqs. (2)–(3)) and Corollary 1 (Eq. (7)) quantify over `i, j, k ∈ V` with the implicit triangle convention that the three vertices are pairwise distinct. In Lean, `triangle_monogamy_linear`, `triangle_monogamy_quadratic`, and `triangle_bound` state `i ≠ j`, `j ≠ k`, and `i ≠ k` explicitly (since `g_{ii} = -1/2`, and taking `j = k` on a singlet edge yields `h⁺_{ij} + h⁺_{jj} + h⁺_{ij} = 1 > 1/2`).
   - *Nonnegative edge weights in Theorem 2 (and Remark 1):* Consistent with the paper's definition of Quantum Max Cut on positive weighted graphs (`main.tex:71`), the approximation ratio theorems (`main_theorem_sdp`, `main_theorem`, `exists_densityMatrix_approx_595`, `bipartite_approx_ratio_sdp`, and `bipartite_approx_ratio`) explicitly assume nonnegative edge weights `w_e ≥ 0` for all edges `e` of `G`.
