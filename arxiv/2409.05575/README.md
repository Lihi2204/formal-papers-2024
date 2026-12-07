# Communication in Multiplex Transportation Networks (`arXiv:2409.05575`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Silvia Noschese and Lothar Reichel,
*Communication in Multiplex Transportation Networks* (`arXiv:2409.05575`, submitted 2024-09-09),
inside namespace `Papers.arxiv_2409_05575`.

## Formalization Notes

1. **Section 3.2 (`main.tex`, lines 415–436, `arXiv:2409.05575`): scalar shortest-path recurrence tracking only last edge layers of shortest `(K - 1)`-paths**
   - **Note**: For `1 < K ≤ N - 1`, the paper specifies computing the off-diagonal entries of
     the multiplex `K`-path length matrix `P^K` by a scalar recurrence
     $$p_{ij}^K = \min_{h, \ell} \Bigl\{ p_{ih}^{K-1} + p_{hj}^{(\ell)} + \frac{1}{\gamma} \delta_h^{(\ell)} \Bigr\},$$
     where $\delta_h^{(\ell)} = 0$ if $v_i = v_h$, $p_{ih}^{K-1} = \infty$, $v_h = v_j$,
     $p_{hj}^{(\ell)} = \infty$ for all $\ell$, or layer $\ell$ matches the last edge layer of some
     shortest path from $v_i$ to $v_h$ of at most $K - 1$ edges and length $p_{ih}^{K-1}$, and
     $\delta_h^{(\ell)} = 1$ otherwise. When `L ≥ 2`, a shortest multiplex `K`-path from $v_i$ to
     $v_j$ can consist of a non-optimal `(K - 1)`-path from $v_i$ to $v_h$ ending in layer $\ell$
     followed by $(v_h, v_j)$ in the same layer $\ell$ (incurring zero switching penalty), which
     has smaller total length than extending any shortest `(K - 1)`-path from $v_i$ to $v_h$ ending
     in a different layer $\ell' \neq \ell$ plus $1/\gamma$.
   - **Counterexample (`Witnesses.lean`: `erratumTensor_discrepancy`)**: Let `N = 3`,
     `L = 2`, `γ = 1 / 10`, with symmetric nonnegative layer matrices (`erratumTensor`):
     $$A^{(0)} = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad
       A^{(1)} = \begin{pmatrix} 0 & 1/2 & 0 \\ 1/2 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}.$$
     The aggregated matrix $A^+ = A^{(0)} + A^{(1)}$ is irreducible (`aggMatrix_erratumTensor_isIrreducible`).
     For $K = 2$, vertex $0$, and vertex $2$:
     - The shortest $1$-path from $0$ to $1$ uses layer $0$ with length $p_{01}^1 = 1$ (since layer
       $1$ has direct length $2$), so its unique last layer is $\ell' = 0$. From $1$ to $2$, the
       only edge lies in layer $\ell = 1$ (length $1$), so the literal scalar recurrence incurs the
       switching penalty $1/\gamma = 10$ and computes $p_{02}^2 = 1 + 1 + 10 = 12$
       (`paperScalarRecurrence_erratumTensor_two_zero_two`).
     - In contrast, the two-edge walk $0 \to 1 \to 2$ staying entirely within layer $1$ incurs no
       switching cost and has total length $2 + 1 = 3$, which is the true multiplex $2$-path
       length (`pathLength_erratumTensor_two_zero_two`).
   - **Resolution (`Efficiency.lean`: `dpLayerLen`, `pathLength_eq_iInf_walkLength`)**: Tracking the
     shortest `(k, ℓ)`-path lengths $D_k(i, j, \ell)$ conditioned on the terminal edge layer $\ell$
     restores the optimal-substructure property (`dpLayerLen_eq_iInf_walkLength`), and setting
     $p_{ij}^K = \min_{\ell} D_K(i, j, \ell)$ matches the exact infimum of `walkLength` over all
     multiplex walks with at most $K$ intra-layer edges (`pathLength_eq_iInf_walkLength`). For
     single-layer networks (`L = 1`), `paperScalarRecurrence_finOne_eq_pathLength` (`Witnesses.lean`)
     proves that the literal scalar recurrence coincides exactly with `pathLength`.

2. **Section 4, Proposition 9 (`main.tex`, lines 644–658, `arXiv:2409.05575`): formalizing `tc_B(γ) ≈ κ(ρ) Pc_B(γ)`**
   - **Note**: Proposition 9 states the informal approximation $tc_B(\gamma) \approx \kappa(\rho) Pc_B(\gamma)$
     (and $tc_B(\gamma) \approx Pc_B(\gamma)$ when the multiplex is undirected so $\kappa(\rho) = 1$)
     when the Perron root $\rho$ dominates all other eigenvalues of $B(\gamma)$.
   - **Resolution (`Popularity.lean`)**: We formalize this via the exact rank-1 biorthogonal Perron
     projector decomposition (`totalComm_sub_perronCond_mul_perronComm_eq`), an unconditional
     operator-norm residual bound (`abs_totalComm_sub_perronCond_mul_perronComm_le`), quantitative
     absolute and relative spectral-gap bounds for diagonalizable supra-adjacency matrices
     (`abs_totalComm_sub_perronCond_mul_perronComm_le_of_diagonalizable` and
     `abs_totalComm_sub_perronCond_mul_perronComm_div_le_of_diagonalizable`), and the undirected
     eigenbasis expansion and `(NL - 1)` spectral-gap bounds (`totalComm_eq_perronComm_add_sum_of_isSymm`,
     `abs_totalComm_sub_perronComm_le_of_isSymm`, `abs_totalComm_sub_perronComm_div_perronComm_le_of_isSymm`).

3. **Section 3.4, Propositions 4 and 8 (`main.tex`, lines 540–552, 607–613) & `ℝ≥0∞` totalizations**
   - **Note**: Global efficiency `e_A(γ)` normalizes by `1 / (N(N - 1))`, implicitly requiring
     `N ≥ 2`. Accordingly, `perronRoot_fullEfficiencyMatrix_le_globalEfficiency` (Proposition 4) and
     `perronRoot_efficiencyMatrix_le_globalKEfficiency` (Proposition 8) carry the explicit
     hypothesis `2 ≤ N`. All reciprocal-weight definitions (`switchCost`, `stepLength`, `edgeLength`)
     take values in `ℝ≥0∞`, mapping `γ ≤ 0` or `A ℓ i j ≤ 0` to `⊤` and mapping `⊤⁻¹` to `0` in
     `efficiencyMatrix`, matching the paper's `1 / ∞ = 0` convention.

## Source & Attribution

- **Title**: *Communication in Multiplex Transportation Networks*
- **Author(s)**: Silvia Noschese, Lothar Reichel
- **Copyright**: Copyright © 2024 Silvia Noschese, Lothar Reichel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05575 (`arXiv:2409.05575v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, sensitivity identities, bounds, single-layer reductions, and
concrete counterexample and non-vacuity witnesses are formalized and proved in Lean 4 under
standard Lean axioms.

**Formalization boundary**:
- Sections 1–4 and the algebraic single-layer (`L = 1`) reductions of Section 5.1 are formalized
  in full generality over arbitrary finite vertex and layer counts `N, L : ℕ` and arbitrary
  real layer matrices.
- The Section 3.2 multiplex `K`-path length matrix `P^K(γ)` is formalized via layer-tracked
  dynamic programming (`dpLayerLen`), proved equal to the exact infimum of `walkLength` over
  multiplex walks of at most `K` intra-layer edges. As detailed in `## Formalization Notes`, the
  literal scalar recurrence written in Section 3.2 diverges from shortest multiplex walk lengths
  when `L ≥ 2`; we also formalize that literal scalar recurrence (`paperScalarRecurrence`) and
  commit an explicit symmetric, irreducible `N = 3, L = 2, γ = 1 / 10` counterexample.
- The large-scale empirical transportation experiments and MATLAB tables in Sections 5.1–5.2
  (*Air500*, *Autobahn*, *European airlines*, and *London transportation* datasets) rely on
  external network datasets not distributed with the arXiv source and are outside the scope of
  this formalization; instead, concrete verified multiplex witnesses (`witnessA`, `witnessSymmA`,
  and `erratumTensor`) verify joint satisfiability and strict separation of the main bounds.

## Module & Section Map

| Source section | Mathematical content | Lean module / key declarations |
|:--- |:--- |:--- |
| Section 1, 2 (lines 327–340), 5.1 | Aggregated matrix `A⁺`, block-diagonal `B_d`, inter-layer matrix, supra-adjacency `B(γ)`, irreducibility of `B(γ)`, support patterns, `L = 1` reduction | [Multiplex.lean](Papers/arxiv_2409_05575/Multiplex.lean): `aggMatrix`, `blockDiagMatrix`, `interLayerMatrix`, `supraAdj`, `isIrreducible_supraAdj`, `finOneProdEquiv`, `supraAdj_finOne_submatrix`, `supportPattern_*_finOne` |
| Section 2, Section 4.1 | Unstructured and structured Perron condition numbers `κ(ρ)` and `κ^{struct}(ρ)`, Frobenius sparsity projection, Wilkinson optimality and right derivative, Fréchet derivative of `exp_0` and adjoint sensitivity identity | [Sensitivity.lean](Papers/arxiv_2409_05575/Sensitivity.lean): `perronCond`, `structPerronCond`, `frobenius_norm_sub_sparsityProj_le`, `abs_dotProduct_mulVec_div_le_perronCond_of_frobenius`, `abs_dotProduct_mulVec_div_le_perronCond_of_l2_opNorm`, `hasDerivWithinAt_perronRoot_wilkinsonMatrix`, `abs_dotProduct_mulVec_div_le_structPerronCond`, `structWilkinsonPerturb_optimal`, `hasFDerivAt_expTail_one`, `dotProduct_one_expFDeriv_single_mulVec_one` |
| Section 1, 3.1–3.4, 5.1 | Edge-length tensor, `MultiplexWalk` cycle deletion (`P^K = P^{N-1}`), layer-tracked DP `dpLayerLen`, single-layer min-plus tropical recurrence, efficiency matrices `P^K_{-1}` and `P_{-1}`, global efficiency, harmonic centralities, Propositions 1–8 | [Efficiency.lean](Papers/arxiv_2409_05575/Efficiency.lean): `edgeLength`, `pathLengthOne`, `MultiplexWalk`, `walkLength`, `exists_simple_walk_le`, `dpLayerLen`, `dpLayerLen_eq_iInf_walkLength`, `pathLength`, `pathLength_eq_iInf_walkLength`, `pathLength_eq_pathLength_pred`, `minPlusMul`, `pathLengthMatrix_finOne_succ`, `efficiencyMatrix`, `fullEfficiencyMatrix`, `globalKEfficiency`, `globalEfficiency`, `harmonicInCentrality`, `harmonicOutCentrality`, `perronRoot_efficiencyMatrix_le_min_harmonic`, `perronRoot_efficiencyMatrix_le_globalKEfficiency`, `perronRoot_efficiencyMatrix_chain` |
| Section 1, 4, 4.2, 5.1 | Total, Perron, and structured Perron communicabilities (`tc_B`, `Pc_B`, `Pc_B^{struct}`), Proposition 9 (biorthogonal rank-1 projector decomposition, general diagonalizable and undirected spectral-gap bounds), Propositions 10–12, `L = 1` reduction, concrete multiplex witnesses | [Popularity.lean](Papers/arxiv_2409_05575/Popularity.lean): `totalComm`, `totalComm_eq_tsum`, `perronComm`, `structPerronComm`, `perronProj`, `totalComm_sub_perronCond_mul_perronComm_eq`, `abs_totalComm_sub_perronCond_mul_perronComm_le_of_diagonalizable`, `totalComm_eq_perronComm_add_sum_of_isSymm`, `abs_totalComm_sub_perronComm_le_of_isSymm`, `perronComm_bounds`, `structPerronComm_le_perronComm`, `structPerronComm_le_mul_structPerronCond_div`, `totalComm_finOne`, `perronComm_finOne`, `witnessA`, `witnessSymmA` |
| Section 2, 3.2, 3.4, 4.2 | Literal Section 3.2 scalar recurrence (`L = 1` agreement and `erratumTensor` `L = 2` counterexample), general irreducibility of `efficiencyMatrix` and `fullEfficiencyMatrix`, structured Wilkinson optimality and single-edge sensitivity bridges for efficiency and popularity | [Witnesses.lean](Papers/arxiv_2409_05575/Witnesses.lean): `paperScalarRecurrence`, `erratumTensor`, `erratumTensor_discrepancy`, `paperScalarRecurrence_finOne_eq_pathLength`, `erratumTensor_efficiency_nondegenerate`, `isIrreducible_efficiencyMatrix`, `isIrreducible_fullEfficiencyMatrix`, `efficiency_structWilkinson_optimal`, `popularity_structWilkinson_optimal`, `popularity_relative_edge_hasDerivWithinAt` |
