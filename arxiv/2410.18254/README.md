# Refining Ky Fan's Majorization Relation with Linear Programming

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad A. Alhejji, *"Refining Ky Fan's majorization relation with linear programming"*, `arXiv:2410.18254v3` (Ann. Henri Poincaré, 2025).

Every definition, construction, lemma, proposition, theorem, corollary, and counterexample in the compiled preprint (`main.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with minor index-range and intermediate proof repairs for Proposition 3.3 documented in [Formalization Notes](#formalization-notes). All declarations reside in `namespace Papers.arxiv_2410_18254`.

## Source & Attribution

- **Title**: *Refining Ky Fan's majorization relation with linear programming*
- **Author(s)**: Mohammad A. Alhejji
- **Copyright**: Copyright © 2025 Mohammad A. Alhejji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18254 (`arXiv:2410.18254v3`); DOI: https://doi.org/10.1007/s00023-025-01592-w; Ann. Henri Poincaré (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Mathematical scope |
| :--- | :--- |
| [`Papers/arxiv_2410_18254.lean`](Papers/arxiv_2410_18254/) | Root export umbrella re-exporting all paper modules. |
| [`Defs.lean`](Papers/arxiv_2410_18254/Defs.lean) | Ky Fan sums `kyFanSum` / `opKyFanSum`, spectral majorization `IsMatrixMajorizedBy`, `alignmentMap`, `IsPerfectlyAligned`, `SpectralFlag`, overlap vectors `overlapVec`, polyhedra `basicPolyhedron` / `alignedPolyhedron`, `alignmentTermVal`, `lpBound`, diagonal sets `diagTopIdx` / `IsFeasiblePair`, and quantum-channel/platypus definitions (`StinespringChannel`, `coherentInfo`, `spinAlignmentTwo`, `platypusChannel`, `IsPlatypusChannel`). |
| [`LinearProgram.lean`](Papers/arxiv_2410_18254/LinearProgram.lean) | Sections 1–3.0: Ky Fan's maximum principle (`opKyFanSum_eq_max_re_trace_subspaceProj`), Ky Fan majorization (`kyFan_majorization`, `kyFan_majorization_conic`), perfect alignment equality (`sortedEigenvalues_add_eq_iff_isPerfectlyAligned`), `n = 1` spin alignment (`spin_alignment_n1`), the linear programming bound (`linear_programming_bound`), and spectral-flag independence (`lpBound_eq_of_spectralFlag`). |
| [`DiagonalTightness.lean`](Papers/arxiv_2410_18254/DiagonalTightness.lean) | Section 3.3 and Appendix A: explicit diagonal alignment terms (`explicit_form_for_alignment_terms`), constraint reduction (`some_align_are_ok`, `isFeasiblePair_iff_reduced`, `every_sym_pair_is_feasible`), two-step symmetrization (`minimality_implies_equalities`, `ys_are_distinct_and_monotonic`, `feasibility_of_S`, `optimal_S`, `the_other_foot`, `final_lemma`), and combinatorial tightness (`comb_tightness_for_diagonal_operators`). |
| [`AlignmentBounds.lean`](Papers/arxiv_2410_18254/AlignmentBounds.lean) | Sections 3.1–3.3: consecutive-ones total unimodularity (`isTotallyUnimodular_of_hasConsecutiveOnes`), mirror permutation (`mirrorSumEquiv`), `{0, 1}` extreme points (`alignedPolyhedron_subset_convexHull_zeroOne_of_int`), unconditional diagonal tightness (`tightness_for_diagonal_operators`), alignment-term bounds (`alignmentTermVal_le_min_add_min`, `min_add_min_le_alignmentTermVal`, `alignmentTermVal_eq_add_of_add_le`), staggered eigenvalue bounds (`inequality_for_sk_based_on_ell_unconditional`, `inequality_for_sk_based_on_ell`), and Proposition 3.3 counterexamples. |
| [`TensorGeometry.lean`](Papers/arxiv_2410_18254/TensorGeometry.lean) | Sections 4.1–4.2: downward-closed spectral chains (`prodSpectralEquiv`, `spectralChainSet`), Amir-Moéz subspace lemma (`amirMoez_exists_subspace`), subspace intersection bound (`orthogonal_tensor_products`), projector-sum majorization (`isMatrixMajorizedBy_sum_topEigProj_tensor`), and tensor alignment-term comparison (`bound_for_alignment_terms`, `bound_for_alignment_terms_prodSpectralEquiv`). |
| [`TensorMajorization.lean`](Papers/arxiv_2410_18254/TensorMajorization.lean) | Sections 1 and 4: polyhedral inclusion (`alignedPolyhedron_tensor_subset`), LP bound monotonicity (`lpBound_tensor_le`), separable Ky Fan majorization (`sep_fan_majorization`, `sep_fan_majorization_reindex`), and non-commuting joint non-vacuity check (`exists_sep_fan_majorization_nontrivial`). |
| [`ChannelEntropy.lean`](Papers/arxiv_2410_18254/ChannelEntropy.lean) | Block-diagonal majorization, Bondar's tensor majorization (`isMatrixMajorizedBy_kronecker_right`, `isMatrixMajorizedBy_kronecker_left`), top-eigenvector orthogonal split (`remState`, `isMatrixMajorizedBy_remState_add_pureStateDensity`), Schur-concavity (`vonNeumannEntropyTwo_le_of_isMatrixMajorizedBy`) and tensor additivity (`vonNeumannEntropyTwo_kronecker`) of `Matrix.vonNeumannEntropyTwo`, and superadditivity of `coherentInfo` (`coherentInfo_tensorTwo_ge`). |
| [`PlatypusChannel.lean`](Papers/arxiv_2410_18254/PlatypusChannel.lean) | Complete Section V reduction of Leditzky et al. (`platypus_coherentInfo_tensorTwo_le_of_spinAlignment`), reducing 2-letter coherent information additivity for generalized platypus channels to the 2-letter spin-alignment entropy inequality. |
| [`SpinAlignment.lean`](Papers/arxiv_2410_18254/SpinAlignment.lean) | Sections 1 and 4.3: 2-letter spin alignment majorization (`spin_alignment_n2`), 2-letter spin alignment entropy inequality (`spin_alignment_n2_entropy`), 2-letter platypus channel additivity (`platypus_channel_additivity`), and joint non-vacuity checks (`exists_spin_alignment_n2_nontrivial`, `exists_platypus_channel_additivity_nontrivial`). |
| [`Counterexamples.lean`](Papers/arxiv_2410_18254/Counterexamples.lean) | Sections 4 and 5: Hermitian counterexample showing positive semidefiniteness cannot be omitted (`ex41_not_isMatrixMajorizedBy`), single-factor alignment majorization (`isMatrixMajorizedBy_one_factor_aligned`), and PSD counterexample against aligning only one tensor factor (`ex51_opKyFanSum_two_sub_lt`, `ex51_not_isMatrixMajorizedBy`). |
| [Formalization Notes](#formalization-notes) | Statement and proof discrepancies in Proposition 3.3 of `arXiv:2410.18254v3`, counterexamples, and repairs. |

## Main Formalized Results

All Lean identifiers below are in `namespace Papers.arxiv_2410_18254`:

- **Definitions 1.1–1.2** (`def: alignment map`, `def: perfect alignment`): `alignmentMap`, `IsPerfectlyAligned`, and Niezgoda's equality characterization `sortedEigenvalues_add_eq_iff_isPerfectlyAligned` together with the `n = 1` spin-alignment case `spin_alignment_n1`.
- **Theorem 1.3** (`thm: sep Fan majorization`, `eq: sep Fan majorization relations`): `sep_fan_majorization` proves $B_1 \otimes C_1 + B_2 \otimes C_2 \preceq B_1^\downarrow \otimes C_1^\downarrow + B_2^\downarrow \otimes C_2^\downarrow$ for positive semidefinite operators $B_1, B_2$ and $C_1, C_2$, verified non-vacuously on non-commuting matrices in `exists_sep_fan_majorization_nontrivial`.
- **Definition 3.1 & Theorem 3.2** (`def: alignment term`, `thm: linear programming bound`): `alignmentTerm`, `alignmentTermVal`, `alignedPolyhedron`, `lpBound`, `linear_programming_bound` ($s_k(A_1 + A_2) \le u_k(A_1, A_2)$), relaxation monotonicity `lpBound_le_of_alignedPolyhedron_subset`, and flag independence `lpBound_eq_of_spectralFlag`.
- **Section 3.1 & Proposition 3.3** (`subsec: TU`, `prop: inequality for s_k based on ell_1, ell_2`): `isTotallyUnimodular_of_hasConsecutiveOnes`, `alignedPolyhedron_subset_convexHull_zeroOne_of_int`, repaired verbatim bound `inequality_for_sk_based_on_ell`, unconditional restricted-index bound `inequality_for_sk_based_on_ell_unconditional`, and counterexamples `exists_prop33_out_of_bounds` and `exists_prop33_lp_strict_lt`.
- **Lemma 3.4, Theorem 3.5, and Appendix A** (`lem: explicit form for alignment terms`, `thm: tightness for diagonal operators`, `lem: some align are ok`–`lem: final lemma`): `explicit_form_for_alignment_terms`, `every_sym_pair_is_feasible`, `minimality_implies_equalities`, `ys_are_distinct_and_monotonic`, `feasibility_of_S`, `optimal_S`, `the_other_foot`, `final_lemma`, `comb_tightness_for_diagonal_operators`, and `tightness_for_diagonal_operators` ($u_k(D_1, D_2) = s_k(D_1 + D_2)$).
- **Example 4.1, Propositions 4.2–4.3** (`ex: counter example with negative eigenvalues`, `prop: orthogonal tensor products`, `prop: bound for alignment terms`): `ex41_not_isMatrixMajorizedBy`, `orthogonal_tensor_products` ($|\Upsilon \setminus \Upsilon'| \le \dim(F_\Upsilon \cap G_{\Upsilon'}^\perp)$), and `bound_for_alignment_terms_prodSpectralEquiv`.
- **Proposition 4.4 & Corollary 4.5** (`prop: spin alignment n=2`, `eq: align entropy`, `cor: platypus channel additivity`): `spin_alignment_n2`, `spin_alignment_n2_entropy`, `platypus_coherentInfo_tensorTwo_le_of_spinAlignment`, and `platypus_channel_additivity` ($I^{\mathrm{(coh)}}(\mathcal{M}^{\otimes 2}) = 2 I^{\mathrm{(coh)}}(\mathcal{M})$), with joint non-vacuity witnesses `exists_spin_alignment_n2_nontrivial` and `exists_platypus_channel_additivity_nontrivial`.
- **Section 5** (`eq: wrong maj rel`, `ex: counter example to one da`): `isMatrixMajorizedBy_one_factor_aligned`, `ex51_opKyFanSum_two_sub_lt`, and `ex51_not_isMatrixMajorizedBy`.

## Formalization Notes

In `arXiv:2410.18254v3`, Proposition 3.3 (`prop: inequality for s_k based on ell_1, ell_2`, `main.tex:400-447`) omits the index-range bounds $k - m + \ell_1 \le d$ and $k - m + \ell_2 \le d$ needed for the staggered subscripts in $\mu$, and its proof claims equality rather than an upper bound for the single-constraint LP value. Counterexamples (`exists_prop33_out_of_bounds`, `exists_prop33_lp_strict_lt`) and both the unconditional and guarded repairs are formalized in [`AlignmentBounds.lean`](Papers/arxiv_2410_18254/AlignmentBounds.lean) and detailed in [Formalization Notes](#formalization-notes).

Compiled-source discrepancies identified while formalizing Mohammad A. Alhejji,
*"Refining Ky Fan's majorization relation with linear programming"*,
`arXiv:2410.18254v3` (Ann. Henri Poincaré, 2025).

### 1. Index-range and single-constraint LP equality in Proposition 3.3 (`prop: inequality for s_k based on ell_1, ell_2`)

- **Location**: `main.tex`, Proposition 3.3
  (`prop: inequality for s_k based on ell_1, ell_2`, L400–447), `def: staggered vec` (L404–406),
  and `def: lin prog for stagg` (L414–419), `arXiv:2410.18254v3`.
- **Discrepancies**:
  1. **Out-of-bounds eigenvalue subscripts in $\mu$**: Proposition 3.3 defines
     `m := \lceil \alpha_{(\ell_1, \ell_2)}^{(k)} \rceil - k` under the standing assumptions
     $k, \ell_1, \ell_2 \in [d]$ and the slackness hypothesis
     $m < \min(\ell_1, k) + \min(\ell_2, k) - k$, and defines the staggered vector
     $$\mu := (\lambda_i(A_1) + \lambda_{i - m + \ell_2}(A_2))_{i=m+1}^k \oplus (\lambda_{i - m + \ell_1}(A_1) + \lambda_i(A_2))_{i=m+1}^k.$$
     At $i = k$, these formulas require $k - m + \ell_2 \le d$ and $k - m + \ell_1 \le d$, which
     are not guaranteed by the stated hypotheses: for $d = 4$, $k = 3$, $\ell_1 = 2$, $\ell_2 = 3$
     with diagonal Hermitian matrices $A_1 = \operatorname{diag}(3, 2, 1, 0)$ and
     $A_2 = \operatorname{diag}(0, 1, 2, 3)$, all standing and slackness hypotheses hold
     ($\alpha_{(2, 3)}^{(3)} = 4$, $m = 1 < \min(2,3) + \min(3,3) - 3 = 2$), yet
     $k - m + \ell_2 = 5 > 4 = d$
     (`Papers.arxiv_2410_18254.exists_prop33_out_of_bounds`).
  2. **Strict inequality in the single-constraint LP bound inside the proof**: The proof claims
     (`main.tex:412–419, 447`) that the optimal value of the single-constraint linear program
     maximizing $(\lambda(A_1) \oplus \lambda(A_2))^T x$ over
     $\mathcal{P}_0^{(k)} \cap \{x : (\mathtt{1}_{[\ell_1]} \oplus \mathtt{1}_{[\ell_2]})^T x \le m + k\}$
     equals $s_m(A_1) + s_m(A_2) + s_{k-m}(\mu)$. In fact, the LP optimum is bounded *above* by
     $s_m(A_1) + s_m(A_2) + s_{k-m}(\mu)$ (which suffices for the proposition's `≤` bound on
     $s_k(A_1 + A_2)$), and can be strictly smaller even when $k - m + \ell_1 \le d$ and
     $k - m + \ell_2 \le d$, because $r_1 = |S_1 \cap [\ell_1]|$ is bounded above by $\ell_1$ and
     below by $m + k - \ell_2$, preventing $i$ from ranging freely up to $k$ in both branches. On
     $d = 9$, $k = 5$, $\ell_1 = 2$, $\ell_2 = 5$ with $A_1 = \operatorname{diag}(100^{\times 4}, 0^{\times 5})$
     and $A_2 = \operatorname{diag}(100^{\times 3}, 0^{\times 6})$ (with suitable eigenflags giving
     $\alpha_{(2,5)}^{(5)} = 6$, $m = 1$, $k - m + \ell_1 = 6 \le 9$, $k - m + \ell_2 = 9 \le 9$),
     the single-constraint LP optimum is $700$ while $s_1(A_1) + s_1(A_2) + s_4(\mu) = 800$
     (`Papers.arxiv_2410_18254.exists_prop33_lp_strict_lt`).
- **Resolution & Repairs in Lean (`Papers/arxiv_2410_18254/AlignmentBounds.lean`)**:
  - `Papers.arxiv_2410_18254.inequality_for_sk_based_on_ell_unconditional` defines
    `validStaggeredVec`, restricting each staggered branch to valid in-bounds indices
    ($\min(k - m, \ell_1 - m, d - \ell_2)$ and $\min(k - m, \ell_2 - m, d - \ell_1)$), and proves
    the upper bound unconditionally for all $1 \le k, \ell_1, \ell_2 \le d$ under slackness.
  - `Papers.arxiv_2410_18254.inequality_for_sk_based_on_ell` proves the verbatim conclusion of
    Proposition 3.3 under the explicit in-range index hypotheses $k - m + \ell_1 \le d$ and
    $k - m + \ell_2 \le d$, replacing the claimed LP equality with the valid LP upper bound.

## Verification

```bash
lake build
```
