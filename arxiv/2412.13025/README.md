# Formalization of *The Free Product of $q$-Matroids*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gianira N. Alfarano, Eimear Byrne, and Andrew Fulcher,
*The Free Product of $q$-Matroids* (`arXiv:2412.13025`, *The Electronic Journal of Combinatorics*,
2025, DOI `10.37236/13647`).

## Source & Attribution

- **Title**: *The Free Product of $q$-Matroids*
- **Author(s)**: Gianira N. Alfarano, Eimear Byrne, Andrew Fulcher
- **Copyright**: Copyright © 2025 Gianira N. Alfarano, Eimear Byrne, Andrew Fulcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.13025 (`arXiv:2412.13025v1`); DOI: https://doi.org/10.37236/13647; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2412_13025` and are re-exported by
`Papers/arxiv_2412_13025.lean`:

- `Papers/arxiv_2412_13025/Defs.lean`: Loops, coloops, rank-lack $\lambda$, nullity $\nu$,
  independence and cyclic-flat axiom predicates, minors $M[A,B]$, weak maps and weak order, free
  separators, pinchpoints, the lattice $\mathcal{D}(M)$, disconnectedness, free irreducibility,
  coordinate projections/intersections, and the free product `freeProduct`.
- `Papers/arxiv_2412_13025/FreeProduct.lean`: Section 3 — monotonicity lemmas, independence-axiom
  cryptomorphism, rank formula, closure/cyclic-core identities (with counterexamples and sharp
  two-branch repairs for Corollary 3.8), cyclic-flat axioms and description of
  $\mathcal{Z}(M_1 \square M_2)$, and characterization of free products of uniform $q$-matroids
  (with counterexamples and sharp repairs for Theorem 3.14).
- `Papers/arxiv_2412_13025/CyclicFlatExamples.lean`: Section 3 (Example 3.12, Figures 1 and 2) —
  concrete binary $q$-matroids $M$, $N$, and $L = M^*$, cyclic-flat stacking for $M \square N$
  and $L \square M$, and counterexamples to the literal printed generators for $Z_4$.
- `Papers/arxiv_2412_13025/AlgebraicProps.lean`: Section 4 (intro and Section 4.1) — duality of the
  free product, associativity and $k$-fold free product `finFreeProduct`, direct-sum coincidence
  when $r_1(M_1)=0$ or $\nu_2(M_2)=0$, weak order, maximality of $M_1 \square \cdots \square M_k$
  in $\mathcal{M}_q(M_1, \dots, M_k)$, and Example 4.15 showing the direct sum is not minimal.
- `Papers/arxiv_2412_13025/UniqueFactorization.lean`: Section 4.2 (first half) — equivalence between
  free separators and free-product decompositions, irreducibility via absence of nontrivial free
  separators, irreducibility of disconnected loopless coloopless $q$-matroids, pinchpoints in
  $\mathcal{D}(M)$, uniformity criteria, interval order isomorphisms of free separators, and
  construction/properties of the primary flag $\mathcal{T}_M$.
- `Papers/arxiv_2412_13025/PrimaryFactorization.lean`: Section 4.2 (second half) — primary factors,
  unique primary factorization (Theorem 4.33), and unique factorization into free-irreducible
  $q$-matroids (Corollary 4.34).
- `Papers/arxiv_2412_13025/FactorizationCorollaries.lean`: Section 4.2 (corollaries and Vámos
  example) — existence of irreducible factorizations, cancellation for free products
  (Corollary 4.35), multiplicative counting bound on isomorphism classes (Corollary 4.36), and
  definition and free-irreducibility of the Vámos $q$-matroid (Definition 4.37, Example 4.38).
- `Papers/arxiv_2412_13025/Representability.lean`: Section 5.1 — $[n,k]_{q^m/q}$-systems,
  $\mathbb{F}_{q^m}$-rank, equivalence between matrix representations and $q$-systems, block upper
  triangular representation of a representable free product (Proposition 5.5), and the lifted
  system $\mathcal{S}_1 \square_X \mathcal{S}_2$ (Lemma 5.7).
- `Papers/arxiv_2412_13025/UniformRepresentability.lean`: Section 5.2 (theory) — subspace weights,
  $(\mathcal{A}, h)$-evasivity, $i$-clubs, independent spaces of
  $\mathcal{U}_{k_1,n_1} \square \mathcal{U}_{k_2,n_2}$, geometric/evasivity characterizations
  (Proposition 5.13, Theorem 5.14), and $i$-club characterization for $k_1 = k_2 = 1$
  (Theorem 5.16).
- `Papers/arxiv_2412_13025/Examples.lean`: Section 5.2 (computational examples) — explicit
  representations and non-representations of $\mathcal{U}_{1,2}(2) \square \mathcal{U}_{1,2}(2)$
  over $\mathbb{F}_{2^4}$ (Example 5.17) and the $2$-club of rank $5$ in $\mathrm{PG}(1, 2^7)$
  representing $\mathcal{U}_{1,2}(2) \square \mathcal{U}_{1,3}(2)$.

## Main Results

| Paper Item (`arxiv17.12.tex`) | Lean Declaration (`Papers.arxiv_2412_13025.*`) |
| --- | --- |
| Lemma 3.2 (`lem:rank_nullity`, L443) | `finrank_eq_finrank_fstInfInl_add_finrank_sndProj` |
| Lemma 3.3 (`lem:lin_alg_1`, L451) | `fstInfInl_mono`, `sndProj_mono`, `sndInfInr_mono`, `fstProj_mono` |
| Theorem 3.4 (`thm:free_prod_indep_axiom`, L459) | `freeProductIndepSet_satisfiesIndepAxioms`, `qMatroidOfIndepAxioms_freeProductIndepSet` |
| Definition 3.5 (L529) & Theorem 3.6 (`thm:free_prod_rank_function`, L541) | `freeProduct`, `freeProduct_rk_eq_min`, `freeProduct_rk_eq_sSup_indep` |
| Lemma 3.7 (`lem:ext_cases_rank`, L557) | `freeProduct_rk_prod_bot`, `freeProduct_rk_top_prod` |
| Corollary 3.8 (`cor:cyc_cl`, L567) | `freeProduct_closure_prod_bot`, `freeProduct_cyc_prod_bot`, `freeProduct_closure_top_prod`, `freeProduct_cyc_top_prod`, `freeProduct_closure_sup_prod_bot_top_prod`, `freeProduct_cyc_inf_prod_bot_top_prod`, `cor_cyc_cl_item1_counterexample`, `cor_cyc_cl_item2_counterexample` |
| Theorem 3.10 (`thm:cyc_flats_axioms`, L598) | `freeProductCyclicFlatsExtended_satisfiesCyclicFlatAxioms`, `freeProductCyclicFlatsBase_satisfiesCyclicFlatAxioms` |
| Example 3.12 (`ex:no_loop_coloop`, Figs. 1–2, L654) | `ex312M`, `ex312N`, `ex312L`, `ex312_M_freeProd_N_isCyclicFlat_iff`, `ex312_L_freeProd_M_isCyclicFlat_iff`, `ex312_literal_Z4_not_contains_Z2`, `ex312_literal_Z4_not_contains_Z3` |
| Theorem 3.13 (`thm:union_of_cycflats`, L744) | `freeProduct_isCyclicFlat_iff`, `freeProduct_isCyclicFlat_iff_of_coloopless_loopless`, `freeProduct_isCyclicFlat_iff_of_not_coloopless_loopless` |
| Theorem 3.14 (`thm:char_uniform`, L780) | `eq_freeProduct_uniform_iff_cyclicFlats`, `isEquiv_freeProduct_uniform_iff_cyclicFlats`, `thm_char_uniform_boundary_counterexample`, `thm_char_uniform_iso_counterexample` |
| Proposition 4.5 (`prop:dual_free_prod`, L841) | `dualFreeProductEquiv`, `dual_freeProduct_isEquiv` |
| Proposition 4.6 (`prop:assoc_dir_prod`, L865) | `freeProductAssocEquiv`, `freeProduct_assoc_isEquiv` |
| Proposition 4.7 (L908) | `freeProduct_eq_directSum_of_rank_zero_or_nullity_zero` |
| Lemma 4.11 (`lem:cyccl_ineq`, L950) | `rk_add_finrank_quot_ge_cyc_closure` |
| Theorem 4.12 (`thm:free_prod_is_maximal`, L967) | `freeProduct_weakMap_of_chain` |
| Corollary 4.13 (`cor:maximality_free_prod`, L985) | `finFreeProduct_inPosetMq`, `weakLe_finFreeProduct_of_inPosetMq` |
| Lemma 4.14 (`lem:cyc_flat_weak_map`, L991) | `id_isWeakIso_of_cyclicFlat_subset` |
| Example 4.15 (`eg:dir_sum_not_minimal`, L1005) | `directSum_not_minimal_in_Mq` |
| Theorem 4.19 (`thm:free_sep_free_prod`, L1034) | `eq_freeProduct_restrict_contract_iff_isFreeSeparator` |
| Corollary 4.20 (`thm:irred_iff_no_free_sep`, L1055) | `isFreeIrreducible_iff_no_nontrivial_freeSeparator` |
| Corollary 4.22 (L1067) | `isFreeIrreducible_of_isLoopless_isColoopless_isDisconnected` |
| Proposition 4.26 (`prop:D(M)_of_uniform`, L1099) | `isUniform_iff_dLattice_eq_bot_top` |
| Theorem 4.27 (`thm:no_pinchp_iff_irred`, L1105) | `isFreeIrreducible_iff_no_nontrivial_pinchpoint` |
| Lemma 4.29 (`lem:free_sep_isom`, L1124) | `freeSeparatorIntervalOrderIso` |
| Lemma 4.30 (`lem:unif_lat_of_free_seps`, L1135) | `isUniform_iff_freeSeparators_eq_univ` |
| Lemma 4.31 (`lem:prim_flag_free_seps`, L1141) | `exists_mem_primaryFlag_Icc_of_isFreeSeparator`, `primaryFlag_interval_of_covers`, `primaryFlag_interval_of_not_covers` |
| Theorem 4.33 (`thm:unique_prim_factorisation`, L1158) | `isEquiv_finFreeProduct_primaryFactor`, `unique_primary_factorisation` |
| Corollary 4.34 (L1176) | `unique_irreducible_factorisation`, `exists_irreducible_factorisation` |
| Corollary 4.35 (`cor:two-prod_isom`, L1180) | `freeProduct_isEquiv_cancel` |
| Corollary 4.36 (L1187) | `cardinal_qMatroidIsoClass_mul_le`, `natCard_qMatroidIsoClass_mul_le` |
| Definition 4.37 (`def:Vamos`, L1193) & Example 4.38 (`ex:vamos_irred`, L1204) | `vamosQMatroid`, `vamosQMatroid_isFreeIrreducible` |
| Theorem 5.3 (`thm:independentrank`, L1246) | `systemRank_matrixSystem`, `ofMatrix_isEquiv_qSystem`, `isRepresentable_iff_exists_isQSystem` |
| Proposition 5.5 (L1257) | `exists_blockUpperTriangular_rep_of_freeProduct_representable`, `exists_blockUpperTriangular_fin_rep_of_freeProduct_representable` |
| Lemma 5.7 (L1309) | `span_phi1_phi2_le_systemFreeProduct`, `span_phi1_phi2_matrix_le_systemFreeProduct` |
| Corollary 5.11 (`cor:ind_free_uniforms`, L1366) | `freeProduct_uniform_isIndep_iff` |
| Proposition 5.13 (`prop:geo_prod_unif`, L1377) | `systemFreeProduct_represents_uniform_iff` |
| Theorem 5.14 (`thm:repr_evasivity`, L1400) | `isAEvasive_of_represents_freeProduct_uniform` |
| Theorem 5.16 (`thm:evasive-clubs`, L1428) | `systemFreeProduct_represents_uniform_one_iff_isIClub` |
| Example 5.17 (`ex:dependence_from_Gi`, L1446) | `ex517Pos_represents`, `ex517Pos_isIClub`, `ex517Neg_not_represents` |
| Section 5.2 $2$-club of rank $5$ in $\mathrm{PG}(1, 2^7)$ (L1476) | `clubRank5_represents`, `clubRank5_isIClub`, `clubRank5_isCyclicFlat_iff` |

## Formalization Notes

During formalization of `arXiv:2412.13025` (`arxiv17.12.tex`), three local boundary/typographical
discrepancies were identified, proved false as literally stated by explicit counterexamples on the
intended $q$-matroid carriers, and formalized with sharp repaired statements covering all
downstream results (plus one harmless index typo in Definition 4.37 noted below):

1. **Corollary 3.8 (`cor:cyc_cl`, `arxiv17.12.tex:567–576`, `arXiv:2412.13025`)**:
   - In item (1), the stated identity
     $\mathrm{cl}_r(X+Y) = \mathrm{cl}_{r_1}(\overline{X}+\overline{Y}) \oplus \mathbf{0}$ fails
     when $r_1(\overline{X}+\overline{Y}) = r_1(E_1)$ and $M_2$ has loops (in that regime, the
     closure is $E_1 \oplus \mathrm{cl}_{r_2}(\mathbf{0})$); item (1) also has a typographical
     subscript $\mathrm{cyc}_{r_2}$ in place of $\mathrm{cyc}_{r_1}$. Proved false as literally
     stated by `Papers.arxiv_2412_13025.cor_cyc_cl_item1_counterexample` (using trivial rank-$0$
     $q$-matroids on $\mathbb{F}_2$).
   - In item (2), the stated identity
     $\mathrm{cyc}_r(X \cap Y) = E_1 \oplus \mathrm{cyc}_{r_2}(\overline{X}\cap\overline{Y})$ fails
     when $\nu_2(\overline{X}\cap\overline{Y}) = 0$ and $M_1$ has coloops (in that regime, the
     cyclic core is $\mathrm{cyc}_{r_1}(E_1) \oplus \mathbf{0}$). Proved false as literally stated
     by `Papers.arxiv_2412_13025.cor_cyc_cl_item2_counterexample` (using free rank-$1$
     $q$-matroids on $\mathbb{F}_2$).
   - Sharp two-branch characterizations and the exact sufficient conditions recovering the stated
     formulas are proved in `freeProduct_closure_prod_bot`,
     `freeProduct_closure_prod_bot_of_lt_or_loopless`, `freeProduct_cyc_prod_bot`,
     `freeProduct_closure_top_prod`, `freeProduct_cyc_top_prod`,
     `freeProduct_cyc_top_prod_of_pos_or_coloopless`,
     `freeProduct_closure_sup_prod_bot_top_prod`, and `freeProduct_cyc_inf_prod_bot_top_prod`.

2. **Theorem 3.14 (`thm:char_uniform`, `arxiv17.12.tex:780–786`, `arXiv:2412.13025`)**:
   - The stated hypotheses assume only $0 < k_1 + k_2 < n_1 + n_2$ rather than $0 < k_1 < n_1$ and
     $0 < k_2 < n_2$. When a factor is trivial or free (e.g., $k_1 = 0, n_1 = 1, k_2 = 1, n_2 = 2$),
     $\mathbf{0}$ is not a cyclic flat of $\mathcal{U}_{0,1} \square \mathcal{U}_{1,2}$, disproved
     by `Papers.arxiv_2412_13025.thm_char_uniform_boundary_counterexample`.
   - Item (1) asserts isomorphism $M \cong \mathcal{U}_{k_1,n_1}(q) \square \mathcal{U}_{k_2,n_2}(q)$
     while item (2) pins the intermediate cyclic flat to the fixed coordinate subspace
     $\mathbb{F}_q^{n_1} \oplus \mathbf{0}$; swapping coordinates of
     $\mathcal{U}_{1,2}(2) \square \mathcal{U}_{1,2}(2)$ yields an isomorphic $q$-matroid whose
     intermediate cyclic flat is $\mathbf{0} \oplus \mathbb{F}_2^2 \ne \mathbb{F}_2^2 \oplus \mathbf{0}$,
     disproved by `Papers.arxiv_2412_13025.thm_char_uniform_iso_counterexample`.
   - Both sharp repaired versions are proved: fixed-coordinate equality in
     `eq_freeProduct_uniform_iff_cyclicFlats`, and isomorphism-invariant characterization (existence
     of an $n_1$-dimensional subspace $W$) in `isEquiv_freeProduct_uniform_iff_cyclicFlats`.

3. **Example 3.12 (`ex:no_loop_coloop`, `arxiv17.12.tex:669`, `arXiv:2412.13025`)**:
   - The printed generators $Z_4^{\mathrm{lit}} = \langle e_1+e_5, e_2, e_3+e_4, e_4\rangle$ satisfy
     $x_1 = x_5$ on every vector and therefore fail to contain $Z_2 = \langle e_1+e_3, e_4\rangle$
     and $Z_3 = \langle e_3+e_5, e_1+e_2+e_4+e_5\rangle$, as proved by
     `Papers.arxiv_2412_13025.ex312_literal_Z4_not_contains_Z2` and
     `Papers.arxiv_2412_13025.ex312_literal_Z4_not_contains_Z3`.
   - Replacing the third generator $e_3+e_4$ with $e_3+e_5$ recovers the intended hyperplane
     $Z_4 = F_0^\perp = \langle e_1+e_5, e_2, e_3+e_5, e_4\rangle$ of the dual $q$-matroid
     $L = M^*$, for which all cyclic flats, ranks, and both free-product lattices
     (`ex312_M_freeProd_N_isCyclicFlat_iff` and `ex312_L_freeProd_M_isCyclicFlat_iff`, Figures 1
     and 2) hold as stated.
   - Similarly, in Definition 4.37 (`def:Vamos`, `arxiv17.12.tex:1195`), the third $4$-dimensional
     subspace is printed as $\langle e_3, e_4, e_5, e_5\rangle$ (a typographical repetition of
     $e_5$ for $e_6$); `vamosSubspaces` uses the intended 4-dimensional coordinate subspace
     $\langle e_3, e_4, e_5, e_6\rangle$ matching the cited definition.
