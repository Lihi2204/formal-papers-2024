# A Jump Operator on the Weihrauch Degrees (`arXiv:2402.13163v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms of *"A jump operator on the Weihrauch
degrees"* by Uri Andrews, Steffen Lempp, Alberto Marcone, Joseph S. Miller, and Manlio Valenti.

## Formalization Notes

All numbered definitions, lemmas, propositions, theorems, and corollaries in Uri Andrews, Steffen
Lempp, Alberto Marcone, Joseph S. Miller, and Manlio Valenti, *"A jump operator on the Weihrauch
degrees"* (`arXiv:2402.13163v2`, *Computability* 14 (2025), no. 2, pp. 73–94) hold as stated and
are proved in full under standard Lean axioms. Below we record three proof-level refinements made
explicit during formalization.

### 1. Section 5 (`jump.tex:1923`) — Cofinal-Chain Recursion in Countable Directed Posets

In Section 5, the parenthetical proof sketch that every nonempty countable upper-directed partial
order $(P, \le)$ without maximum admits a strictly increasing cofinal chain $(q_n)_{n \in \mathbb{N}}$
fixes an enumeration $(p_n)_{n \in \mathbb{N}}$ of $P$ and defines $q_0 := p_0$ and $q_{n+1} := p_m$
for the least $m$ satisfying $q_n < p_m$.

- **Counterexample to the unrefined step rule:** Without incorporating $p_{n+1}$ at step $n$, this
  least-index recursion (`Papers.arxiv_2402_13163.leastGtStepChain` in
  `Papers/arxiv_2402_13163/AbstractJump.lean`) need not be cofinal. The theorem
  `Papers.arxiv_2402_13163.exists_bijective_least_gt_step_not_cofinal` constructs a bijective
  enumeration $p : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$ of the upper-directed, maximum-free
  partial order $\mathbb{N} \times \mathbb{N}$ for which `leastGtStepChain` equals $(0, n + 1)$ at
  every step $n$ and therefore never dominates $(1, 0)$.
- **Repaired construction and proved statement:** Using upper-directedness and absence of maxima to
  choose $q_{n+1}$ strictly above $q_n$ and above $p_{n+1}$ yields a strictly increasing cofinal
  chain (`Papers.arxiv_2402_13163.exists_strictMono_cofinal_of_countable_isDirected`), proving the
  stated jump-existence result for countable upper-directed partial orders without maximum
  (`Papers.arxiv_2402_13163.exists_isJumpOperator_of_countable_isDirected`).

### 2. Proposition 3.11 (`jump.tex:757`) — Concrete Non-Computable Witness Stream

In the proof of Proposition 3.11 (`Papers/arxiv_2402_13163/TotJumpOneSided.lean`), the counterexample
problem $f : \mathbb{N}^\mathbb{N} \rightharpoonup \mathbb{N}^\mathbb{N}$ uses a stream $A$ that is
neither $0^\omega$ nor computable, and in the second clause requires a second stream $B$ not
Turing-reducible to $A$. In Lean, $A$ and $B$ are instantiated concretely via the universal Type-2
domain jump `Papers.arxiv_2402_13163.domJump` (`Papers.arxiv_2402_13163.domJumpOne` and
`Papers.arxiv_2402_13163.domJumpTwo` in `Papers.arxiv_2402_13163.oneSidedCounterexample`),
yielding unconditional proofs of both clauses of Proposition 3.11
(`Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_totalize_wPi02Pi01_compProd`,
`Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_totalize_compProd_wPi02Pi01`, and
`Papers.arxiv_2402_13163.exists_not_weihrauchReducible_totJump_one_sided_compProd_wPi02Pi01`).

### 3. Theorem 4.5 (`jump.tex:1372`) — Stagewise Bounded Witness Search

In the inductive reduction $\mathsf{tJ}(g_n) \le_{\mathrm{W}} g_{n+1}$ of Theorem 4.5
(`Papers/arxiv_2402_13163/TotJumpIdIter.lean`), checking at finite stage $s$ whether every valid
$g_n$-solution $q$ on a prefix makes $\Phi_i(p \oplus q)$ produce output coordinate $k$ is made
primitive recursive at each stage by bounding the monotone-tail witness indices $(m_0, \dots, m_{n-1})$
by the stage parameter before forming the canonical block-tail witness stream
(`Papers.arxiv_2402_13163.blockTailStream`). By continuity of $\Phi_i$ and compactness of the
bounded index cube, this establishes `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_monotoneTailProblem`
and `Papers.arxiv_2402_13163.weihrauchEquiv_totJumpIter_idBaire_monotoneTailProblem`.

## Source & Attribution

- **Original work:** Uri Andrews, Steffen Lempp, Alberto Marcone, Joseph S. Miller, and Manlio
  Valenti, *"A jump operator on the Weihrauch degrees"*, *Computability* 14 (2025), no. 2,
  pp. 73–94.
- **Links:** arXiv preprint <https://arxiv.org/abs/2402.13163> (`arXiv:2402.13163v2`); published
  DOI <https://doi.org/10.1177/22113568241309768>.
- **Copyright and license:** Original paper copyright (c) 2024 the author(s), licensed under the
  Creative Commons Attribution 4.0 International License (CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/>).
- **Disclaimer of warranties:** The original work is provided "as-is" without warranties or
  conditions of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation notice:** This directory and `Papers/arxiv_2402_13163.lean` constitute an adapted
  work translating and formalizing the mathematical definitions, constructions, lemmas,
  propositions, theorems, and corollaries of the source paper into Lean 4. No endorsement by the
  original authors is implied.

## Overview and Module Structure

The root umbrella `Papers/arxiv_2402_13163.lean` re-exports 27 submodules inside
`namespace Papers.arxiv_2402_13163`:

- **Section 1 & Section 5 (Abstract jump operators on partial orders):**
  - `Papers/arxiv_2402_13163/AbstractJump.lean`: abstract jump operators, semilattices without
    maximum, countable upper-directed partial orders without maximum, and the Section 5 cofinal-chain
    refinement.
  - `Papers/arxiv_2402_13163/AlephOneJumpPoset.lean`: Remark 5.1 ($\aleph_1$-sized upper-directed
    partial order without maximum admitting no jump operator).
  - `Papers/arxiv_2402_13163/CodedOrderReduction.lean`: Theorem 5.2 (computable reduction from
    ill-foundedness of countable linear orders to existence of a jump operator on countable partial
    orders without maximum, together with well-founded and ill-founded witnesses).
- **Section 2 (Weihrauch lattice, universal enumerations, compositional product, choice problems):**
  - `Papers/arxiv_2402_13163/Basic.lean`, `Papers/arxiv_2402_13163/DegreeLattice.lean`,
    `Papers/arxiv_2402_13163/Type2Realizers.lean`: Baire reflections, domain restrictions, empty
    problem $\emptyset$, distributive Weihrauch degree lattice, cylinders, join-irreducibility, and
    fractals.
  - `Papers/arxiv_2402_13163/ComputableEnum.lean`, `Papers/arxiv_2402_13163/ContinuousEnum.lean`:
    universal Type-2 computable enumeration $(\Phi_e)_{e \in \mathbb{N}}$ with s-m-n, Kleene
    recursion, and $\Pi^0_2$ domain characterization; universal Type-2 continuous enumeration
    $(\Gamma_p)_{p \in \mathbb{N}^\mathbb{N}}$ with $G_\delta$ domain characterization.
  - `Papers/arxiv_2402_13163/CompositionalProduct.lean`,
    `Papers/arxiv_2402_13163/Totalization.lean`: compositional product $f * g$, iterated
    compositional product $f^{[n]}$, total continuation $\mathsf{T}f$, Proposition 3.8, and the
    non-degree-invariance counterexamples for the Brattka–Gherardi–Marcone jump and totalization.
  - `Papers/arxiv_2402_13163/ZeroWitnessAndDis.lean`,
    `Papers/arxiv_2402_13163/ChoiceFinNat.lean`, `Papers/arxiv_2402_13163/ChoiceCantor.lean`,
    `Papers/arxiv_2402_13163/ChoiceBaireAndLim.lean`: $W_{\Pi^0_2 \to \Pi^0_1}$,
    $\chi_{\Pi^0_2 \to \Pi^0_1}$, $\mathsf{DIS}$, choice problems on $k$, $\mathbb{N}$,
    $2^\mathbb{N}$, and $\mathbb{N}^\mathbb{N}$, Lemma 4.12, and $\lim \equiv_{\mathrm{sW}}
    \widehat{\mathsf{LPO}}$.
- **Section 3 (The tot-jump $\mathsf{tJ}$ and structural properties of $\mathbf{j}$):**
  - `Papers/arxiv_2402_13163/TotJump.lean`: Definition 3.1, Remark 3.2, Theorem 3.3, Theorem 3.4,
    and Remark 3.5.
  - `Papers/arxiv_2402_13163/TotJumpEndomorphism.lean`: Theorem 3.7, non-cylinder corollary to
    Proposition 3.8, and Theorem 4.1.
  - `Papers/arxiv_2402_13163/TotJumpCompProd.lean`: Remark 3.6, Theorem 3.10, Theorem 3.12, and
    Corollary 3.13.
  - `Papers/arxiv_2402_13163/TotJumpOneSided.lean`: Proposition 3.11.
  - `Papers/arxiv_2402_13163/TotJumpLattice.lean`: Lemma 3.14, Theorem 3.15, Corollary 3.16, and
    Proposition 3.19.
  - `Papers/arxiv_2402_13163/TotJumpDensityAndIdeals.lean`: Theorem 3.17, Theorem 3.18, and
    Theorem 4.10.
  - `Papers/arxiv_2402_13163/CoTotalAndDis.lean`: Definition 3.20, Theorem 3.21, Corollary 3.22,
    Theorem 3.23, Corollary 3.24, Proposition 3.25, Corollary 3.26, and Proposition 3.27.
- **Section 4 (Evaluating the tot-jump of concrete problems):**
  - `Papers/arxiv_2402_13163/TotJumpId.lean`, `Papers/arxiv_2402_13163/MonotoneTailProblem.lean`,
    `Papers/arxiv_2402_13163/TotJumpIdIter.lean`: Definition 4.2, Proposition 4.3, Theorem 4.4,
    Theorem 4.5, Theorem 4.6, Theorem 4.7, Corollary 4.8, Corollary 4.9, and Proposition 4.11.
  - `Papers/arxiv_2402_13163/TotJumpChoiceNatCantor.lean`,
    `Papers/arxiv_2402_13163/TotJumpChoiceCantor.lean`,
    `Papers/arxiv_2402_13163/TotJumpLimAndBaire.lean`: Theorem 4.13, Remark 4.14, Theorem 4.15,
    Theorem 4.16, Theorem 4.17, and Theorem 4.18.

## Source-to-Lean Correspondence

| Paper Item | Lean Declarations | Module |
|:--- |:--- |:--- |
| Definition 1.1 (`def:jump`) | `Papers.arxiv_2402_13163.IsJumpOperator`, `Papers.arxiv_2402_13163.JumpPartialOrder` | `Papers/arxiv_2402_13163/AbstractJump.lean` |
| Section 1 / Section 5 semilattice jump | `Papers.arxiv_2402_13163.exists_isJumpOperator_of_semilatticeSup` | `Papers/arxiv_2402_13163/AbstractJump.lean` |
| Section 2 BGM jump non-invariance & $f' \le_{\mathrm{sW}} f * \lim$ | `Papers.arxiv_2402_13163.strongWeihrauchReducible_jump_compProd_lim`, `Papers.arxiv_2402_13163.not_weihrauchReducible_jump_idBaire_jump_constZeroProblem`, `Papers.arxiv_2402_13163.exists_not_weihrauchReducible_compProd_lim_jump` | `Papers/arxiv_2402_13163/CompositionalProduct.lean` |
| Section 2 totalization $\mathsf{T}f$ & non-invariance | `Papers.arxiv_2402_13163.totalize`, `Papers.arxiv_2402_13163.exists_weihrauchEquiv_not_weihrauchEquiv_totalize` | `Papers/arxiv_2402_13163/Totalization.lean` |
| Definition 3.1 (tot-jump $\mathsf{tJ}$) | `Papers.arxiv_2402_13163.totJump`, `Papers.arxiv_2402_13163.totJumpIter` | `Papers/arxiv_2402_13163/TotJump.lean` |
| Remark 3.2 (input-jump variant) | `Papers.arxiv_2402_13163.inputTotJump`, `Papers.arxiv_2402_13163.strongWeihrauchEquiv_inputTotJump_totJump` | `Papers/arxiv_2402_13163/TotJump.lean` |
| Theorem 3.3 ($\max\{\mathsf{T}g : g \le_{\mathrm{W}} f\}$) | `Papers.arxiv_2402_13163.isGreatest_totJump_degree_le`, `Papers.arxiv_2402_13163.isGreatest_totJump_degree_equiv`, `Papers.arxiv_2402_13163.exists_represented_not_weihrauchReducible_totalize_totJump` | `Papers/arxiv_2402_13163/TotJump.lean` |
| Theorem 3.4 (`thm:tot-jump_is_jump`) | `Papers.arxiv_2402_13163.totJumpDegree`, `Papers.arxiv_2402_13163.isJumpOperator_totJumpDegree`, `Papers.arxiv_2402_13163.weihrauchStrictLt_totJump` | `Papers/arxiv_2402_13163/TotJump.lean` |
| Remark 3.5 (strong Weihrauch jump) | `Papers.arxiv_2402_13163.StrongWeihrauchDegreeBaire`, `Papers.arxiv_2402_13163.strongTotJumpDegree`, `Papers.arxiv_2402_13163.isJumpOperator_strongTotJumpDegree` | `Papers/arxiv_2402_13163/TotJump.lean` |
| Remark 3.6 (`rem:no_sigma11_def`) | `Papers.arxiv_2402_13163.IsLightfaceSigma11Rel`, `Papers.arxiv_2402_13163.not_weihrauchStrictLt_choiceBaire_of_isLightfaceSigma11Rel` | `Papers/arxiv_2402_13163/TotJumpCompProd.lean` |
| Theorem 3.7 (`thm:jump_endomorphism`) | `Papers.arxiv_2402_13163.weihrauchReducible_of_weihrauchReducible_totJump`, `Papers.arxiv_2402_13163.weihrauchReducible_totJump_iff`, `Papers.arxiv_2402_13163.totJumpDegreeOrderEmbedding` | `Papers/arxiv_2402_13163/TotJumpEndomorphism.lean` |
| Proposition 3.8 & non-cylinder corollary | `Papers.arxiv_2402_13163.not_isCylinder_totalize_of_strongWeihrauchStrictLt`, `Papers.arxiv_2402_13163.not_isCylinder_totJump` | `Papers/arxiv_2402_13163/Totalization.lean`, `Papers/arxiv_2402_13163/TotJumpEndomorphism.lean` |
| Definition 3.9 ($W_{\Pi^0_2 \to \Pi^0_1}$) | `Papers.arxiv_2402_13163.wPi02Pi01`, `Papers.arxiv_2402_13163.strongWeihrauchReducible_wPi02Pi01_idBaire` | `Papers/arxiv_2402_13163/ZeroWitnessAndDis.lean` |
| Theorem 3.10 (`thm:jump=w*f*w`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_right`, `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_left` | `Papers/arxiv_2402_13163/TotJumpCompProd.lean` |
| Proposition 3.11 (`prop:both_w_necessary`) | `Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_totalize_wPi02Pi01_compProd`, `Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_totalize_compProd_wPi02Pi01`, `Papers.arxiv_2402_13163.exists_not_weihrauchReducible_totJump_one_sided_compProd_wPi02Pi01` | `Papers/arxiv_2402_13163/TotJumpOneSided.lean` |
| Theorem 3.12 (`thm:totjump=totalization`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_of_index_maps` | `Papers/arxiv_2402_13163/TotJumpCompProd.lean` |
| Corollary 3.13 (`thm:jump=tot`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_of_total_simulation` | `Papers/arxiv_2402_13163/TotJumpCompProd.lean` |
| Lemma 3.14 (`lem:fractal`) | `Papers.arxiv_2402_13163.exists_totJump_fractal_pair`, `Papers.arxiv_2402_13163.isBaireFractal_totJump_iff`, `Papers.arxiv_2402_13163.not_isBaireFractal_totJump` | `Papers/arxiv_2402_13163/TotJumpLattice.lean` |
| Theorem 3.15 (`thm:total_and_join_irreducible`) | `Papers.arxiv_2402_13163.isJoinIrreducibleProblem_totJump`, `Papers.arxiv_2402_13163.isJoinIrreducibleDegree_totJumpDegree` | `Papers/arxiv_2402_13163/TotJumpLattice.lean` |
| Corollary 3.16 | `Papers.arxiv_2402_13163.weihrauchStrictLt_coprod_totJump_iff`, `Papers.arxiv_2402_13163.totJumpDegree_sup_lt_iff`, `Papers.arxiv_2402_13163.totJumpDegree_sup_eq_iff` | `Papers/arxiv_2402_13163/TotJumpLattice.lean` |
| Theorem 3.17 (`thm:no_min_jumps`) | `Papers.arxiv_2402_13163.exists_weihrauchStrictLt_between_self_totJump`, `Papers.arxiv_2402_13163.exists_lt_between_self_totJumpDegree` | `Papers/arxiv_2402_13163/TotJumpDensityAndIdeals.lean` |
| Theorem 3.18 | `Papers.arxiv_2402_13163.exists_nonempty_interval_totJump_disjoint_range`, `Papers.arxiv_2402_13163.exists_nonempty_interval_totJumpDegree_disjoint_range` | `Papers/arxiv_2402_13163/TotJumpDensityAndIdeals.lean` |
| Proposition 3.19 (`thm:tj-meet`) | `Papers.arxiv_2402_13163.weihrauchReducible_totJump_meet_meet_totJump`, `Papers.arxiv_2402_13163.exists_weihrauchStrictLt_totJump_meet`, `Papers.arxiv_2402_13163.exists_lt_totJumpDegree_inf` | `Papers/arxiv_2402_13163/TotJumpLattice.lean` |
| Definition 3.20 (co-totality) | `Papers.arxiv_2402_13163.IsCoTotal`, `Papers.arxiv_2402_13163.IsBaireCoTotal`, `Papers.arxiv_2402_13163.exists_isBaireCoTotal_not_isCoTotal` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Theorem 3.21 (`thm:dis_x_g`) | `Papers.arxiv_2402_13163.isBaireCoTotal_iff_forall_weihrauchReducible_totJump`, `Papers.arxiv_2402_13163.isBaireCoTotal_iff_degree_le_totJumpDegree` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Corollary 3.22 | `Papers.arxiv_2402_13163.IsBaireCoTotal.degree_notMem_range_totJumpDegree` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Theorem 3.23 (`thm:product_dis`) | `Papers.arxiv_2402_13163.weihrauchReducible_of_disProblem_prod_weihrauchReducible_totJump`, `Papers.arxiv_2402_13163.isBaireCoTotal_of_disProblem_prod_weihrauchReducible` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Corollary 3.24 | `Papers.arxiv_2402_13163.not_weihrauchEquiv_totJump_of_disProblem_prod_weihrauchReducible` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Proposition 3.25 | `Papers.arxiv_2402_13163.isBaireCoTotal_choiceNat`, `Papers.arxiv_2402_13163.isBaireCoTotal_choiceCantor` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Corollary 3.26 | `Papers.arxiv_2402_13163.not_weihrauchEquiv_choiceNat_totJump`, `Papers.arxiv_2402_13163.not_weihrauchEquiv_choiceCantor_totJump`, `Papers.arxiv_2402_13163.choiceNat_degree_notMem_range_totJumpDegree`, `Papers.arxiv_2402_13163.choiceCantor_degree_notMem_range_totJumpDegree` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Proposition 3.27 | `Papers.arxiv_2402_13163.not_isBaireCoTotal_disProblem`, `Papers.arxiv_2402_13163.not_isCoTotal_disProblem`, `Papers.arxiv_2402_13163.isJoinIrreducibleProblem_disProblem` | `Papers/arxiv_2402_13163/CoTotalAndDis.lean` |
| Theorem 4.1 (`thm:tot_jump_empty`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_emptyProblem`, `Papers.arxiv_2402_13163.totJumpDegree_bot`, `Papers.arxiv_2402_13163.weihrauchReducible_totJump_idBaire_iff` | `Papers/arxiv_2402_13163/TotJumpEndomorphism.lean` |
| Definition 4.2 ($\chi_{\Pi^0_2 \to \Pi^0_1}$) | `Papers.arxiv_2402_13163.chiPi02Pi01`, `Papers.arxiv_2402_13163.isFiniteSierpinski`, `Papers.arxiv_2402_13163.strongWeihrauchEquiv_chiPi02Pi01_isFiniteSierpinski` | `Papers/arxiv_2402_13163/ZeroWitnessAndDis.lean` |
| Proposition 4.3 (`prop:tw_equiv_chi`) | `Papers.arxiv_2402_13163.weihrauchEquiv_chiPi02Pi01_totalize_wPi02Pi01` | `Papers/arxiv_2402_13163/ZeroWitnessAndDis.lean` |
| Theorem 4.4 (`thm:tj(id)`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_idBaire_chiPi02Pi01`, `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_idBaire_isFiniteSierpinski` | `Papers/arxiv_2402_13163/TotJumpId.lean` |
| Theorem 4.5 (iterated jumps $\mathsf{tJ}^{(n)}(\mathrm{id})$) | `Papers.arxiv_2402_13163.monotoneTailProblem`, `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_monotoneTailProblem`, `Papers.arxiv_2402_13163.weihrauchEquiv_totJumpIter_idBaire_monotoneTailProblem` | `Papers/arxiv_2402_13163/MonotoneTailProblem.lean`, `Papers/arxiv_2402_13163/TotJumpIdIter.lean` |
| Theorem 4.6 (`thm:nothing_below_tj(id)`) | `Papers.arxiv_2402_13163.not_weihrauchEquiv_totJump_of_lt_totJump_idBaire_of_computable_dom` | `Papers/arxiv_2402_13163/TotJumpId.lean` |
| Theorem 4.7 (`thm:lpo_tj(id)`) | `Papers.arxiv_2402_13163.weihrauchStrictLt_lpoProblem_totJump_idBaire`, `Papers.arxiv_2402_13163.weihrauchEquiv_parallelize_totJump_idBaire_lim`, `Papers.arxiv_2402_13163.weihrauchStrictLt_totJump_idBaire_parallelize` | `Papers/arxiv_2402_13163/TotJumpId.lean` |
| Corollary 4.8 | `Papers.arxiv_2402_13163.not_weihrauchEquiv_disProblem_totJump`, `Papers.arxiv_2402_13163.not_weihrauchEquiv_lpoProblem_totJump`, `Papers.arxiv_2402_13163.disProblem_and_lpoProblem_degree_notMem_range_totJumpDegree` | `Papers/arxiv_2402_13163/TotJumpId.lean` |
| Corollary 4.9 (`thm:j_not_onto_total_join-irred`) | `Papers.arxiv_2402_13163.exists_total_not_isBaireCoTotal_joinIrreducible_notMem_range_totJump` | `Papers/arxiv_2402_13163/TotJumpId.lean` |
| Theorem 4.10 (`thm:f_incomp_tj(id)`) | `Papers.arxiv_2402_13163.exists_weihrauchStrictLt_and_not_weihrauchReducible_totJump`, `Papers.arxiv_2402_13163.exists_lt_and_not_totJumpDegree_le` | `Papers/arxiv_2402_13163/TotJumpDensityAndIdeals.lean` |
| Proposition 4.11 (`prop:tj(id)_vs_tcn`) | `Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_idBaire_totalChoiceNat`, `Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_idBaire_choiceNat`, `Papers.arxiv_2402_13163.not_weihrauchReducible_choiceNat_totJump_idBaire` | `Papers/arxiv_2402_13163/TotJumpId.lean` |
| Lemma 4.12 (`lem:tcn_fractal`) | `Papers.arxiv_2402_13163.isBaireFractal_totalChoiceNat`, `Papers.arxiv_2402_13163.isBaireFractal_choiceNat` | `Papers/arxiv_2402_13163/ChoiceFinNat.lean` |
| Theorem 4.13 (`thm:tcn_notin_ran(j)`) | `Papers.arxiv_2402_13163.not_weihrauchEquiv_totalChoiceNat_totJump`, `Papers.arxiv_2402_13163.totalChoiceNat_degree_notMem_range_totJumpDegree`, `Papers.arxiv_2402_13163.weihrauchStrictLt_totalChoiceNat_totJump_choiceNat` | `Papers/arxiv_2402_13163/TotJumpChoiceNatCantor.lean` |
| Remark 4.14 ($\mathsf{TC}_{\mathbb{N}}$ not Baire co-total) | `Papers.arxiv_2402_13163.not_isBaireCoTotal_totalChoiceNat`, `Papers.arxiv_2402_13163.weihrauchStrictLt_choiceNat_totalChoiceNat` | `Papers/arxiv_2402_13163/TotJumpChoiceNatCantor.lean` |
| Theorem 4.15 (`thm:tot_jump_cn`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_choiceNat_totalize_prod_wPi02Pi01` | `Papers/arxiv_2402_13163/TotJumpChoiceNatCantor.lean` |
| Theorem 4.16 (`thm:tot_jump_wkl`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_choiceCantor_totalize_prod_wPi02Pi01` | `Papers/arxiv_2402_13163/TotJumpChoiceCantor.lean` |
| Theorem 4.17 (`thm:tj(lim)`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_compProdIter_lim_totalize`, `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_lim_totalize` | `Papers/arxiv_2402_13163/TotJumpLimAndBaire.lean` |
| Theorem 4.18 (`thm:tj(baire)`) | `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_uniqueChoiceBaire_totalize`, `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_choiceBaire_totalChoiceBaire` | `Papers/arxiv_2402_13163/TotJumpLimAndBaire.lean` |
| Section 5 countable upper-directed jump & formalization note | `Papers.arxiv_2402_13163.exists_isJumpOperator_of_strictMono_cofinal`, `Papers.arxiv_2402_13163.exists_strictMono_cofinal_of_countable_isDirected`, `Papers.arxiv_2402_13163.exists_isJumpOperator_of_countable_isDirected`, `Papers.arxiv_2402_13163.exists_bijective_least_gt_step_not_cofinal` | `Papers/arxiv_2402_13163/AbstractJump.lean` |
| Remark 5.1 ($\aleph_1$ upper-directed poset without jump) | `Papers.arxiv_2402_13163.AlephOneDirectedPoset`, `Papers.arxiv_2402_13163.not_exists_isJumpOperator_alephOneDirectedPoset`, `Papers.arxiv_2402_13163.exists_aleph_one_isDirected_noMaxOrder_not_exists_isJumpOperator` | `Papers/arxiv_2402_13163/AlephOneJumpPoset.lean` |
| Theorem 5.2 ($\Sigma^1_1$-completeness reduction $F : \mathrm{LO} \to \mathrm{PO}_0$) | `Papers.arxiv_2402_13163.jumpTestCodeMap`, `Papers.arxiv_2402_13163.isType2Computable_jumpTestCodeMap`, `Papers.arxiv_2402_13163.isCodedNoMaxPartialOrder_jumpTestCodeMap`, `Papers.arxiv_2402_13163.not_wellFounded_iff_exists_isJumpOperator_jumpTestCodeMap`, `Papers.arxiv_2402_13163.wellFounded_ltOfCode_natLeCode`, `Papers.arxiv_2402_13163.not_wellFounded_ltOfCode_natGeCode` | `Papers/arxiv_2402_13163/CodedOrderReduction.lean` |

Section 6 of the paper records open research problems (`Open Question 6.1`–`Open Question 6.4`),
which state unsolved questions rather than proved claims. Proof-level refinements are documented in
`## Formalization Notes`.
