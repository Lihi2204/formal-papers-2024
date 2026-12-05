# Two Colored Diagrams for Central Configurations of the Planar Five-Vortex Problem

## Formalization Notes

All core definitions, coloring rules, sub-diagram constraints, and the exhaustive 31-diagram
classification of Xiang Yu and Shuqiang Zhu, *Two Colored Diagrams for Central Configurations of
the Planar Five-vortex Problem* (`arXiv:2411.09715`), hold unconditionally as used in the proofs.
The following typographical repair, explicit hypothesis clarifications, and subsequence-extraction
refinements were recorded during formalization:

1. **Proposition 4.1 (`finiteness_of_5-VCC-Diagram_by_hand_arxiv.tex:467`)**:
   - **Printed formula**: $\overline{\Lambda} z_{12} w_{12} \sim \frac{1}{\Gamma_1 + \Gamma_2}$.
   - **Mathematical issue**: From the pairwise $w$-difference equation
     $\overline{\Lambda} w_{12} = (\Gamma_1 + \Gamma_2) W_{12} + \sum_{j \notin \{1, 2\}} \Gamma_j
     (W_{j2} - W_{j1})$ and the reciprocal constraint $W_{12} z_{12} = 1$, multiplying by $z_{12}$
     yields $\overline{\Lambda} z_{12} w_{12} = (\Gamma_1 + \Gamma_2) + \sum_{j \notin \{1, 2\}}
     \Gamma_j (W_{j2} - W_{j1}) z_{12} \to \Gamma_1 + \Gamma_2$ rather than
     $\frac{1}{\Gamma_1 + \Gamma_2}$ (the reciprocal $\frac{1}{\Gamma_1 + \Gamma_2}$ is instead the
     asymptotic value of $\Lambda Z_{12} W_{12} = (\overline{\Lambda} z_{12} w_{12})^{-1}$). On
     Roberts' explicit rational five-vortex continuum with $\Gamma = (2, 2, -1, 2, 2)$ and
     $\Lambda = 1$, vertices $1$ and $2$ satisfy all hypotheses of Proposition 4.1 with
     $\Gamma_1 + \Gamma_2 = 4$ and $\overline{\Lambda} z_{12} w_{12} = 4 \neq \frac{1}{4}$.
   - **Formal counterexample (proved under standard Lean axioms)**:
     `Papers.arxiv_2411_09715.not_prp_sumT12_reciprocal_literal`
     (`Papers/arxiv_2411_09715/RobertsContinuum.lean`).
   - **Amended theorem (proved under standard Lean axioms)**:
     `Papers.arxiv_2411_09715.SingularSequence.prp_sumT12`
     (`Papers/arxiv_2411_09715/SubdiagramConstraints.lean`), proving $\Gamma_1 + \Gamma_2 \neq 0$,
     $\overline{\Lambda} z_{12} w_{12} \sim \Gamma_1 + \Gamma_2$, and absence of a $z$-stroke
     between the two vertices. Every downstream use of Proposition 4.1 in the paper (Corollary 4.2,
     Propositions 4.5–4.6, and Section 5) uses only $\Gamma_1 + \Gamma_2 \neq 0$ and absence of a
     $z$-stroke, and therefore holds without change.

2. **Corollary 4.2 (`finiteness_of_5-VCC-Diagram_by_hand_arxiv.tex:471–485`) — explicit Rule III and nonzero-vorticity hypotheses**:
   - The proof of Corollary 4.2 invokes Rule III to deduce
     $\Gamma_1 z_1 + \Gamma_2 z_2 \prec \epsilon^{-2}$, which requires either that $\{1, 2\}$ is an
     isolated component of the $z$-diagram or that $1$ and $2$ are the only two $z$-circled
     vertices in the diagram, together with the paper's standing nonzero-vorticity convention
     ($\forall i, \Gamma_i \neq 0$, likewise made explicit in Corollary 4.4
     `SingularSequence.cor_L_and_Gamma`).
   - Both variants are formalized explicitly in `Papers/arxiv_2411_09715/SubdiagramConstraints.lean`:
     `Papers.arxiv_2411_09715.SingularSequence.cor_sumT12` (assuming `{u, v}` is an isolated
     component of the $z$-diagram) and
     `Papers.arxiv_2411_09715.SingularSequence.cor_sumT12_only_two` (assuming `u` and `v` are the
     only two $z$-circled vertices in the diagram).

3. **Propositions 4.7, 4.9, and 4.10 (`finiteness_of_5-VCC-Diagram_by_hand_arxiv.tex:637–755`) — subsequence-extraction refinement**:
   - In the source proofs of Propositions 4.7, 4.9, and 4.10, a contradiction is derived from the
     assumption that $1 \prec z_{k1}$ (or $1 \prec w_{k1}$) for every external vertex $k$. For a
     general complex sequence $f$, negating $1 \prec f$ yields $\neg(1 \prec f)$ on the given
     singular sequence, which guarantees boundedness $f \circ \varphi \preceq 1$ along an extracted
     strictly monotone subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ (via
     `exists_subseq_asympPrecEq_constOne_of_not_asympPrec`), rather than uniform boundedness
     $f \preceq 1$ on the unextracted sequence.
   - Accordingly, in `Papers/arxiv_2411_09715/PolygonConstraints.lean`:
     - **Proposition 4.7** (`SingularSequence.prp_triangle`) proves that there exist an external
       vertex $k \notin \{u, v, w\}$ with $\neg(1 \prec z_{ku})$ and a strictly monotone
       subsequence $\varphi$ with $z_{ku} \circ \varphi \preceq 1$, together with
       `SingularSequence.prp_triangle_uncircled_rest_false` for the Section 5 exclusion.
     - **Proposition 4.9** (`SingularSequence.prp_dumbbell`) strengthens the conclusion to a
       $z$-only obstruction, proving that there exist $k \notin \{u_1, v_1, u_2, v_2\}$ with
       $\neg(1 \prec z_{k u_1}) \lor \neg(1 \prec z_{k u_2})$ and a strictly monotone subsequence
       $\varphi$ with $z_{k u_1} \circ \varphi \preceq 1$ or $z_{k u_2} \circ \varphi \preceq 1$,
       together with `SingularSequence.prp_dumbbell_five_false` for the $N = 5$ exclusion.
     - **Proposition 4.10** (`SingularSequence.prp_quadrilateral`) is proved coordinate-freely via
       the subset virial identity (avoiding Gröbner-basis elimination) and proves that there exist
       $k \notin \{v_1, v_2, v_3, v_4\}$ with $\neg(1 \prec w_{k v_1})$ and a strictly monotone
       subsequence $\varphi$ with $w_{k v_1} \circ \varphi \preceq 1$, together with
       `SingularSequence.prp_quadrilateral_uncircled_rest_false` for the Section 5 exclusion.

## Source & Attribution

- **Title**: *Two Colored Diagrams for Central Configurations of the Planar Five-vortex Problem*
- **Author(s)**: Xiang Yu, Shuqiang Zhu
- **Copyright**: Copyright © 2024 Xiang Yu, Shuqiang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09715 (`arXiv:2411.09715v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, self-contained Lean 4 formalization of `arXiv:2411.09715`
under namespace `Papers.arxiv_2411_09715`. All definitions, lemmas, propositions, corollaries,
coloring rules, explicit candidate diagrams, impossibility proofs, and the main 31-diagram
classification theorem are proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, zero `native_decide`,
and zero external assumptions.

The planar point-vortex velocity carrier `vortexVelocity` is explicitly bridged to
`TauCeti.PDE.kirchhoffVelocity` via `I_mul_vortexVelocity_eq_two_pi_smul_kirchhoffVelocity`
(`BasicNotations.lean`), and the algebraic elimination step (Lemma 3.4) is proved directly from
Mathlib's Chevalley constructibility theorem (`PrimeSpectrum.isConstructible_comap_image`) and
weak Nullstellensatz (`MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal`). Proposition 4.10
(the isolated fully-stroked quadrilateral constraint, proved in the source paper via Gröbner-basis
elimination) is proved coordinate-freely via the subset virial identity in
`SingularSequence.not_forall_constOne_prec_of_isolated_fullyStroked` (`PolygonConstraints.lean`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_09715.lean` | Umbrella module exporting the full formalization |
| `Papers/arxiv_2411_09715/BasicNotations.lean` | Section 2 & Section 3.1: `vortexVelocity` (bridged to `TauCeti.PDE.kirchhoffVelocity` via `I_mul_vortexVelocity_eq_two_pi_smul_kirchhoffVelocity`), Definitions 2.1–2.4, O'Neil's stationary classification (`isStationaryConfig_iff_four_classes`), Definitions 3.1–3.2, extended polynomial system (6) (`IsExtendedSolution`, `IsComplexNormalizedCC`, `IsRealNormalizedCC`, `IsMaxNormComplexCC`), linear-momentum and subset virial identities |
| `Papers/arxiv_2411_09715/SingularSequences.lean` | Section 3.2 & Section 3.3 (carriers): Definition 3.3 (`SingularSequence`), sequential compactness extraction (`exists_singularSequence_of_unbounded`), Lemma 3.4 (`elimination_theory_lemma`), asymptotic relations (`AsympSim`, `AsympPrec`, `AsympPrecEq`, `AsympApprox`), and `TwoColoredDiagram` |
| `Papers/arxiv_2411_09715/DiagramRules.lean` | Section 3.3 (estimates & rules): Proposition 3.5 (`estimate_bounds`..`estimate_zwEdge`), Remark 3.6 (`maximalZStroke_iff_maximalZEdge`, `not_maximalZStroke_of_isZWEdge`), and Coloring Rules I–VI |
| `Papers/arxiv_2411_09715/RobertsContinuum.lean` | Explicit rational parameterization of Roberts' five-vortex continuum (`robertsSingularSequence`) and formal counterexample `not_prp_sumT12_reciprocal_literal` to the Proposition 4.1 reciprocal typo |
| `Papers/arxiv_2411_09715/SubdiagramConstraints.lean` | Section 4 (part 1): Proposition 4.1 (`SingularSequence.prp_sumT12`), Corollary 4.2 (`cor_sumT12`, `cor_sumT12_only_two`), Proposition 4.3 (`prp_LI`), Corollary 4.4 (`cor_L_and_Gamma`), Proposition 4.5 (`prp_isolate_z12`), and Proposition 4.6 (`prp_isolate_z123`) |
| `Papers/arxiv_2411_09715/PolygonConstraints.lean` | Section 4 (part 2): master virial obstruction (`not_forall_constOne_prec_of_isolated_fullyStroked`), Proposition 4.7 (`prp_triangle`), Proposition 4.8 (`prp_triangle2`), Proposition 4.9 (`prp_dumbbell`, `prp_dumbbell_five_false`), Proposition 4.10 (`prp_quadrilateral`), and `isolated_zTriangle_two_circles_sum_ne_zero` |
| `Papers/arxiv_2411_09715/DiagramAdmissibility.lean` | Section 5 symmetries & soundness: `SingularSequence.permute`, `DiagramIso` (`diagramIso_equivalence`), maximal bicolored degree $C$ (`maxBicoloredStrokes`), `AdmissibleFiveVortexDiagram`, and `SingularSequence.admissible_five_vortex_diagram` |
| `Papers/arxiv_2411_09715/FiveVortexDiagrams.lean` | Sections 5 & 6 classification: all 39 explicit candidate diagrams (`figC0_1`..`figC8_2`), impossibility of all 8 excluded diagrams (`not_realizable_of_mem_eightExcludedDiagrams`), Roberts realizability (`robertsSingularSequence_diagramIso_figC2_2`), pairwise non-isomorphism (`thirtyOnePossibleDiagrams_pairwise_not_iso`), per-$C$ counts (`thirtyOnePossibleDiagrams_count_by_C`), and `five_vortex_singular_sequence_diagram_classification` |

## Source-to-Lean Declaration Map

| Paper Item (`.tex` location) | Lean Declaration(s) |
|:--- |:--- |
| Definition 2.1 (lines 149–159) | `subsetVorticity`, `totalVorticity`, `subsetAngularMomentum`, `totalAngularMomentum` |
| Definition 2.2 (lines 164–169) | `IsStationaryConfig` |
| Definition 2.3 (lines 184–191) & O'Neil's classification | `IsEquilibriumConfig`, `IsRigidlyTranslatingConfig`, `IsRelativeEquilibriumConfig`, `IsCollapseConfig`, `isStationaryConfig_iff_four_classes` |
| Definition 2.4 (lines 213–219) | `ConfigEquiv`, `equivalence_configEquiv`, `IsTranslationNormalized`, `IsRotationNormalized`, `IsDilationNormalized`, `IsNormalizedConfig` |
| Definition 3.1 (lines 243–245) | `IsCentralConfig`, `isCentralConfig_iff` |
| Definition 3.2 (lines 293–297) | `ExtendedConfig`, `IsExtendedSolution`, `IsComplexNormalizedCC`, `IsRealNormalizedCC`, `IsRealNormalizedCC.isCentralConfig` |
| Definition 3.3 (Singular sequence, lines 330–334) | `SingularSequence`, `exists_singularSequence_of_unbounded` |
| Lemma 3.4 (lines 337–341) | `elimination_theory_lemma` |
| Proposition 3.5 (lines 390–402) | `SingularSequence.estimate_bounds`, `estimate_zStroke`, `estimate_maximalZStroke`, `estimate_zEdge`, `estimate_zwEdge` |
| Remark 3.6 (lines 404–406) | `SingularSequence.maximalZStroke_iff_maximalZEdge`, `not_maximalZStroke_of_isZWEdge` |
| Coloring Rules I–VI (lines 409–452) | `SingularSequence.rule_I_circle_has_stroke`, `rule_I_stroke_end`, `rule_I_exists_stroke`, `rule_II`, `rule_III_lim`, `rule_III`, `rule_IV`, `rule_V`, `rule_VI` |
| Proposition 4.1 (lines 466–468) | `SingularSequence.prp_sumT12` (repaired) & `not_prp_sumT12_reciprocal_literal` (refutation of typo) |
| Corollary 4.2 (lines 471–485) | `SingularSequence.cor_sumT12`, `cor_sumT12_only_two` |
| Proposition 4.3 (lines 497–503) | `SingularSequence.prp_LI` |
| Corollary 4.4 (lines 508–537) | `SingularSequence.cor_L_and_Gamma` |
| Proposition 4.5 (lines 544–586) | `SingularSequence.prp_isolate_z12` |
| Proposition 4.6 (lines 591–630) | `SingularSequence.prp_isolate_z123` |
| Proposition 4.7 (lines 637–660) | `SingularSequence.prp_triangle`, `prp_triangle_uncircled_rest_false` |
| Proposition 4.8 (lines 665–679) | `SingularSequence.prp_triangle2` |
| Proposition 4.9 (lines 692–719) | `SingularSequence.prp_dumbbell`, `prp_dumbbell_five_false` |
| Proposition 4.10 (lines 722–755) | `SingularSequence.prp_quadrilateral`, `prp_quadrilateral_uncircled_rest_false` |
| Section 5 & Section 6 Classification (lines 768–1377) | `eightExcludedDiagrams`, `nineList1Diagrams`, `twentyTwoList2Diagrams`, `thirtyOnePossibleDiagrams`, `not_realizable_of_mem_eightExcludedDiagrams`, `robertsSingularSequence_diagramIso_figC2_2`, `thirtyOnePossibleDiagrams_pairwise_not_iso`, `thirtyOnePossibleDiagrams_count_by_C`, `five_vortex_singular_sequence_diagram_classification`, `five_vortex_diagram_in_list1_or_list2` |

## Refuted Key Results

- **Proposition 4.1 printed reciprocal formula (`finiteness_of_5-VCC-Diagram_by_hand_arxiv.tex:467`)**:
  The displayed asymptotic equivalence in Proposition 4.1 is printed with a typographical reciprocal
  as $\overline{\Lambda} z_{12} w_{12} \sim \frac{1}{\Gamma_1 + \Gamma_2}$ instead of
  $\overline{\Lambda} z_{12} w_{12} \sim \Gamma_1 + \Gamma_2$ (equivalently,
  $\Lambda Z_{12} W_{12} \sim \frac{1}{\Gamma_1 + \Gamma_2}$). We formally refute the literal
  reciprocal formula under standard Lean axioms in
  `Papers.arxiv_2411_09715.not_prp_sumT12_reciprocal_literal` using Roberts' explicit rational
  five-vortex singular sequence `robertsSingularSequence`
  ($\Gamma = (2, 2, -1, 2, 2)$, $\Lambda = 1$, where $\overline{\Lambda} z_{12} w_{12} = 4 =
  \Gamma_1 + \Gamma_2 \neq \frac{1}{4}$), and prove the amended Proposition 4.1 in
  `Papers.arxiv_2411_09715.SingularSequence.prp_sumT12`. All subsequent arguments in the paper
  rely only on $\Gamma_1 + \Gamma_2 \neq 0$ and the absence of a $z$-stroke, and remain completely
  unaffected (see [Formalization Notes](#formalization-notes)).
