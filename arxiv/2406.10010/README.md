# Consistent Update Synthesis via Privatized Beliefs (`arXiv:2406.10010v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Consistent Update Synthesis via Privatized Beliefs* by Thomas Schlögl,
Roman Kuznets, and Giorgio Cignarale (`arXiv:2406.10010v1`, 2024).

## Formalization Notes

The notes below record a statement discrepancy observed while formalizing Thomas Schlögl, Roman
Kuznets, and Giorgio Cignarale, *Consistent Update Synthesis via Privatized Beliefs*
(`arXiv:2406.10010v1`, `main.tex`).

### 1. Corollary `\label{cor:weakly_privat_via_wacc}` (`main.tex`, lines 1995–2003, `arXiv:2406.10010v1`)

- **Compiled source text**:
  > **Corollary (Weakly privatized alternative).** A pointed Kripke frame $(\mathcal{F}, w)$ is
  > privatized w.r.t. $\varphi$ iff for any root path $\sigma \in \mathsf{rootp}(\varphi)$,
  > $$(\forall s \in C_{\mathcal{F}, w}^{\mathsf{agseq}(\sigma)})\ \bigl|\mathsf{agseq}(\mathsf{wacc}(s, \mathcal{F}, w))\bigr| = 1.$$
  > *Proof.* Follows from Defs. `\ref{def:agseq}`, `\ref{def:weakly_privatized}` and `\ref{def:wacc}`.

- **Note**:
  Immediately following Corollary `\label{cor:privat_via_wacc}` (*Privatized alternative*, lines
  1985–1993), which characterizes full privatization by requiring both
  $C_{\mathcal{F}, w}^{\mathsf{agseq}(\sigma)} \ne \varnothing$ and the singleton walk-accessibility
  condition, Corollary `\label{cor:weakly_privat_via_wacc}` drops the nonemptiness condition
  $C_{\mathcal{F}, w}^{\mathsf{agseq}(\sigma)} \ne \varnothing$ in order to characterize *weak*
  privatization, as reflected in its title (*Weakly privatized
  alternative*), label (`cor:weakly_privat_via_wacc`), and proof reference to
  `\ref{def:weakly_privatized}`. In line 1996, however, the body text repeats "is privatized"
  instead of "is weakly privatized".

  Under the literal wording "is privatized", the equivalence does not hold whenever a root-path
  cluster $C_{\mathcal{F}, w}^{\mathsf{agseq}(\sigma)}$ is empty: the universal quantification over
  $s \in C_{\mathcal{F}, w}^{\mathsf{agseq}(\sigma)}$ holds vacuously (so the frame is weakly
  privatized), whereas full privatization requires every root-path
  cluster $C_{\mathcal{F}, w}^{\mathsf{agseq}(\sigma)}$ to be nonempty.

- **Lean counterexample to the literal wording**:
  `Papers.arxiv_2406_10010.cor_weakly_privat_via_wacc_literal_counterexample` in
  `Papers/arxiv_2406_10010/Examples.lean` constructs a concrete pointed Kripke frame on the world
  set $\mathbb{Z}$ with two agents `Fin 2`, empty accessibility relations (`counterexRel`), and the
  DBI-normal formula $\varphi = B_0 p$ (`counterexFormula`), proving that the pointed frame is
  weakly privatized (`counterex_isWeaklyPrivatized`) and satisfies
  $|\mathsf{agseq}(\mathsf{wacc}(s, \mathcal{F}, 0))| = 1$ for every $\sigma \in \mathsf{rootp}(\varphi)$
  and $s \in C_{\mathcal{F}, 0}^{\mathsf{agseq}(\sigma)}$ (`counterex_walkAcc_cond`), while failing
  `IsPrivatized` (`counterex_not_isPrivatized`).

- **Amended Lean statement**:
  `Papers.arxiv_2406_10010.isWeaklyPrivatized_iff_walkAcc` (along with
  `isWeaklyPrivatized_iff_walkAcc_subsingleton` and `isWeaklyPrivatized_iff_walkAcc_ncard`) in
  `Papers/arxiv_2406_10010/Privatization.lean` proves the intended equivalence for
  `IsWeaklyPrivatized`. Full privatization remains characterized by
  `Papers.arxiv_2406_10010.isPrivatized_iff_walkAcc`.

## Source & Attribution

- **Title**: *Consistent Update Synthesis via Privatized Beliefs*
- **Author(s)**: Thomas Schlögl, Roman Kuznets, Giorgio Cignarale
- **Copyright**: Copyright © 2024 Thomas Schlögl, Roman Kuznets, Giorgio Cignarale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10010 (`arXiv:2406.10010v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, intermediate lemmas, theorems, corollaries, and concrete examples in
`arXiv:2406.10010v1` are formalized inside `namespace Papers.arxiv_2406_10010` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
or unproved conjecture hypotheses.

Multimodal epistemic syntax, Kripke semantics, pointed (group) bisimulations, action-model
bisimulations, Kripke model isomorphisms, and standard product updates
$\mathcal{M} \otimes \mathcal{U}$ are stated on the shared `MultiModal` carriers in
`PaperLib.Logic.NeighborhoodModal.{Syntax,Semantics,Bisimulation,ActionModel}`.

For one corollary in Section 4 (`\label{cor:weakly_privat_via_wacc}`, lines 1995–2000 of
`main.tex`), the prose writes "is privatized" where the heading,
label, omitted cluster-nonemptiness condition, and proof reference indicate "is weakly privatized";
`Papers/arxiv_2406_10010/Privatization.lean` proves the intended characterization for weak
privatization (`isWeaklyPrivatized_iff_walkAcc`), while `Papers/arxiv_2406_10010/Examples.lean`
provides a compiling counterexample (`cor_weakly_privat_via_wacc_literal_counterexample`) to the
literal wording. Details are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Topic | Source Labels (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Core definitions across Sections 2–4 | `def:target`, `def:pointed_update`, `def:goal_formula`, `def:synth_am1`, `def:independent`, `def:am_idempotent`, `def:Synthtree`–`def:wacc` | `Papers/arxiv_2406_10010/Defs.lean` | `targetAgents`, `IsK45Frame`, `PointedUpdateWorld`, `pointedUpdateFrame`, `IsPropositional`, `IsDBIGoalFormula`, `IsDBINormal`, `DBIView`, `SynthEvent`, `synthActionRel`, `synthActionPre`, `HasTopShape`, `IsIndependent`, `IsIdempotentAction`, `ModalTreeNode`, `ModalTreeEdge`, `rootPaths`, `rootWalksNsr`, `cluster`, `IsPrivatized`, `IsWeaklyPrivatized`, `walkAcc` |
| Section 2 & Section 3 preliminaries | `bisme`, `th:sameupdates`, `th:updatepreserve`, $\mathcal{K}45$ normalization, `lem:Gbisimgoal`, `lem:prop_upd_stay` | `Papers/arxiv_2406_10010/Preliminaries.lean` | `bisme_all`, `bisme_group`, `pointedUpdate_bisimilarBetween_prodUpdate`, `pointedUpdate_satisfies_iff_prodUpdate`, `prodUpdate_bisimilarBetween`, `prodUpdate_groupBisimilarBetween`, `pointedUpdate_bisimilarBetween`, `pointedUpdate_groupBisimilarBetween`, `exists_k45_normal_form`, `GroupBisimilarBetween.satisfies_of_isDBIGoalFormula`, `pointedUpdate_satisfies_iff_of_isPropositional` |
| Synthesized action-model transitions | `def:synth_am1`, `def:independent` | `Papers/arxiv_2406_10010/SynthModel.lean` | `synthNext`, `mem_synthActionRel_iff`, `synthNext_unique`, `synthWalkEnd`, `relWalk_synthActionRel_iff`, `hasTopShape_iff_synthWalkEnd`, `hasTopShape_box_iff` |
| Submodel bisimilarities & syntactic trees | `def:synth_am1`, `def:Synthtree`–`def:agseq` | `Papers/arxiv_2406_10010/SynthTrees.lean` | `synthAction_sink_bisimilar`, `synthAction_boxSub_groupBisimilar`, `synthAction_boxAnd_groupBisimilar`, `synthAction_and_left_groupBisimilar`, `synthAction_and_right_groupBisimilar`, `mem_synthActionRel_node_node_iff`, `isNsrSeq_agSeq_of_mem_rootPaths` |
| Section 3: Consistent DBI update synthesis | `thm:update_synth_succ`, `thm:minimalityr`, `cor:minim`, `thm:minimality`, `thm:synth_ac_idempotent` | `Papers/arxiv_2406_10010/MainTheorems.lean` | `synthActionPre_root_satisfies`, `pointedUpdate_synth_satisfies`, `update_synth_success`, `topShape_satisfies_iff`, `update_synth_minimality`, `minimality_cor_not_mem_targetAgents`, `minimality_cor_no_prop_component`, `diamondPreSeq_satisfies_iff_not_boxSeq_bot`, `consistency_cor_preserved`, `consistency_cor_prop_part`, `synth_action_idempotent` |
| Section 4: Privatization & walk accessibility | `cor:privat_via_wacc`, `cor:weakly_privat_via_wacc`, `thm:synth_ac_privatized`, `lem:rootp_up_equiv_act`, `thm:update_with_privatized_ac_leads_to_weakly_privatized_em`, `thm:synth_ac_privatizing` | `Papers/arxiv_2406_10010/Privatization.lean` | `isPrivatized_iff_walkAcc`, `isWeaklyPrivatized_iff_walkAcc`, `synth_action_isPrivatized`, `mem_cluster_pointedUpdate_subset`, `pointedUpdate_isWeaklyPrivatized_of_isPrivatized`, `synth_pointedUpdate_isWeaklyPrivatized` |
| Section 1–4 concrete examples & non-vacuity | `Ex:BLT`, `fig:LT_a`, `BOOM_1`–`BOOM_3`, independence examples, formalization note counterexample | `Papers/arxiv_2406_10010/Examples.lean` | `bltExplicitUpdatedIso`, `bltUpdated_satisfies_bltGoal`, `blt_groupModalEquivs`, `card_bltPointedUpdateWorld`, `card_bltProdUpdateWorld`, `card_boomProd1`, `card_boomProd2`, `card_boomProd3`, `boomPointed_iso_double`, `isIndependent_bltIndepFormula`, `not_isIndependent_bltDepFormula`, `cor_weakly_privat_via_wacc_literal_counterexample`, `joint_nonvacuity_blt` |
