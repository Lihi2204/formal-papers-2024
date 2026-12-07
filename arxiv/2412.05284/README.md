# Lean 4 Formalization of `arXiv:2412.05284v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the corrigenda paper by Rodyna A. Hosny, Naglaa M. Madbouly, and Mostafa K. El-Bably on generalized rough approximation spaces induced by $\mathbb{I}_{j}$-neighborhoods and set ideals.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of Rodyna A. Hosny, Naglaa M. Madbouly, and Mostafa K. El-Bably, *"Essential Corrigenda to 'Generalized approximation spaces generation from $\mathbb{I}_{j}$-neighborhoods and ideals with application to Chikungunya disease'"*, `arXiv:2412.05284v1` (`main.tex`). Each item below is accompanied by a compiling formal witness or counterexample in `Papers/arxiv_2412_05284/`.

### 1. Unbound Neighborhood Index `j` in Example `\label{e4}` (`main.tex`, line 377)

- **Compiled source statement**: After computing $\omega_{b}$, $\omega_{\langle b \rangle}$, $\rho_{b}$, $\rho_{\langle b \rangle}$, $\mathbb{I}^{\mathcal{K}}_{b}$, and $\mathbb{I}^{\mathcal{K}}_{\langle b \rangle}$ on $U = \{p, q, s, t\}$ with $R = \{(p, s), (p, t), (p, q), (t, q), (t, t)\}$ and $\mathcal{K} = \{\emptyset, \{t\}\}$, Example `\label{e4}` concludes:
  $$\text{``Consequently, } \mathbb{I}^{\mathcal{K}}_{j}(x) \neq \mathbb{I}^{\mathcal{K}}_{\langle j \rangle}(x) \text{, for all } x \in U\text{.''}$$
- **Note**: The index $j$ is unbound in the concluding sentence. While the inequality holds for $j = b$ across all $x \in U$ (`Papers.arxiv_2412_05284.ex4_idealI_ne_min_before`), it fails for $j = i$ at every $x \in U$ (where $\mathbb{I}^{\mathcal{K}}_{i}(x) = \emptyset = \mathbb{I}^{\mathcal{K}}_{\langle i \rangle}(x)$) and for $j = u$ at $x = p$ (where $\mathbb{I}^{\mathcal{K}}_{u}(p) = \emptyset = \mathbb{I}^{\mathcal{K}}_{\langle u \rangle}(p)$).
- **Formalization & witnesses**: Specialized to $j = b$ for the refutation of Theorem 3.4(5) in [`Counterexamples.lean`](Papers/arxiv_2412_05284/Counterexamples.lean) (`ex4_idealI_ne_min_before`, `refute_alShami2024_thm3_4_item5`), with compiling equality witnesses for $j = i$ and $j = u$ in `ex4_errata_idealI_eq_min_inter` and `ex4_errata_idealI_eq_min_union_zero`.

### 2. Indefinite Accuracy Claim for a Nonempty Singleton in Table 2 Notes (`main.tex`, line 488)

- **Compiled source statement**: Item (1) of the commentary on Table 2 states:
  $$\text{``By the same manner, } ACC_{R}^{\star\mathbb{I}_{b}^{\mathcal{K}}}(\emptyset)\text{, } ACC_{R}^{\star\mathbb{I}_{i}^{\mathcal{K}}}(\emptyset) \text{ and } ACC_{R}^{\star\mathbb{I}_{u}^{\mathcal{K}}}(\{p\}) \text{ should be indefinite quantities.''}$$
- **Note**: By Definition `\label{d13}` (`main.tex`, line 289), the denominator of $ACC_{R}^{\star\mathbb{I}_{j}^{\mathcal{K}}}(F)$ is $|R^{\star\mathbb{I}_{j}^{\mathcal{K}}}(F) \cup F|$. Whenever $F \neq \emptyset$ (in particular, $F = \{p\}$), $F \subseteq R^{\star\mathbb{I}_{j}^{\mathcal{K}}}(F) \cup F$, so the denominator cardinality is strictly positive (`≥ 1`) and the ratio is always well-defined rather than indefinite (compare item (5) at line 492, which notes that $R_{\star}^{\mathbb{I}_{u}^{\mathcal{K}}}(\{p\}) = \{q\} \neq \emptyset$).
- **Formalization & witnesses**: Proved in general in [`Approximations.lean`](Papers/arxiv_2412_05284/Approximations.lean) (`idealAccuracyApprox_denom_pos`) and specialized in [`RemarksAndExamples.lean`](Papers/arxiv_2412_05284/RemarksAndExamples.lean) (`errata_line488_nonempty_accuracy_denom_ne_zero`, `errata_line488_singleton_accuracy_denom_ne_zero`).

### 3. Reversed Inclusion Symbol in Remark 4.4 Commentary (`main.tex`, line 499)

- **Compiled source statement**: Following the refutation $R^{\star\mathbb{I}_{a}^{\mathcal{K}}}(U) = \{p\} \nsupseteq U$ of Proposition 4.3(3) of Al-Shami and Hosny (2024), the text reads:
  $$\text{``However, this assertion is also inaccurate, as } R^{\star\mathbb{I}_{a}^{\mathcal{K}}}(U) \subseteq U \text{ does not hold in this context.''}$$
- **Note**: Because $R^{\star\mathbb{I}_{a}^{\mathcal{K}}}(U) = \{x \in U : \mathbb{I}_{a}^{\mathcal{K}}(x) \cap U \notin \mathcal{K}\} \subseteq U$ holds identically for every relation $R$ and ideal $\mathcal{K}$ on $U$, the intended false inclusion is $U \subseteq R^{\star\mathbb{I}_{a}^{\mathcal{K}}}(U)$ (equivalently $R^{\star\mathbb{I}_{a}^{\mathcal{K}}}(U) \supseteq U$), as in line 497.
- **Formalization & witnesses**: [`RemarksAndExamples.lean`](Papers/arxiv_2412_05284/RemarksAndExamples.lean) (`errata_line499_improvedUpperApprox_subset_univ`) proves $R^{\star\mathbb{I}_{j}^{\mathcal{K}}}(U) \subseteq U$ unconditionally, while [`Counterexamples.lean`](Papers/arxiv_2412_05284/Counterexamples.lean) (`refute_alShami2024_prop4_3_item3`) disproves $U \subseteq R^{\star\mathbb{I}_{a}^{\mathcal{K}}}(U)$.

### 4. Existential vs. Universal Phrasing in the Reflexive Topology Remark (`main.tex`, lines 567–568)

- **Compiled source statement**: The remark after Proposition `\label{P3.1}` reads:
  $$\text{``If } R \text{ is reflexive, then } \rho_{j}(x) \nsubseteq \mathbb{I}^{\mathcal{K}}_{j}(x)\text{, for all } j \in \Omega\text{, and for every } x \in U\text{. Consequently, } \tau^{\rho_{j}^{\mathcal{K}}} \nsubseteq \tau^{\mathbb{I}_{j}^{\mathcal{K}}}\text{, } \forall j \in \Omega\text{.''}$$
- **Note**: As in Remark `\label{rem3-2}`(1), these non-inclusions hold *in general* (existentially over reflexive spaces $(U, R, \mathcal{K})$ for every $j \in \Omega$), rather than universally for every reflexive relation $R$ and proper ideal $\mathcal{K}$. For instance, when $R = \mathrm{Eq}$ on `Fin 2` and $\mathcal{K} = \{\emptyset\}$, both $\rho_{j}(x) = \{x\} \subseteq \mathbb{I}^{\mathcal{K}}_{j}(x)$ and $\tau^{\rho_{j}^{\mathcal{K}}} \subseteq \tau^{\mathbb{I}_{j}^{\mathcal{K}}}$ hold for all $j \in \Omega$ and all $x \in U$.
- **Formalization & witnesses**: [`RemarksAndExamples.lean`](Papers/arxiv_2412_05284/RemarksAndExamples.lean) proves the intended existential non-inclusion for every $j \in \Omega$ (`remark_reflexive_not_rhoTop_subset_idealITop`, `refute_alShami2024_prop5_4_item8`) as well as the compiling counterexample to the literal universal reading (`errata_line567_literal_universal_counterexample`, `refute_line567_literal_universal`).

## Source & Attribution

- **Title**: *Essential Corrigenda to "Generalized approximation spaces generation from $\mathbb{I}_{j}$-neighborhoods and ideals with application to Chikungunya disease"*
- **Author(s)**: Rodyna A. Hosny, Naglaa M. Madbouly, Mostafa K. El-Bably
- **Copyright**: Copyright © 2024 Rodyna A. Hosny, Naglaa M. Madbouly, Mostafa K. El-Bably (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05284 (`arXiv:2412.05284v1`); DOI: https://doi.org/10.29020/nybg.ejpam.v18i4.6358; Eur. J. Pure Appl. Math. 18 (4) (2025) Article 6358
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, positive corrigenda theorems, finite counterexamples, universal refutations, and formal witnesses for source-text statement notes in `arXiv:2412.05284v1` are formalized inside `namespace Papers.arxiv_2412_05284` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- General definitions and structural theorems are stated universe-polymorphically (`universe u`, `U : Type u`) using Mathlib's canonical `Order.Ideal (Set U)`, `Std.Refl`, `Std.Symm`, `IsTrans`, `IsPreorder`, `IsEquiv`, `TopologicalSpace U`, `interior`, `closure`, `AlexandrovDiscrete`, and `Set.ncard`.
- Finite counterexamples are instantiated on Mathlib's canonical `Fin 4` and `Fin 3` with principal set ideals `Order.Ideal.principal`.
- Numerical table corrections summarizing external tables from Al-Shami and Hosny (2024) (where the underlying table relation and ideal are not reproduced in `arXiv:2412.05284v1`) are captured structurally via the general exactness and denominator-positivity theorems in `Approximations.lean` and `RemarksAndExamples.lean`.

## Module Map

- [`Papers/arxiv_2412_05284.lean`](Papers/arxiv_2412_05284/): umbrella module re-exporting all five submodules.
- [`Papers/arxiv_2412_05284/Neighborhoods.lean`](Papers/arxiv_2412_05284/Neighborhoods.lean): relation properties (`IsSerial`, `isPreorder_iff_refl_trans`, `symm_iff_rel_iff`, `isEquiv_iff_refl_symm_trans`), Kuratowski set ideals (`isIdeal_set_iff`), the eight neighborhood index types `NbhdType` ($\Omega = \{a, b, \langle a \rangle, \langle b \rangle, i, u, \langle i \rangle, \langle u \rangle\}$), the four neighborhood families `omegaNbhd` ($\omega_j$), `rhoNbhd` ($\rho_j$), `iNbhd` ($\mathbb{I}_j$), and `idealINbhd` ($\mathbb{I}_j^{\mathcal{K}}$), the trivial-ideal specialization `idealINbhd_bot`, and the $\mathbb{I}$-$G$ approximation space structure `IGApproxSpace` ($(U, R, \mathcal{K})$).
- [`Papers/arxiv_2412_05284/Approximations.lean`](Papers/arxiv_2412_05284/Approximations.lean): classical approximation operators (`omegaLowerApprox`, `rhoLowerApprox`, `iLowerApprox`, upper approximations, boundaries, and accuracy measures), ideal-based approximation operators (`idealILowerApprox`, `improvedLowerApprox`, upper approximations, boundaries, and accuracy measures), empty-set exactness (`IsExactEmpty`, `isExactEmpty_iff`), Alexandrov neighborhood topologies (`nbhdTopology`, `omegaTopology`, `rhoTopology`, `iTopology`), topological rough approximations (`iTopLowerApprox`, `iTopUpperApprox`), and ideal-neighborhood topologies (`idealNbhdTopology`, `idealITopology`, `idealRhoTopology`, `idealITopology_bot`).
- [`Papers/arxiv_2412_05284/MainTheorems.lean`](Papers/arxiv_2412_05284/MainTheorems.lean): exact intersection/union chains (`idealINbhd_base_chain`, `idealINbhd_min_chain`), reflexive/preorder/symmetric neighborhood comparisons, the five-part corrected structure theorem (`igApproxSpace_corrected_thm3_4`), equivalence-class collapse for symmetric and transitive relations (`omegaNbhd_eq_of_mem_of_symm_trans`, `idealINbhd_subset_omegaNbhd_of_symm_trans`, `idealINbhd_subset_of_mem_of_symm_trans`, `idealINbhd_eq_of_mem_of_symm_trans`), reflexive ideal-topology inclusions (`idealITopology_min_le_base_of_refl`, `idealRhoTopology_le_idealITopology_of_refl`), and finite joint non-vacuity witnesses on `Fin 3`.
- [`Papers/arxiv_2412_05284/Counterexamples.lean`](Papers/arxiv_2412_05284/Counterexamples.lean): the four finite counterexample $\mathbb{I}$-$G$ approximation spaces (`ex1Space`, `ex18Space`, `ex4Space`, `ex5Space`), verification of every reported neighborhood set, universal refutations of items (3), (4), and (5) of Theorem 3.4 and item (3) of Proposition 4.3 of Al-Shami and Hosny (2024), and witnesses for the unbound index $j$ in Example `\label{e4}`.
- [`Papers/arxiv_2412_05284/RemarksAndExamples.lean`](Papers/arxiv_2412_05284/RemarksAndExamples.lean): `ex2Space` refuting the converse of the symmetric-transitive neighborhood inclusion, `ex3Space` (including the 12-set open-set enumeration) refuting Proposition 5.4(5) of Al-Shami and Hosny (2024), all three universal non-implications of Remark `\label{rem3-2}`, the reflexive topology non-inclusion remark refuting Proposition 5.4(8), and formal witnesses for the source-text statement notes in `## Formalization Notes`.
