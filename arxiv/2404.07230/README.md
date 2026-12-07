# Interval-Valued Fuzzy Soft $\beta$-Covering Approximation Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shizhan Lu, *"Interval-valued fuzzy soft $\beta$-covering approximation spaces"*, `arXiv:2404.07230v1` (`math.GM`, `cs.AI`, 2024).

## Formalization Notes

Source: Shizhan Lu, *"Interval-valued fuzzy soft $\beta$-covering approximation spaces"*, `arXiv:2404.07230v1` (`IntervalValuedSbetaCov.tex`).

### 1. Theorem 4.16 (1) and (2) (`\label{prorelfu}`, `IntervalValuedSbetaCov.tex:779-801`)

- **Source statement (`arXiv:2404.07230v1`, lines 779–783)**: For an interval-valued number $\beta$ and $X \in IF(U)$ in an interval-valued fuzzy soft $\beta$-covering approximation space $(U, F, A)_{\beta}$,
  1. $\widetilde{SA}_{-3}^{\beta}(X) = \widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-2}^{\beta}(X)$,
  2. $\widetilde{SA}_{+3}^{\beta}(X) = \widetilde{SA}_{+1}^{\beta}(X) \cap \widetilde{SA}_{+2}^{\beta}(X)$.
- **Note**: In the proof at lines 798–801, part (1) rewrites
  $$\left(\bigwedge_{y \in U} ((\widetilde{SN}_x^{\beta})^c(y) \vee X(y))\right) \vee \left(\bigwedge_{y \in U} ((\widetilde{SM}_x^{\beta})^c(y) \vee X(y))\right)$$
  as the diagonal infimum $\bigwedge_{y \in U} ((\widetilde{SN}_x^{\beta})^c(y) \vee (\widetilde{SM}_x^{\beta})^c(y) \vee X(y))$, and part (2) analogously rewrites
  $$\left(\bigvee_{y \in U} (\widetilde{SN}_x^{\beta}(y) \wedge X(y))\right) \wedge \left(\bigvee_{y \in U} (\widetilde{SM}_x^{\beta}(y) \wedge X(y))\right)$$
  as the diagonal supremum $\bigvee_{y \in U} (\widetilde{SN}_x^{\beta}(y) \wedge \widetilde{SM}_x^{\beta}(y) \wedge X(y))$. In a distributive lattice, binary $\vee$ distributes over two independent infima over $y_1, y_2 \in U$ (yielding cross-terms with $y_1 \neq y_2$), so the diagonal infimum in $\widetilde{SA}_{-3}^{\beta}(X)(x)$ is an upper bound for $\widetilde{SA}_{-1}^{\beta}(X)(x) \vee \widetilde{SA}_{-2}^{\beta}(X)(x)$ rather than equal to it in general; dually, $\widetilde{SA}_{+3}^{\beta}(X)(x)$ is a lower bound for $\widetilde{SA}_{+1}^{\beta}(X)(x) \wedge \widetilde{SA}_{+2}^{\beta}(X)(x)$.
- **Compiling Lean counterexample (`Papers/arxiv_2404_07230/Relationships.lean`)**:
  - `Papers.arxiv_2404_07230.thm416CounterexampleSpace` constructs a 3-object, 3-parameter IFS$\beta$CAS $(U, F, A)_{\beta}$ over $U = E = \mathrm{Fin}\ 3$ with $A = E$ and $\beta = [3/5, 4/5]$, where $\widetilde{SN}_0^{\beta}(1) = [1/2, 3/5]$, $\widetilde{SN}_2^{\beta}(0) = [1/2, 3/5]$ (so $\widetilde{SM}_0^{\beta}(2) = [1/2, 3/5]$), and off-diagonal grades at $(0, 2)$ and $(1, 0)$ are $[0, 0]$.
  - With $X(0) = [1/5, 2/5]$ and $X(1) = X(2) = [1/2, 3/5]$ (`thm416CounterexampleX`, which also satisfies the diagonal sandwich assumption $(\widetilde{SN}_x^{\beta})^c(x) \le X(x) \le \widetilde{SN}_x^{\beta}(x)$ of Theorem 4.18), $\widetilde{SA}_{+3}^{\beta}(X)(0) = [1/5, 2/5]$ whereas $(\widetilde{SA}_{+1}^{\beta}(X) \cap \widetilde{SA}_{+2}^{\beta}(X))(0) = [1/2, 3/5]$ (`Papers.arxiv_2404_07230.thm416_fuzzyUpper3_ne_inf`), and for $Y = X^c$ equality fails in part (1) (`Papers.arxiv_2404_07230.thm416_fuzzyLower3_ne_sup`).
- **Amended statements (`Papers/arxiv_2404_07230/Relationships.lean`)**:
  - Universal sharp inclusions: `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyLower1_sup_fuzzyLower2_le_fuzzyLower3` ($\widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-2}^{\beta}(X) \subseteq \widetilde{SA}_{-3}^{\beta}(X)$) and `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_le_fuzzyUpper1_inf_fuzzyUpper2` ($\widetilde{SA}_{+3}^{\beta}(X) \subseteq \widetilde{SA}_{+1}^{\beta}(X) \cap \widetilde{SA}_{+2}^{\beta}(X)$).
  - Equality under neighborhood symmetry ($\forall x,\ \widetilde{SN}_x^{\beta} = \widetilde{SM}_x^{\beta}$): `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyLower3_eq_fuzzyLower1_sup_fuzzyLower2_of_symm` and `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyUpper3_eq_fuzzyUpper1_inf_fuzzyUpper2_of_symm`.

### Minor Typographical Conventions Noted Quietly in Formalization

- In Theorem 3.14 (3)–(4) (`\label{pro322n}`, `IntervalValuedSbetaCov.tex:408-410`), the superscript `a\beta` denotes `\beta`, matching the proof at lines 417–422.
- In Theorem 4.17 (`\label{prorelcla}`, `IntervalValuedSbetaCov.tex:818`), $X \in IF(U)$ stands for a classical subset $X \subseteq U$, matching the crisp operators $\overline{SA}_{\pm k}^{\beta}(X)$ of Definitions 4.3, 4.9, 4.12, and 4.15 referenced in line 837.

## Source & Attribution

- **Title**: *Interval-valued fuzzy soft $\beta$-covering approximation spaces*
- **Author(s)**: Shizhan Lu
- **Copyright**: Copyright © 2024 Shizhan Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07230 (`arXiv:2404.07230v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and examples of `arXiv:2404.07230v1` (`IntervalValuedSbetaCov.tex`, Sections 2–4) are formalized inside `namespace Papers.arxiv_2404_07230` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

- **Shared mathematical carriers**: Interval-valued truth lattices `FuzzySet.IntervalTruth L` ($L^{[2]} = \{(a, b) \in L \times L \mid a \le b\}$ with the componentwise product truth order, complete distributive lattice structure, De Morgan involution, and Gehrke–Walker–Walker Kleene-regularity characterization) and `FuzzySet.UnitIntervalTruth` ($\mathcal{I}([0, 1])$), together with `FuzzySet.IntervalValuedFuzzySet U`, are developed in `PaperLib/Logic/ManyValued/IntervalTruth.lean` on top of Mathlib's `unitInterval`, `NonemptyInterval`, and `Setoid` and `PaperLib`'s `FuzzySet.LFuzzySet` and `LatticeNegator`.
- **Generality**: Theorem 4.2 (2) and its counterparts in Theorems 4.8, 4.11, and 4.14 are proved over arbitrary universes $U$ (finite or infinite) via complete De Morgan duality on `UnitIntervalTruth`, generalizing the finite-induction argument in the preprint.
- **Source discrepancy disclosed in `## Formalization Notes`**: In Theorem 4.16 (1) and (2), equality between the 3rd-kind interval-valued fuzzy rough approximations and the union/intersection of the 1st- and 2nd-kind approximations does not hold in general; `Relationships.lean` proves the sharp universal inclusions $\widetilde{SA}_{-1}^{\beta}(X) \cup \widetilde{SA}_{-2}^{\beta}(X) \subseteq \widetilde{SA}_{-3}^{\beta}(X)$ and $\widetilde{SA}_{+3}^{\beta}(X) \subseteq \widetilde{SA}_{+1}^{\beta}(X) \cap \widetilde{SA}_{+2}^{\beta}(X)$, proves equality under symmetry $\widetilde{SN}_x^{\beta} = \widetilde{SM}_x^{\beta}$, and provides a concrete counterexample (`thm416CounterexampleSpace`, `thm416_fuzzyLower3_ne_sup`, `thm416_fuzzyUpper3_ne_inf`). See `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Shared Prerequisite | Interval truth lattice $L^{[2]}$, $\mathcal{I}([0, 1])$, De Morgan involution, $IF(U)$ | `PaperLib/Logic/ManyValued/IntervalTruth.lean` | `FuzzySet.IntervalTruth`, `FuzzySet.UnitIntervalTruth`, `FuzzySet.IntervalValuedFuzzySet`, `FuzzySet.LFuzzySet.ivCompl` |
| §2.1, §2.2, §3.1 (Defs 2.1–2.8, Thm 2.9, Defs 3.1–3.2) | Fuzzy sets, soft sets, Pawlak rough sets, fuzzy $\beta$-coverings, interval values, interval-valued fuzzy soft sets, De Morgan / distributive laws, IFS$\beta$CASs | `Papers/arxiv_2404_07230/Basic.lean` | `FuzzySetOn`, `SoftSet`, `pawlakLower`, `pawlakUpper`, `FuzzyBetaCoveringSpace`, `RealIntervalValue`, `IntervalValue`, `IVFuzzySet`, `IVFuzzySoftSet`, `ivFuzzySoftSet_algebraic_laws`, `IVFuzzySoftCoveringSpace`, `IVFuzzySoftBetaCoveringSpace` |
| §3.1–§3.2 (Def 3.3, Lem 3.4, Thms 3.5–3.8, Def 3.9, Thms 3.10–3.14, Ex 3.15) | Interval-valued fuzzy soft $\beta$-neighborhoods $\widetilde{SN}_x^{\beta}$, soft $\beta$-neighborhoods $\overline{SN}_x^{\beta}$, weak-cut laws, strict union example | `Papers/arxiv_2404_07230/Neighborhoods.lean` | `fuzzySoftBetaNbhd`, `IVFuzzySoftBetaCoveringSpace.fuzzyNbhd`, `intervalValue_sInf_sSup_properties`, `beta_le_fuzzyNbhd_self`, `beta_le_fuzzyNbhd_trans`, `beta_le_fuzzyNbhd_iff_le`, `softNbhd`, `fuzzyNbhd_le_iff_softNbhd_subset`, `softNbhd_union_inter_laws`, `example315Space`, `example315_strict_union_inclusion` |
| §4.1 (Def 4.1, Thm 4.2, Def 4.3, Thms 4.4–4.5) | 1st-kind interval-valued fuzzy and crisp soft $\beta$-covering rough approximations and their properties | `Papers/arxiv_2404_07230/FirstModel.lean` | `IVFuzzySoftBetaCoveringSpace.fuzzyLower1`, `fuzzyUpper1`, `fuzzyApprox1_properties`, `crispLower1`, `crispUpper1`, `crispApprox1_properties`, `crispApprox1_eq_of_softNbhd_eq` |
| §4.2–§4.4 (Defs 4.6–4.7, Thm 4.8, Defs 4.9–4.10, Thm 4.11, Defs 4.12–4.13, Thm 4.14, Def 4.15) | Complementary neighborhoods $\widetilde{SM}_x^{\beta}$, $\overline{SM}_x^{\beta}$ and the 2nd, 3rd, and 4th fuzzy and crisp rough approximation models | `Papers/arxiv_2404_07230/ComplementaryModels.lean` | `IVFuzzySoftBetaCoveringSpace.fuzzyComplNbhd`, `softComplNbhd`, `fuzzyLower2`–`4`, `fuzzyUpper2`–`4`, `fuzzyApprox2_properties`–`fuzzyApprox4_properties`, `crispLower2`–`4`, `crispUpper2`–`4` |
| §4.5 (Thms 4.16–4.18) | Relationships among the four fuzzy and crisp models, Theorem 4.16 (1)–(2) counterexamples, full sandwich chain, non-vacuity | `Papers/arxiv_2404_07230/Relationships.lean` | `IVFuzzySoftBetaCoveringSpace.fuzzyApprox_relationships`, `thm416CounterexampleSpace`, `thm416_fuzzyLower3_ne_sup`, `thm416_fuzzyUpper3_ne_inf`, `crispApprox_relationships`, `fuzzyApprox_full_chain`, `intendedDomain_nonvacuity` |
| Root export | Public re-export of all paper modules | `Papers/arxiv_2404_07230.lean` | — |
