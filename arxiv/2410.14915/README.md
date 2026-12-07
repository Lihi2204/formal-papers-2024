# Enumeration of Rooted Binary Perfect Phylogenies (`arXiv:2410.14915v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Enumeration of rooted binary perfect phylogenies*
- **Author(s)**: Chloe E. Shiff, Noah A. Rosenberg
- **Copyright**: Copyright © 2024 Chloe E. Shiff, Noah A. Rosenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14915 (`arXiv:2410.14915v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of **Chloe E. Shiff and Noah A. Rosenberg**, *"Enumeration of rooted binary perfect phylogenies"* (`arXiv:2410.14915v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical statements, recurrences, generating function identities, closed-form floor/ceiling formulas, asymptotic theorem, numerical prefactor bounds, and enumeration tables across Sections 1–6 (`Tables 1–4`, `Propositions 1, 2, 6, 10, 11, 12, 14, 15`, `Lemmas 3, 13`, `Corollaries 4, 7, 8, 9`, `Theorem 5`) are formalized and mechanically checked:

- **Canonical combinatorial models**: Non-planar rooted binary unlabeled trees (`UnlabeledTree`) and rooted binary perfect phylogenies with positive integer leaf sample counts (`PerfectPhylogeny`) are defined directly via unordered pair (`Sym2`) quotient induction, equipped with decidable equality, constructive `Fintype` enumeration instances (`u`, `b`, `bLeaf`, `gLeaf`, `g`, `N`), and the cherry-collapse refinement partial order (`Refines`, Section 2.2 / `Figure 2`).
- **Analytic and certified asymptotic bounds**: In addition to proving the exact asymptotic formula $b_s \sim \frac{\gamma}{2\sqrt{\pi}} r^{-s} s^{-3/2}$ (`b_asymptotics`, `Theorem 5`) for the unique root $r \in (0, 1/2)$ of $B(r^2) + \frac{2r}{1 - r} = 1$ and $\gamma = \sqrt{2r\bigl(r B'(r^2) + (1 - r)^{-2}\bigr)}$, `SampleSizeAsymptoticsBounds` establishes certified bounds $r \in (0.306760, 0.306761)$, $r^{-1} \in (3.25985, 3.25995)$, $\gamma \in (1.24755, 1.24765)$, and $\frac{\gamma}{2\sqrt{\pi}} \in (0.35185, 0.35195)$ matching the numerical approximation $0.3519(3.2599)^s s^{-3/2}$ in eq. (6).

## Section-to-Module Mapping

| Paper Section | Content & Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1–§2 (`Figures 1–2`) | Non-planar binary trees, perfect phylogenies, cherry-collapse refinement poset, caterpillar shapes, counting functions | `Papers/arxiv_2410_14915/Basic.lean` | `UnlabeledTree`, `PerfectPhylogeny`, `fig1Phylogeny`, `Refines`, `IsCaterpillar`, `caterpillarShape`, `u`, `b`, `bLeaf`, `gLeaf`, `g`, `N` |
| §1 (eqs. (1)–(2)) | Wedderburn–Etherington recurrence for $u_n$, initial values, generating function $U(z) = z + \frac{1}{2}(U(z)^2 + U(z^2))$ | `Papers/arxiv_2410_14915/UnlabeledTrees.lean` | `nonLeafUnlabeledEquivSym2`, `u_rec`, `u_table_values`, `USeries`, `USeries_eq` |
| §3.1–§3.3 (`Propositions 1–2`, `Lemma 3`, `Corollary 4`, `Table 1`, eqs. (3)–(5)) | Recurrence for $b_s$, exact values up to $b_{60}$, generating function $B(z) = \frac{z}{1 - z} + \frac{1}{2}(B(z)^2 + B(z^2))$, Catalan & radius bounds $\frac{1}{4} \le \beta \le \rho$ | `Papers/arxiv_2410_14915/SampleSizeEnumeration.lean` | `b_rec`, `b_table_values`, `b_five_eq_fourteen`, `b_sixty_eq`, `BSeries`, `BSeries_eq`, `b_le_catalan`, `BSeries_radius_bounds` |
| §3.3 (`Theorem 5`, eqs. (6)–(8)) | Implicit equation $B(r^2) + \frac{2r}{1 - r} = 1$, analyticity on $\{\lvert z \rvert < r\}$, asymptotic theorem $b_s \sim \frac{\gamma}{2\sqrt{\pi}} r^{-s} s^{-3/2}$ | `Papers/arxiv_2410_14915/SampleSizeAsymptotics.lean` | `existsUnique_charFunReal_eq_one`, `BAsympRadius`, `BAsympConst_sq`, `BSeries_onOpenDisc_radius`, `b_asymptotics` |
| §3.3 (eq. (6)) | Certified 4-decimal bounds on $r$, $r^{-1}$, $\gamma$, and prefactor $\frac{\gamma}{2\sqrt{\pi}}$ | `Papers/arxiv_2410_14915/SampleSizeAsymptoticsBounds.lean` | `BAsympRadius_sharp_bounds`, `inv_BAsympRadius_bounds`, `BAsympConst_bounds`, `b_asymp_prefactor_bounds` |
| §4.1–§4.2 (`Propositions 6, 10`, `Corollaries 7–9`, `Table 2`, `Figures 4–5`, eqs. (9)–(28)) | Bivariate recurrence for $b_{s,n}$, `Table 2` ($1 \le n \le s \le 14$), closed forms for $n = 2, 3, 4$, generating function recurrence $B_n(z)$ and $B_1 \dots B_4$ | `Papers/arxiv_2410_14915/LeafCountEnumeration.lean` | `bLeaf_rec`, `bLeaf_table_values`, `bLeaf_table_rows_10_to_14`, `bLeaf_two_right`, `bLeaf_three_right`, `bLeaf_four_right`, `BLeafSeries_rec`, `BLeafSeries_one_eq`..`BLeafSeries_four_eq` |
| §5.1–§5.2 (`Propositions 11, 15`, eqs. (29)–(31), (45)) | General unlabeled tree shape recurrence $N_{s,T}$ and caterpillar recurrence & iterated floor sum for $g_{s,n}$ | `Papers/arxiv_2410_14915/GeneralTreeShape.lean` | `N_unlabeledLeaf`, `two_mul_N_unlabeledBranch_self`, `N_unlabeledBranch_ne`, `N_branch_rec`, `gLeaf_two_right`, `gLeaf_succ_rec`, `gLeaf_eq_iterSum` |
| §5.1–§5.2 (`Propositions 12, 14`, `Lemma 13`, `Table 3`, eqs. (32)–(44), (46)–(48)) | Polynomials $f_{s,n}^e, f_{s,n}^o$, closed forms (35)–(41), `Table 3` ($2 \le n \le s \le 13$), $G_n(z)$, $g_s$, $G(z)$, and $b_{s,4} = g_{s,4} + N_{s,T_{\mathrm{sym}}}$ | `Papers/arxiv_2410_14915/TreeShapeEnumeration.lean` | `caterpillarEvenPoly_sub_oddPoly`, `gLeaf_eq_floor_caterpillarEvenPoly`, `gLeaf_three_right`..`gLeaf_nine_right`, `gLeaf_table_values`, `GLeafSeries_eq`, `three_mul_g_eq`, `GSeries_eq`, `GSeries_hasSum_GLeafSeries`, `bLeaf_four_eq_symFour_add_caterpillar` |
