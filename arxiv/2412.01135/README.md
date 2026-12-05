# Graph-Based Proofs of Indistinguishability of Linear Compartmental Models (`arXiv:2412.01135`)

## Formalization Notes

Checked against `indist-ug.tex` (`arXiv:2412.01135`, submitted 2024-12-02). Only compiled intermediate claims in Example 1.13 do not hold as stated under the paper's standing assumptions; the final input-output equation in Example 1.13 and all theorems/propositions in the paper are unaffected and verified in Lean under standard Lean axioms.

### Intermediate Arithmetic Discrepancies in Example 1.13 (`indist-ug.tex:504-535`)

In Example 1.13, after differentiating $x_2$ correctly (`indist-ug.tex:500-502`), substituting $x_2$ and $x_2'$ into $x_2' = a_{21} x_1 - a_{32} x_2$ cancels the $a_{32}$ factor in $-a_{32}\cdot\frac{1}{a_{43}a_{32}} y_4'' = -\frac{1}{a_{43}} y_4''$. On `indist-ug.tex:510`, the coefficient is instead written with $a_{32}$ retained in the numerator, $-\frac{a_{32}}{a_{43}} y_4''$. That factor propagates into the expressions for $x_1$ (`indist-ug.tex:519`), $x_1'$ (`indist-ug.tex:524`), and the substitution into $x_1' = -a_{21} x_1 + u_1$ (`indist-ug.tex:532-533`). Additionally, solving `indist-ug.tex:510` for $x_1$ on `indist-ug.tex:519` omits division by $a_{21}$ (which is nevertheless cleared when jumping to the final input-output equation on `indist-ug.tex:540-541`).

#### Counterexample Witness

In [`EliminationExamples.lean`](Papers/arxiv_2412_01135/EliminationExamples.lean), the positive parameter assignment `m3WitnessParam` ($a_{21} = 2$, $a_{32} = 2$, $a_{43} = 1$, $a_{03} = 1$) and smooth polynomial trajectory (`m3WitnessX`, `m3WitnessU`, `m3WitnessY`) with $x_4(t) = t^2$, $x_3(t) = 2t$, $x_2(t) = 2t + 1$, $x_1(t) = 2t + 2$, $u_1(t) = 4t + 6$, $y_4(t) = t^2$ satisfy all standing positivity, smoothness, and compartmental ODE hypotheses (`m3WitnessParam_pos`, `m3WitnessX_contDiff`, `m3WitnessU_contDiff`, `isCompartmentalTrajectory_m3Witness`), while disproving the four compiled displays:

1. `indist-ug.tex:510` (`erratum_ex_ioequation_line510`): at every $t \in \mathbb{R}$, the LHS evaluates to $2$ while the printed RHS evaluates to $0$ ($2 \ne 0$).
2. `indist-ug.tex:519` (`erratum_ex_ioequation_line519`): for every $t \ge 0$, $x_1(t) = 2t + 2$ while the printed RHS evaluates to $4t + 6$ ($2 \ne 6$ at $t = 0$).
3. `indist-ug.tex:524` (`erratum_ex_ioequation_line524`): at every $t \in \mathbb{R}$, $x_1'(t) = 2$ while the printed RHS evaluates to $4$ ($2 \ne 4$).
4. `indist-ug.tex:532-533` (`erratum_ex_ioequation_line532`): for every $t \ge 0$, the printed LHS evaluates to $4$ while the printed RHS evaluates to $-4t - 6$ ($4 \ne -6$ at $t = 0$).

#### Sharp Amended Statements

For every smooth trajectory $(x, u, y)$ of `modelM3` and nonzero parameters $a_{43}, a_{32}, a_{21} \ne 0$, [`EliminationExamples.lean`](Papers/arxiv_2412_01135/EliminationExamples.lean) proves the corrected intermediate identities:

- `modelM3_elim_step5_repaired` (repairing `indist-ug.tex:510` with $-\frac{1}{a_{43}} y_4''$),
- `modelM3_elim_x1_repaired` (repairing `indist-ug.tex:519` with denominator $a_{43} a_{32} a_{21}$, $\frac{1}{a_{43} a_{21}} y_4''$, and $\frac{a_{03}}{a_{43} a_{21}} + \frac{1}{a_{21}}$),
- `modelM3_elim_x1_deriv_repaired` (repairing `indist-ug.tex:524`), and
- `modelM3_elim_io_equation` (deriving the exact cleared input-output equation on `indist-ug.tex:540-541` by multiplying by $a_{21} a_{32} a_{43}$ rather than $a_{32} a_{43}$).

## Source & Attribution

- **Title**: *Graph-Based Proofs of Indistinguishability of Linear Compartmental Models*
- **Author(s)**: Cashous Bortner, John Gilliana, Dev Patel, Zaia Tamras
- **Copyright**: Copyright © 2024 Cashous Bortner, John Gilliana, Dev Patel, Zaia Tamras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01135 (`arXiv:2412.01135`); arXiv math.CO (2024), submitted 2024-12-02 (`indist-ug.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, theorems, propositions, running examples, figures, and graph-theoretic proofs of Cashous Bortner, John Gilliana, Dev Patel, and Zaia Tamras, *Graph-Based Proofs of Indistinguishability of Linear Compartmental Models* (`arXiv:2412.01135`), strictly inside `namespace Papers.arxiv_2412_01135` and entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In particular, Theorem 3.1 of Bortner–Gross–Meshkat–Shiu–Sullivant (*Advances in Applied Mathematics*, 2023), cited as Theorem 2.3 in the paper, is proved directly from the underlying Directed Matrix-Tree and adjugate theorems on canonical PaperLib/TauCeti carriers (`ioCoeffC_eq_sum_incomingForests`, `ioCoeffDAt_eq_sum_incomingForestsPath`, `satisfiesInputOutputODE_of_incomingForests`). Every intermediate step of Example 1.13 is formalized as well, with explicit smooth positive-rate counterexamples and amended identities for four intermediate arithmetic typos noted in `## Formalization Notes`.

## Formalization Scope

All compiled definitions, theorems, propositions, remarks, TikZ figures, and worked examples in `indist-ug.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Graph-theoretic & LCM foundations** (`Defs.lean`, `Basic.lean`, `PathParams.lean`): incoming forests (`IsIncomingForest`, `incomingForests`, `incomingForestsPath`), edge productivity (`productivity`), linear compartmental models (`LinearCompartmentalModel`), skeletal path models (`IsSkeletalPathModel`, `pathLeakModel`, `pathCycleModel`), compartmental matrix (`compartmentalMatrix`), input-output ODE elimination (`satisfiesInputOutputODE_of_isCompartmentalTrajectory`), coefficient maps (`coeffMapAt`), equivalence-relation properties of permutation indistinguishability (`IsPermIndistinguishableVia`, `IsPermIndistinguishable`), integer-indexed elementary symmetric polynomials (`elemSymmOn`), pair-exclusion identity (`elemSymmOn_sub_mul_sdiff_pair`), and associated digraphs $\widetilde{G}$ / $\widetilde{G}^\ast$ (`associatedGraph`, `associatedGraphStar`).
- **Incoming-forest input-output expansion (Theorem 2.3)** (`SinkForests.lean`, `InputOutput.lean`): bijection between Wentzell sink-forests and incoming forests on $\widetilde{G}$, proof of `ioCoeffC_eq_sum_incomingForests`, `ioCoeffDAt_eq_sum_incomingForestsPath`, and `satisfiesInputOutputODE_of_incomingForests`.
- **Main indistinguishability results & sharpness** (`Forests.lean`, `Indistinguishability.lean`): explicit elementary-symmetric formulas for $\mathcal{M}_i$ (Proposition 3.1: `ioCoeffC_pathLeakModel`, `ioCoeffDAt_pathLeakModel`, `pathLeakModel_io_equation`) and $\mathcal{M}_n$ (Proposition 3.3: `ioCoeffC_pathCycleModel`, `ioCoeffDAt_pathCycleModel`, `pathCycleModel_io_equation`), permutation indistinguishability of $\mathcal{M}_{n-1}$ and $\mathcal{M}_n$ (Theorems 2.6 and 3.4: `isPermIndistinguishableVia_pathLeakModel_last_pathCycleModel`, `isPermIndistinguishable_pathLeakModel_last_pathCycleModel`), permutation indistinguishability of $\mathcal{M}_i$ and $\mathcal{M}_k$ (Theorems 2.5 and 3.5: `isPermIndistinguishableVia_pathLeakModel`, `isPermIndistinguishable_pathLeakModel`, `isPermIndistinguishable_pathLeakModel_of_lt`), transitivity with $\mathcal{M}_n$ (`isPermIndistinguishable_pathLeakModel_pathCycleModel`), and sharpness when the leak lies at the output compartment $n$ (`ioCoeffC_pathLeakModel_last_zero_ne_zero`, `not_isPermIndistinguishable_pathLeakModel_last`, `not_isPermIndistinguishable_pathLeakModel_last_cycle`).
- **Worked examples, figures & differential elimination formalization notes** (`Examples.lean`, `EliminationExamples.lean`): Example 1.2 / Figure 1, Example 1.9 / Figure 2, Example 1.17 / Figure 3, Example 1.19, Figure 4, Example 2.4, Example 3.2, and Example 1.13 with repaired steps and smooth positive counterexamples to four intermediate lines.

## Module Map

| Module | Contents | Source Correspondence |
| --- | --- | --- |
| [`Papers/arxiv_2412_01135.lean`](Papers/arxiv_2412_01135/) | Public umbrella re-exporting all modules | Full paper |
| [`Defs.lean`](Papers/arxiv_2412_01135/Defs.lean) | Core definitions & definitional API | §1.1–1.4, §2 (Definition 1.8, §1.3) |
| [`Basic.lean`](Papers/arxiv_2412_01135/Basic.lean) | Closure lemmas, differential elimination, `elemSymmOn` pair identity | §1.1–1.4, §2 |
| [`PathParams.lean`](Papers/arxiv_2412_01135/PathParams.lean) | Arc-parameter & skeletal-path parameter bijections | §1.2, §3 |
| [`Forests.lean`](Papers/arxiv_2412_01135/Forests.lean) | Incoming-forest classifications & productivities for $\mathcal{M}_i$, $\mathcal{M}_n$ | Propositions 3.1, 3.3 |
| [`SinkForests.lean`](Papers/arxiv_2412_01135/SinkForests.lean) | Combinatorial bridge between `wGraphFinset` and `incomingForests` | Theorem 2.3 |
| [`InputOutput.lean`](Papers/arxiv_2412_01135/InputOutput.lean) | Incoming-forest expansion of `ioCoeffC` and `ioCoeffDAt` | Theorem 2.3 (Equation (7)) |
| [`Indistinguishability.lean`](Papers/arxiv_2412_01135/Indistinguishability.lean) | Propositions 3.1, 3.3; Theorems 2.5–2.6, 3.4–3.5; output-leak sharpness | §2, §3 (Propositions 3.1, 3.3; Theorems 2.5–2.6, 3.4–3.5) |
| [`Examples.lean`](Papers/arxiv_2412_01135/Examples.lean) | Running models $\mathcal{M}_3$, $\mathcal{M}_4$, graphs, and coefficient maps | Examples 1.2, 1.9, 1.17, 1.19, 2.4, 3.2; Figures 1–4 |
| [`EliminationExamples.lean`](Papers/arxiv_2412_01135/EliminationExamples.lean) | Differential elimination steps, repairs, and counterexamples | Example 1.13 |
