# Planar Bilipschitz Extension from Separated Nets (`arXiv:2410.22294v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Planar bilipschitz extension from separated nets*
- **Author(s)**: Michael Dymond, Vojtěch Kaluža
- **Copyright**: Copyright © 2026 Michael Dymond, Vojtěch Kaluža (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22294 (`arXiv:2410.22294v3`); DOI: https://doi.org/10.1112/jlms.70540; Journal of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a `sorry`-free Lean 4 formalization of every compiled definition, lemma, proposition, claim, theorem, and corollary in `2d_p.tex` (`arXiv:2410.22294v3`). The intermediate modules (`StripEquivalence.lean`, `InitialShore.lean`, `SeparationSquareWave.lean`, `SeparationDetour.lean`, and `CurveSeparation.lean`) and the gluing, trapezium, bisector, bridge, and ladder results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, while the main extension theorems (`exists_unitSquare_boundary_extension`, `exists_line_straightening`, `exists_strips_extension_of_one_horizontal_line`, `exists_one_horizontal_line_extension`, `exists_strips_extension`, `exists_deformed_square_extension`, `exists_strip_extension`, and the main results in `MainResults.lean`) additionally depend on Kovalev's two published planar bi-Lipschitz extension `megatheorem`s in `PaperLib` (`PaperLib.EuclideanSpace.exists_kovalev_circle_extension` from Kovalev 2019 and `PaperLib.EuclideanSpace.exists_kovalev_line_extension` from Kovalev 2012). All declarations live inside `namespace Papers.arxiv_2410_22294` and are built on shared canonical metric and Euclidean carriers (`EuclideanSpace ℝ (Fin 2)`, `Metric.SymmBiLipschitzWith`, `Metric.SymmBiLipschitzOnWith`, `Metric.IsSeparatedNet`, `EuclideanSpace.intLattice2`).

## Module Map

| Module | Paper Section / Labels | Main Results |
| --- | --- | --- |
| `Papers/arxiv_2410_22294/Preliminaries.lean` | Sections 1–2 (`thm:simultaneous_switching`, `lemma:pwaff_bil`, `lemma:circle_to_square`, `thm:Kovalev`, `lemma:normalise_step`, `def:gluing`, `lem:gluing_lip`, `cor:gluing_bilip`) | Quantitative gluing, simultaneous switching, piecewise-affine & disk-to-square lemmas, Kovalev straightening, and counterexample for Lemma 2.6 (`lem:gluing_lip`) when `0 < C < 1` |
| `Papers/arxiv_2410_22294/StripEquivalence.lean` | Section 1 (`thm:bil_ext_equiv`) | Four-step routing proof of the 2D strip-partition equivalence with explicit bound `10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * T ^ 30` |
| `Papers/arxiv_2410_22294/InitialShore.lean` | Section 3 (`lemma:twodiscs`, `cl:coarse_bilip`, `prop:initial_red_shore`) | Two-disc separation, coarse bi-Lipschitz grid selection, and `(40 * L)`-bi-Lipschitz initial shore `ξ` |
| `Papers/arxiv_2410_22294/SeparationSquareWave.lean` | Section 4 Part 1 (`claim:phi`, `claim:axbx`) | Square-wave base curve `φ` and strip-clearance geometry |
| `Papers/arxiv_2410_22294/SeparationDetour.lean` | Section 4 Part 2 (`claim:phix`, `claim:gammaBL`) | Local detour deformation `φ_x` around separated points and global bi-Lipschitz bound on `γ` |
| `Papers/arxiv_2410_22294/CurveSeparation.lean` | Section 4 Part 3 (`thm:separation`) | Global `(1200 * w / s)`-bi-Lipschitz curve separating `Y` from `X \ Y` in a horizontal strip |
| `Papers/arxiv_2410_22294/HorizontalLineGlue.lean` | Section 5 Part 1 (`lemma:brute_force_bilipschitz`, `lemma:hor_line_red`) | Brute-force gluing on `ℤ² ∪ (ℝ × {1/2})` and reduction from single-line to multi-strip extensions |
| `Papers/arxiv_2410_22294/HorizontalLines.lean` | Section 5 Part 2 (`lemma:one_horizontal_line`, `thm:strips`) | Single shifted horizontal line extension and full multi-strip extension `F` with disjoint open domains `V i` |
| `Papers/arxiv_2410_22294/StripLadder.lean` | Section 6 Part 1 (`p:generalised_DP`, `lem:trapezium_bilip`, `fact:bisector`, `lem:bisector`, `claim:F_k_bilip`, `claim:F_ks_together_bilip`) | Generalized Daneri–Pratelli square extension, trapezium & bisector geometry, and ladder gluing on strip boundaries |
| `Papers/arxiv_2410_22294/StripExtension.lean` | Section 6 Part 2 (`claim:strip_trapezia_bilip`, `thm:ext_to_strip`) | Trapezia decomposition and `(10 ^ 19 * L ^ 7)`-bi-Lipschitz extension from strip boundary to closed strip |
| `Papers/arxiv_2410_22294/MainResults.lean` | Section 1 (`thm:mainres2`, `thm:mainres`, Corollary 1.2) | Explicit `(10 ^ 20000 * L ^ 6000)` lattice extension, polynomial lattice extension, separated-net corollary, and non-vacuity witness |

## Supporting `PaperLib` Modules

Reusable, paper-independent planar bi-Lipschitz and separated-set theory lives in `PaperLib`:
- `PaperLib/Analysis/PlanarBiLipschitz/`: `Basic.lean`, `CoarseSurjectivity.lean`, `DiskToSquare.lean`, `LineSeparation.lean`, `PiecewiseAffine.lean`, `SeparatedNet.lean`, `Switching.lean`, and `Trapezium.lean`.
- `PaperLib/Analysis/Holder/PlanarBiLipschitz/Kovalev.lean` (Kovalev's circle-to-disk and line-to-plane `megatheorem`s and standard corollaries).
- `PaperLib/Topology/MetricSpace/SeparatedSet.lean`.

## Formalization Notes

Source: Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*, `arXiv:2410.22294v3` (`2d_p.tex`, DOI `10.1112/jlms.70540`).

### 1. Missing lower bound $C \ge 1$ in Lemma 2.6 (`lem:gluing_lip`)

- **Location**: `2d_p.tex`, Section 2, Lemma 2.6 (`lem:gluing_lip`, lines 517–526).
- **Published statement**: Let $f_i \colon A_i \subset \mathbb{R}^2 \to \mathbb{R}^2$ ($i \in \{1, 2\}$) be $L$-Lipschitz mappings such that $f_1 \cup f_2$ is well-defined. If there exists $C > 0$ such that for every $x \in A_1 \setminus A_2$ and $y \in A_2 \setminus A_1$ there is $z(x, y) \in A_1 \cap A_2$ satisfying $C \|x - y\| \ge \|x - z(x, y)\| + \|y - z(x, y)\|$, then $f_1 \cup f_2$ is $C L$-Lipschitz.
- **Discrepancy**: When $0 < C < 1$ and one domain is contained in the other (for example $A_1 \subseteq A_2$, so $A_1 \setminus A_2 = \emptyset$), the transition hypothesis holds vacuously, while pairs $x, y \in A_1$ (or $x, y \in A_2$) only satisfy $\|f_i(x) - f_i(y)\| \le L \|x - y\|$, which does not imply $\|f_i(x) - f_i(y)\| \le C L \|x - y\|$.
- **Formalized counterexample**: `Papers.arxiv_2410_22294.not_lipschitz_gluePair_of_lt_one_counterexample` in `Papers/arxiv_2410_22294/Preliminaries.lean` takes $A_1 = \overline{B}(0, 1)$, $A_2 = \overline{B}(0, 2)$, $f_1 = f_2 = \mathrm{id}$, $L = 1$, and $C = 1/2$, satisfying all standing and local assumptions of Lemma 2.6 while $f_1 \cup f_2$ fails to be $(1/2)$-Lipschitz on $A_1 \cup A_2$.
- **Sharp repair**: Require $C \ge 1$ (which is automatically forced whenever both $A_1 \setminus A_2$ and $A_2 \setminus A_1$ are nonempty by the triangle inequality, proved in `Papers.arxiv_2410_22294.one_le_of_transition_nonempty`). Every downstream invocation in the paper uses $C \ge 1$ (specifically $C = 1$, $C = 2$, $C = 2 L^2$, and $C = 12 L^2$), so no subsequent theorem is affected. The repaired statement is formalized as `Papers.arxiv_2410_22294.dist_le_mul_gluePair_of_transition` (backed by `Metric.dist_le_mul_union_of_transition`).
