# Addendum to "Structure of Seeds in Generalized Cluster Algebras" (`arXiv:2406.07582v1`)

## Formalization Notes

None. All mathematical statements, formulas, and remarks in Tomoki Nakanishi, *Addendum to "Structure of seeds in generalized cluster algebras"*, `arXiv:2406.07582v1` (`24n2.tex`, lines 1–95), formalized faithfully without modification.

## Source & Attribution

- **Title**: *Addendum to "Structure of seeds in generalized cluster algebras"*
- **Author(s)**: Tomoki Nakanishi
- **Copyright**: Copyright © 2024 Tomoki Nakanishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07582 (`arXiv:2406.07582v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Formalized version**: `arXiv:2406.07582v1` (`24n2.tex`, lines 1–95).
- **Completeness**: Every mathematical definition, mutation formula, application, obstruction, and extended structural theorem in the compiled source text is formalized completely and unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2406_07582`, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.CoefficientSemifield`, `TauCeti.generalizedMatrixMutation`, `TauCeti.TropicalIntVec`, `TauCeti.IsSignCoherentVec`, etc.).

## Module Map (`24n2.tex` -> Lean 4)

| Source (`24n2.tex`) | Lean 4 Module | Formalized Content |
| --- | --- | --- |
| Lines 31–41, 80 | `Papers/arxiv_2406_07582/SemifieldProjection.lean` | Semiring completion $\mathbb{P} \sqcup \{0\}$ (`SemifieldAdjoinZero`), cone embedding $\mathbb{Z}_{\ge 0}\mathbb{P} \hookrightarrow \mathbb{Z}\mathbb{P}$ (`coneToGroupRing`), canonical projection $z_{i,s} \mapsto \tilde z_{i,s} \in \mathbb{P} \sqcup \{0\}$ (`semifieldTilde`), `AddendumExchangeData`, and denominator zero-summand omission (`addendumYDenom`). |
| Lines 42–79 | `Papers/arxiv_2406_07582/ExtendedSeedMutation.lean` | Extended $Y$-seed and cluster-variable mutation formulas (`addendumYTupleMutation`, `addendumXTupleMutation`) replacing `(2.5)` and `(2.6)` of `[Nak15]`, sign independence in $\varepsilon \in \{1, -1\}$, $\hat y$-mutation compatibility (`[Nak15, Prop. 2.7]`), seed involutivity, and `ClusterAmbientField`. |
| Lines 82–83 | `Papers/arxiv_2406_07582/GyodaMarkovApplication.lean` | Trivial semifield specialization $\mathbb{P} = \mathbf{1}$ (`PUnit`), exact identification with Gyoda--Matsushita generalized Markov seed mutation (`[GM23]`), preservation of the generalized Markov invariant, and infinite positive-integer mutation orbits. |
| Lines 84–86 | `Papers/arxiv_2406_07582/ChekhovShapiroObstruction.lean` | Positive Chekhov--Shapiro (`[CS14]`) / `[Nak15]` Section 2A exchange-polynomial correspondence when $z_{i,s} \in \mathbb{P}$, and sharp group-ring, rational, and tropical obstructions whenever some $z_{i,s} \notin \mathbb{P}$. |
| Lines 87–89 (`[Nak15, Props. 3.10 & 3.14]`) | `Papers/arxiv_2406_07582/TropicalCAndGVectors.lean` | Tropical specialization into `TropicalIntVec K`, generalized $c$- and $g$-matrices along mutation words (`addendumCMatrixAtWord`, `addendumGMatrixAtWord`), and fundamental duality $G_w B_w = B^0 C_w^T$ (`addendumGMatrix_mul_generalizedMatrixAtWord`). |
| Lines 87–89 (`[Nak15, Prop. 3.12, Thms. 3.22–3.23]`) | `Papers/arxiv_2406_07582/SeparationAndPeriodicity.lean` | Field and semifield $F$-polynomial evaluations $F_i^w\vert_{\mathcal{F}}(\hat{\mathbf{y}}, \mathbf{z})$ and $F_i^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}})$, extended $y$- and $x$-separation formulas (`addendumYSeed_mutateWord_y_separation`, `addendumSeed_mutateWord_x_separation`), extended tropical periodicity (`addendumSeed_nu_periodic_of_separation`), and rank-1 period-2 verification (`rankOne_generalized_period_two`). |
| Umbrella | `Papers/arxiv_2406_07582.lean` | Public re-export of all six modules. |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2406_07582'
lake exe axioms --module 'Papers.arxiv_2406_07582'
```
