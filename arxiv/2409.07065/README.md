# Fast Simulation of Cellular Automata by Self-Composition (`arXiv:2409.07065`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Joseph Natal and Oleksiy Al-saadi, *Fast Simulation of Cellular Automata by Self-Composition* (`arXiv:2409.07065`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero custom axioms.

## Source & Attribution

- **Title**: *Fast Simulation of Cellular Automata by Self-Composition*
- **Author(s)**: Joseph Natal, Oleksiy Al-saadi
- **Copyright**: Copyright © 2025 Joseph Natal, Oleksiy Al-saadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07065 (`arXiv:2409.07065v2`, version `v3`, updated `2025-11-04`); DOI: https://doi.org/10.25088/ComplexSystems.34.3.259; Published (cs.CC, DOI 10.25088/ComplexSystems.34.3.259)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Computational Model

The formalization faithfully models one-dimensional two-color cellular automata (`CellularAutomaton`), their colored De Bruijn graphs (`DeBruijnGraph`), local rule composition (`ruleComp`), and `k`-fold self-composition (`ruleFold`). All algorithmic time and space bounds (Lemmas 6 and 7, Theorem 8, and Corollary 9) are verified on the canonical unit-cost Word RAM model (`Cslib.WordRAM` from `cslib-frontier`, with logarithmic word width `w = O(log n)`) via explicit uniform `Cslib.WordRAM.Code .standard` programs certified by `Cslib.WordRAM.ExecBounded` (simultaneously bounding instruction count and maximum memory address).

## Module & Theorem Map

| Source Item (`unformatted.tex`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2, Eqs. (1)–(5) | `Defs.lean` | `CellularAutomaton`, `globalUpdate`, `configAt`, `simpleSeed`, `rule150`, `rule30`, `rule30_eq_algebraic`, `rule30_eq_wolfram`, `rule150_eq_wolfram` |
| Definition 1 (`def:deB`, L143–146) | `Defs.lean` | `DeBruijnGraph`, `deBruijnNextVertex`, `DeBruijnGraph.edgeColor`, `DeBruijnGraph.walk_computes_globalUpdate` |
| Definition 2 (`def:composition`, L154–160) | `Defs.lean` | `ruleComp`, `globalUpdate_ruleComp`, `ruleComp_assoc` |
| Lemma 3 (`lem:doubler`, L166–169) | `SelfComposition.lean` | `CellularAutomaton.doubler`, `lemma_doubler` |
| Table 1 (L195–207) | `Defs.lean` | `rule30_kFold_1_eq_wolfram`, `rule30_kFold_2_eq_wolfram` |
| Definition 4 (`def:folding`, L217–220) | `Defs.lean` | `ruleFold`, `IsKFoldComposition`, `CellularAutomaton.kFold`, `globalUpdate_ruleFold` |
| Lemma 5 (`lem:kfoldcomplexity`, L225–228) | `SelfComposition.lean` | `lemma_kfold_evolution` (sharp repair), `lemma_kfold_literal_counterexample`, `rule30CA_standing_hypotheses` |
| Lemma 6 (`lem:fastFold`, L244–248) | `WordRAMFold.lean` | `FastFold.code`, `FastFold.execBounded`, `lemma_fastFold` |
| Lemma 7 (`lem:fastRadius`, L266–269) | `WordRAMWalk.lean` | `DeBruijnWalk.code`, `DeBruijnWalk.execBounded`, `lemma_fastRadius` |
| Eqs. (10)–(11) (L288–296) | `Asymptotics.lean`, `WordRAMChooseK.lean` | `lambertW0`, `optimalKReal`, `optimalKReal_eq_bigequality`, `optimalK`, `optimalK_eq_floor_optimalKReal`, `ChooseK.code`, `ChooseK.execBounded` |
| Theorem 8 (`thr:faster`, L278–281) | `FastSimCore.lean`, `FastSimulation.lean` | `FastSim.code`, `FastSim.execBounded`, `theorem_faster` |
| Corollary 9 (`cor:memUsage`, L299–302) | `FastSimulation.lean` | `corollary_memUsage`, `theorem_faster_and_memUsage`, `rule30_fastSim_nonvacuity`, `rule150_fastSim_nonvacuity` |

## Formalization Notes

- **Generation index in Lemma 5 (`lem:kfoldcomplexity`, `unformatted.tex:225–228`, `arXiv:2409.07065`)**: Under the paper's `1`-indexed generation convention (`X₁` is the initial configuration and `X_{n+1}` is obtained after `n` applications of the local rule, `unformatted.tex:112, 191`), `n - 1` steps of a `k`-fold composition `F` correspond to `k(n - 1)` steps of `H`, i.e., generation `k(n - 1) + 1 = kn - k + 1` of `H`. The text of Lemma 5 prints `X_{kn - 1}ᴴ = X_nᶠ`, which matches `k(n - 1) + 1` only for `k = 2` (Lemma 3). We formalize the compiling counterexample `Papers.arxiv_2409_07065.lemma_kfold_literal_counterexample` on Rule 30 with the simple seed at `k = 3, n = 1` (`X₂ᴴ ≠ X₁ᶠ`) and `k = 3, n = 2` (`X₅ᴴ ≠ X₂ᶠ = X₄ᴴ`) under all standing hypotheses (witnessed by `Papers.arxiv_2409_07065.rule30CA_standing_hypotheses`), and prove the sharp identity `X_{k(n - 1) + 1}ᴴ = X_nᶠ` in `Papers.arxiv_2409_07065.lemma_kfold_evolution`, which powers Theorem 8 and Corollary 9.
