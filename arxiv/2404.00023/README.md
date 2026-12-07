# Conciseness on Normal Subgroups and New Concise Words from Outer Commutator Words (`arXiv:2404.00023`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gustavo A. Fernández-Alcober and Matteo Pintonello, *"Conciseness on normal subgroups and new concise words from outer commutator words"* (`arXiv:2404.00023`). All theorems, definitions, and non-vacuity/sharpness witnesses in `Papers/arxiv-2404.00023/` are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no megatheorems, and no conjecture hypotheses.

## Source & Attribution

- **Title**: *Conciseness on normal subgroups and new concise words from outer commutator words*
- **Author(s)**: Gustavo A. Fernández-Alcober, Matteo Pintonello
- **Copyright**: Copyright © 2024 Gustavo A. Fernández-Alcober, Matteo Pintonello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00023 (`arXiv:2404.00023v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Compiled source coverage**: All six numbered/lettered results in `main.tex` (Theorems A, B, 1.1, 1.2 and Corollaries 1.3, 1.4) are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Explicit convention note**: In Theorem 1.2, the paper's convention $\mathbb{N} = \{1, 2, \dots\}$ is formalized explicitly as `0 < n i` (`n : Fin r → ℕ`), matching `n_i ∈ ℤ \ {0}` in Corollary 1.3; `sharpness_witness_zero_exponent_multiplicative_int` exhibits failure when `n 0 = 0`. In the same theorem, the "(m, r, n₁, …, nᵣ)-bounded order" conclusion is witnessed explicitly by `ocwConciseOrderBound m r n`.

## Result Map

All declarations live in `namespace Papers.arxiv_2404_00023`.

| Paper result (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Theorem A (`main.tex:115-119`) | `theorem_A`, `theorem_A_of_disjoint`, `theorem_A_power` |
| Theorem B (`main.tex:123-128`) | `theorem_B` |
| Theorem 1.1 (`main.tex:164-184`) | `linearSeriesRecipe`, `linearSeriesWitness`, `theorem_linear_series_ocw`, `theorem_linear_series_ocw_word` |
| Theorem 1.2 (`main.tex:422-435`) | `ocwConciseOrderBound`, `theorem_ocw_concise_most_general_tree`, `theorem_ocw_concise_most_general` |
| Corollary 1.3 (`main.tex:516-521`) | `substDisjoint`, `corollary_ocw_of_non_comm_concise`, `corollary_ocw_of_non_comm_concise_of_disjoint`, `corollary_ocw_of_non_comm_concise_power` |
| Corollary 1.4 (`main.tex:525-529`) | `corollary_ocw_concise_on_normal_tree`, `corollary_ocw_concise_on_normal` |
| Non-vacuity & sharpness witnesses | `nonvacuity_witness_perm_fin_three`, `nonvacuity_witness_solvable_two_perm_fin_four`, `nonvacuity_witness_cubes_perm_fin_four`, `sharpness_witness_zero_exponent_multiplicative_int` |

## Module Layout

- `Papers/arxiv-2404.00023.lean` — root export module importing all paper submodules.
- `Papers/arxiv-2404.00023/Defs.lean` — tree height utilities, slot evaluation (`evalAtSlot`), linearity modulo normal subgroups (`IsLinearAtSlotMod`), linearity lifting lemmas, `LinearSeriesRecipe`/`LinearSeriesWitness`, and base linear series (`height = 0, 1`).
- `Papers/arxiv-2404.00023/LinearSeriesCombine.lean` — inductive `h ≥ 2` combination (`combineRecipe`, `combineWitness`) via P. Hall's Three Subgroups Lemma.
- `Papers/arxiv-2404.00023/LinearSeries.lean` — Theorem 1.1 (`theorem_linear_series_ocw`, `theorem_linear_series_ocw_word`) and length bound `linearSeriesRecipe_len_le`.
- `Papers/arxiv-2404.00023/BoundedConciseness.lean` — Theorem 1.2, Corollaries 1.3 and 1.4, Theorems A and B, and concrete non-vacuity and sharpness witnesses.

Reusable background carriers and general results used by this formalization live in `PaperLib.GroupTheory.VerbalConciseness.{NormalSubset,OuterCommutator,OuterCommutatorHeight,ExtendedWord}` and `PaperLib.GroupTheory.Profinite.StrongConciseness`.
