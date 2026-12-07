# Formalization of *3-uniform monotone paths and multicolor Ramsey numbers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *3-uniform monotone paths and multicolor Ramsey numbers*
- **Author(s)**: Andrew Suk, Ji Zeng
- **Copyright**: Copyright © 2024 Andrew Suk, Ji Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15649 (`arXiv:2411.15649v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, corollaries, and proofs from `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Two-sided main relation (Theorem `\ref{main}`)**: For every integer `n ≥ 1`,
  $$r(3; n) \le R(P_{n+2}, \mathcal{J}_n) \le 4^n \cdot r(3; n),$$
  formalized in `multicolorCliqueRamsey_three_le_orderedRamseyFamily_le` on canonical `SimpleGraph.multicolorCliqueRamsey`, `TauCeti.UniformHypergraph.tightPath 3`, and `IsMonotonePathWithJumps n`.
- **Power-path corollary (Corollary 1.4)**: `r(3; n) ≤ R(P_{n+2}, P_{3n}^4)` for every `n ≥ 1` (`multicolorCliqueRamsey_three_le_orderedHypergraphRamsey_powerPath_4`). For `n = 1`, `powerPath 4 3` is edgeless (`4 > 3`) and does not satisfy `IsMonotonePathWithJumps 1`, so the `n = 1` inequality `3 ≤ R(P_3, P_3^4)` is proved directly alongside the `n ≥ 2` jump-family reduction `powerPath_four_mem_jumps`.
- **Generalized lower bound (Theorem 3.1)**: `r(m; n) ≤ R(P_{n+2}, P_{mn}^{m+1})` for all integers `m, n ≥ 3` (`multicolorCliqueRamsey_le_orderedHypergraphRamsey_powerPath_main`).
- **Exponential-growth equivalence (Abstract & Problem `\ref{prob}`)**: `n`-th root inequalities `r(3; n)^(1/n) ≤ R(P_{n+2}, \mathcal{J}_n)^(1/n) ≤ 4 · r(3; n)^(1/n)` for `n ≥ 1`, together with equivalences for exponential upper bounds, eventual upper boundedness, and divergence to `∞` (`exists_pow_ge_multicolorCliqueRamsey_iff_orderedRamseyFamily`, `isBoundedUnder_rpow_inv_multicolorCliqueRamsey_iff`, `tendsto_atTop_rpow_inv_multicolorCliqueRamsey_iff`).

## Module Layout

| Module | Contents | Source section |
|:--- |:--- |:--- |
| `OrderedHypergraph.lean` | Two-color hyperedge subgraphs, `OrderedHypergraphCopy`, `orderedHypergraphRamsey`, `orderedRamseyFamily`, `monotonePath`, `powerPath`, `IsMonotonePathWithJumps` | Section 1 (`main.tex:51-70`) |
| `LowerSetCount.lean` | Bijections `LowerSet (Fin m × Fin n) ≃ {f // Antitone f} ≃ {S ⊆ Fin (m + n) // #S = m}`, `(m + n).choose m` formula, `4 ^ n` bound and pigeonhole lemma | Section 2 (`main.tex:114-118`) |
| `LowerBound.lean` | `jumpGraph`, non-increasing triangle claim `exists_mono_triangle_jumpGraph`, `r(3; n) ≤ R(P_{n+2}, \mathcal{J}_n)`, and Theorem 3.1 (`r(m; n) ≤ R(P_{n+2}, P_{mn}^{m+1})`) | Sections 2–3 (`main.tex:76-95, 132-134`) |
| `UpperBound.lean` | Canonical jump path `canonicalJumpPath` (`I_n`), `α`/`β`/`D(v)` argument, and `R(P_{n+2}, \mathcal{J}_n) ≤ 4 ^ n · r(3; n)` | Section 2 (`main.tex:97-122`) |
| `MainResults.lean` | Main two-sided theorem, Corollary 1.4 (`n ≥ 1`), Theorem 3.1 re-export, `n`-th root equivalences, and concrete `n = 1, 2` witnesses | Abstract, Sections 1 & 3 (`main.tex:25-70, 132-134`) |
| `Papers/arxiv_2411_15649.lean` | Root module re-exporting all five submodules | All sections |

## Concrete Witnesses

`concrete_witnesses_one_and_two` verifies exact small-case values and bounds on nontrivial intended-domain objects:
- `r(3; 1) = 3` and `r(3; 2) = 6`;
- `canonicalJumpPath 1 ∈ IsMonotonePathWithJumps 1` and `canonicalJumpPath 2 ∈ IsMonotonePathWithJumps 2`, while `monotonePath 5 ∉ IsMonotonePathWithJumps 2`;
- `3 ≤ R(P_3, \mathcal{J}_1) ≤ 12`, `6 ≤ R(P_4, \mathcal{J}_2) ≤ 96`, `3 ≤ R(P_3, P_3^4)`, and `6 ≤ R(P_4, P_6^4)`.
