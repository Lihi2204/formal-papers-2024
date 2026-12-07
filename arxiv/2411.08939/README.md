# Local generation of tilings: the even bicolor Wang tilesets (`arXiv:2411.08939`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juliette Favereau and Mathieu Hoyrup, *Local generation of tilings: the even bicolor Wang tilesets* (`arXiv:2411.08939`, `math.DS`, 2024), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2411_08939`.

## Formalization Notes

1. **Finite pattern domain in Definition 3.2 (`content2.tex`, Section 3.1, line 156)**
   - **Source statement**: In `arXiv:2411.08939` (`content2.tex`, Section 3.1, Definition 3.2, line 156), an `(r, v)`-ramification is stated with an arbitrary subset `F ⊆ ℤ^2` without explicitly restricting `F` to be finite (whereas every application in the article uses the singleton `F = {(0, 0)}`, matching the finite-pattern convention of Favereau–Hoyrup 2024).
   - **Formalization note & counterexample**: If arbitrary infinite subsets `F ⊆ ℤ^2` are permitted (`IsRamifiedUnrestricted` in `Papers/arxiv_2411_08939/ObstructionsL0.lean`), Theorem 3.1 (`thm_obs_C0`) does not hold as stated: the subshift `rowGatedSubshift` belongs to `L^0_2` (`rowGatedSubshift_inL0`) and is weakly mixing (`rowGatedSubshift_isWeaklyMixing`), yet admits `(r, v)`-ramifications using the infinite vertical axis `F = {q ∈ ℤ^2 | q 0 = 0}` (`exists_inL0_isWeaklyMixing_isRamifiedUnrestricted`). Formalizing `IsRamification` with `F : Finset (Zd 2)` restores Theorem 3.1 unconditionally (`not_inL0_of_isRamified_of_isWeaklyMixing`).

## Source & Attribution

- **Title**: *Local generation of tilings: the even bicolor Wang tilesets*
- **Author(s)**: Juliette Favereau, Mathieu Hoyrup
- **Copyright**: Copyright © 2024 Juliette Favereau, Mathieu Hoyrup (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08939 (`arXiv:2411.08939v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, intermediate lemma, proposition, and theorem in the compiled TeX source (`article2.tex`, `\input{abstract2}`, `\input{content2}`) is formalized and proved under standard Lean axioms:

- **Background (Section 2)**: `ℤ^d`-actions, weak factors, weak conjugacies, subshifts, `H`-periodic shifts, Wang tilesets, dynamical mixing properties (`IsTransitive`, `IsStronglyIrreducible`, `IsMixing`, `IsWeaklyMixing`), the local generation classes `L^0_d` and `L^1` with `L^0 ⊊ L^1` (Proposition 2.1), the order-32 symmetry group `SymGroup = K_4 ⋊_φ D_4`, weak conjugacy of symmetric tilesets (Proposition 2.2), and the exact partition of all `255` nonempty even bicolor Wang tilesets into `36` symmetry orbits.
- **Obstructions to `L^0` (Section 3)**: `r`-grafting, finite-support `(r, v)`-ramifications, ramified subshifts, Theorem 3.1 (every ramified weakly mixing `ℤ^2`-subshift lies outside `L^0_2`), a counterexample (`rowGatedSubshift`) showing finite pattern domain `F` is required in Definition 3.2, and Theorem 3.2 (all `8` minimal wire/corner classes `T_1`–`T_8` are ramified and mixing, hence outside `L^0_2`).
- **Obstructions to `L^1` (Section 4)**: the monotone-transition subshift `\overline{ℤ}`, the Erdős–Rado sunflower lemma, Theorem 4.1 (no weakly mixing `ℤ^d`-subshift having `\overline{ℤ}` as a weak factor belongs to `L^1`), the zigzag subshifts `Z` and `Z_0`, and Theorem 4.2 (all `7` transition classes `T_1`–`T_7` lie outside `L^1`).
- **Positive `L^0` Constructions (Section 5)**: higher power presentations `[X]_a` and `X ∈ L^0_d ↔ [X]_a ∈ L^0_d` (Theorem 5.1), `L^0_2` membership of the 6-tile corners-plus-two-even class (`sec5CornersTwoEven`, Lemmas 5.2–5.3), `L^0_2` membership of the 7-tile corners-plus-three-even class (`sec5CornersThreeEven`, Lemma 5.4), and `L^0_2` membership of the full 8-tile even bicolor tileset (`evenTilesFinset`).
- **Complete Classification (Section 6)**: classification of all `36` symmetry orbits and all `255` nonempty even bicolor Wang tilesets into `13` minimal `L^0_2` classes, `8` minimal non-`L^0_2` classes, `7` minimal non-`L^1` classes, and `8` non-minimal classes (`2` empty subshifts and `6` unused-corner classes reducing to smaller `L^0_2` orbits), together with an exact equivalence characterizing `InL0 2 (wangSubshift T)`.

## Module Map

- `Papers/arxiv_2411_08939.lean`: root umbrella exporting all formalization modules.
- `Papers/arxiv_2411_08939/Defs.lean`: foundational symbolic dynamics, mixing, and local-generation exports.
- `Papers/arxiv_2411_08939/LatticeAndShifts.lean`: `ℤ^d` sup-metric geometry, subshifts, weak factors, weak conjugacies, periodic shifts, and Wang tilesets (Sections 2.1–2.2).
- `Papers/arxiv_2411_08939/Mixing.lean`: transitivity, strong irreducibility, mixing, weak mixing, Furstenberg return-time characterization, and invariance under factors/weak conjugacies (Section 2.3).
- `Papers/arxiv_2411_08939/LocalGeneration.lean`: narrow functions, `InL0`, `InL1`, closure properties, and strict inclusion `L^0 ⊊ L^1` (Section 2.4, Proposition 2.1).
- `Papers/arxiv_2411_08939/Symmetry.lean`: the 16 bicolor tiles, 8 even tiles, symmetry group `K_4 ⋊_φ D_4` of order 32, weak conjugacy under symmetries, and exact 36-orbit enumeration (Section 2.5, Proposition 2.2).
- `Papers/arxiv_2411_08939/ObstructionsL0.lean`: `r`-grafting, `(r, v)`-ramifications, Theorem 3.1, and the infinite-support counterexample `rowGatedSubshift` (Section 3.1).
- `Papers/arxiv_2411_08939/WiresRamified.lean`: ramification and failure of strong irreducibility for the eight wire/corner tilesets `T_1`–`T_8` (Sections 3.2–3.4).
- `Papers/arxiv_2411_08939/WiresMixing.lean`: white-boundary and staircase mixing extensions (Lemmas 3.3–3.5) and non-`L^0_2` conclusion for `T_1`–`T_8` (Theorem 3.2).
- `Papers/arxiv_2411_08939/TransitionsNotL1.lean`: `\overline{ℤ}`, the Erdős–Rado sunflower lemma, and Theorem 4.1 (Section 4).
- `Papers/arxiv_2411_08939/Section4Tilesets.lean`: weak factor maps onto `\overline{ℤ}` and weak mixing for transition tilesets `T_1`–`T_6` (Section 4, Lemmas 4.3–4.4).
- `Papers/arxiv_2411_08939/Section4Zigzag.lean`: zigzag subshifts `Z` and `Z_0`, conjugacy `Z ≃ X_{T_7}`, and non-`L^1` proof for all seven tilesets `T_1`–`T_7` (Theorem 4.2).
- `Papers/arxiv_2411_08939/PositiveL0.lean`: higher power presentations (Theorem 5.1) and positive `L^0_2` constructions for `6`-, `7`-, and `8`-tile classes (Section 5, Lemmas 5.2–5.4, Section 6.8).
- `Papers/arxiv_2411_08939/PositiveSmallOrbits.lean`: `L^0_2` membership and emptiness proofs for the remaining `18` equivalence classes of sizes `1`–`4` (Section 6).
- `Papers/arxiv_2411_08939/Classification.lean`: symmetry-orbit bridge and master classification of all `36` equivalence classes and `255` nonempty even bicolor Wang tilesets (Section 6, Tables 1–2).
