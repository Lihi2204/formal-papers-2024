# Formalization of *Steiner systems S(2,6,121/126), S(2,7,169) based on difference families*

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Items 1–2 below document two formula discrepancies in the compiled text of Section 2 of Ivan Hetman, *"Steiner systems S(2,6,121/126), S(2,7,169) based on difference families"* (`arXiv:2401.08274`, source dated `2025-04-09`; `main.tex`), where in both cases the intended mathematical definition is confirmed immediately by the author's worked numerical examples in the same section and in Section 3; Item 3 documents the deductive coverage and empirical search scope of the Section 3 Java-search claims.

### 1. Short-Orbit Subgroup Block Formula (`main.tex` line 28)

- **Source statement**: In Section 2 ("Algorithm description", `main.tex` line 28), when `k ∣ v`, the last (short-orbit) block in $\mathbb{Z}_v$ is written as
  $$(0, k, 2k, \dots, v - k).$$
- **Note**: The progression $(0, k, 2k, \dots, v - k)$ generates the subgroup of index $k$ and cardinality $v / k$ rather than a block of size $k$ whenever $v \ne k^2$. For $v = 15, k = 3$ it yields $\{0, 3, 6, 9, 12\}$ of size $5 \ne 3$, and for $v = 126, k = 6$ it yields $\{0, 6, 12, \dots, 120\}$ of size $21 \ne 6$. The intended short-orbit subgroup of order $k$—used explicitly by the author on line 32 ($(0, 5, 10)$ for $v = 15, k = 3$) and on line 49 ($\{0, 21, 42, 63, 84, 105\}$ for $v = 126, k = 6$)—is
  $$\left(0, \frac{v}{k}, \frac{2v}{k}, \dots, v - \frac{v}{k}\right).$$
- **Formalization**:
  - Counterexamples (`Papers/arxiv_2401_08274/Section2.lean`): `hetman15WrongShortBlock_card_ne` proves `#hetman15WrongShortBlock = 5 ≠ 3` and shows `{0, 3, 6, 9, 12}` is not a coset of `ZMod.zmodOrderSubgroup 15 3` and has nonzero self-difference multiplicity at `3 : ZMod 15`; `ex2WrongShortBlock_card_ne` proves `#ex2WrongShortBlock = 21 ≠ 6`.
  - Amended statement (`Papers/arxiv_2401_08274/Section2.lean`): `zmodOrderSubgroup_shortOrbit_repair` proves that whenever `0 < v`, `0 < k`, and `k ∣ v`, `ZMod.zmodOrderFinset v k` has cardinality `k` and coincides elementwise with the order-`k` subgroup `ZMod.zmodOrderSubgroup v k`.

### 2. Block Mirroring Transformation Formula (`main.tex` line 32)

- **Source statement**: In Section 2 ("Algorithm description", `main.tex` line 32), when mirroring a block $(b_1, b_2, \dots, b_k)$ with $b_1 = 0$ and $b_2$ fixed, the transformation on the remaining entries ($i \ge 3$) is written as
  $$b_i \mapsto b_1 + (v - b_i).$$
- **Note**: With $b_1 = 0$, $b_i \mapsto b_1 + (v - b_i) \equiv -b_i \pmod v$ does not preserve internal block differences when $b_2 \not\equiv 0 \pmod v$. For $v = 15$ and $(0, 7, 9)$, it produces $\{0, 7, 6\}$, whose difference $7 - 6 = 1$ collides with $12 - 11 = 1$ in the second block $(0, 11, 12)$. The intended reflection about $b_2$—illustrated immediately on line 32 by $(0, 7, 9) \mapsto (0, 7, 13)$ and $(0, 11, 12) \mapsto (0, 11, 14)$, and used throughout Section 3—is
  $$b_i \mapsto (b_2 + v - b_i) \bmod v \quad (z \mapsto b_2 - z \text{ in } \mathbb{Z}_v).$$
- **Formalization**:
  - Counterexample (`Papers/arxiv_2401_08274/Section2.lean`): `hetman15LiteralBadBlock_disproof` proves that `{0, 7, 6} ≠ {0, 7, 13}` and that `![{0, 7, 6}, {0, 11, 12}]` fails to be a `(15, 3, 3, 1)`-relative difference family due to a difference multiplicity of `2` at `1 : ZMod 15`.
  - Amended statements (`Papers/arxiv_2401_08274/Section2.lean`, `Papers/arxiv_2401_08274/Defs.lean`): `hetman15_mirrorBlock_eq` verifies `Finset.mirrorBlock (7 : ZMod 15) {0, 7, 9} = {0, 7, 13}` and `Finset.mirrorBlock (11 : ZMod 15) {0, 11, 12} = {0, 11, 14}`, and `hetman15_corrected_mirror_preserves` (together with `isDifferenceFamily_mirrorNatFamily_iff` and `isRelativeDifferenceFamily_mirrorNatFamily_iff`) proves that `z ↦ b₂ - z` preserves internal difference counts and relative difference families.

### 3. Cyclic Short-Orbit Obstructions and Empirical Search Scope (`main.tex` lines 21, 35, 37, 39, 49, 62)

- **Source statements**: The preprint reports several empirical outputs from the author's external Java backtracking program (explicitly noting on `main.tex` line 21: *"There is no solid proof that presented algorithm is exhaustive or correct"*):
  - Exhaustiveness of the listed difference families in Examples 1–3 (`main.tex` lines 39, 49, 62) and the `(73, 4, 1)` search count `1428546` (`main.tex` line 35).
  - Non-existence of `12` difference families for `k ∈ 7..11` (`main.tex` line 37): `5` ordinary parameter triples with `k ∤ v` (`(127, 7, 1)`, `(113, 8, 1)`, `(145, 9, 1)`, `(169, 8, 1)`, `(181, 10, 1)`) and `7` short-orbit triples with `k ∣ v` (`(133, 7, 1)`, `(120, 8, 1)`, `(153, 9, 1)`, `(176, 8, 1)`, `(190, 10, 1)`, `(231, 11, 1)`, `(175, 7, 1)`).
- **Formalization**:
  - **Ordinary `k ∣ v` arithmetic obstructions (`Papers/arxiv_2401_08274/Example3.lean`)**: `not_isDifferenceFamily_of_dvd` and `main_tex_line37_k_dvd_v_obstructions` rule out ordinary `(v, k, 1)` difference families in every finite additive group `G` for all `7` triples with `k ∣ v` and record the exact full-orbit block counts `(3, 2, 2, 3, 2, 2, 4)` for candidate `(v, k, k, 1)` short-orbit relative difference families.
  - **Deductive cyclic short-orbit relative obstructions (`Papers/arxiv_2401_08274/ShortOrbitObstructions.lean`, `Papers/arxiv_2401_08274/ShortOrbit231.lean`, `Papers/arxiv_2401_08274/Example3.lean`)**: `not_isRelativeDifferenceFamily_120_8_all` proves that no `(120, 8, 8, 1)` relative difference family exists in `ZMod 120` relative to any subgroup `H : AddSubgroup (ZMod 120)`, `not_isRelativeDifferenceFamily_153_9_all` proves that no `(153, 9, 9, 1)` relative difference family exists in `ZMod 153` relative to any subgroup `H : AddSubgroup (ZMod 153)`, and `not_isRelativeDifferenceFamily_231_11_all` proves that no `(231, 11, 11, 1)` relative difference family exists in `ZMod 231` relative to any subgroup `H : AddSubgroup (ZMod 231)` (combined with the `7` ordinary `k ∣ v` obstructions in `main_tex_line37_shortOrbit_obstructions`).
  - **Empirical Java-search reports**: For the remaining `9` negative line-37 claims (`(127, 7, 1)` cited to Baicheva & Topalova 2019, plus the `8` Java-search reports `(133, 7, 7, 1)`, `(113, 8, 1)`, `(145, 9, 1)`, `(169, 8, 1)`, `(176, 8, 8, 1)`, `(181, 10, 1)`, `(190, 10, 10, 1)`, `(175, 7, 7, 1)`), `isRelativeDifferenceFamily_zmod_subgroup_eq` and `main_tex_line37_remaining_necessary_conditions` prove the exact block counts `(3, 2, 2, 3, 2)` / `(3, 3, 2, 4)` and unique cyclic short-orbit subgroup `ZMod.zmodOrderSubgroup v k`, while full non-existence for those `9` parameters, the `(73, 4, 1)` count `1428546`, and exhaustiveness of Examples 1–3 have no deductive proof in the preprint (`main.tex` line 21) and are not formalized in Lean.

## Source & Attribution

- **Title**: *Steiner systems S(2,6,121/126), S(2,7,169) based on difference families*
- **Author(s)**: Ivan Hetman
- **Copyright**: Copyright © 2025 Ivan Hetman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08274 (`arXiv:2401.08274v5`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical constructions, symmetry theorems, Steiner `2`-design developments, multiplier automorphism groups, pairwise multiplier non-equivalence certificates, arithmetic `k ∣ v` non-existence obstructions, and cyclic short-orbit relative non-existence proofs for `(120, 8, 8, 1)`, `(153, 9, 9, 1)`, and `(231, 11, 11, 1)` from Ivan Hetman, *"Steiner systems S(2,6,121/126), S(2,7,169) based on difference families"* (`arXiv:2401.08274`, source dated `2025-04-09`; `main.tex`). All Lean theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Main Formalized Results

- **Difference-family & short-orbit Steiner development**: Development of `(v, k, 1)` difference families and short-orbit `(v, k, k, 1)` relative difference families in finite groups into `(v, k, 1)`-BIBDs and Steiner `2`-designs (`Configuration.IsSteinerTwoDesign`).
- **Mirroring symmetry & reduction**: Block and selective-family mirroring invariance, multiplier equivalence of complementary masks `s` and `fun i ↦ !s i`, induced design isomorphisms, and the `2 ^ (v / (k * (k - 1)) - 1)` reduced-mask count.
- **Worked small-parameter examples (`v = 15, k = 3` and `v = 13, k = 3`)**: Full verification of the `(15, 3, 3, 1)` relative difference family (`35`-block `STS(15)` developments, simultaneous mirroring equivalence, and non-isomorphism of the two reduced mirrorings via Pasch vs anti-Pasch separation) and the `(13, 3, 1)` difference family (`26`-block `STS(13)` developments and mirroring isomorphism via multiplier `2 : (ZMod 13)ˣ`).
- **Example 1 (`(121, 6, 1)`)**: All `6` base families, all `6 × 8 = 48` reduced mirrorings, their `484`-block Steiner systems `S(2, 6, 121)`, and pairwise multiplier non-equivalence of all `48` mirrored families.
- **Example 2 (`(126, 6, 1)`)**: All `8` base `(126, 6, 6, 1)` relative difference families, the omitted short-orbit block `{0, 21, 42, 63, 84, 105}`, all `8 × 8 = 64` reduced mirrorings, their `525`-block Steiner systems `S(2, 6, 126)`, and pairwise multiplier non-equivalence of all `64` mirrored families.
- **Example 3 (`(169, 7, 1)`) & line-37 non-existence obstructions**: All `4` difference families, their `676`-block Steiner systems `S(2, 7, 169)`, exact multiplier automorphism group orders `[1, 1, 3, 3]` (with explicit order-`3` multipliers `22` and `146` for the last two families), pairwise multiplier non-equivalence, reduction of all `2^4 = 16` mirrorings of the first family to the `4` listed representatives, arithmetic non-existence of ordinary `(v, k, 1)` difference families whenever `2 ≤ k` and `k ∣ v` (ruling out ordinary difference families for `(133, 7, 1)`, `(120, 8, 1)`, `(153, 9, 1)`, `(176, 8, 1)`, `(190, 10, 1)`, `(231, 11, 1)`, and `(175, 7, 1)`), and deductive cyclic non-existence of short-orbit `(120, 8, 8, 1)`, `(153, 9, 9, 1)`, and `(231, 11, 11, 1)` relative difference families in `ZMod 120`, `ZMod 153`, and `ZMod 231`. Empirical counts and negative search reports from the author's external Java backtracking program (such as the `(73, 4, 1)` search count `1428546`, computer-exhaustion remarks, and the remaining `9` negative search reports on `main.tex` line 37) describe external program execution rather than deductive theorems (see `## Formalization Notes` §3).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2401_08274`)

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2401_08274/Defs.lean` | `List ℕ`-to-`ZMod v` family conversion, sorting helpers, `mirrorNatBlock`/`mirrorNatFamily`, and concrete families for `(15, 3, 1)`, `(13, 3, 1)`, `(121, 6, 1)`, `(126, 6, 1)`, and `(169, 7, 1)`. |
| `Papers/arxiv_2401_08274/Section2.lean` | BIBD & short-orbit Steiner `2`-design development, mirroring reduction, worked `v = 15, k = 3` and `v = 13, k = 3` theorems, and Section 2 formalization notes counterexamples and repairs. |
| `Papers/arxiv_2401_08274/SkewCentroidInvariant.lean` | Multiplier-invariant skew-centroid difference multisets and fast sorted-run `List ℕ` signatures. |
| `Papers/arxiv_2401_08274/Example1.lean` | Verification of the `6` base `(121, 6, 1)` families, `48` mirrorings, `484`-block `S(2, 6, 121)` designs, and pairwise multiplier non-equivalence. |
| `Papers/arxiv_2401_08274/Example2.lean` | Verification of the `8` base `(126, 6, 6, 1)` families, short block `{0, 21, 42, 63, 84, 105}`, `64` mirrorings, `525`-block `S(2, 6, 126)` designs, and pairwise multiplier non-equivalence. |
| `Papers/arxiv_2401_08274/Example3.lean` | Verification of the `4` `(169, 7, 1)` families, `676`-block `S(2, 7, 169)` designs, multiplier orders `[1, 1, 3, 3]`, pairwise non-equivalence, `16`-mask mirroring reduction, and combined `k ∣ v` / cyclic short-orbit obstructions. |
| `Papers/arxiv_2401_08274/ShortOrbitObstructions.lean` | Deductive cyclic non-existence proofs (`not_isRelativeDifferenceFamily_120_8_all`, `not_isRelativeDifferenceFamily_153_9_all`) for `(120, 8, 8, 1)` in `ZMod 120` and `(153, 9, 9, 1)` in `ZMod 153` relative to any subgroup `H`. |
| `Papers/arxiv_2401_08274/ShortOrbit231Mod11.lean` | Internal modulo-`11` autocorrelation classification helper (`mod11_classification`) for `ShortOrbit231.lean`. |
| `Papers/arxiv_2401_08274/ShortOrbit231Mod33.lean` | Internal modulo-`33` lift elimination helper (`mod33_aligned_pair_false`) for `ShortOrbit231.lean`. |
| `Papers/arxiv_2401_08274/ShortOrbit231.lean` | Deductive cyclic non-existence proof (`not_isRelativeDifferenceFamily_231_11_all`) for `(231, 11, 11, 1)` in `ZMod 231` relative to any subgroup `H`. |

### Shared Combinatorics Library Modules (`PaperLib`)

- `PaperLib.Combinatorics.DifferenceFamily.Defs`: multiplicative and additive difference families, subgroup-relative difference families, counting identities, transport lemmas, `ZMod.zmodOrderSubgroup`, and `mergeSort` verification certificates.
- `PaperLib.Combinatorics.DifferenceFamily.Development`: indexed and set-family BIBD/Steiner development, short-orbit subgroup development, multiplier equivalence, multiplier automorphism subgroups, and the `ZMod` unit-automorphism bridge.
- `PaperLib.Combinatorics.DifferenceFamily.Mirroring`: block and selective family mirroring, complementary mask equivalence, reduced-mask counting, and triple-difference correlation signatures.

## Source Correspondence

- **Section 1 ("Introduction", `main.tex` line 26)**: `diffFamily_produces_bibd`, `shortOrbit_diffFamily_produces_bibd`.
- **Section 2 ("Algorithm description", `main.tex` lines 28–32)**:
  - Mirroring invariance and `2 ^ (v / (k * (k - 1)) - 1)` reduced count: `mirroring_preserves_and_reduces`.
  - Worked `v = 15, k = 3` relative difference family and `35`-block `STS(15)` developments: `hetman15_isRelativeDifferenceFamily`, `hetman15_develops_steiner`, `hetman15_simultaneous_mirror_equiv`, `hetman15_reducedMirrors_not_multiplierEquiv`, `not_isAntiPasch_hetman15_reducedMirrors_zero`, `isAntiPasch_hetman15_reducedMirrors_one`, `hetman15_reducedMirrors_not_steinerIso`, `hetman15_reducedMirrors_not_configIso`.
  - Worked `v = 13, k = 3` difference family and `26`-block `STS(13)` developments: `hetman13_isDifferenceFamily`, `hetman13_develops_steiner`, `hetman13_mirroring_multiplierEquiv`, `hetman13_mirroring_configIso`.
  - Formula discrepancies on lines 28 and 32: see `## Formalization Notes`.
- **Section 3 ("Results", `main.tex` lines 37–67)**:
  - Arithmetic `k ∣ v` and cyclic short-orbit non-existence obstructions (line 37): `not_isDifferenceFamily_of_not_dvd`, `not_isDifferenceFamily_of_dvd`, `isRelativeDifferenceFamily_counting_dvd`, `isRelativeDifferenceFamily_zmod_subgroup_eq`, `main_tex_line37_k_dvd_v_obstructions`, `main_tex_line37_shortOrbit_obstructions`, `main_tex_line37_remaining_necessary_conditions`, `not_isRelativeDifferenceFamily_120_8`, `not_isRelativeDifferenceFamily_120_8_all`, `not_isRelativeDifferenceFamily_153_9`, `not_isRelativeDifferenceFamily_153_9_all`, `not_isRelativeDifferenceFamily_231_11`, `not_isRelativeDifferenceFamily_231_11_all`.
  - Example 1 (`(121, 6, 1)`, lines 39–48): `ex1Base_isDifferenceFamily`, `ex1Mirroring_isDifferenceFamily`, `ex1Mirroring_reduction`, `ex1Mirroring_develops_steiner`, `ex1Mirroring_pairwise_not_multiplierEquiv`.
  - Example 2 (`(126, 6, 1)`, lines 49–60): `ex2Base_isRelativeDifferenceFamily`, `ex2Mirroring_isRelativeDifferenceFamily`, `ex2ShortBlock_cosets`, `ex2Mirroring_reduction`, `ex2Mirroring_develops_steiner`, `ex2Mirroring_pairwise_not_multiplierEquiv`.
  - Example 3 (`(169, 7, 1)`, lines 62–67): `ex3Family_isDifferenceFamily`, `ex3Family_develops_steiner`, `ex3Family_nonTrivialMultipliers`, `ex3Family_multiplierSubgroup_card`, `ex3Family_pairwise_not_multiplierEquiv`, `ex3Mirroring_all_masks_equiv`.
