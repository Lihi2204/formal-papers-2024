# On Isolated Gaps of Numerical Semigroups of Embedding Dimension Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Shubh N. Singh and Ranjan K. Ram
- **Title**: *On Isolated Gaps of Numerical Semigroups of embedding dimension two*
- **Preprint / Publication**: `arXiv:2406.09848v1`; *Communications in Algebra* (2024), DOI: `10.1080/00927872.2024.2439500`
- **Umbrella module**: `Papers.arxiv_2406_09848` (`Papers/arxiv_2406_09848.lean`)

## Formalization Notes

**Paper**: Shubh N. Singh and Ranjan K. Ram, *On Isolated Gaps of Numerical Semigroups of embedding dimension two*, `arXiv:2406.09848v1` (*Communications in Algebra*, 2024, DOI: `10.1080/00927872.2024.2439500`).

---

### 1. Converse Scope in Lemma 4.3

- **Source location**: `main.tex` (`arXiv:2406.09848v1`), Section 4, Lemma 4.3 (`\label{lem-Ii(S)-elements-form}`, lines 390–398).
- **Source statement and proof step**: For $S = \langle a, b \rangle$ (with relatively prime $1 < a < b$) and $i \in [1, a - 1]$ such that $I_{i, a}(S) \neq \varnothing$, Lemma 4.3 states that
  $$x \in I_{i, a}(S) \iff x = h_i + k a \text{ for some } k \in \mathbb{N},$$
  where $h_i = \min I_{i, a}(S)$. In the converse direction (line 397), the proof observes $x = h_i + k a \equiv i \pmod{a}$ and concludes $x \in I_{i, a}(S)$.
- **Note**: By definition (Section 3, line 233), $I_{i, a}(S) = \{s \in I(S) \colon s \equiv i \pmod{a}\} \subseteq I(S)$ is finite, whereas $\{h_i + k a \colon k \in \mathbb{N}\}$ is infinite and meets $S$ for all sufficiently large $k \in \mathbb{N}$ (in fact, for every $k \ge |u|$, since $h_i + |u| a \in b\mathbb{N} \subseteq S$). Thus the congruence $h_i + k a \equiv i \pmod{a}$ yields membership in $I_{i, a}(S)$ only when $x$ is also required to lie in $I(S)$ (or equivalently when $k < |u|$). Only the unconditional forward implication $x \in I_{i, a}(S) \implies \exists k \in \mathbb{N},\; x = h_i + k a$ is used downstream (in the proof of Lemma 4.6, line 436), so all subsequent results in Section 4 are unaffected.
- **Lean counterexample on genuine carriers** (in `namespace Papers.arxiv_2406_09848`):
  - `Papers.arxiv_2406_09848.counterexample_isolatedGapsMod_iff_nine_thirteen` (`Papers/arxiv_2406_09848/BlockProgression.lean`): on the numerical semigroup $S = \langle 9, 13 \rangle$ from Examples 3.5 and 4.10, all standing and local assumptions hold ($1 < 9 < 13$, $\gcd(9, 13) = 1$, $i = 1 \in [1, 8]$, $I_{1, 9}(S) = \{64, 73, 82\} \neq \varnothing$, $h_1 = 64$), while for $k = 3 \in \mathbb{N}$ we have $h_1 + 3 \cdot 9 = 64 + 27 = 91 = 7 \cdot 13 \in S$, so $91 \notin I_{1, 9}(S)$ (`Papers.arxiv_2406_09848.notMem_isolatedGapsMod_closure_nine_thirteen_91`).
  - `Papers.arxiv_2406_09848.not_forall_mem_isolatedGapsMod_iff_exists_add_mul` (`Papers/arxiv_2406_09848/BlockProgression.lean`): for every numerical semigroup $S$ and every $m \neq 0$, taking $k = c(S)$ places $h_i + c(S) m \ge c(S)$ inside $S$ and therefore outside $I_{i, m}(S)$.
- **Amended Lean statements**:
  - `Papers.arxiv_2406_09848.exists_eq_minIsolatedGapMod_add_mul_of_mem` (`BlockProgression.lean`): unconditional forward implication $x \in I_{i, m}(S) \implies \exists k \in \mathbb{N},\; x = h_i + k m$.
  - `Papers.arxiv_2406_09848.mem_isolatedGapsMod_iff_exists_add_mul_of_mem_isolatedGaps` (`BlockProgression.lean`): under $I_{i, m}(S) \neq \varnothing$ and $x \in I(S)$, $x \in I_{i, m}(S) \iff \exists k \in \mathbb{N},\; x = h_i + k m$.
  - `Papers.arxiv_2406_09848.mem_isolatedGapsMod_closure_pair_iff_exists_lt` (`IsolatedGaps.lean`): for arbitrary $x \in \mathbb{N}$ under the standing two-generator hypotheses, $x \in I_{i, a}(\langle a, b \rangle) \iff \exists k < |u|,\; x = h_i + k a$.

## Source & Attribution

- **Title**: *On Isolated Gaps of Numerical Semigroups of embedding dimension two*
- **Author(s)**: Shubh N. Singh, Ranjan K. Ram
- **Copyright**: Copyright © 2024 Shubh N. Singh, Ranjan K. Ram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09848 (`arXiv:2406.09848v1`, formalized from `arXiv:2406.09848v1`); DOI: https://doi.org/10.1080/00927872.2024.2439500; *Communications in Algebra* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, and concrete example in `arXiv:2406.09848v1` (Sections 1–4) is formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. All declarations in `Papers/arxiv_2406_09848/` are scoped inside `namespace Papers.arxiv_2406_09848`.

Numerical semigroups are represented directly as additive submonoids `S : AddSubmonoid ℕ` satisfying `AddSubmonoid.IsNumericalSemigroup`, reusing `AddSubmonoid.numericalGaps`, `AddSubmonoid.numericalGenus`, `AddSubmonoid.numericalConductor`, `AddSubmonoid.numericalFrobenius`, `AddSubmonoid.aperySet`, `AddSubmonoid.IsSymmetricNumerical`, and `AddSubmonoid.minimalGenerators`. For a numerical semigroup $S = \langle a, b \rangle$ generated by coprime integers $1 < a < b$ with definitely least solution $(u, v)$ of $a x + b y = 1$, the formalization establishes:

1. **Exact isolated-gap count**: $\# I(\langle a, b \rangle) = |u v|$, via the Frobenius reflection bijection $\alpha \colon T(S) \to I(S)$, $x \mapsto F(S) - x$, and the rectangle parameterization $T(\langle a, b \rangle) = \{a \lambda_1 + b \lambda_2 \colon 0 \le \lambda_1 < |u|,\; 0 \le \lambda_2 < |v|\}$.
2. **Uniform residue-block structure**: the congruence partition $\{I_{i, a}(\langle a, b \rangle) \neq \varnothing \colon 1 \le i \le a - 1\}$ of $I(\langle a, b \rangle)$ is uniform with $|v|$ blocks, each of cardinality $|u|$.
3. **Explicit enumeration and matrix representation**: the smallest isolated gap satisfies
   $$h = \min I(\langle a, b \rangle) = F(\langle a, b \rangle) - (|u| - 1) a - (|v| - 1) b = a b - |u| a - |v| b,$$
   the minimal isolated gaps modulo $a$ are $h + j b$ ($0 \le j < |v|$), and the $|v| \times |u|$ matrix $L(S)(i, j) = h + (i - 1) b + (j - 1) a = F(S) - (|u| - j) a - (|v| - i) b$ enumerates $I(\langle a, b \rangle)$ bijectively.

See `## Formalization Notes` for a minor scope note on the converse of Lemma 4.3.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_09848/DiophantineLeastSolution.lean` | Set partitions (`IsPartitionOn`), uniform partitions (`IsUniformPartitionOn`), Levit's definitely least solution (`IsDefinitelyLeastSolution`, `definitelyLeastSolution`), Lemma 2.1, sign/bound consequences, and concrete evaluations on `(9, 13)`, `(8, 13)`, `(7, 16)`, and `(7, 11)`. |
| `Papers/arxiv_2406_09848/SemigroupPreliminaries.lean` | Embedding dimension (`embeddingDimension`), two-generator Frobenius/conductor/symmetry formulas, integer-complement symmetry equivalence, Lemma 2.2, isolated gaps `I(S)`, perfect numerical semigroups, `N(S)`, `T(S)`, and `I_{i, m}(S)`. |
| `Papers/arxiv_2406_09848/CombinatorialResults.lean` | Reflection bijection $\alpha \colon T(S) \simeq I(S)$ (Proposition 3.1, Notation 3.2), Lemma 3.3, Theorem 3.4 (`#I(⟨a, b⟩) = |uv|`), non-perfection in embedding dimension two, Lemmas 3.7–3.8, Propositions 3.9 and 3.11, uniformity modulo $a$, and Examples 3.5, 3.6, 3.10, and 3.12. |
| `Papers/arxiv_2406_09848/BlockProgression.lean` | Minimal isolated gaps `minIsolatedGap`, `minIsolatedGapMod`, and `minimalIsolatedGapsMod`, Lemmas 4.3–4.6 on arithmetic progressions in residue blocks, plus the standing-assumption counterexample and repaired equivalence for Lemma 4.3. |
| `Papers/arxiv_2406_09848/IsolatedGaps.lean` | Smith's shift, residue, and $\langle a, b, h \rangle$ perfection properties, Theorem 4.1, Propositions 4.2, 4.7, and 4.9, Theorem 4.8, Examples 4.10 and 4.11, the isolated-gap matrix `isolatedGapMatrix`, Corollary 4.12, and the $3 \times 7$ matrix example for $\langle 7, 16 \rangle$. |
| `Papers/arxiv_2406_09848.lean` | Top-level umbrella re-exporting all five modules. |

## Source-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2406_09848`.

| Source item (`arXiv:2406.09848v1`) | Lean declaration(s) |
|:--- |:--- |
| Section 1 (line 78): isolated gap, perfect numerical semigroup | `IsIsolatedGap`, `isolatedGaps`, `IsPerfectNumerical` |
| Section 1 (line 78, `[3, Corollary 4]`): embedding-dimension-two numerical semigroups are not perfect | `not_isPerfectNumerical_closure_pair`, `not_isPerfectNumerical_of_embeddingDimension_eq_two` |
| Section 1 (line 78, `[7, Theorem 3.1]`): $\langle a, b, h \rangle$ is perfect for $h = \min I(\langle a, b \rangle)$ | `two_mul_minIsolatedGap_mem_closure_pair`, `isPerfectNumerical_closure_pair_insert_minIsolatedGap` |
| Section 2 (line 101): partitions and uniform partitions | `IsPartitionOn`, `IsUniformPartitionOn`, `IsPartitionOn.preimage_bijOn`, `IsUniformPartitionOn.ncard_mem_eq_of_ncard_eq_mul` |
| Section 2 (lines 106, 117, `[1, Theorem 3]`): definitely least solution (d.l.s.) and uniqueness | `IsDefinitelyLeastSolution`, `definitelyLeastSolution`, `IsDefinitelyLeastSolution.unique`, `existsUnique_isDefinitelyLeastSolution`, `existsUnique_isDefinitelyLeastSolution_of_gt_one` |
| Section 2 (line 112): $N(S)$, embedding dimension, symmetry, two-generator symmetry | `sporadicElements`, `embeddingDimension`, `isNumericalSemigroup_and_embeddingDimension_eq_two_iff`, `isSymmetricNumerical_iff_forall_int_sub_mem`, `isSymmetricNumerical_of_embeddingDimension_eq_two` |
| Lemma 2.1 (`\label{le_iff-condition-for-dls}`, lines 124–126) | `isDefinitelyLeastSolution_iff_abs_le_half`, `isDefinitelyLeastSolution_iff_abs_le_half_rat`, `isDefinitelyLeastSolution_iff_two_mul_abs_le`, `isDefinitelyLeastSolution_iff_two_mul_natAbs_le` |
| Lemma 2.2 (`\label{le_rosales-laa05-le1}`, lines 128–130) | `notMem_coe_closure_pair_iff`, `notMem_coe_closure_pair_iff_pos` |
| Section 3 (line 146): $T(S) = \{s \in N(S) \colon s - 1, s + 1 \notin S\}$ | `isolatedDualElements`, `mem_isolatedDualElements_iff_int`, `mem_isolatedDualElements_iff_sub` |
| Proposition 3.1 (`\label{pr_card-of-IS-NS-are-same}`, lines 152–161) and Notation 3.2 (lines 167–169) | `gapReflect`, `bijOn_gapReflect_isolatedDualElements`, `isolatedDualEquivIsolatedGaps`, `ncard_isolatedGaps_eq_ncard_isolatedDualElements` |
| Lemma 3.3 (`\label{le_card-of-the-subset-of-NS}`, lines 176–207) | `isolatedDualElements_closure_pair_eq_image`, `mem_isolatedDualElements_closure_pair_iff`, `ncard_isolatedDualElements_closure_pair`, `ncard_isolatedDualElements_closure_pair_int` |
| Theorem 3.4 (`\label{th_card-of-iso-gaps-set}`, lines 213–215) | `ncard_isolatedGaps_closure_pair`, `ncard_isolatedGaps_closure_pair_int`, `ncard_isolatedGaps_closure_pair_dls` |
| Example 3.5 (`\label{ex-1_card-of-IS}`, lines 220–222, $\langle 9, 13 \rangle$) | `definitelyLeastSolution_9_13`, `ncard_isolatedGaps_closure_9_13`, `isolatedGaps_closure_9_13` |
| Example 3.6 (lines 226–228, $\langle 8, 13 \rangle$) | `definitelyLeastSolution_8_13`, `ncard_isolatedGaps_closure_8_13`, `isolatedGaps_closure_8_13` |
| Section 3 (lines 233–235, `[7, Theorem 2.7]`): $I_{i, m}(S)$ partition and uniformity for $m = a$ | `isolatedGapsMod`, `isolatedGapBlocks`, `isPartitionOn_isolatedGapBlocks`, `isUniformPartitionOn_isolatedGapBlocks_closure_pair` |
| Lemma 3.7 (`\label{le_partition-of-TS}`, lines 242–260) | `isolatedDualPreimageMod`, `isolatedDualBlocks`, `isPartitionOn_isolatedDualBlocks`, `modEq_of_mem_isolatedDualPreimageMod` |
| Lemma 3.8 (`\label{le_no-of-cells-in TS}`, lines 267–304) | `ncard_isolatedDualBlocks_closure_pair`, `ncard_isolatedDualBlocks_closure_pair_int` |
| Proposition 3.9 (`\label{pr_no-of-cells-in IS}`, lines 309–314) | `ncard_isolatedGapBlocks_closure_pair`, `ncard_isolatedGapBlocks_closure_pair_int` |
| Example 3.10 (`\label{ex_no-of-blocks}`, lines 320–331, $\langle 7, 16 \rangle$) | `definitelyLeastSolution_7_16`, `ncard_isolatedGapBlocks_closure_7_16`, `isolatedGaps_closure_7_16`, `isolatedGapsMod_closure_7_16_1` .. `isolatedGapsMod_closure_7_16_6` |
| Proposition 3.11 (`\label{pr_card-of-cells-in IS}`, lines 337–339) | `ncard_mem_isolatedGapBlocks_closure_pair`, `ncard_isolatedGapsMod_closure_pair`, `ncard_isolatedGapsMod_closure_pair_int` |
| Example 3.12 (`\label{ex_three-blocks-elements}`, lines 344–346, $\langle 7, 16 \rangle$) | `ncard_mem_isolatedGapBlocks_closure_7_16` |
| Section 4 (lines 353, 358, `[7, Theorem 2.11, Proposition 3.3]`): $h = \min I(S)$, shift and residue properties | `minIsolatedGap`, `exists_eq_minIsolatedGap_add_of_mem_isolatedGaps`, `minIsolatedGap_eq_one_or_mod_eq` |
| Section 4 (line 369): minimal isolated gaps modulo $a$ ($h_i = \min I_{i, a}(S)$) | `minIsolatedGapMod`, `minimalIsolatedGapsMod`, `isLeast_isolatedGapsMod_minIsolatedGapMod` |
| Theorem 4.1 (`\label{th_minimal-isolated-gaps}`, lines 372–374) | `isLeast_minIsolatedGap_add_mul_mem_range_mul`, `minimalIsolatedGapsMod_closure_pair_eq_of_isLeast` |
| Proposition 4.2 (`\label{pr_min-iso-gaps}`, lines 379–382) | `minimalIsolatedGapsMod_closure_pair`, `ncard_minimalIsolatedGapsMod_closure_pair`, `ncard_minimalIsolatedGapsMod_closure_pair_int` |
| Lemma 4.3 (`\label{lem-Ii(S)-elements-form}`, lines 390–398; see `## Formalization Notes`) | `exists_eq_minIsolatedGapMod_add_mul_of_mem`, `mem_isolatedGapsMod_iff_exists_add_mul_of_mem_isolatedGaps`, `mem_isolatedGapsMod_closure_pair_iff_exists_lt`, `counterexample_isolatedGapsMod_iff_nine_thirteen` |
| Lemma 4.4 (`\label{le_either-in-S-or-IS}`, lines 403–408) | `add_mem_or_mem_isolatedGapsMod`, `add_mem_or_mem_isolatedGapsMod_closure_pair` |
| Lemma 4.5 (`\label{le_smallest-n-x+na-in-bN}`, lines 413–422) | `exists_mul_eq_of_isLeast_add_mul_mem`, `dvd_of_isLeast_add_mul_mem`, `exists_isLeast_add_mul_mem_closure_pair` |
| Lemma 4.6 (`\label{le_elements-of-each-cells}`, lines 427–438) | `isolatedGapsMod_closure_pair_eq_of_isLeast`, `exists_isLeast_minIsolatedGapMod_add_mul_mem_range_mul` |
| Proposition 4.7 (`\label{pr_block-isolated-gaps}`, lines 445–448) | `isLeast_minIsolatedGapMod_add_mul_eq_fst_natAbs`, `isolatedGapsMod_closure_pair` |
| Theorem 4.8 (`\label{th_list-of-isolated-gaps}`, lines 455–465) | `isolatedGaps_closure_pair_eq_biUnion` |
| Proposition 4.9 (`\label{pr_min-isolated-gap}`, lines 476–482) | `coe_minIsolatedGap_closure_pair`, `minIsolatedGap_closure_pair`, `minIsolatedGap_closure_pair_eq_mul_sub`, `minIsolatedGap_add_natAbs_mul_eq`, `minIsolatedGap_closure_pair_dls` |
| Example 4.10 (lines 489–492, $\langle 9, 13 \rangle$) | `minIsolatedGap_closure_9_13` |
| Example 4.11 (lines 497–499, $\langle 7, 11 \rangle$) | `definitelyLeastSolution_7_11`, `numericalFrobenius_closure_7_11`, `minIsolatedGap_closure_7_11`, `isolatedGaps_closure_7_11` |
| Matrix $L(S)$ and $\langle 7, 16 \rangle$ matrix example (lines 504–525) | `isolatedGapMatrix`, `isolatedGapMatrix_apply`, `injective_uncurry_isolatedGapMatrix`, `range_uncurry_isolatedGapMatrix`, `minIsolatedGap_closure_7_16`, `isolatedGapMatrix_closure_7_16` |
| Corollary 4.12 (lines 528–540, Frobenius entry rule for $L(S)$) | `coe_isolatedGapMatrix_apply`, `isolatedGapMatrix_apply_eq_frobenius_sub`, `isolatedGapMatrix_oneBased_int` |
