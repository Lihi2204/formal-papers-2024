# Non-Binary Covering Codes for Low-Access Computations (`arXiv:2405.05845v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Non-Binary Covering Codes for Low-Access Computations"* by
Vinayak Ramkumar, Netanel Raviv, and Itzhak Tamo (`arXiv:2405.05845v1`).

## Formalization Notes

The notes below record three minor statement/counting discrepancies identified during the Lean 4
formalization of Vinayak Ramkumar, Netanel Raviv, and Itzhak Tamo, *"Non-Binary Covering Codes for
Low-Access Computations"*, `arXiv:2405.05845v1` (`arXiv.tex`).

---

### 1. Corollary 1 (`\label{cor:F3}`, `arXiv.tex` lines 562–565): Denominator $p$ vs. Block Length $m$

#### Source location and statement (`arXiv:2405.05845v1`)

In Section III (`arXiv.tex`, lines 562–565), Corollary 1 specializes Theorem 2
to $p = 3$ and $\mathcal{A}_3 = \{0, \pm 1\}$ and is printed as:

> **Corollary 1.** *If there exists a (not necessarily linear) code $\mathcal{C}$ of length $m$ and
> covering radius $r$ over $\mathbb{F}_3$, then the pair
> $\left(\frac{m+|\tilde{C}|}{p}, \frac{r+1}{m}\right)$ is $\{0, \pm 1\}$-feasible.*

#### Explanation of the discrepancy

In Theorem 2 (`\label{theorem:Fp}`, `arXiv.tex` lines 527–531), the feasible pair for a code
$\mathcal{C} \subseteq \mathbb{F}_p^m$ of length $m$ and covering radius $r$ is
$\left(\frac{m+|\tilde{\mathcal{C}}|}{m}, \frac{r+1}{m}\right)$. When specializing Theorem 2 to
$p = 3$ in Corollary 1, the denominator of the redundancy ratio was inadvertently written as $p$
rather than the block length $m$ (whereas all applications of Corollary 1 in Section IV,
lines 674–738, divide by the block length $m$).

Because every systematic linear encoding matrix $M \in \mathbb{R}^{k \times n}$ has at least $k$
columns (`Protocol.k_le_n`), every feasible pair $(\alpha, \beta)$ satisfies $\alpha \ge 1$
(`one_le_fst_of_isFeasiblePair`). When $p = 3$, $m = 1$, and $\mathcal{C} = \mathbb{F}_3^1$, every
codeword has Hamming weight at most $1$, so $\tilde{\mathcal{C}} = \emptyset$
(`reducedCode_univ_fin_one_zmod_three`) and $r = 0$. The literal ratio with denominator $p = 3$ is
therefore $\frac{1 + 0}{3} = \frac{1}{3} < 1$, which is not $\{0, \pm 1\}$-feasible.

#### Compiling counterexample and amended statement

- **Counterexample (`Papers.arxiv_2405_05845.not_isFeasiblePair_ternary_univ_div_three`)**:
  In `Papers/arxiv_2405_05845/CoveringSchemes.lean`, we prove that for $m = 1$ and the full code
  $\mathcal{C} = \mathbb{F}_3^1$ (which has covering radius $0$ and $|\tilde{\mathcal{C}}| = 0$),
  `¬ IsFeasiblePair ({0, 1, -1} : Set ℝ) (((1 : ℝ) + (Nat.card (reducedCode (Set.univ : Set (Fin 1 → ZMod 3))) : ℝ)) / 3) (((TauCeti.coveringRadius (Set.univ : Set (Fin 1 → ZMod 3)) : ℝ) + 1) / 1)`.
- **Amended statement (`Papers.arxiv_2405_05845.isFeasiblePair_ternary_of_coveringCode`)**:
  In `Papers/arxiv_2405_05845/CoveringSchemes.lean`, we prove the intended specialization of
  Theorem 2 with denominator $m$:
  `IsFeasiblePair ({0, 1, -1} : Set ℝ) (((m : ℝ) + (Nat.card (reducedCode C) : ℝ)) / (m : ℝ)) (((TauCeti.coveringRadius C : ℝ) + 1) / (m : ℝ))`.

---

### 2. Section IV Repetition Code (`arXiv.tex` lines 677–679): Reduced Cardinality $\tilde{c}$ at $i = 1$

#### Source location and statement (`arXiv:2405.05845v1`)

In Section IV, paragraph *"Repetition code"* (`arXiv.tex`, lines 677–679), the paper writes:

> *It is readily verified that the repetition code $\mathcal{C} = \operatorname{span}_{\mathbb{F}_3}\{\bar{\mathbf{1}}\} \subseteq \mathbb{F}_3^i$ is a code of size $3$ and covering radius $r = \lfloor \frac{2i}{3} \rfloor$. It also readily verified that $\tilde{c} = 1$, which gives rise to the $\{0, \pm 1\}$-feasible pairs $\left\{\left(\frac{i+1}{i}, \frac{1 + \lfloor \frac{2i}{3} \rfloor}{i}\right)\right\}_{i \ge 1}$.*

#### Explanation of the discrepancy

By Definition 1 (`\label{def:hatC}`, `arXiv.tex` lines 503–507),
$\mathcal{S} = \{\bar{\mathbf{c}} \in \mathcal{C} \mid w_{\mathrm{H}}(\bar{\mathbf{c}}) \le 1\}$
removes all codewords of Hamming weight at most $1$ before pairing $\pm \bar{\mathbf{c}}$ into
$\tilde{\mathcal{C}}$:
- For $i \ge 2$, the two nonzero constant codewords $\bar{1}^i$ and $\bar{2}^i$ have Hamming weight
  $i \ge 2 > 1$, so $\mathcal{S} = \{\bar{0}\}$ and indeed $|\tilde{\mathcal{C}}| = (3 - 1) / 2 = 1$.
- At $i = 1$, however, $\mathcal{C} = \mathbb{F}_3^1$ consists entirely of words of length $1$ (hence
  Hamming weight $\le 1$), so $\mathcal{S} = \mathcal{C}$ and
  $\tilde{c} = |\tilde{\mathcal{C}}| = 0 \ne 1$. Corollary 1 yields the tighter pair $(1, 1)$ at
  $i = 1$; the weaker pair $\left(\frac{1+1}{1}, \frac{1+0}{1}\right) = (2, 1)$ stated for $i = 1$
  nevertheless remains $\{0, \pm 1\}$-feasible by padding the $1$-node identity protocol with one
  unused storage node.

#### Compiling counterexample and amended statement

- **Counterexample for $i = 1$
  (`Papers.arxiv_2405_05845.natCard_reducedCode_ternaryRepetitionCode_one_ne_one`)**:
  In `Papers/arxiv_2405_05845/TernaryRepetitionHamming.lean`, we prove
  `Nat.card (reducedCode (ternaryRepetitionCode 1)) = 0`
  (`natCard_reducedCode_ternaryRepetitionCode_one`) and hence
  `Nat.card (reducedCode (ternaryRepetitionCode 1)) ≠ 1`.
- **Verified $i \ge 2$ count and full $i \ge 1$ feasible-pair theorem**:
  In `Papers/arxiv_2405_05845/TernaryRepetitionHamming.lean`, we prove
  `Nat.card (reducedCode (ternaryRepetitionCode i)) = 1` for all `2 ≤ i`
  (`natCard_reducedCode_ternaryRepetitionCode`), and prove the stated $\{0, 1, -1\}$-feasible pair
  `IsFeasiblePair ({0, 1, -1} : Set ℝ) (((i : ℝ) + 1) / (i : ℝ)) ((1 + ((2 * i / 3 : ℕ) : ℝ)) / (i : ℝ))`
  for every `0 < i` (`isFeasiblePair_ternaryRepetitionCode`), as well as the asymptotic limit `(1, 2 / 3)`
  (`isFeasiblePair_ternaryRepetitionCode_limit`).

---

### 3. Section IV Amalgamated Codes $\mathcal{C}_i$ (`arXiv.tex` lines 730–738): Reduced Cardinality $\tilde{c}$ for $i \ge 2$

#### Source location and statement (`arXiv:2405.05845v1`)

In Section IV, paragraph *"Expanded Hamming code and its amalgamations"* (`arXiv.tex`,
lines 730–738), the paper amalgamates the $[5, 3]_3$ expanded Hamming code with the ternary
$i$-repetition code ($i \ge 1$) to obtain the linear code $\mathcal{C}_i \subseteq
\mathbb{F}_3^{i+4}$ of length $m = i + 4$, cardinality $27$, and covering radius at most
$r = 1 + \lfloor 2i / 3 \rfloor$, spanned by
$$\begin{pmatrix}
\bar{0} & \bar{1} & \bar{1} & \bar{1} & \bar{0}^i \\
\bar{1} & \bar{0} & \bar{1} & \bar{2} & \bar{0}^i \\
\bar{0} & \bar{0} & \bar{0} & \bar{0} & \bar{1}^i
\end{pmatrix},$$
and states (`arXiv.tex`, line 738):

> *It can be verified that $\tilde{c} = 12$, which implies the $\{0, \pm 1\}$-feasibility of the
> pair $\left\{\left(\frac{i+16}{i+4}, \frac{\lfloor \frac{2i}{3} \rfloor + 2}{i+4}\right)\right\}_{i \ge 1}$.*

#### Explanation of the discrepancy

By Definition 1 (`\label{def:hatC}`, `arXiv.tex` lines 503–507; see also line 672),
$\mathcal{S} = \{\bar{\mathbf{c}} \in \mathcal{C}_i \mid w_{\mathrm{H}}(\bar{\mathbf{c}}) \le 1\}$
consists of the codewords of Hamming weight at most $1$, and $\tilde{c} = |\tilde{\mathcal{C}}_i| =
|\mathcal{C}_i \setminus \mathcal{S}| / 2$.

Each codeword of $\mathcal{C}_i$ has the form $(\mathbf{h}, a^i)$ where $\mathbf{h}$ belongs to the
$[4, 2]_3$ Hamming code $\mathcal{H}$ ($9$ codewords) and $a \in \mathbb{F}_3$. Since every nonzero
codeword of $\mathcal{H}$ has Hamming weight $3$, the $24$ codewords with $\mathbf{h} \ne \bar{0}$
all have Hamming weight at least $3 > 1$. For $\mathbf{h} = \bar{0}$:
- When $i = 1$ ($\mathcal{C}_1$ is the $[5, 3]_3$ expanded Hamming code), the two nonzero codewords
  $(\bar{0}, \bar{0}, \bar{0}, \bar{0}, \bar{1})$ and $(\bar{0}, \bar{0}, \bar{0}, \bar{0}, \bar{2})$
  have Hamming weight $1$ and therefore belong to $\mathcal{S}$. Thus $|\mathcal{S}| = 3$,
  $|\mathcal{C}_1 \setminus \mathcal{S}| = 24$, and $\tilde{c} = 24 / 2 = 12$, giving the feasible
  pair $\left(\frac{1+16}{1+4}, \frac{2}{1+4}\right) = \left(\frac{17}{5}, \frac{2}{5}\right)$
  plotted in Figure 1.
- When $i \ge 2$, however, the two codewords $(\bar{0}, \bar{0}, \bar{0}, \bar{0}, \bar{1}^i)$ and
  $(\bar{0}, \bar{0}, \bar{0}, \bar{0}, \bar{2}^i)$ have Hamming weight $i \ge 2 > 1$, so they do
  not belong to $\mathcal{S}$. Consequently $\mathcal{S} = \{\bar{0}\}$ has cardinality $1$,
  $|\mathcal{C}_i \setminus \mathcal{S}| = 26$, and Definition 1 yields
  $\tilde{c} = |\tilde{\mathcal{C}}_i| = 26 / 2 = 13 \ne 12$, so Theorem 2 / Corollary 1 gives the
  redundancy ratio $\frac{(i+4) + 13}{i+4} = \frac{i+17}{i+4}$.

#### Compiling counterexample and amended statement

- **Counterexample for $i \ge 2$
  (`Papers.arxiv_2405_05845.natCard_reducedCode_amalgamatedHammingCode_ne_twelve`)**:
  In `Papers/arxiv_2405_05845/AmalgamatedHamming.lean`, we prove that for every $i \ge 2$,
  `lowWeightSubcode (amalgamatedHammingCode i) = {0}`
  (`lowWeightSubcode_amalgamatedHammingCode`),
  `Nat.card (reducedCode (amalgamatedHammingCode i)) = 13`
  (`natCard_reducedCode_amalgamatedHammingCode`), and hence
  `Nat.card (reducedCode (amalgamatedHammingCode i)) ≠ 12`.
- **Verified $i = 1$ statement and repaired $i \ge 2$ statement**:
  In `Papers/arxiv_2405_05845/AmalgamatedHamming.lean`, we prove both:
  1. For $i = 1$: `Nat.card (reducedCode (amalgamatedHammingCode 1)) = 12`
     (`natCard_reducedCode_amalgamatedHammingCode_one`) and
     `IsFeasiblePair ({0, 1, -1} : Set ℝ) (17 / 5) (2 / 5)`
     (`isFeasiblePair_amalgamatedHammingCode_one`).
  2. For $i \ge 2$:
     `IsFeasiblePair ({0, 1, -1} : Set ℝ) (((i : ℝ) + 17) / ((i : ℝ) + 4)) ((((2 * i / 3 : ℕ) : ℝ) + 2) / ((i : ℝ) + 4))`
     (`isFeasiblePair_amalgamatedHammingCode`).

## Source & Attribution

- **Title**: *Non-Binary Covering Codes for Low-Access Computations*
- **Author(s)**: Vinayak Ramkumar, Netanel Raviv, Itzhak Tamo
- **Copyright**: Copyright © 2024 Vinayak Ramkumar, Netanel Raviv, Itzhak Tamo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05845 (`arXiv:2405.05845v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, lemma, proposition, theorem, corollary, and example in
`arXiv:2405.05845v1` (`arXiv.tex`, Sections II, III, and IV,
including the Figure 1 trade-off points and complexity comparisons) is formalized in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, and zero external
megatheorems or conditional conjecture hypotheses. Three minor counting/typographical discrepancies
in Corollary 1 and Section IV of `arXiv:2405.05845v1` are documented in `## Formalization Notes`
alongside compiling counterexamples and amended theorems.

## Canonical Shared Carriers Reused

- `TauCeti.coveringRadius`, `TauCeti.hammingBall`, `TauCeti.card_hammingBall`,
  `TauCeti.hammingDistInf` (`PaperLib.InformationTheory.Coding.SpherePacking`)
- `TauCeti.repetitionCode`, `Matrix.generatedBy`, `TauCeti.LinearCode.IsGeneratorMatrix`
  (`TauCeti.InformationTheory.Coding.Elementary.Basic`, `TauCeti.InformationTheory.Coding.Matrix`)
- `InformationTheory.coordSlice`, `InformationTheory.coordCoveringNorm`,
  `InformationTheory.IsAcceptableCoord`, `InformationTheory.IsNormalCode`,
  `InformationTheory.amalgamatedDirectSum`, `InformationTheory.amalgamatedDirectSumSubmodule`,
  `InformationTheory.coveringRadius_amalgamatedDirectSum_le`,
  `InformationTheory.amalgGeneratorMatrix`, `InformationTheory.isGeneratorMatrix_amalgGeneratorMatrix`
  (`PaperLib.InformationTheory.Coding.AmalgamatedCovering`)
- `Finset.binaryPairSumset`, `Finset.HasBinarySumDecomp`, `Finset.binarySumComplexity`,
  `Finset.hasBinarySumDecomp_binarySumComplexity`
  (`PaperLib.Combinatorics.Additive.BinarySumComplexity`)

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section II-A**: Quantized linear computations, systematic storage & access protocols, combiner equivalence, feasible pairs, convexity, universal sequences | `Papers/arxiv_2405_05845/Defs.lean` | `linearQuery`, `quantizedLinearFamily`, `IsSystematicMatrix`, `CanRecoverWithinAccess`, `CanRecoverByCombiner`, `canRecoverWithinAccess_iff_canRecoverByCombiner`, `Protocol`, `Protocol.replicate`, `Protocol.sum`, `IsFeasiblePair`, `one_le_fst_of_isFeasiblePair`, `nonneg_snd_of_isFeasiblePair`, `isFeasiblePair_of_protocol`, `IsFeasiblePair.convexCombo`, `convex_setOf_isFeasiblePair`, `IsUniversalEncodingSeq` |
| **Section II-B**: `Fin`-indexed bridge to canonical normal codes & amalgamated direct sum | `Papers/arxiv_2405_05845/AmalgamatedBridge.lean` | `amalgamatedFinEquiv`, `finAmalgamatedWord`, `finAmalgamatedDirectSum`, `mem_finAmalgamatedDirectSum`, `coveringRadius_finAmalgamatedDirectSum_le`, `coordCoveringNorm_singleton_zero_zmod_three`, `not_isAcceptableCoord_singleton_zero_zmod_three` |
| **Section III-A, Theorem 1**, **Eq. (1)**, **Def. 1**, **Theorem 2**, **Corollary 1**: General and reduced $\mathbb{F}_p$/$\mathbb{F}_3$ covering-code schemes + Note 1 | `Papers/arxiv_2405_05845/CoveringSchemes.lean` | `protocolOfCoveringCode`, `isFeasiblePair_of_coveringCode`, `coeffSetFp`, `coeffSetFp_three`, `fpToReal`, `fpToReal_neg`, `lowWeightSubcode`, `IsReducedCode`, `reducedCode`, `two_mul_natCard_reducedCode_of_neg_mem`, `protocolOfFpCoveringCode`, `isFeasiblePair_coeffSetFp_of_isReducedCode`, `isFeasiblePair_coeffSetFp_of_coveringCode`, `isFeasiblePair_ternary_of_coveringCode`, `not_isFeasiblePair_ternary_univ_div_three` |
| **Section III-B, Proposition 1** & **Section IV** 3-AP equivalence | `Papers/arxiv_2405_05845/FpEquivalence.lean` | `IsArithmeticProgressionOfCard`, `isArithmeticProgressionOfCard_coeffSetFp`, `isArithmeticProgressionOfCard_three`, `adjoinOnesMatrix`, `Protocol.toArithmeticProgression`, `Protocol.toArithmeticProgression_of_exists_col_ones`, `exists_protocol_toArithmeticProgression_at_most_one`, `Protocol.ofArithmeticProgression`, `isFeasiblePair_iff_coeffSetFp`, `isFeasiblePair_three_ap_iff_ternary` |
| **Section III-B, Def. 2**, **Example 2**, **Lemma 1**, **Theorem 3**, **Section IV** complexity evaluations | `Papers/arxiv_2405_05845/CoefficientComplexity.lean` | `sumsetCover`, `HasAPSumsetCover`, `pComplexity`, `pComplexity_two_eq_binarySumComplexity`, `ncard_le_pow_pComplexity`, `ceil_logb_le_pComplexity_and_le_ncard_sub_one`, `Protocol.ofHasAPSumsetCover`, `Protocol.toUniversal`, `Protocol.toUniversalWorstCase`, `exists_universalEncodingSeq_of_coeffSetFp`, `isFeasiblePair_mul_pComplexity`, `isFeasiblePair_mul_ncard_sub_one`, `Protocol.ofHasBinarySumDecomp`, `isFeasiblePair_mul_pComplexity_two_of_pmOne`, `rangeNineSet`, `skipEightNineSet`, `pComplexity_three_rangeNineSet`, `pComplexity_three_skipEightNineSet_le`, `pComplexity_two_coeffSetFp_three`, `pComplexity_two_rangeNineSet`, `isFeasiblePair_rangeNineSet_of_ternary` |
| **Example 1** & **Sections IV.1–IV.3**: Entire space $\mathbb{F}_3^i$, ternary repetition code (`TauCeti.repetitionCode`) + Note 2, and $[4, 2]_3$ Hamming code (`Matrix.generatedBy`) | `Papers/arxiv_2405_05845/TernaryRepetitionHamming.lean` | `ternaryEntireCode`, `natCard_reducedCode_ternaryEntireCode`, `isFeasiblePair_ternaryEntireCode`, `isFeasiblePair_ternaryEntireCode_three`, `ternaryRepetitionCode`, `coveringRadius_ternaryRepetitionCode`, `coordCoveringNorm_ternaryRepetitionCode`, `isNormalCode_ternaryRepetitionCode`, `natCard_reducedCode_ternaryRepetitionCode`, `natCard_reducedCode_ternaryRepetitionCode_one_ne_one`, `isFeasiblePair_ternaryRepetitionCode`, `isFeasiblePair_ternaryRepetitionCode_limit`, `hamming42Generator`, `hamming42Code`, `hamming42Code_eq_explicit`, `natCard_reducedCode_hamming42Code`, `coveringRadius_hamming42Code`, `isFeasiblePair_hamming42Code_general`, `isFeasiblePair_hamming42Code`, `coordCoveringNorm_hamming42Code`, `not_isNormalCode_hamming42Code` |
| **Section IV.4, Proposition 2**, amalgamated codes $\mathcal{C}_i$ + Note 3, and **Section IV / Figure 1** comparisons | `Papers/arxiv_2405_05845/AmalgamatedHamming.lean` | `expandedHammingGenerator`, `expandedHammingCode`, `coveringRadius_expandedHammingCode`, `coordCoveringNorm_expandedHammingCode_last`, `isAcceptableCoord_expandedHammingCode_last`, `isNormalCode_expandedHammingCode`, `amalgamatedHammingGenerator`, `amalgamatedHammingCode`, `isGeneratorMatrix_amalgGeneratorMatrix_expanded_rep`, `amalgamatedHammingCode_succ_eq_finAmalgamatedDirectSum`, `coveringRadius_amalgamatedHammingCode_le`, `natCard_reducedCode_amalgamatedHammingCode_one`, `isFeasiblePair_amalgamatedHammingCode_one`, `lowWeightSubcode_amalgamatedHammingCode`, `natCard_reducedCode_amalgamatedHammingCode`, `natCard_reducedCode_amalgamatedHammingCode_ne_twelve`, `isFeasiblePair_amalgamatedHammingCode`, `convexCombo_isFeasiblePair_ternary`, `isFeasiblePair_three_ap_of_ternary`, `isFeasiblePair_rangeNineSet_hamming42`, `pComplexity_two_rangeNineSet_eq_two_mul_three` |
