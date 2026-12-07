# On the Trajectories of a Particle in a Translation Invariant Involutive Field (`arXiv:2403.14894`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cristian Cobeli and Alexandru Zaharescu, *On the trajectories of a particle in a translation invariant involutive field* (`arXiv:2403.14894`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the trajectories of a particle in a translation invariant involutive field*
- **Author(s)**: Cristian Cobeli, Alexandru Zaharescu
- **Copyright**: Copyright © 2024 Cristian Cobeli, Alexandru Zaharescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14894 (`arXiv:2403.14894v2`; `TrajectoriesArXiv.tex`; no separate version metadata file is present in the staged source directory); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint, translating its definitions, theorems, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every theorem, lemma, proposition, and structural calculation in `TrajectoriesArXiv.tex` (`arXiv:2403.14894`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and additionally proves Conjecture 1 unconditionally. All declarations reside strictly inside `namespace Papers.arxiv_2403_14894`.

- **Preparatory Lemmas**: The parameterized affine operators $F', F''$, specialized operators $K', K'', L', L''$, unit grid steps $M', M'', M''', M^{iv}$, diagonal translation invariance, the characterization of involutivity and diagonal translation invariance, orbit partitions, and the alternating-iteration closed forms (`\label{LemmaLL}`, repaired to $L^{[n]}$).
- **$K$-Generated Trajectories**: Explicit 6-point cycle traversal and reverse order, degenerate symmetry lines and orbit cardinalities $\{1, 3, 6\}$, `Setoid.IsPartition` of $\mathbb{Z}^2$, universal upper bound of at most three $k$-th powers ($k \ge 2$) per cycle, infinite square families `squareGen1` ($t \ge 2$) and repaired `squareGen2Repaired` ($t \ge 2$), Mahler's three-cube identity and infinite cube family `cubeGen` ($t \ge 1$), concrete prime-only cycles and Goldbach-twin-prime characterization of $\mathcal{G}(T)$, exact single/double grid sums for $S(x, y)$ and $A_{\mathrm{step}}(T) = \frac{2}{\sqrt{3}} T + O(1)$, exact discrete double-sum evaluation and asymptotic $A_{\mathrm{path}}(T) = \frac{17}{3} T + O(1)$, plus exact evaluation of the three Section 3.5 iterated integrals.
- **$L$-Generated Parabolic Trajectories**: Parabolic vertex invariant $m = \frac{1}{2}(a + b - (a - b)^2)$, coordinate-difference descent to the diagonal, moving-away monotonicity, triangular-number ladders on $\mathscr{P}_L(0, 0)$ (built on `Nat.polygonalNumber 3` / `Nat.genPolygonal 3`), parabola characterization $x + y = (x - y)^2$, diagonal translation equivalence $\mathscr{P}_L(a, b) = \mathscr{P}_L(0, 0) + m$, and lattice partition $\mathbb{Z}^2 = \bigcup_{m \in \mathbb{Z}} \mathscr{P}_L(m, m)$.
- **Residue-Class Densities Modulo Primes**: Counting functions $\#(\mathscr{R}_L(0, 0) \cap [0, T])$ and $N_L(l, p; T)$, completing the square $(k + 2^{-1})^2 \equiv 2l + 2^{-2} \pmod p$, periodic discrepancy bounds modulo $p = 2$ and odd primes $p \ge 3$, exact limit densities $\mathrm{dens}_L(l, p) \in \{0, 1/p, 2/p\}$ (and $1/2$ for $p = 2$), and explicit verifications for $p \in \{2, 3, 5, 13, 17, 37, 101\}$ including Figure 9's nine nonzero classes modulo $17$.
- **Parabolic-Taxicab Distance & Proof of Conjecture 1**: Simple-graph models `taxicabGraph` and `parabolicTaxicabGraph` on $\mathbb{Z}^2$, canonical `EuclideanSpace ℝ (Fin 2)` distance `dE`, `MetricSpace (ℤ × ℤ)` induced by `dP`, comparison inequalities $\mathrm{d_E} \le \mathrm{d_M}$ and $\mathrm{d_{pc}} \le \mathrm{d_M}$, diagonal-translation and swap automorphisms, sharp parabolic walk invariant, concrete evaluations including $(0, 1)$, $(1, 1)$, $(3, 6)$, Figure 5's $\mathrm{d_{pc}}((5, 2), (15, 23)) = 5$, and Section 6.1's exact $\mathrm{d_{pc}}((0, 0), (2023, 2024)) = 127$, together with an exact arithmetic characterization of $\mathscr{B}_{\mathrm{pc}}((0, 0), r)$ and a complete unconditional proof of Conjecture 1 (`\eqref{eqAreaBall}`), the sequence `\eqref{eqAB}` for $r = 0, \dots, 17$, Figure 4's areas $931$ and $4349$, and the alternating $6, 4, 6, 4, \dots$ third differences.

## Formalization Notes

The following compiled-source statement discrepancies were identified in `arXiv:2403.14894` (`TrajectoriesArXiv.tex`). Every item below is accompanied by a machine-checked counterexample in `Papers/arxiv_2403_14894/Errata.lean` and the corresponding repaired statement in the main modules.

1. **Section 2, proof of Lemma `\label{LemmaInvolutionsGeneral}` (`TrajectoriesArXiv.tex:725-736`)**:
   - **Compiled text**: The proof expands $F'(F'(x, y)) = (\alpha^2 x + \beta(\alpha + 1) y, y)$, dropping the constant $+1$ term from `\eqref{eqF}` ($F'(x, y) = (\alpha x + \beta y + 1, y)$), and concludes that $F'$ is an involution when $\alpha = -1$ or $(\alpha, \beta) = (1, 0)$ (identified with $F' = \mathrm{Id}$).
   - **Discrepancy**: With the $+1$ term from `\eqref{eqF}`, $F'(F'(x, y)) = (\alpha^2 x + \beta(\alpha + 1) y + (\alpha + 1), y)$. Thus $(\alpha, \beta) = (1, 0)$ yields $F'(x, y) = (x + 1, y)$, which is neither the identity nor an involution ($F'(F'(0, 0)) = (2, 0)$); in fact, $F' \neq \mathrm{Id}$ and $F'' \neq \mathrm{Id}$ for all integers $\alpha, \beta$. The literal statements of parts (1) and (3) of `\label{LemmaInvolutionsGeneral}` remain logically true because the disjunct $F' = F'' = \mathrm{Id}$ is always false.
   - **Lean counterexample & formalization**: `Papers.arxiv_2403_14894.errata_lemmaInvolutionsGeneral_no_id` (`Errata.lean`); both the exact condition $\alpha = -1$ (`fOp1_involutive_iff_eq_neg_one`, `fOp2_involutive_iff_eq_neg_one`) and the stated equivalences (`lemmaInvolutionsGeneral_involution`, `lemmaInvolutionsGeneral_both`) are proved in `Basic.lean`.

2. **Section 2, Lemma `\label{LemmaLL}` (`TrajectoriesArXiv.tex:751-797`)**:
   - **Compiled statement**: States closed forms for the alternating iterates $K^{[n]}(a, 0)$ and $K^{[n]}(0, b)$ of $K'$ and $K''$ in terms of triangular numbers $T_m$.
   - **Discrepancy**: Both the closed forms and the proof table (`K^{[1]}(0, b) = (2b + 1, b)`, `K^{[2]}(a, 0) = (-a + 1, -2a + 3)`, etc.) evaluate the alternating iterates $L^{[n]}$ of $L'$ and $L''$, not $K^{[n]}$ (whose alternating iterates have period $6$). For $K^{[n]}$, $K^{[2]}(0, 0) = (1, 2) \neq (1, 3)$ and $K^{[1]}(0, 1) = (2, 1) \neq (3, 1)$.
   - **Lean counterexample & repair**: `Papers.arxiv_2403_14894.errata_lemmaLL_counterexample_K` (`Errata.lean`); the repaired closed forms for $L^{[n]}$ are proved in `lAltIter_zero_right` and `lAltIter_zero_left` (`Orbits.lean`).

3. **Section 3.2, square generator family `\eqref{eqGSquare1}` at $t = 1$ (`TrajectoriesArXiv.tex:946-949`)**:
   - **Compiled statement**: Parameterizes generators $(x_1(t), y_1(t)) = ((2t^2 + 1)^2, (2t^2)^2)$ "for integers $t \ge 1$" as producing $6$-tuples $\mathcal{R}_K^{|\cdot|}(x, y)$ containing three squares each, with third square $z_1(t) = (2t)^2$.
   - **Discrepancy**: At $t = 1$, $(x_1(1), y_1(1)) = (9, 4)$ gives $z_1(1) = 4 = y_1(1)$, so $\mathcal{R}_K^{|\cdot|}(9, 4) = \{2, 4, 6, 7, 9\}$ has cardinality $5$ and contains only two perfect squares ($4$ and $9$). Table 1 begins at $t = 2$.
   - **Lean counterexample & repair**: `Papers.arxiv_2403_14894.errata_eqGSquare1_t_one` (`Errata.lean`); `squareGen1_three_squares` and `orbitK_squareGen1_inj` (`KTrajectories.lean`) prove three distinct squares and distinct $K$-orbits for all $t \ge 2$.

4. **Section 3.2, second square generator family `\eqref{eqGSquare2}` and Table 1 caption (`TrajectoriesArXiv.tex:955-958, 978`)**:
   - **Compiled statement**: Prints $(x_2(t), y_2(t)) = ((2t)^2, (2t^2 - 1)^2)$ in `\eqref{eqGSquare2}` and in the caption of Table 1.
   - **Discrepancy**: In the body of Table 1, the displayed generators are $(64, 49), (324, 289), (1024, 961), \dots$, i.e. $((2t^2)^2, (2t^2 - 1)^2)$. With the printed first coordinate $(2t)^2$, at $t = 2$ one obtains $(16, 49)$ with $\mathcal{R}_K^{|\cdot|}(16, 49) = \{14, 16, 32, 34, 47, 49\}$, which contains only two perfect squares ($4^2$ and $7^2$).
   - **Lean counterexample & repair**: `Papers.arxiv_2403_14894.errata_eqGSquare2_typo` (`Errata.lean`); the repaired family `squareGen2Repaired t = ((2t^2)^2, (2t^2 - 1)^2)` is formalized in `squareGen2Repaired_three_squares` and `orbitK_squareGen2Repaired_inj` (`KTrajectories.lean`) for all $t \ge 2$.

5. **Section 3.5, pointwise cycle length formula (`TrajectoriesArXiv.tex:1288-1291`)**:
   - **Compiled text**: States that "the steps in a cycle may have only two different lengths, so that $\mathrm{length}_K(x, y) = 4|2x - y - 1| + 2|x + y - 2|$."
   - **Discrepancy**: By `\eqref{eqLengthPath}`, $\mathrm{length}_K(x, y) = 2|2x - y - 1| + 2|x + y - 2| + 2|x - 2y + 1|$, which has up to three distinct step lengths and differs pointwise from $4|2x - y - 1| + 2|x + y - 2|$ (for instance, at $(1, 0)$, $\mathrm{length}_K(1, 0) = 8 \neq 6$). However, summing over the symmetric grid $[-T, T]^2$, the coordinate swap $(x, y) \mapsto (y, x)$ equates $\sum |x - 2y + 1|$ with $\sum |2x - y - 1|$, so the double sum and the resulting asymptotic $A_{\mathrm{path}}(T) = \frac{17}{3} T + O(1)$ hold without modification.
   - **Lean counterexample & repair**: `Papers.arxiv_2403_14894.errata_lengthK_pointwise_counterexample` (`Errata.lean`); the double-sum identity is proved in `sum_abs_sub_two_mul_eq` and `sum_lengthK_double`, yielding `theoremK_two_asymptotic` (`KAsymptotics.lean`).

6. **Section 4.1, Figure `\label{Figure17parabolas}` caption (`TrajectoriesArXiv.tex:1368`)**:
   - **Compiled text**: Writes the parabola equations for $\mathscr{P}_L(m, m)$ as $x + y + 2m = (x - y)^2$.
   - **Discrepancy**: Translating $x + y = (x - y)^2$ by $(m, m)$ replaces $(x, y)$ by $(x - m, y - m)$, yielding $x + y - 2m = (x - y)^2$ (matching part (5) of `\label{TheoremMain}`, $m = \frac{1}{2}(a + b - (a - b)^2)$). At $(1, 1) \in \mathscr{P}_L(1, 1)$, $1 + 1 + 2 \cdot 1 = 4 \neq 0 = (1 - 1)^2$.
   - **Lean counterexample & repair**: `Papers.arxiv_2403_14894.errata_section4_parabola_sign` (`Errata.lean`); the exact parabola characterization $x + y - 2m = (x - y)^2$ is proved in `orbitL_eq_parabola` (`LTrajectories.lean`).

7. **Section 4.4, intermediate vertex calculation (`TrajectoriesArXiv.tex:1482-1483`)**:
   - **Compiled text**: Writes $m = a - \frac{(b - 1)(b - a - 1)}{2} = \frac{(b + a) - (b - a)^2}{2}$.
   - **Discrepancy**: Substituting $k = b - a - 1$ into $T_k = \frac{k(k + 1)}{2}$ yields $m = a - \frac{(b - a)(b - a - 1)}{2}$; the printed factor $(b - 1)$ omits $-a$ (e.g. at $(a, b) = (2, 4)$, where $m = 1$, $2 - \frac{(4 - 1)(4 - 2 - 1)}{2} = \frac{1}{2} \neq 1$). The final formula $m = \frac{a + b - (a - b)^2}{2}$ is unaffected.
   - **Lean counterexample & repair**: `Papers.arxiv_2403_14894.errata_section4_vertex_numerator` (`Errata.lean`); `two_mul_vertexL_apply` and `theoremMain_five` (`LTrajectories.lean`).

8. **Section 6.1, ladder step counts and $\mathrm{d}_{\mathrm{pc}}((0, 0), (2023, 2024))$ (`TrajectoriesArXiv.tex:1775-1795`)**:
   - **Compiled text**: Counts $2 \cdot 63 + 1 = 127$ steps along the parabola from $O = (0, 0)$ to $X = (T_{63}, T_{64}) = (2016, 2080)$ (yielding $\mathrm{d}_{\mathrm{pc}}(O, Y) \le 190$), $2 \cdot 62 + 1 = 125$ steps to $Z = (T_{62}, T_{63}) = (1953, 2016)$ (yielding $\mathrm{d}_{\mathrm{pc}}(O, Y) \le 203$), and states that $\mathrm{d}_{\mathrm{pc}}(O, Y) = 83$ for $Y = (2023, 2024)$.
   - **Discrepancy**: Each single application of $L'$ or $L''$ increases the triangular index by $1$ (not $1/2$), so $X = L^{[64]}(0, 0)$ is reached in $64$ steps (`dP_origin_2016_2080_eq_64`) and $Z$ in $63$ steps (`dP_origin_1953_2016_eq_63`). Thus the path via $X$ already has length $64 + 56 + 7 = 127$ (and via $Z$ has length $63 + 70 + 8 = 141$). Moreover, the walk invariant $\max(x, y) \le T_{\lfloor (t + |x - y|)/2 \rfloor}$ (`dP_origin_max_le_tri`) forces $\lfloor (t + 1)/2 \rfloor \ge 64$ since $T_{63} = 2016 < 2024 \le 2080 = T_{64}$, so $t \ge 127$. Hence $\mathrm{d}_{\mathrm{pc}}((0, 0), (2023, 2024)) = 127$, not $83$.
   - **Lean counterexample & repair**: `Papers.arxiv_2403_14894.errata_section61_distances` (`Errata.lean`), proved from `dP_origin_2016_2080_eq_64`, `dP_origin_1953_2016_eq_63`, `dP_origin_2023_2024_le_via_2016_2080`, `dP_origin_2023_2024_ge`, and `dP_origin_2023_2024` (`ParabolicTaxicab.lean`).

## Section-to-Module Map

| Source section / item | Lean module | Key declarations |
| :--- | :--- | :--- |
| §1.1, §2, §6 | `Papers/arxiv_2403_14894/Basic.lean` | `fOp1`, `fOp2`, `kOp1`, `kOp2`, `lOp1`, `lOp2`, `mOp1`–`mOp4`, `diagTrans`, `IsDiagTransInvariant`, `lemmaInvolutionsGeneral_involution`, `lemmaInvolutionsGeneral_transInvariant`, `lemmaInvolutionsGeneral_both` |
| §1.1, §2 | `Papers/arxiv_2403_14894/Orbits.lean` | `evalWord`, `orbitSet`, `orbitSetoid`, `orbitK`, `orbitL`, `repIntK`, `repIntL`, `repAbsSetK`, `altIter`, `lAltIter_zero_right`, `lAltIter_zero_left` |
| §3.1–3.3, `\label{TheoremK}` (1), partition of (2), (3) | `Papers/arxiv_2403_14894/KTrajectories.lean` | `kCyclePoints`, `orbitKFinset`, `onKDegenerateLine`, `theoremK_one`, `isPartition_range_orbitK`, `repAbsFinsetK`, `card_le_three_of_subset_repAbsFinsetK_pow`, `squareGen1`, `squareGen2Repaired`, `mahler_three_cubes`, `cubeGen`, `primeCyclePairs`, `theoremK_three` |
| §3.4–3.5, `\label{TheoremK}` (2) asymptotic | `Papers/arxiv_2403_14894/KAsymptotics.lean` | `lengthK`, `sumSqSteps`, `sum_sumSqSteps_double`, `avgStepL2`, `avgStepL2_isBigO`, `avgPathLen`, `sum_lengthK_double`, `avgPathLen_sub_bound`, `theoremK_two_asymptotic`, `section35_integral_eval` |
| §4, `\eqref{eqPartition}` | `Papers/arxiv_2403_14894/LTrajectories.lean` | `vertexL`, `tri`, `exists_diag_evalWord_length`, `diag_mem_orbitL_of_least`, `theoremMain_one`–`theoremMain_five`, `theoremMain_partition`, `isPartition_range_orbitL`, `repIntL_zero_eq` |
| §5, `\label{TheoremLmodp}` | `Papers/arxiv_2403_14894/LDensities.lean` | `numTriLe`, `repLCountTotal`, `countLMod`, `densityLRatio`, `densityL`, `discMod`, `tri_zmod_eq_iff`, `countLMod_two_discrepancy`, `countLMod_odd_nonresidue`, `countLMod_odd_apex_sub_qr_discrepancy`, `countLMod_odd_qr_discrepancy`, `theoremLmodp_two`, `theoremLmodp_odd`, `nonzero_density_mod_17` |
| §6, §6.1 | `Papers/arxiv_2403_14894/ParabolicTaxicab.lean` | `dE`, `taxicabGraph`, `parabolicTaxicabGraph`, `dM`, `dM_eq`, `dP`, `dP_eq_sInf_stepList`, `parabolicMetricSpace`, `propositionDP_one`–`propositionDP_three`, `walk_parabolic_invariant`, `dP_origin_3_6`, `dP_5_2_15_23`, `dP_origin_2023_2024` |
| §6.2, `\eqref{eqAB}` | `Papers/arxiv_2403_14894/BallAreas.lean` | `ballPC`, `ballPCMeasure`, `ballPCMeasure_diagTrans`, `mem_ballPC_origin_iff`, `conjectureBallArea`, `conjectureBallArea_real`, `ballPCMeasure_origin_seq`, `ballPCMeasure_third_diff` |
| Compiled-source discrepancy counterexamples | `Papers/arxiv_2403_14894/Errata.lean` | `errata_lemmaInvolutionsGeneral_no_id`, `errata_lemmaLL_counterexample_K`, `errata_eqGSquare1_t_one`, `errata_eqGSquare2_typo`, `errata_lengthK_pointwise_counterexample`, `errata_section4_parabola_sign`, `errata_section4_vertex_numerator`, `errata_section61_distances` |
| Umbrella export | `Papers/arxiv_2403_14894.lean` | Re-exports all nine modules |
