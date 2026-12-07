# Set-Valued Catalan Combinatorics (`arXiv:2410.04860v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`, published in *SIAM Journal on Discrete Mathematics*, 2025). Each item documents a compiled source statement that requires additional hypotheses or index/constant adjustments to hold as written, together with a compiling Lean 4 counterexample and the corresponding amended theorem proved under standard Lean axioms inside `Papers.arxiv_2410_04860`.

1. **Section 1, Lemma 1 — Missing subshape compatibility condition**
   - **Source statement**: States that a set-valued SYT of shape $\lambda$ is equivalent to arbitrary triples $(S^*, \lambda_1 \subseteq \dots \subseteq \lambda_k \subseteq \lambda, (u_1, \dots, u_k))$ of a standard Young tableau, a chain of subshapes, and corners $u_i \in \mathrm{corners}(\lambda_i)$.
   - **Counterexample**: Without requiring each $\lambda_i$ to be the initial subshape consisting of the smallest $|\lambda_i|$ entries of $S^*$, there are strictly more unconstrained triples than set-valued tableaux. For $\lambda = (2, 1)$ and $k = 1$, `card_setValuedSYT_twoRow_two_one_one` gives $8$ tableaux whereas `card_unconstrainedSVSYTTriple_twoRow_two_one_one` gives $10$ unconstrained triples (`isEmpty_equiv_unconstrainedSVSYTTriple_twoRow_two_one_one`, `TableauTriple.lean`).
   - **Formalization**: `SetValuedSYT.tripleEquiv` (`TableauTriple.lean`) proves the bijection under the explicit compatibility condition `subshapes_compat` (which is stated in Section 6, Proposition 21).

2. **Section 1, Example 3 (continuing Example 2) — Arithmetic sum in $\mathrm{comaj}^{+4}(T)$**
   - **Source statement**: For $T \in \mathrm{SYT}^{+4}(3 \times 4)$ with $D^{+4}(T) = \{5, 6, 9, 10, 12, 15\}$ (1-indexed), Example 3 states $\mathrm{comaj}^{+4}(T) = 38$.
   - **Counterexample**: Summing $(16 - x)$ over $x \in \{5, 6, 9, 10, 12, 15\}$ yields $11 + 10 + 7 + 6 + 4 + 1 = 39 \ne 38$ (`comaj_example1Tableau_eq`, `comaj_example1Tableau_ne_38`, `TableauExample.lean`).

3. **Section 2, Kreweras formula (preceding Corollary 8) — Off-by-one falling factorial**
   - **Source statement**: Writes $\mathrm{Krew}(n, m, \mu) = \frac{n(n-1)\cdots(n-m+1)}{\prod_j \mu_j!}$, multiplying by $m$ descending factors $n^{\underline{m}}$ instead of $(m - 1)$ descending factors $n^{\underline{m-1}}$.
   - **Counterexample**: At $n = 3, m = 2, \mu = \{1, 2\}$, there are $3$ Dyck paths of semilength $3$ with peak-up-run type $\{1, 2\}$, whereas $3^{\underline{2}} / (1! \cdot 1!) = 6$ (`erratum_line_280_kreweras_counterexample`, `PermRefinements.lean`).
   - **Formalization**: `krewerasNumber` and `card_dyckWord_peakUpRuns_multiset_mul_factorial` (`PermRefinements.lean`) use the factor $n^{\underline{m-1}}$ ($= n! / (n - m + 1)!$).

4. **Section 2, Corollary 8 — Restriction $k \ge 1$ and fixed top-row set vs gap multiset**
   - **Source statement (Eq. (2))**: States "For any $b, k \ge 1$" when forming the disjoint union $\bigsqcup_{2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$ with $m$ entries in the top row, equating its size to $\frac{1}{m}\binom{n-1}{m-1}\binom{n-2}{m-1} = N_{n-1, m}$. Because the union varies over $b$ and $k$, restricting to $k \ge 1$ excludes the ordinary ($k = 0$) tableaux when $n$ is even.
   - **Counterexample (Eq. (2))**: At $n = 4, m = 2$, imposing $1 \le k$ leaves only $1$ tableau whereas $N_{3, 2} = 3$ (`erratum_line_288_cor321_bij2_counterexample`, `PermRefinements.lean`).
   - **Source statement (Eq. (3))**: Filters tableaux by a fixed ordered tuple $(a_1, \dots, a_m)$ of top-row entries and equates the count to $\mathrm{Krew}(n, m, \mu)$, rather than filtering by the gap multiset $\mu$ of the $(n - 1)$-partition $(c_1, \dots, c_m)$ (with $a_1 = 1$ forced and $\sum c_i = n - 1$), alongside the falling-factorial typo in the Kreweras formula above.
   - **Counterexample (Eq. (3))**: At $n = 5, m = 2$, the 0-indexed top-row entry sets $\{0, 1\}$ and $\{0, 3\}$ both induce gap multiset $\mu = \{1, 3\}$, yet occur $3$ times and $1$ time respectively in `TwoRowRectFixedTotal 5`; their sum is $4 = \mathrm{Krew}(4, 2, \{1, 3\})$, whereas Eq. (3)'s formula evaluates to $5^{\underline{2}} / (1! \cdot 1!) = 20$ (`erratum_line_293_cor321_bij2_counterexample`, `PermRefinements.lean`).
   - **Formalization**: `card_twoRowRectFixedTotal_topRow_card_eq_narayana` (summing over all $k \ge 0$, $b \ge 1$ with $2b + k = n$) and `card_twoRowRectFixedTotal_topRowGapMultiset_eq_krewerasNumber` (`PermRefinements.lean`).

5. **Section 2, Corollary 9, Eq. (5) — Shifted Catalan indices for skew shapes**
   - **Source statement**: For $n \ge 3$, Eq. (5) states $\bigl|\bigsqcup_{2b + k = n} \mathrm{SYT}^{+k}(b+1, b)/(1)\bigr| = \mathrm{Cat}(n) - 2\mathrm{Cat}(n-1) + \mathrm{Cat}(n-2)$. As shown in the proof of Corollary 9, rotating $\mathrm{SYT}^{+k}(b+1, b)$ yields total entry count $n + 1$ in $(b+1, b+1)/(1)$ (size $\mathrm{Cat}(n+1) - \mathrm{Cat}(n)$) minus those tableaux where $n+1$ is not alone in its box (size $\mathrm{Cat}(n) - \mathrm{Cat}(n-1)$), yielding $\mathrm{Cat}(n+1) - 2\mathrm{Cat}(n) + \mathrm{Cat}(n-1)$.
   - **Counterexample**: At $n = 3$, there are $6$ tableaux in $\bigsqcup_{2b + k = 3} \mathrm{SYT}^{+k}(b+1, b)/(1)$, whereas $\mathrm{Cat}(3) - 2\mathrm{Cat}(2) + \mathrm{Cat}(1) = 5 - 4 + 1 = 2$ (`erratum_eq_305_counterexample_three`, `NearRectSkewTableaux.lean`).
   - **Formalization**: `card_twoRowSkewOneFixedTotal` proves the identity $\mathrm{Cat}(n+1) - 2\mathrm{Cat}(n) + \mathrm{Cat}(n-1)$ for all $n \ge 2$ (`NearRectSkewTableaux.lean`).

6. **Section 3, Corollary 10 — Index shift between $[2b + k]$ and $[2b + k - 1]$**
   - **Source statement**: Section 3 defines $a_{n, k}^{\mathrm{pk}}(321)$ as the count of $321$-avoiding permutations of $[n]$ ($n = 2b + k$) with $k$ inner peaks, and Corollary 10 equates $a_{n, k}^{\mathrm{pk}}(321)$ with the Anderson–Chen–Tarasca sum (Eq. (6)) counting $\mathrm{SYT}^{+k}(2 \times b)$. Under Theorem 7, $\mathrm{SYT}^{+k}(2 \times b)$ maps bijectively onto $321$-avoiding permutations of $[2b + k - 1]$ having $b - 1$ inner peaks.
   - **Counterexamples**: At $(b = 2, k = 1)$ ($2b + k = 5$), `innerPeakCount321 5 1 = 32 ≠ 10 = actSum 2 1` while `innerPeakCount321 4 1 = 10` (`erratum_321PeaksCor_b2_k1`); at $(b = 1, k = 2)$ ($2b + k = 4$), `innerPeakCount321 4 2 = 0 ≠ 3 = actSum 1 2` while `innerPeakCount321 3 0 = 3` (`erratum_321PeaksCor_b1_k2`, `PeaksEnumeration.lean`).
   - **Formalization**: `card_innerPeaks_321_eq_actSum` (`PeaksEnumeration.lean`) proves `innerPeakCount321 (2 * b + k - 1) (b - 1) = actSum b k` for all $b \ge 1$. Note that Eq. (7) for $\sum_{n,k \ge 0} a_{n,k}^{\mathrm{pk}}(321) q^k z^n$ holds unconditionally (`peaksGenFun_eq`, `PeaksGenFun.lean`).

7. **Section 5, Theorem 16 (Eqs. (14)–(15)), Corollary 18 (Eqs. (17)–(18)), and Example 19 — Omitted $u^*$ prefix and constant term $1$**
   - **Source statement for $\mathbf{E}^{\{2\}}$ (Eqs. (14) and (17))**: Writes $\mathbf{E}^{\{2\}} = \frac{UDt^2\mathbf{E}}{1 - (UDt^2\mathbf{E} + ut)}$ and $\frac{1 - (u+d)t - \sqrt{\Delta}}{1 - (u-d)t + \sqrt{\Delta}}$, counting only $\mathrm{Motz}^2$ paths containing at least one down step and omitting the $u^* = (1 - ut)^{-1}$ prefix factor.
   - **Counterexamples**: At $U = D = u = d = 1$, the stated $\mathbf{E}^{\{2\}}$ expression has constant term $0 \ne 1$ and $t^3$ coefficient $3 \ne 5$ (`motz2_paperFormula_coeff_zero`, `motz2_paperFormula_coeff_three`, `motz2_paperFormula_ne`, `motz2_paperCorollary_ne`, `motz2_paperCorollary_coeff_three`, `GeneratingFunctions.lean`).
   - **Repair for $\mathbf{E}^{\{2\}}$**: `motz2GF_eq` proves $(1 - (UDt^2\mathbf{E} + ut))\mathbf{E}^{\{2\}} = 1$ and `motz2GF_posSqrt_eq` proves $(1 - (u - d)t + \sqrt{\Delta})\mathbf{E}^{\{2\}} = 2$.
   - **Source statement for $\mathbf{E}^{\{1,2\}}$ (Eqs. (15) and (18), Example 19)**: Omits the constant term $1$ from the empty path $[] \in \mathrm{Motz}^{1,2}(0)$ (`motz12GF_ne_motz12PosGF`), and therefore describes the positive-length series `motz12PosGF := motz12GF - 1` (proven in `motz12PosGF_eq`, `motz12GF_sub_one_eq`, `motz12PosGF_posSqrt_eq`, `coeff_two_motz12PosGF`, `coeff_three_motz12PosGF`, `coeff_four_motz12PosGF`, `GeneratingFunctions.lean`).

8. **Section 6, Remark 25 and the display following Proposition 26 — Repeated descent thresholds and omitted $\prod \mathrm{ddeg}(I_j)$ factor**
   - **Source statement (Remark 25)**: Expresses $\vartheta(T, \{t_1, \dots, t_k\})$ using a product over $i = 1, \dots, k$ that drops $n - t_i$ once for each index $i$ with $t_i \in \mathrm{Des}(T)$ instead of once overall per descent in $\mathrm{Des}(T) \cap \{t_1, \dots, t_k\}$.
   - **Counterexample**: On the 4-element diamond poset `Fin 2 × Fin 2` with row-major labeling, $k = 2$, linear extension visiting `(0,0), (1,0), (0,1), (1,1)` ($\mathrm{Des}(T) = \{2\}$), and repeated threshold $t = (2, 2)$, the true $\mathrm{comaj}^{+2}(S)$ is $5$ whereas Remark 25 yields $3$ (`comaj_diamondCounterexample_eq_five`, `remark19Exp_diamondCounterexample_eq_three`, `comaj_diamondCounterexample_ne_remark19Exp`, `LinearExtensionsComaj.lean`).
   - **Formalization**: `thetaExp_eq_remark19Exp_iff` gives the exact characterization (equality iff no descent of $T$ is repeated in $t$), while Proposition 26 (`sum_linearExtensions_thetaWeight`) and Theorem 27 (`expected_prod_downDegree_muLinQ`) hold unconditionally for the true $\vartheta$.
   - **Source statement (display following Proposition 26)**: Equates $\mu_{\mathcal{L}}^q(\mathcal{I})$ with $\frac{1}{\mathcal{Z}_{\mathcal{L}}(q)} \sum_{S \text{ compatible with } \mathcal{I}} q^{\mathrm{comaj}^{+k}(S)}$, omitting the fiber multiplicity $\prod_{j=1}^k \mathrm{ddeg}(I_j)$ (which is restored in the proof of Theorem 27).
   - **Counterexample**: On `Fin 2 × Fin 2` at $k = 1, q = 1$ with $I_1 = \{(0,0), (0,1), (1,0)\}$ ($\mathrm{ddeg}(I_1) = 2$), `muLinWeight_ne_sum_compat_diamond_nonempty` disproves the unscaled identity (`LinearExtensionsComaj.lean`), while `prod_downDegree_mul_muLinWeight_eq_sum_compat` proves the exact scaled relation.

## Source & Attribution

- **Title**: *Set-Valued Catalan Combinatorics*
- **Author(s)**: Alexander Lazar, Svante Linusson
- **Copyright**: Copyright © 2025 Alexander Lazar, Svante Linusson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04860 (`arXiv:2410.04860v1`); DOI: https://doi.org/10.1137/24m1700533; *SIAM Journal on Discrete Mathematics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, bijections, theorems, propositions, lemmas, corollaries, generating-function identities, explicit polynomial tables, and worked examples from Sections 1–7 and Sections 8.1–8.2 of `arXiv:2410.04860v1` (`Paper__Clean_for_ArXiv_.tex`) are formalized inside `namespace Papers.arxiv_2410_04860` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero unproved hypotheses.

Note on open problems and source discrepancies:
- The four `Question` items in Section 8 (Questions 30–33: Section 8.1 closed-form $q$-Catalan/$q$-Narayana formulas, bijective proofs of expected columns, closed-form $q$-expected columns, and bijective proofs of Theorem 29) are open research questions rather than proved theorems; the concrete polynomials $\widetilde{\mathrm{Cat}}_n(q)$ ($1 \le n \le 5$), $\widetilde{N}_{n,m}(q)$ ($1 \le m \le n \le 4$), and $\mathbb{E}_q$ formulas from Sections 8.1–8.2 are proved and specialized at $q = 1$.
- Several compiled statements in `arXiv:2410.04860v1` contain index slips, missing hypotheses, or omitted boundary terms; each is documented with a compiling counterexample and its sharp amended theorem in `## Formalization Notes`.

## Shared Carriers

The formalization builds on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:
- Poset linear extensions, natural labelings, and Stanley's flag $f$-/$h$-vector descent equidistribution: `PaperLib.Combinatorics.OrderPolytope.Ehrhart` and `PaperLib.Combinatorics.OrderPolytope.FlagHVector`.
- Young diagrams, standard and skew tableaux, row-superstandard reading order, corners, and the hook-length formula: `TauCeti.Combinatorics.Young.{OfRowLens,StandardTableau.Basic,StandardTableau.Corner,StandardTableau.Order,StandardTableau.Reading,StandardTableau.Skew,HookLength.Formula}`.
- Catalan numbers, Dyck words, Narayana numbers, and Krattenthaler's $123$-/$321$-avoiding Dyck bijection: `Mathlib.Combinatorics.Enumerative.{Catalan.Basic,DyckWord}`, `TauCeti.Combinatorics.Enumerative.Catalan`, `PaperLib.Combinatorics.NarayanaDelannoy.Narayana`, and `PaperLib.Combinatorics.Enumerative.Krattenthaler`.
- Formal power series square roots, Lagrange inversion, and $q$-binomial coefficients: `PaperLib.RingTheory.PowerSeries.Sqrt`, `PaperLib.Combinatorics.Analytic.LagrangeInversion`, `PaperLib.RingTheory.HabiroRing.QAnalogue`, and `TauCeti.RingTheory.PowerSeries.Derivative`.

## Module Map (`Papers/arxiv_2410_04860/`)

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Defs.lean` | §1, §6 | `SetValuedLinearExtension P k`, `SetValuedLinTriple P n k`, $k=0$ and `OrderIso` equivalences |
| `TripleBijection.lean` | §6 | `SetValuedLinearExtension.tripleEquiv` (Proposition 21) and `tripleEquivOfNaturalLabeling` |
| `ComajDefs.lean` | §1, §6 | `linExtComaj`, `SetValuedLinearExtension.descentSet`, skew-block union, `SetValuedLinearExtension.comaj` |
| `TableauDefs.lean` | §1 | `SetValuedSYT`, `SkewSetValuedSYT`, `twoRow`, `twoRowRect`, `rowMajorLabeling`, `initialSubshape` |
| `TableauTriple.lean` | §1 | `SetValuedSYT.tripleEquiv` (Lemma 1) and unconstrained $(2,1)$ counterexample |
| `TableauExample.lean` | §1 | Worked $3 \times 4$ tableau `example1Tableau` (Examples 2–3), $\mathrm{comaj}^{+4}(T) = 39 \ne 38$ |
| `PermAvoidance.lean` | §2 | `Is321Avoiding`, `rightToLeftMinPositions`/`Values`, `innerValleys`/`Peaks`, `avoids321DyckWordEquiv`, Example 4 |
| `PermBijection.lean` | §2 | Column-reading bijection `alphaEquiv` (Theorem 7), Catalan enumeration (Eq. (1)) |
| `PeakUpRuns.lean` | §2 | Dyck peak up-runs `peakUpRuns` and top-row entry gap compositions `topRowGapList`/`Multiset` |
| `CycleLemmaDyck.lean` | §2 | Cycle Lemma counting identity `card_dyckWord_filter_mul_add_one` and multinomial list counts |
| `PermRefinements.lean` | §2 | Narayana and Kreweras refinements (Corollary 8), counterexamples (Kreweras formula, Eqs. (2)–(3)) and repairs |
| `NearRectSkewTableaux.lean` | §2 | Near-rectangular $(b+1,b)$ and skew $(b+1,b)/(1)$ counts (Corollary 9), Eq. (5) repair |
| `PeaksEnumeration.lean` | §3 | Two-row hook-length formula, double Lagrange inversion, Anderson–Chen–Tarasca formula `actFormula_eq` (Eq. (6)), Corollary 10 counterexamples and repair |
| `PeaksGenFun.lean` | §3 | Bivariate inner-peak generating function `peaks321GF` and radical identity `peaksGenFun_eq` (Eq. (7)) |
| `MotzkinPaths.lean` | §4 | Bicolored Motzkin families (`MotzPath`, `Motz1Path`, `Motz2Path`, `Motz12Path`) and `betaEquiv` (Theorem 11) |
| `MotzkinCatalan.lean` | §4 | Step-doubling (`motzPathEquivDyckWord`, `motz1PathEquivDyckWord`) and contraction (`phiMotz2`, `phiMotz12`) bijections (Proposition 12, Eqs. (8)–(11)) |
| `MotzkinExample.lean` | §4 | Worked $2 \times 3$ examples `motzkinEx1Tableau` and `motzkinEx2Tableau` (Figure 2) |
| `BallotEnumeration.lean` | §4.1 | `BallotlikePath n i`, $e_{n,i}$/$f_{n,i}$ recurrences and closed forms, `card_twoRowBallotFixedTotal_*` (Theorem 13, Lemma 15), Example 14, Figure 3 column sums |
| `GeneratingFunctions.lean` | §5 | Weighted Motzkin series, Theorem 16, Corollaries 17–18, Example 19, counterexamples and repairs for $\mathbf{E}^{\{2\}}$ (Eqs. (14), (17)) and $\mathbf{E}^{\{1,2\}}$ (Eqs. (15), (18)) |
| `ExpectedColumns.lean` | §5 | Generating-function $U$-derivative, Theorem 20 (`expectedColumns_eq`), and full step-expectation table |
| `LinearExtensionsComaj.lean` | §6 | `downDegree`, Hopkins' `permStatEquiv` (Lemma 24), Proposition 26, `muLinQ`, Theorem 27, Remark 25 & unscaled $\mu_{\mathcal{L}}^q$ counterexamples |
| `DescentEquidistribution.lean` | §7 | `transposeSetValuedSYTEquiv` and `equivSetValuedSYTTransposeDescentSet` (Theorem 29) |
| `BallotWordComaj.lean` | §8.1 | `topRowEntryCount`, ballot-word enumeration `ballotGen`, monotone thresholds `threshLists`, `listComaj` |
| `TwoRowBallotBridge.lean` | §8.1 | Equivalence `twoRowRectTripleEquivWTR` connecting two-row set-valued tableaux to ballot-word threshold triples |
| `QCatalanNarayana.lean` | §8.1–8.2 | `qCatalanPoly`, `qNarayanaPoly`, Figures 6–7 polynomial values, `qExpectedColumns`, and $q=1$ specializations |

Entry point: `Papers/arxiv_2410_04860.lean` re-exports all 25 modules above.
