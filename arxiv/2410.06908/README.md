# Formalization of `arXiv:2410.06908v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Gadjev, Parvan Parvanov, and Rumen Uluchev, *Higher Order
Approximation of Functions by Modified Goodman-Sharma Operators* (`arXiv:2410.06908v2`, `math.CA`).

## Source & Attribution

- **Title**: *Higher Order Approximation of Functions by Modified Goodman-Sharma Operators*
- **Author(s)**: Ivan Gadjev, Parvan Parvanov, Rumen Uluchev
- **Copyright**: Copyright © 2024 Ivan Gadjev, Parvan Parvanov, Rumen Uluchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06908v2 (`arXiv:2410.06908v2`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, and main theorems (Direct Theorem 1.1, Strong Converse
Theorem 1.2, and the Section 1 $K$-functional equivalence Remark) of `main.tex`
(`arXiv:2410.06908v2`, English) are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

An intermediate step in the proof of Lemma 4.2 (Eqs. (4.5) and (4.10),
`main.tex` lines 779 and 855–860) omits a factor of $2$ in the negative-part correction for
$b_n(x)$; we formalize explicit counterexamples (`erratum_eq_4_5_counterexample` and
`erratum_eq_4_10_counterexample`), prove the sharp bound `b_n(x) ≤ 5 n` (`auxiliaryB_le`), and
recover the paper's exact constant $\widetilde{C} = 6.5 + \sqrt{6}$ (`lemma_4_2`) via sign
cancellation at $k = 2$ on $(0, 1/n)$ (`auxiliaryD_le`). See [Formalization Notes](#formalization-notes).

In the Lean formalization, `InWeightedSobolevW2Fun` explicitly includes `ContinuousOn · [0, 1]`
(left implicit in `main.tex` line 157's definition of $W^2(\varphi)[0, 1]$), `InWeightedSobolevW2Zero`
matches the boundary condition $\lim_{x\to 0^+} \widetilde{D} g = 0 = \lim_{x\to 1^-} \widetilde{D} g$
of $W^2_0(\varphi)[0, 1]$ (`main.tex` lines 159–163), `proposition_2_2_a`–`e` and `g` make
$n \ge 2$ explicit (matching Eq. (1.1)), and `lemma_4_1` (`main.tex` line 568) makes explicit
the regularity $\widetilde{D}^2 f \in W^2(\varphi)[0, 1]$ (`hf₂ :
InWeightedSobolevW2Fun (iteratedWeightedSecondDeriv 2 (evalUnit f))`) implicitly used in
`main.tex` line 586 when applying Eq. (2.6) (`norm_goodmanSharmaOp_sub_le`) to $\widetilde{D}^2 f$.
See [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2410_06908/](Papers/arxiv_2410_06908/): Lean 4 formalization modules (`lakefile.toml` glob `Papers.arxiv_2410_06908.+`).
- [Defs.lean](Papers/arxiv_2410_06908/Defs.lean): `evalUnit`, `bernsteinBasis`, `bernsteinCentralMoment`, `jacobiWeight`,
  `weightedSecondDerivFun`, `weightedSecondDeriv`, `iteratedWeightedSecondDeriv`,
  `linftyUnitNorm`, `InWeightedSobolevW2Fun`, `InWeightedSobolevW2`, `InWeightedSobolevW2Zero`,
  `goodmanSharmaCoeff`, `goodmanSharmaOp`, `modifiedBernsteinBasis`, `modifiedGoodmanSharmaOp`,
  `goodmanSharmaKFunctional`, `auxiliaryT`, `auxiliaryPhi`, `tailLambda`, `tailTheta`,
  `bernsteinTypeConst`.
- [Preliminaries.lean](Papers/arxiv_2410_06908/Preliminaries.lean): Bernstein identities and central moments
  (`proposition_2_1_a`, `proposition_2_1_b`), `auxiliaryT`/`auxiliaryPhi` identities
  (`proposition_2_3_a`, `proposition_2_3_b`), and tail bounds (`proposition_2_4`).
- [GoodmanSharmaOp.lean](Papers/arxiv_2410_06908/GoodmanSharmaOp.lean): linearity, positivity, polynomial reproduction,
  contraction (`norm_goodmanSharmaOp_le`), Korovkin convergence (`tendsto_goodmanSharmaOp` via
  `PaperLib.Analysis.Approximation.Korovkin`), and consecutive difference identity
  (`goodmanSharmaOp_diff_succ`).
- [GoodmanSharmaProps.lean](Papers/arxiv_2410_06908/GoodmanSharmaProps.lean): Parvanov--Popov integral representation
  (`weightedSecondDeriv_goodmanSharmaOp_of_mem_W2`), commutativity (`goodmanSharmaOp_comm`),
  Proposition 2.2 `(a)`–`(g)` (`proposition_2_2_a`..`g`), and Eq. (2.6)
  (`norm_goodmanSharmaOp_sub_le`).
- [DirectTheorem.lean](Papers/arxiv_2410_06908/DirectTheorem.lean): operator norm bound (`lemma_3_1`), weighted Sobolev
  Jackson-type inequality (`lemma_3_2`), and direct approximation theorem (`theorem_1_1`).
- [VoronovskayaLemma.lean](Papers/arxiv_2410_06908/VoronovskayaLemma.lean): `InWeightedSobolevW2ZeroFun`, pointwise
  estimate (`abs_modifiedGoodmanSharmaOp_sub_add_tailLambda_le`), and Voronovskaya-type lemma
  (`lemma_4_1`).
- [BernsteinDerivBounds.lean](Papers/arxiv_2410_06908/BernsteinDerivBounds.lean): derivative expansion
  $\widetilde{D}\widetilde{P}_{n,k} = -A_{n,k} + B_{n,k} + C_{n,k}$, estimates for $a_n(x)$ and
  $c_n(x)$ (`auxiliaryA_eq`, `auxiliaryC_le`), reflection symmetries, and summation by parts for
  $B_{n,k}$ (`sum_termB_eq`, `auxiliaryB_eq_four_pred_add_two_max`, `termB_neg_imp`).
- [BernsteinInequality.lean](Papers/arxiv_2410_06908/BernsteinInequality.lean): Bernstein basis peak bounds, negative-part
  bounds, `erratum_eq_4_10_counterexample`, sharp bounds `auxiliaryB_le` and `auxiliaryD_le`,
  and Bernstein-type inequality (`lemma_4_2`).
- [ConverseTheorem.lean](Papers/arxiv_2410_06908/ConverseTheorem.lean): commutativity of $\widetilde{U}_n$ on
  $C([0, 1])$ (`modifiedGoodmanSharmaOp_comm`), strong converse inequality with universal constants
  (`theorem_1_2_uniform`) and literal quantifier order (`theorem_1_2`), $K$-functional
  equivalence Remark (`kFunctional_equiv_modifiedGoodmanSharmaOp`), and Eq. (4.5)
  counterexample (`erratum_eq_4_5_counterexample`).

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Section 1, Eqs. (1.1)–(1.6) | `goodmanSharmaOp`, `bernsteinBasis`, `weightedSecondDeriv`, `modifiedGoodmanSharmaOp`, `modifiedBernsteinBasis`, `goodmanSharmaKFunctional` | Exact |
| Section 1, Theorem 1.1 | `Papers.arxiv_2410_06908.theorem_1_1` | Proved |
| Section 1, Theorem 1.2 | `Papers.arxiv_2410_06908.theorem_1_2`, `theorem_1_2_uniform` | Proved |
| Section 1, Remark (lines 192–195) | `Papers.arxiv_2410_06908.kFunctional_equiv_modifiedGoodmanSharmaOp` | Proved ($k = 16$) |
| Section 2, Proposition 2.1 (Eqs. (2.1)–(2.5)) | `proposition_2_1_a`, `proposition_2_1_b` | Proved |
| Section 2, Proposition 2.2 `(a)`–`(g)` (Eq. (2.6)) | `proposition_2_2_a`..`g`, `norm_goodmanSharmaOp_sub_le` | Proved |
| Section 2, Proposition 2.3 (Eqs. (2.7)–(2.10)) | `auxiliaryT_eq_moment_form`, `deriv_auxiliaryT`, `iteratedDeriv_two_auxiliaryT`, `proposition_2_3_a`, `proposition_2_3_b` | Proved |
| Section 2, Proposition 2.4 (Eqs. (2.11)–(2.12)) | `proposition_2_4` | Proved |
| Section 3, Lemma 3.1 (Eq. (3.1)) | `Papers.arxiv_2410_06908.lemma_3_1` | Proved |
| Section 3, Lemma 3.2 (Eq. (3.2)) | `Papers.arxiv_2410_06908.lemma_3_2` | Proved |
| Section 4, Lemma 4.1 (Eq. (4.1)) | `Papers.arxiv_2410_06908.lemma_4_1`, `abs_modifiedGoodmanSharmaOp_sub_add_tailLambda_le` | Proved (explicit `hf₂`) |
| Section 4, Lemma 4.2 (Eq. (4.2)) | `Papers.arxiv_2410_06908.lemma_4_2`, `lemma_4_2_pointwise` | Proved (intermediate Eqs. (4.5), (4.10) repaired in [Formalization Notes](#formalization-notes)) |
| Section 4, Eqs. (4.5), (4.10) | `erratum_eq_4_5_counterexample`, `erratum_eq_4_10_counterexample`, `auxiliaryB_le`, `auxiliaryD_le` | Refuted & repaired |

## Formalization Notes

Source: Ivan Gadjev, Parvan Parvanov, Rumen Uluchev, *Higher Order Approximation of Functions by
Modified Goodman-Sharma Operators* (`arXiv:2410.06908v2`, `main.tex`).

### 1. Intermediate negative-part bound for $b_n(x)$ in Lemma 4.2 (Eqs. (4.5) and (4.10), `main.tex` lines 779, 855–860)

- **Location**: `main.tex` (`arXiv:2410.06908v2`), proof of
  Lemma 4.2, lines 774–781 (Eq. (4.5)) and lines 853–861 (Eq. (4.10)).
- **Source statements**:
  1. Line 779 (Eq. (4.5)) asserts that for $k = 1, \ldots, \lfloor (n-1)/2 \rfloor$ and
     $x \in [\xi_k, k/n]$,
     $$b_n(x) = 4(n - 1) + \frac{2\varphi(x)}{n} |T_{n,k}'(x) P_{n,k}'(x)|.$$
  2. Lines 855–860 (Eq. (4.10)) deduce from Eq. (4.5) and
     $h_k \le h_1 \le n/2$ that
     $$b_n(x) \le 4(n - 1) + \frac{n}{2} \le 4.5\,n, \qquad x \in [0, 1].$$
- **Mathematical discrepancy**: By lines 702–704 (Eq. (4.4)),
  $$S(x) = \sum_{k=0}^n B_{n,k}(x) = 4(n - 1), \qquad
    B_{n,k}(x) := -\frac{2\varphi(x)}{n} T_{n,k}'(x) P_{n,k}'(x).$$
  Since $|r| = r + 2\max(-r, 0)$ for every $r \in \mathbb{R}$, the term where $B_{n,k}(x) < 0$
  contributes $2|B_{n,k}(x)| = 2(-B_{n,k}(x))$ above $S(x)$, rather than $1 \cdot |B_{n,k}(x)|$:
  $$b_n(x) = \sum_{k=0}^n |B_{n,k}(x)| = 4(n - 1) + 2 \sum_{k=0}^n \max(-B_{n,k}(x), 0).$$
  For $k = 1$ and $x \in (0, 1/n)$, $B_{n,1}(x) < 0$ and the sharp supremum of $2(-B_{n,1}(x))$
  approaches $n$ (not $n/2$) as $n \to \infty$ near $x \approx 1/(2n)$.
- **Formalized counterexamples (proved under standard Lean axioms)**:
  - `Papers.arxiv_2410_06908.erratum_eq_4_5_counterexample` (`ConverseTheorem.lean`):
    exhibits $n = 200$, $k = 1$ ($\xi_1 = 0$), and
    $x = 1/500 \in (\xi_1, 1/n] \subset [\frac{k-1}{n}, \frac{k}{n}]$ with $B_{n,1}(x) < 0$
    satisfying
    $$4(n - 1) + |B_{n,1}(x)| < b_n(x).$$
  - `Papers.arxiv_2410_06908.erratum_eq_4_10_counterexample` (`BernsteinInequality.lean`):
    exhibits $n = 200$, $x = 1/500 \in (0, 1)$ satisfying
    $$4.5\,n < b_n(x).$$
- **Sharp repair and preservation of Lemma 4.2 and downstream theorems**:
  - `Papers.arxiv_2410_06908.auxiliaryB_eq_four_pred_add_two_max` (`BernsteinDerivBounds.lean`)
    establishes the exact identity $b_n(x) = 4(n - 1) + 2\sum_{k=0}^n \max(-B_{n,k}(x), 0)$.
  - `Papers.arxiv_2410_06908.auxiliaryB_le` (`BernsteinInequality.lean`) proves the sharp
    uniform bound $b_n(x) \le 5\,n$ on $(0, 1)$ for all $n \ge 2$ (split across the cases
    $x \in (0, 1/n)$ for $n \ge 4$, where $2(-B_{n,1}(x)) \le n$, and the complement, where
    $2\sum \max(-B_{n,k}(x), 0) \le n/2$).
  - `Papers.arxiv_2410_06908.auxiliaryD_le` (`BernsteinInequality.lean`) proves that
    $d_n(x) := \sum_{k=0}^n |-A_{n,k}(x) + B_{n,k}(x)| \le 6.5\,n$ on $(0, 1)$ for all $n \ge 2$,
    matching the paper's constant $2(n-1) + 4.5\,n < 6.5\,n$ directly on the combined sum by
    exploiting sign cancellation at $k = 2$ on $(0, 1/n)$ (`termA_two_ge` and `termB_two_ge` show
    $A_{n,2}(x) \ge n/2$ and $B_{n,2}(x) \ge n/4$, giving at least $n/2$ of cancellation against
    $|A_{n,2}(x)| + |B_{n,2}(x)|$).
  - Consequently, Lemma 4.2 (`Papers.arxiv_2410_06908.lemma_4_2`) with the paper's exact
    constant $\widetilde{C} = 6.5 + \sqrt{6}$, Theorem 1.2
    (`Papers.arxiv_2410_06908.theorem_1_2` and
    `Papers.arxiv_2410_06908.theorem_1_2_uniform`), and the Section 1 $K$-functional
    equivalence Remark (`Papers.arxiv_2410_06908.kFunctional_equiv_modifiedGoodmanSharmaOp`)
    all hold without modification.

### 2. Weighted Sobolev spaces $W^2(\varphi)[0, 1]$ and $W^2_0(\varphi)[0, 1]$, Proposition 2.2, and Lemma 3.2

- **Endpoint continuity in $W^2(\varphi)[0, 1]$ (`Defs.lean` lines 610–628 vs. `main.tex` line 157)**:
  `main.tex` line 157 writes $W^2(\varphi)[0, 1] := \{g : g, g' \in AC_{\mathrm{loc}}(0, 1),\ \widetilde{D} g \in L_\infty[0, 1]\}$,
  leaving continuity at the endpoints $0, 1$ implicit (though $U_n g$ in Eq. (1.1) evaluates $g(0), g(1)$,
  Proposition 2.2`(f)` asserts uniform convergence $\lim_{n\to\infty}\widetilde{U}_n g = g$ on $[0, 1]$, and Eq. (2.6)
  bounds $\|U_n g - g\|$). Accordingly, `InWeightedSobolevW2Fun h` explicitly includes
  `ContinuousOn h unitInterval` alongside local absolute continuity of `h` and `deriv h` on all
  $[a, b] \subset (0, 1)$ and `MemLp (weightedSecondDerivFun h) ⊤ (volume.restrict (Set.Ioo 0 1))`, and
  `InWeightedSobolevW2` is defined on `g : C(unitInterval, ℝ)`.
- **Boundary-vanishing condition in $W^2_0(\varphi)[0, 1]$ and $K$-functional (`Defs.lean` lines 636–639, 917–920 vs. `main.tex` lines 159–163, 169)**:
  `main.tex` lines 159–163 explicitly define $W^2_0(\varphi)[0, 1]$ as the subspace of $W^2(\varphi)[0, 1]$
  satisfying $\lim_{x\to 0^+} \widetilde{D} g = 0 = \lim_{x\to 1^-} \widetilde{D} g$ (mathematically needed to exclude
  functions such as $x \log x$ with $\widetilde{D}(x\log x) = 1 - x \not\to 0$ as $x \to 0^+$ and
  $\widetilde{D}^2(x\log x) = 0$). `InWeightedSobolevW2Zero` and `InWeightedSobolevW2ZeroFun`
  (`VoronovskayaLemma.lean` lines 68–71) formalize these exact boundary limits, and
  `goodmanSharmaKFunctional` matches Eq. (1.6) (`main.tex` line 169) 1-to-1 over
  $g \in W^2_0(\varphi)[0, 1]$ with $\widetilde{D} g \in W^2(\varphi)[0, 1]$.
- **Explicit degree bounds on Proposition 2.2 and Lemma 3.2 (`GoodmanSharmaProps.lean` lines 523, 976, 1042, 1112, 1125, 1165, 1265; `DirectTheorem.lean` lines 254–257)**:
  `proposition_2_2_a`–`e` require `hf : InWeightedSobolevW2Zero f` (`main.tex` lines 252–264) and
  `proposition_2_2_f`, `g` require `hf : InWeightedSobolevW2 f` (`main.tex` lines 267–270); parts
  `(a)`–`(e)` and `(g)` explicitly state `2 ≤ n` (and `2 ≤ m` in `(e)`), matching $U_n$ in Eq. (1.1) via
  $P_{n-2, k-1}$. `lemma_3_2` states `1 ≤ n`, `hf₀ : InWeightedSobolevW2Zero f`, and
  `hf₁ : InWeightedSobolevW2Fun (weightedSecondDeriv f)`, matching `main.tex` line 482.

### 3. Explicit $\widetilde{D}^2 f \in W^2(\varphi)[0, 1]$ regularity hypothesis in Lemma 4.1 (`main.tex` line 568)

- In `main.tex` line 568, Lemma 4.1 literally states $f, \widetilde{D} f \in W^2_0(\varphi)[0, 1]$ and
  $\widetilde{D}^3 f \in L_\infty[0, 1]$, and its proof (`main.tex` line 586) applies Eq. (2.6)
  (`norm_goodmanSharmaOp_sub_le`) to $\widetilde{D}^2 f$, which implicitly requires
  $\widetilde{D}^2 f \in W^2(\varphi)[0, 1]$ (including continuity on $[0, 1]$ for the $C([0, 1])$ norm on the
  left-hand side of Eq. (4.1) and local absolute continuity of $\widetilde{D}^2 f$ and $(\widetilde{D}^2 f)'$ on
  $(0, 1)$).
- We make this regularity explicit on `Papers.arxiv_2410_06908.lemma_4_1` (and
  `abs_modifiedGoodmanSharmaOp_sub_add_tailLambda_le`) via the hypothesis
  `hf₂ : InWeightedSobolevW2Fun (iteratedWeightedSecondDeriv 2 (evalUnit f))` (whose `MemLp ... ⊤`
  component captures $\widetilde{D}^3 f \in L_\infty(0, 1)$), alongside `hf₀ : InWeightedSobolevW2Zero f` and
  `hf₁ : InWeightedSobolevW2ZeroFun (weightedSecondDeriv f)`, and verify all three hypotheses
  automatically for the polynomial iterates $\widetilde{U}_n^3 f$ in the proof of Theorem 1.2
  (`theorem_1_2_uniform`).
