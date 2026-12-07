# Fixation Probability in Moran-like Processes on Graphs (`arXiv:2403.12598v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, transition matrices, martingale arguments,
and fixation-probability theorems in Peter Keller and Mert Ugurlu, *Fixation probability in
Moran-like Processes on graphs* (`arXiv:2403.12598v2`).

## Formalization Notes

The notes below record four minor statement and display discrepancies encountered while formalizing
`arXiv:2403.12598v2` (Peter Keller and Mert Ugurlu, *Fixation probability in Moran-like Processes
on graphs*), together with their compiling Lean 4 counterexamples on intended-domain spatial Moran
processes and the corresponding amended statements.

---

### 1. Omitted exponent $n$ in the denominator of Theorem 2.1

- **Source location**: `article.tex`, Section 2.3, Theorem 2.1 (lines 407–415) in
  `arXiv:2403.12598v2`.
- **Printed statement**: For $r \ne 1$ and an initial distribution $\alpha$ concentrated on
  configurations with $i$ mutants ($0 < i < n$), Theorem 2.1 writes
  $$\mathbb{P}(T_{\mathrm{fix}} < \infty \mid X_0 \sim \alpha) = \frac{1 - 1 / r^i}{1 - 1 / r}.$$
- **Mathematical note**: The denominator omits the population-size exponent $n$ and should read
  $1 - 1 / r^n$, matching the definition of the Moran fixation probability $\varrho_i$ in Eq. (4)
  (line 215) and Theorem 3.1 (line 567). On the two-vertex complete graph with loops ($n = 2$,
  bistochastic and irreducible $W = \frac{1}{2}\mathbf{1}^\top\mathbf{1}$), uniform selection
  $\pi = (1/2, 1/2)$, fitness $r = 2$, and $i = 1$ initial mutant, the true fixation probability is
  $\varrho_1 = (1 - 1/2) / (1 - 1/4) = 2/3$, whereas $(1 - 1/2^1)/(1 - 1/2) = 1$ (and for
  $n = 3, i = 2, r = 2$ the printed expression evaluates to $3/2 > 1$).
- **Lean counterexample and amended theorems**
  ([`Papers/arxiv_2403_12598/StationarySelection.lean`](Papers/arxiv_2403_12598/StationarySelection.lean)):
  - Counterexample: `Papers.arxiv_2403_12598.fixationProb_completeWeightMatrix_finTwo_ne_printedIsothermal`
  - Amended theorems: `Papers.arxiv_2403_12598.fixationProb_uniformPolicy_of_mem_doublyStochastic`
    and `Papers.arxiv_2403_12598.fixationProb_uniformPolicy_of_isIsothermal`

---

### 2. Sign in the intermediate ratio identity Eq. (26)

- **Source location**: `article.tex`, Section 3.1, proof of Theorem 3.2, Eq. (26) (lines 730–734)
  in `arXiv:2403.12598v2`.
- **Printed display**: For an arbitrary selection policy $\mu$, Eq. (26) writes
  $$\frac{p^-_\mu(X_k)}{p^+_\mu(X_k)}
    = \frac{1}{r}\left(1 + \frac{X_k (W_\mu - W_\mu^\top)\mathbf{1}^\top}{X_k W_\mu (\mathbf{1} - X_k)^\top}\right).$$
- **Mathematical note**: Since $p^+_\mu(x) = \frac{r}{1 + (r - 1) x \mu^\top}\, x W_\mu (\mathbf{1} - x)^\top$
  and
  $$(\mathbf{1} - x) W_\mu x^\top
    = x W_\mu^\top \mathbf{1}^\top - x W_\mu x^\top
    = x W_\mu (\mathbf{1} - x)^\top - x (W_\mu - W_\mu^\top)\mathbf{1}^\top,$$
  dividing $p^-_\mu(x)$ by $p^+_\mu(x)$ yields a minus sign before the fraction (or equivalently
  $W_\mu^\top - W_\mu$ in place of $W_\mu - W_\mu^\top$):
  $$\frac{p^-_\mu(x)}{p^+_\mu(x)}
    = \frac{1}{r}\left(1 - \frac{x (W_\mu - W_\mu^\top)\mathbf{1}^\top}{x W_\mu (\mathbf{1} - x)^\top}\right).$$
  For $n = 2$, $W = \frac{1}{2}\mathbf{1}^\top\mathbf{1}$, $\mu = (2/3, 1/3)$, $r = 1$, and
  $x = (1, 0)$, one has $p^-_\mu(x) / p^+_\mu(x) = (1/6) / (1/3) = 1/2$, while the printed `+`
  expression gives $1 + (1/6)/(1/3) = 3/2$. This sign does not affect the stationarity conclusion
  $(W_\mu - W_\mu^\top)\mathbf{1}^\top = \mathbf{0}^\top \iff \mu W = \mu$ of Theorem 3.2.
- **Lean counterexample and amended theorem**
  ([`Papers/arxiv_2403_12598/StationarySelection.lean`](Papers/arxiv_2403_12598/StationarySelection.lean)):
  - Counterexample: `Papers.arxiv_2403_12598.probDecrease_div_probIncrease_finTwo_ne_printedRatioConst`
  - Amended theorem: `Papers.arxiv_2403_12598.probDecrease_div_probIncrease_eq`

---

### 3. Neutral-selection ($r = 1$) denominator in Proposition 4.1

- **Source location**: `article.tex`, Section 4.1, Proposition 4.1 (lines 826–832) in
  `arXiv:2403.12598v2`.
- **Printed statement**: The second bullet states that Moran fixation holds if $c := w_1 / w_2$ and
  $r$ are not simultaneously equal to $1$ and
  $$m = \frac{a(r + 1) - r}{a(r + 1)(1 - c) + c - r}, \qquad
    a \in \left[\frac{\min(1, r)}{r + 1}, \frac{\max(1, r)}{r + 1}\right].$$
- **Mathematical note**: Whenever $r = 1$ (even for $c \ne 1$, such as $w_1 = 1, w_2 = 1/2,
  c = 2$), the stated interval for $a$ reduces to the single point $a = 1/2$, at which both the
  numerator $a(r + 1) - r = 0$ and the denominator $a(r + 1)(1 - c) + c - r = (1 - c) + c - 1 = 0$
  vanish simultaneously, leaving the rational formula for $m$ indeterminate ($0 / 0$). At $r = 1$
  and $a = 1/2$, Moran fixation ($\varrho_1 = 1/2$) in fact holds for *every* $m \in [0, 1]$ and
  every $w_1, w_2 \in (0, 1]$. Conversely, whenever $r \ne 1$, the affine denominator takes values
  $1 - r$ and $c(1 - r)$ at the endpoints of the $a$-interval, so it is strictly nonzero across the
  entire interval for every $c > 0$ (including $c = 1$), and $m$ lies in $[0, 1]$ and achieves
  Moran fixation.
- **Lean counterexample and amended theorems**
  ([`Papers/arxiv_2403_12598/TwoIndividuals.lean`](Papers/arxiv_2403_12598/TwoIndividuals.lean)):
  - Counterexample: `Papers.arxiv_2403_12598.twoNonStationaryDenom_eq_zero_counterexample`
  - Amended theorems: `Papers.arxiv_2403_12598.twoNonStationaryDenom_ne_zero`,
    `Papers.arxiv_2403_12598.twoNonStationaryPolicyParam_mem_Icc`,
    `Papers.arxiv_2403_12598.fixationProb_twoNonStationaryPolicyParam`, and
    `Papers.arxiv_2403_12598.fixationProb_twoWeightMatrix_neutral_half`

---

### 4. Parameter symmetries of $F(m, a \mid c, r)$ in Corollary 4.1

- **Source location**: `article.tex`, Section 4.1, Corollary 4.1 (lines 900–907) in
  `arXiv:2403.12598v2`.
- **Printed statement**: For $F(m, a \mid c, r) := \mathbb{P}(T_{\mathrm{fix}} < \infty \mid X_0 \sim \alpha) / \varrho_1$,
  Corollary 4.1 states
  $$F(m, a \mid c, r)
    = F\left(m, 1 - a \,\middle|\, c, \frac{1}{r}\right)
    = F\left(1 - m, a \,\middle|\, \frac{1}{c}, r\right).$$
- **Mathematical note**: Neither equality holds globally away from the Moran-fixation locus $F = 1$.
  For $w_1 = 1, w_2 = 1/2$ ($c = 2$), $r = 2$, $m = 1/4$, and $a = 1/5$, direct evaluation gives
  $F(1/4, 1/5 \mid 2, 2) = 51/56$, whereas $F(1/4, 4/5 \mid 2, 1/2) = 33/28$ (for $w_1 = 1,
  w_2 = 1/2, r' = 1/2$) and $F(3/4, 1/5 \mid 1/2, 2) = 15/14$ (for $w_1' = 1/2, w_2' = 1, r = 2$).
  1. **Vertex relabelling ($1 \leftrightarrow 2$)**: exchanging the two vertices swaps
     $(w_1, w_2) \mapsto (w_2, w_1)$ ($c \mapsto 1/c$), $m \mapsto 1 - m$, *and* $a \mapsto 1 - a$,
     yielding the exact invariance
     $$F(m, a \mid c, r) = F\left(1 - m, 1 - a \,\middle|\, \frac{1}{c}, r\right).$$
  2. **Allele complementation ($r \mapsto 1/r$)**: exchanging mutants and wildtypes sends fitness
     $r \mapsto 1/r$ and initial mutant placement $a \mapsto 1 - a$, turning fixation into
     extinction so that the raw fixation probabilities satisfy
     $P(m, a \mid c, r) + P(m, 1 - a \mid c, 1/r) = 1$. Dividing by $\varrho_1(r) = r / (r + 1)$
     and $\varrho_1(1/r) = 1 / (r + 1)$ gives the affine duality
     $$r\,F(m, a \mid c, r) + F\left(m, 1 - a \,\middle|\, c, \frac{1}{r}\right) = r + 1,$$
     which in particular preserves the Moran-fixation isoline
     $F(m, a \mid c, r) = 1 \iff F(m, 1 - a \mid c, 1/r) = 1$.
- **Lean counterexamples and amended theorems**
  ([`Papers/arxiv_2403_12598/TwoIndividuals.lean`](Papers/arxiv_2403_12598/TwoIndividuals.lean)):
  - Counterexamples: `Papers.arxiv_2403_12598.twoFixationRatio_ne_inv_fitness_printed` and
    `Papers.arxiv_2403_12598.twoFixationRatio_ne_inv_ratio_printed`
  - Amended theorems: `Papers.arxiv_2403_12598.twoFixationRatio_swap_vertices`,
    `Papers.arxiv_2403_12598.fixationProb_twoWeightMatrix_add_inv_fitness_compl`,
    `Papers.arxiv_2403_12598.twoFixationRatio_inv_fitness_duality`,
    `Papers.arxiv_2403_12598.twoFixationRatio_eq_one_iff_inv_fitness`, and
    `Papers.arxiv_2403_12598.twoFixationRatio_eq_one_iff_swap_vertices`

## Source & Attribution

- **Title**: *Fixation probability in Moran-like Processes on graphs*
- **Author(s)**: Peter Keller, Mert Ugurlu
- **Copyright**: Copyright © 2024 Peter Keller, Mert Ugurlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12598 (`arXiv:2403.12598v2`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2403_12598/` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture
hypotheses:

- **Classic one-dimensional Moran process and spatial Moran model on directed weighted graphs**:
  mutant and wildtype selection probabilities, tridiagonal transition matrix, Markov kernel, and
  path law of the classic Moran process; binary graph configurations `V → Bool`, canonical slice
  decomposition $\mathcal{X} = \bigsqcup_{\ell=0}^n \mathcal{X}_\ell$, irreducible row-stochastic
  weight matrices $W$ with unique strictly positive stationary selection policy $\pi$ satisfying
  $\pi W = \pi$ and $\pi \mathbf{1}^\top = 1$, equivalence of the isothermal condition with doubly
  stochastic weight matrices and uniform stationary selection, microscopic (`micSMPLaw`) and
  macroscopic (`macSMP`) spatial Moran dynamics, bilinear-form expressions for $p^+(x)$, $p^-(x)$,
  and $p_0(x)$, and exact path-law projection onto the classic Moran process on the complete graph
  with loops.
- **Martingale optional stopping, Stationary Selection Theorem, and Isothermal Theorem**:
  almost-sure finiteness of the absorption stopping time $T = \inf\{k \ge 0: X_k \in \{\mathbf{0},
  \mathbf{1}\}\}$ for irreducible row-stochastic $W$ and strictly positive selection policies;
  martingale optional stopping for the neutral mutant-count process $(M_k)_{k \ge 0}$ ($r = 1$) and
  the exponential process $(r^{-M_k})_{k \ge 0}$ ($r > 0$); exact fixation probability
  $\mathbb{P}(T_{\mathrm{fix}} < \infty \mid X_0 \sim \alpha) = \varrho_i$ for every initial
  probability distribution $\alpha$ concentrated on $\mathcal{X}_i$ under stationary selection
  $\pi$; the Isothermal Theorem as a direct specialization to doubly stochastic (isothermal) weight
  matrices; necessity and sufficiency of stationary selection $\mu = \pi$ for constancy of
  $p^-_\mu(x) / p^+_\mu(x)$ across transient configurations; and the conditional non-idle step
  probabilities $r / (r + 1)$ and $1 / (r + 1)$ discussed in Section 5.
- **Small population size $n = 2$ and $n = 3$ (including the Galanis weight matrix)**:
  explicit $4 \times 4$ transition matrix and closed-form fixation probability surface for $n = 2$
  across all $w_1, w_2 \in (0, 1]$, $r > 0$, and $a, m \in [0, 1]$; complete characterization of
  stationary and non-stationary parameter pairs $(a, m)$ yielding Moran fixation $\varrho_1 =
  r / (r + 1)$, together with vertex-swap and fitness-inversion symmetry laws for the normalized
  fixation ratio $F(m, a \mid c, r)$; and for $n = 3$, the $8 \times 8$ transition matrix under
  uniform selection, two-slice initial-law mixture identities, the non-isothermal Galanis weight
  matrix with stationary policy $(2/7, 2/7, 3/7)$, exact neutral fixation probabilities across all
  eight states and single-mutant initial laws, and all three non-stationary parameter families
  achieving $\varrho_1 = 1/3$.

Informal open questions raised in prose in Section 5 (existence of non-stationary Moran-fixation
parameters for general $n \ge 2$, characterization of initial-distribution-independent Moran
fixation for arbitrary $n$, and quantitative perturbation bounds) are discussion remarks rather
than formal theorems of the preprint and lie outside formal theorem scope. Four minor typographical
and algebraic discrepancies in `arXiv:2403.12598v2` (the omitted exponent $n$ in Theorem 2.1, a
numerator sign in Eq. (26), the $r = 1$ denominator boundary in Proposition 4.1, and the off-isoline
global symmetry formulas in Corollary 4.1) are documented with compiling counterexamples and
amended statements in `## Formalization Notes`.

## Module Structure

| Paper section (`arXiv:2403.12598v2`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 1.1 & Sections 2.1–2.4 | [`Papers/arxiv_2403_12598/SpatialMoranModel.lean`](Papers/arxiv_2403_12598/SpatialMoranModel.lean) | Classic Moran chain and fixation formula `moranFixationProb`; binary configurations, `configSlice`, `stationaryPolicy`, `IsIsothermal`; `micSMPMatrix`, `micSMPKernel`, `micSMPLaw`, `fixationProb`, `macSMP`; matrix formulas for `probIncrease`, `probDecrease`, `probHold`; complete-graph projection onto `classicMoranLaw`. |
| Sections 1.1, 2.3, 3, 3.1 & 5 | [`Papers/arxiv_2403_12598/StationarySelection.lean`](Papers/arxiv_2403_12598/StationarySelection.lean) | Almost-sure absorption and bounded martingale optional stopping; classic Moran fixation theorem; Stationary Selection Theorem (`fixationProb_stationaryPolicy`) and Corollaries 3.1–3.2; Isothermal Theorem (`fixationProb_uniformPolicy_of_mem_doublyStochastic`); `p⁻/p⁺` constancy equivalence (`exists_const_probDecrease_div_probIncrease_iff_eq_stationaryPolicy`); non-idle step probabilities. |
| Section 4.1 ($n = 2$) | [`Papers/arxiv_2403_12598/TwoIndividuals.lean`](Papers/arxiv_2403_12598/TwoIndividuals.lean) | `twoWeightMatrix`, $4 \times 4$ transition matrix, exact fixation surface `fixationProb_twoWeightMatrix_eq`, stationary and non-stationary Moran-fixation characterization (`twoNonStationaryPolicyParam`), and repaired symmetries of `twoFixationRatio`. |
| Sections 4.2 & 4.3 ($n = 3$) | [`Papers/arxiv_2403_12598/ThreeIndividuals.lean`](Papers/arxiv_2403_12598/ThreeIndividuals.lean) | Eight `Fin 3` configurations and $8 \times 8$ uniform-selection transition matrix, two-slice mixture formulas, `galanisMatrix` and stationary vector `![2/7, 2/7, 3/7]`, exact neutral fixation formula `fixationProb_galanisMatrix_neutral`, and the three non-stationary Moran-fixation regimes. |
| Paper umbrella | [`Papers/arxiv_2403_12598.lean`](Papers/arxiv_2403_12598/) | Re-exports all four modules under `Papers.arxiv_2403_12598`. |
