# Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2408.01466v1** (*Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions*, by K. Marimuthu, A. Jeeva, and Nasir Ali).

## Overview

This formalization covers all definitions, coefficient criteria, inclusion theorems, integral operator theorems, and parameter specializations in `main.tex` (`arXiv:2408.01466v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. All declarations live inside `namespace Papers.arxiv_2408_01466`.

## Module Map

- [`Papers/arxiv_2408_01466.lean`](Papers/arxiv_2408_01466/): Top-level module re-exporting the formalization.
- [`Papers/arxiv_2408_01466/Defs.lean`](Papers/arxiv_2408_01466/Defs.lean): Punctured unit disc $\mathbb{E}$, normalized analytic class $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`), negative-coefficient classes $\mathcal{H}$ and $\mathcal{A}(j)$, complex-order subclasses $\mathcal{S}(\delta)$, $\mathcal{C}(\delta)$, $\mathcal{R}(\delta)$, spirallike and Robertson subclasses $\mathcal{S}^\theta$, $\mathcal{S}^\theta_\zeta$, parameterized subclasses $\mathcal{S}(\delta,\eta,\tau)$, $\mathcal{R}(\delta,\eta,\tau)$, $\mathcal{S}_j(\delta,\eta,\tau)$, $\mathcal{R}_j(\delta,\eta,\tau)$, $\mathcal{K}(\eta,\delta)$, $\mathcal{R}(\eta,\delta)$, Mittag-Leffler-type Poisson series $\mathcal{F}(p,u,v)$, $\mathcal{P}(p,u,v)$, and radial Alexander-type integral transforms $\mathcal{G}(p,u,v)$, $\mathcal{H}(p,u,v)$.
- [`Papers/arxiv_2408_01466/PowerSeries.lean`](Papers/arxiv_2408_01466/PowerSeries.lean): Termwise first and second complex derivatives on `Metric.ball (0 : ℂ) 1` and inclusions $\mathcal{A}(j) \subseteq \mathcal{A}$ and $\mathcal{H} \subseteq \mathcal{A}$.
- [`Papers/arxiv_2408_01466/CoefficientCriteria.lean`](Papers/arxiv_2408_01466/CoefficientCriteria.lean): Necessary and sufficient coefficient inequalities for $\mathcal{S}_j(\delta,\eta,\tau)$ and $\mathcal{R}_j(\delta,\eta,\tau)$ (Lemmas 1.2 and 1.3), sufficient coefficient condition for $\mathcal{K}(\eta,\delta)$ (Lemma 1.5), and sharp sufficient coefficient condition for $\mathcal{R}(\eta,\delta)$ together with a counterexample to the printed factor $2|\delta|$ in Lemma 1.6.
- [`Papers/arxiv_2408_01466/MittagLefflerSeries.lean`](Papers/arxiv_2408_01466/MittagLefflerSeries.lean): Linear and quadratic Mittag-Leffler tail identities, membership in $\mathcal{A}$ and $\mathcal{H}$, series expansions of $\mathcal{G}(p,u,v)$ and $\mathcal{H}(p,u,v)$, Theorems 2.1 and 2.3, amended Theorems 2.2 and 2.4 (with counterexamples to the duplicate $1/u^2$ factor in the printed statements), and Theorems 3.1 and 3.2.
- [`Papers/arxiv_2408_01466/SpecialCases.lean`](Papers/arxiv_2408_01466/SpecialCases.lean): Equivalences with `Complex.IsStarlikeOfOrder` and `Complex.IsConvexAnalytic`, Corollaries 4.1–4.7, amended Corollary 4.8 (with counterexample to the printed statement), and concrete non-vacuity witnesses on $\mathcal{P}(1,2,3)$, $\mathcal{F}(1,2,3)$, $\mathcal{G}(1,2,3)$, and $\mathcal{H}(1,2,3)$.

## Verification & Scope

- Every numbered definition, lemma, theorem, and corollary in `arXiv:2408.01466v1` is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Minor typographical slips and four mathematical discrepancies in `arXiv:2408.01466v1` (Lemma 1.6, Theorem 2.2, Theorem 2.4, and Corollary 4.8) are documented in `## Formalization Notes` with machine-checked counterexamples and adjusted formulations.

## Formalization Notes

The notes below record mathematical discrepancies and typographical slips identified in `main.tex` (`arXiv:2408.01466v1`, *Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions*, by K. Marimuthu, A. Jeeva, and Nasir Ali) during formalization in Lean 4, together with machine-checked counterexamples and adjusted formulations.

### 1. Domain of Analyticity vs. Punctured Unit Disc (`main.tex:84`) and Definition of $\mathcal{R}(\delta)$ (`main.tex:136`)

- **Source text**:
  - `main.tex:84` defines the open unit disc as $\mathbb{E} = \{z \in \mathbb{C} : 0 < |z| < 1\}$ while simultaneously requiring functions $f(z) = z + \sum_{s=2}^\infty a_s z^s \in \mathcal{A}$ to be analytic on $\mathbb{E}$.
  - `main.tex:136` displays $\mathcal{R}\{1 + \frac{1}{\delta}(f'(z)-1)\}, z \in \mathbb{E}$ without the inequality $> 0$.
- **Resolution**:
  - Analyticity and normalization ($f(0) = 0, f'(0) = 1$) are formulated on the full open unit disc `Metric.ball (0 : ℂ) 1` (`IsInClassA`), while the pointwise differential inequalities are evaluated on the punctured open unit disc `puncturedUnitDisc` $= \{z \in \mathbb{C} : 0 < \|z\| < 1\}$.
  - The positivity condition `0 < (1 + δ⁻¹ * (deriv f z - 1)).re` is restored in `IsBoundedTurningComplexOrder` (`Defs.lean`), matching `main.tex:176` and the specialization $\mathcal{R}(0, \delta) = \mathcal{R}(\delta)$ at `main.tex:190`.

### 2. Factor of $2$ in Lemma 1.6 (`main.tex:185-188`)

- **Source text**: Lemma 1.6 states that $f \in \mathcal{A}$ belongs to $\mathcal{R}(\eta, \delta)$ if
  $$\sum_{s=2}^\infty s[\eta(s-1)+1]|a_s| \le 2|\delta|.$$
- **Counterexample (`counterexample_lemma_1_6_printed` in `CoefficientCriteria.lean`)**:
  - Take $\eta = 0$, $\delta = 1$, and $f(z) = z + \frac{3}{4}z^2 \in \mathcal{A}$.
  - The left-hand side equals $2 \cdot 1 \cdot \frac{3}{4} = \frac{3}{2} \le 2|\delta| = 2$, so the printed hypothesis holds.
  - However, at $z = -\frac{3}{4} \in \mathbb{E}$,
    $$\mathrm{Re}\!\left(1 + \delta^{-1}(f'(-3/4) - 1)\right) = 1 + \frac{3}{2}\!\left(-\frac{3}{4}\right) = -\frac{1}{8} \le 0,$$
    so $f \notin \mathcal{R}(0, 1)$.
- **Repair (`isClassREta_of_summable_tsum_le`, `isClassREta_of_hasSum_tsum_le` in `CoefficientCriteria.lean`)**:
  - Replacing $2|\delta|$ by $|\delta|$ yields the sharp sufficient condition $\sum_{s=2}^\infty s[\eta(s-1)+1]|a_s| \le |\delta|$ (which is the bound actually used in Theorems 2.4 and 3.2 at `main.tex:383, 423`).

### 3. Duplicate $1/u^2$ Factor in Theorems 2.2 and 2.4 (`main.tex:312-320, 378-387`) and Class Typo (`main.tex:312, 395`)

- **Source text**:
  - In `main.tex:312` (Theorem 2.2) and `main.tex:395` (Theorem 3.1), the subclass $\mathcal{R}(\delta, \eta, \tau)$ is misprinted as $\mathcal{R}(\delta, \eta, v)$.
  - In `main.tex:315-317` (Theorem 2.2) and `main.tex:381-383` (Theorem 2.4), factoring $1/u^2$ out of the bracketed expression in `main.tex:354-357` left a duplicate $1/u^2$ factor inside the bracket:
    $$\frac{1}{u^2 E_{u,v}(p)}\Big[\frac{\eta}{u^2}(E_{u,v-2}(p) - \Gamma(v-2)^{-1}) + \frac{\eta(3-2v)+u(\eta+1)}{u^2}(E_{u,v-1}(p) - \Gamma(v-1)^{-1}) + \Big(\frac{\eta(1-v)^2}{u^2} + \frac{(\eta+1)(1-v)}{u} + 1\Big)(E_{u,v}(p) - \Gamma(v)^{-1})\Big].$$
- **Counterexamples (`counterexample_theorem_2_2_printed`, `counterexample_theorem_2_4_printed` in `MittagLefflerSeries.lean`)**:
  - Take $p = 1$, $u = 2$, $v = 3$, and $\eta = 0$. Since $\frac{13}{24} \le E_{2,3}(1) \le \frac{2}{3}$ and $0 \le E_{2,2}(1) - 1 \le \frac{2}{9}$, the printed left-hand side equals $\frac{E_{2,2}(1) - 1}{8 E_{2,3}(1)} \le \frac{2}{39} < \frac{1}{16}$.
  - For $\delta = 1, \tau = \frac{1}{16}$ (Theorem 2.2), the printed inequality holds, whereas the $s = 2$ term of Lemma 1.3 gives $\frac{2}{24 E_{2,3}(1)} \ge \frac{1}{8} > \frac{1}{16}$, so $\mathcal{P}(1, 2, 3) \notin \mathcal{R}(1, 0, \frac{1}{16})$.
  - For $\delta = \frac{1}{19}$ (Theorem 2.4), the printed inequality holds ($\frac{2}{39} < \frac{1}{19}$), whereas at $z = -\frac{1}{2} \in \mathbb{E}$, $\mathrm{Re}(1 + 19(\mathcal{F}(1,2,3)'(-1/2) - 1)) \le 1 - \frac{19/25}{E_{2,3}(1)} < 0$, so $\mathcal{F}(1, 2, 3) \notin \mathcal{R}(0, \frac{1}{19})$.
- **Repairs (`theorem_2_2_repaired`, `theorem_2_4_repaired` in `MittagLefflerSeries.lean`)**:
  - Removing the redundant inner $1/u^2$ denominators gives the exact equivalent condition for $\mathcal{P}(p,u,v) \in \mathcal{R}(\delta, \eta, \tau)$ and sufficient condition for $\mathcal{F}(p,u,v) \in \mathcal{R}(\eta, \delta)$.

### 4. Unsubstituted Parameters in Corollary 4.8 (`main.tex:491-498`)

- **Source text**: Corollary 4.8 states that setting $\eta = 0$ in Theorem 2.4 yields $\mathcal{F}(p,u,v)(z) \in \mathcal{R}(\eta)$ under
  $$\frac{1}{u^2 E_{u,v}(p)}\Big[\Big(\frac{\eta(3-2v)+u(\eta+1)}{u^2}\Big)(E_{u,v-1}(p) - \Gamma(v-1)^{-1}) + \Big(\frac{\eta(1-v)^2}{u^2} + \frac{(\eta+1)(1-v)}{u} + 1\Big)(E_{u,v}(p) - \Gamma(v)^{-1})\Big] \le |\delta|.$$
- **Counterexample (`counterexample_corollary_4_8_printed` in `SpecialCases.lean`)**:
  - Because $\eta$ is left un-substituted while the $\eta(E_{u,v-2}(p) - \Gamma(v-2)^{-1})$ term is dropped and the duplicate $1/u^2$ factor is retained, taking $p = 1, u = 2, v = 3, \eta = 1, \delta = \frac{1}{16}$ makes the printed left-hand side equal $\frac{E_{2,2}(1) - 1}{16 E_{2,3}(1)} \le \frac{1}{39} < \frac{1}{16} = |\delta|$, while $\mathrm{Re}(1 + 16(\mathcal{F}(1,2,3)'(-1/2) - \frac{1}{2}\mathcal{F}(1,2,3)''(-1/2) - 1)) < 0$, so $\mathcal{F}(1, 2, 3) \notin \mathcal{R}(1, \frac{1}{16})$.
- **Repair (`corollary_4_8_repaired` in `SpecialCases.lean`)**:
  - Setting $\eta = 0$ in `theorem_2_4_repaired` yields $\mathcal{F}(p, u, v) \in \mathcal{R}(0, \delta) = \mathcal{R}(\delta)$ (`IsBoundedTurningComplexOrder δ`) whenever
    $$\frac{1}{E_{u,v}(p)}\Big[\frac{1}{u}\big(E_{u,v-1}(p) - \Gamma(v-1)^{-1}\big) + \Big(\frac{1-v}{u} + 1\Big)\big(E_{u,v}(p) - \Gamma(v)^{-1}\big)\Big] \le |\delta|.$$

## Source & Attribution

- **Title**: *Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions*
- **Author(s)**: K. Marimuthu, A. Jeeva, Nasir Ali
- **Copyright**: Copyright © 2024 K. Marimuthu, A. Jeeva, Nasir Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01466 (`arXiv:2408.01466v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
