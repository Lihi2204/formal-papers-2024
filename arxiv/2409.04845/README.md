# Algebraic Representations of Entropy and Fixed-Parity Information Quantities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keenan J. A. Down and Pedro A. M. Mediano, *Algebraic Representations of Entropy and Fixed-Parity Information Quantities* (`arXiv:2409.04845v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_04845`.

## Scope

- Every compiled definition, proposition, lemma, theorem, corollary, and worked example in `main.tex` (`arXiv:2409.04845v1`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` placeholders.
- Minor statement-level discrepancies and implicit domain conventions in `arXiv:2409.04845v1` (Appendix A element count prose, alternating derivative sign exponent for $m \ge 1$, strict magnitude decrease at zero boundary weights, the $n \ge 3$ restriction in Lemma 36, the $M \ge 2$ boundary in Theorem 24, and empty-ideal allowance in Definition 6) are documented with compiling counterexamples and sharp amended statements; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2409_04845/Defs.lean`](Papers/arxiv_2409_04845/Defs.lean): Decomposition complex $\Delta\Omega$, atom degree and multiplication, restriction, order ideals (upper-sets) and minimal generators, variable contents $\Delta X$, interior-loss signed measure $\mu_w$, and multivariate Shannon co-information `pmfCoInfoReal`.
- [`Papers/arxiv_2409_04845/LogMeasure.lean`](Papers/arxiv_2409_04845/LogMeasure.lean): Appendix A analytical properties of $\mu_w$ (Lemma 35, Lemma 36, Theorem 37, Corollary 38, and Lemma 26) proved via an exact 1D Laplace integral representation and Möbius inversion.
- [`Papers/arxiv_2409_04845/IdealAlgebra.lean`](Papers/arxiv_2409_04845/IdealAlgebra.lean): Section 2 ideal algebra (Proposition 10), inductive $I$-diagram Yeung correspondence and uniqueness (`IDiagramExpr`, `yeungCorrespondence`, `yeungIMeasure_unique`, Theorem 4), co-information realization (Lemma 13), linear independence and functional distinctness of $\mu_p$ on `PMF Ω` (`interiorLoss_linearIndependent`, `atomSetMeasure_eq_on_pmf_iff`), one-to-one `Equiv` correspondences for co-information functionals (`idealEquivCoInfoFunction`, Theorem 15) and multiplicity-free entropy expressions (`powersetDeltaOmegaEquivMultFreeEntropyExpr`, Corollary 16), cardinality `natCard_multFreeEntropyExpr` (Corollary 17), and degree-2 generation of variable contents (Theorem 18, Corollary 20).
- [`Papers/arxiv_2409_04845/DegreeBounds.lean`](Papers/arxiv_2409_04845/DegreeBounds.lean): Section 3 generator degree bounds for mutual information (Theorem 22), Gács–Körner common information (Corollary 23), and $M$-variable co-information (Theorem 24).
- [`Papers/arxiv_2409_04845/FixedParityXOR.lean`](Papers/arxiv_2409_04845/FixedParityXOR.lean): Section 3 strong parity theorems (Lemma 26 on $\Delta\Omega$, Theorem 29) and Section 4 fixed-parity systems and XOR gate uniqueness (Theorem 31, Theorem 32).
- [`Papers/arxiv_2409_04845/ExamplesAndErrata.lean`](Papers/arxiv_2409_04845/ExamplesAndErrata.lean): All worked examples from Sections 1–3 (binary OR gate mixed parity, $\Delta\Omega$ on four outcomes, triangle partition non-representability, OR-gate $I$-diagram ideal $\langle 14, 123\rangle$, and $\langle 12, 23\rangle$), additional Section 2 identities, and compiling counterexamples for the Appendix A formalization notes.

## Formalization Notes

The notes below record mathematical discrepancies and implicit domain conventions identified in the compiled LaTeX source (`main.tex`, `arXiv:2409.04845v1`) during formalization, together with compiling counterexamples and amended statements.

1. **Alternating derivative sign exponent (`main.tex`, lines 674–680, Theorem 37)**:
   - **Compiled claim**: For $p_2, \ldots, p_n \in \mathbb{R}^+$ ($n \ge 2$) and $m \ge 0$,
     $$(-1)^{m+n} \frac{\partial^m \mu}{\partial x^m}(x, p_2, \ldots, p_n) \ge 0.$$
   - **Counterexample**: For $n = 2$, $m = 1$, $x = 1$, and $p_2 = 1$, $\mu(x, 1) = (x+1)\log(x+1) - x\log x$, so $\frac{\partial \mu}{\partial x}(1, 1) = \log 2 > 0$, giving $(-1)^{1+2} \frac{\partial \mu}{\partial x}(1, 1) = -\log 2 < 0$. This is formalized in `Papers.arxiv_2409_04845.erratum_alternatingDerivatives_counterexample` (`Papers/arxiv_2409_04845/ExamplesAndErrata.lean`).
   - **Formalized statement**: For $m = 0$, $(-1)^n \mu(x, p_2, \ldots, p_n) > 0$ (`Papers.arxiv_2409_04845.interiorLoss_pos`); for every $m \ge 1$ and $x > 0$, the exact sign factor is $(-1)^{m + n - 1}$, i.e.
     $$(-1)^{m + n - 1} \frac{\partial^m \mu}{\partial x^m}(x, p_2, \ldots, p_n) > 0,$$
     proved in `Papers.arxiv_2409_04845.interiorLoss_iteratedDeriv_sign` (`Papers/arxiv_2409_04845/LogMeasure.lean`).

2. **Strict magnitude decrease at zero boundary weights (`main.tex`, lines 686–692, Corollary 38)**:
   - **Compiled claim**: For $p_1, \ldots, p_{n-1}, \tau \in \mathbb{R}^+ \cup \{0\}$ ($n \ge 3$),
     $$|\mu(p_1, \ldots, p_{n-1}, \tau)| < |\mu(p_1, \ldots, p_{n-1})|.$$
   - **Counterexample**: When $p_1 = 0$ (e.g. $n = 3$, $p_1 = 0$, $p_2 = 1$, $\tau = 1$), both $\mu(0, 1, 1)$ and $\mu(0, 1)$ vanish identically by Lemma 35, so $|\mu(0, 1, 1)| = 0 \not< 0 = |\mu(0, 1)|$. This is formalized in `Papers.arxiv_2409_04845.erratum_muMagnitude_counterexample` (`Papers/arxiv_2409_04845/ExamplesAndErrata.lean`).
   - **Formalized statement**: Strict inequality $|\mu(p_1, \ldots, p_{n-1}, \tau)| < |\mu(p_1, \ldots, p_{n-1})|$ holds for all $\tau \ge 0$ when $p_1, \ldots, p_{n-1} \in \mathbb{R}^+$ are strictly positive (`Papers.arxiv_2409_04845.abs_interiorLoss_insert_lt` in `Papers/arxiv_2409_04845/LogMeasure.lean`).

3. **Cardinality of $\Delta\Omega$ in Appendix A prose (`main.tex`, line 626)**:
   - **Compiled claim**: Prose immediately following the definition of $\Delta\Omega$ in Appendix A states that $\Delta\Omega$ contains $2^{|\Omega|} - |\Omega|$ elements.
   - **Formalized statement**: Because $\Delta\Omega = \mathcal{P}(\Omega) \setminus (\{\{\omega\} : \omega \in \Omega\} \cup \{\varnothing\})$ excludes both the $|\Omega|$ singletons and the empty set (for nonempty finite $\Omega$), its exact cardinality is $2^{|\Omega|} - |\Omega| - 1$, matching Corollary 17 (`main.tex`, line 372) and proved in `Papers.arxiv_2409_04845.card_deltaOmega` (`Papers/arxiv_2409_04845/Defs.lean`).

4. **Implicit $n \ge 3$ restriction in Lemma 36 (`main.tex`, Appendix A)**:
   - **Compiled claim**: Lemma 36 states that $\lim_{x \to \infty} |\mu(p_1, \ldots, p_{n-1}, x)| = |\mu(p_1, \ldots, p_{n-1})|$ for $p_1, \ldots, p_{n-1}, x \in \mathbb{R}^+$.
   - **Formalized statement**: For $n = 2$, $\mu(p_1, x) = (p_1 + x)\log(p_1 + x) - p_1 \log p_1 - x \log x \to +\infty$ as $x \to \infty$ rather than converging to $|\mu(p_1)|$. Consistent with the paper's prose ("an atom lying beneath it") and Corollary 38, `Papers.arxiv_2409_04845.tendsto_interiorLoss_atTop` and `Papers.arxiv_2409_04845.tendsto_abs_interiorLoss_atTop` (`Papers/arxiv_2409_04845/LogMeasure.lean`) explicitly require $n \ge 3$ (`2 ≤ S.card` for the base atom $S$ of size $n - 1$).

5. **Boundary case $M = 1$ in Theorem 24 (`main.tex`, Section 3)**:
   - **Formalized statement**: Because every atom in $\Delta\Omega$ has degree at least $2$, the generator degree bound $\le M$ for $M$-variable co-information holds for $M \ge 2$ (`Papers.arxiv_2409_04845.coInfo_ideal_generated_by_deg_le`, matching the paper's induction base $M = 2$), while for all $M \ge 1$ the sharp bound is $\max(M, 2)$ (`Papers.arxiv_2409_04845.coInfo_ideal_generated_by_deg_le_max` in `Papers/arxiv_2409_04845/DegreeBounds.lean`).

6. **Empty ideal allowance in `IsAtomIdeal` (`main.tex`, lines 201–207, Definition 6)**:
   - **Compiled prose**: Definition 6 specifies that an order ideal $J \subseteq \Delta\Omega$ is nonempty ($J \neq \varnothing$) and closed under ascending order.
   - **Formalized statement**: `Papers.arxiv_2409_04845.IsAtomIdeal` (`Papers/arxiv_2409_04845/Defs.lean`) omits the nonemptiness side condition $J \neq \varnothing$ so that the empty ideal $\varnothing$ uniformly represents constant random variables ($\Delta X = \varnothing$, $H(X) = 0$), variable families containing a constant variable, and outcome spaces with $|\Omega| \le 1$, whose co-information vanishes identically across all distributions $p \in \mathrm{PMF}(\Omega)$, in Lemma 13 and Theorem 15 (`Papers.arxiv_2409_04845.idealEquivCoInfoFunction`).

## Source & Attribution

- **Title**: *Algebraic Representations of Entropy and Fixed-Parity Information Quantities*
- **Author(s)**: Keenan J. A. Down, Pedro A. M. Mediano
- **Copyright**: Copyright © 2024 Keenan J. A. Down, Pedro A. M. Mediano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04845 (`arXiv:2409.04845v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
