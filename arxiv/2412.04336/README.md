# On the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Brennecke and Adrien Schertzer, *On the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass* (`arXiv:2412.04336`, DOI: `10.1214/25-ecp697`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor statement discrepancies observed while formalizing Christian Brennecke and Adrien Schertzer, *On the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass* (`arXiv:2412.04336`, DOI: `10.1214/25-ecp697`, compiled source `main.tex` before `\end{document}`).

1. **Boundary $|m| = 1$ in Theorem 1 (`main.tex`, lines 118 and 139–141)**
   - **Observation**: Line 118 introduces the model for $m \in (-1, 1)$, whereas the statement of Theorem 1 (line 140) writes "for every $|m| > m_*$" without repeating $m \in (-1, 1)$ (while Section 2, line 251, restricts to $m \in (0, 1)$ after reducing by symmetry). At $|m| = 1 > m_*$, the base measure $p_m$ concentrates on the single aligned configuration with $\widehat{\sigma}_i = \sigma_i - m = 0$ for all $i$, so $H_{N,\beta,m}(\sigma) = 0$, $Z_{N,\beta,m} = 1$ identically, and $\mathrm{AT}_m = \mathrm{HT}_m = [0, \infty)$, leaving $\mathrm{AT}_m \setminus \mathrm{HT}_m$ empty.
   - **Formalization**: `Papers.arxiv_2412_04336.not_exists_mem_bolthausenATSet_notMem_bolthausenHighTempSet_of_abs_eq_one` (in `Papers/arxiv_2412_04336/ErrataCounterexamples.lean`) proves that $|m| = 1$ satisfies $|m| > m_*$ while $\mathrm{AT}_m = \mathrm{HT}_m$. Theorem 1 (`Papers.arxiv_2412_04336.exists_mem_bolthausenATSet_notMem_bolthausenHighTempSet`) is stated under the standing domain hypothesis $m \in (-1, 1)$ from line 118.

2. **Repeated-argument logarithm in the display of $I(m)$ in Theorem 1 (`main.tex`, lines 140 and 238)**
   - **Observation**: Line 140 prints $I(m) := -\frac{1+m}{2} \log \frac{1+m}{2} - \frac{1-m}{2} \log \frac{1+m}{2}$, repeating $\frac{1+m}{2}$ in the second logarithm; the displayed definition of $I(s)$ in Section 2 (`main.tex`, line 238) gives the standard binary entropy $I(s) = -\frac{1+s}{2} \log \frac{1+s}{2} - \frac{1-s}{2} \log \frac{1-s}{2}$. With the repeated argument, the expression simplifies to $-\log \frac{1+m}{2}$, which is strictly convex rather than strictly concave on $[-1, 1]$ and violates the uniform binomial bound $\binom{N}{k} \le C \exp(N I(-1 + 2k/N))$ (for example at $N = 4r, k = 3r$).
   - **Formalization**: `Papers.arxiv_2412_04336.typo_binaryEntropy_refutes_concavity_and_binomial_bound` (in `Papers/arxiv_2412_04336/ErrataCounterexamples.lean`) provides a formal counterexample to both properties for the repeated-argument expression, and `Papers.arxiv_2412_04336.bolthausenBinaryEntropy` uses the intended symmetric binary entropy from Section 2 (`main.tex`, line 238).

## Source & Attribution

- **Title**: *On the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass*
- **Author(s)**: Christian Brennecke, Adrien Schertzer
- **Copyright**: Copyright © 2025 Christian Brennecke, Adrien Schertzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04336 (`arXiv:2412.04336v2`); DOI: https://doi.org/10.1214/25-ecp697; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For inverse temperature $\beta \ge 0$ and magnetization $m \in (-1, 1)$, Bolthausen's quartic-corrected Sherrington-Kirkpatrick toy model has partition function
$$Z_{N,\beta,m} = E_m \exp\Biggl(\sum_{1 \le i,j \le N} \frac{\beta}{\sqrt{2}} g_{ij} \widehat{\sigma}_i \widehat{\sigma}_j - \frac{\beta^2}{4N} \sum_{1 \le i,j \le N} \widehat{\sigma}_i^2 \widehat{\sigma}_j^2\Biggr),$$
where $\widehat{\sigma}_i = \sigma_i - m$, $p_m(\sigma) = \prod_{i=1}^N \frac{1}{2}(1 + m\sigma_i)$, and $(g_{ij})_{1 \le i,j \le N}$ are i.i.d. $\mathcal{N}(0, N^{-1})$ Gaussian couplings. Let $I(s) = -\frac{1+s}{2}\log\frac{1+s}{2} - \frac{1-s}{2}\log\frac{1-s}{2}$ be the binary entropy rate function and let $m_* \in (0, 1)$ be the unique positive solution to $I(m_*) = \frac{1}{4}$.

All definitions, intermediate concentration and free-energy bounds, and the main theorem of the paper (`main.tex`) are formalized unconditionally under standard Lean axioms:

- **High-temperature regime (Equation (5))**: For $m \in (-1, 1)$ and $16\beta^2 < 1$, both $\frac{1}{N}\log\mathbb{E}[Z_{N,\beta,m}]$ and $\frac{1}{N}\log\mathbb{E}[Z_{N,\beta,m}^2]$ converge to $0$, and $\beta \in \mathrm{HT}_m$.
- **Magnetization-slice concentration (Equations (8)–(10))**: For $m \in (-1, 1)$, $\beta \in \mathrm{HT}_m$, and $\varepsilon > 0$, the restricted log-partition function $\frac{1}{N}\log Z_{N,\beta,m}^{\le \varepsilon}$ agrees with $\frac{1}{N}\log Z_{N,\beta,m}$ in probability and converges to $0$ both in expectation and almost surely.
- **Supercritical restricted free-energy bound (Equations (11)–(12))**: For $m \in (0, 1)$ and $\beta \ge 0$,
  $$\limsup_{\varepsilon \to 0^+} \limsup_{N \to \infty} \mathbb{E}\frac{1}{N}\log Z_{N,\beta,m}^{\le \varepsilon} \le \begin{cases} 0 & \text{if } \beta < \beta_c, \\ -\frac{1}{4}(\beta - \beta_c)^2(1 - m^2)^2 & \text{if } \beta \ge \beta_c, \end{cases}$$
  where $\beta_c = 2(1 - m^2)^{-1}\sqrt{I(m)}$.
- **Failure of the candidate AT condition (Theorem 1)**: For every $m \in (-1, 1)$ with $|m| > m_*$, every $\beta \in (2(1 - m^2)^{-1}\sqrt{I(m)}, (1 - m^2)^{-1}]$ satisfies $\beta \in \mathrm{AT}_m$ and $\beta \notin \mathrm{HT}_m$ (instantiated concretely at $m = 9/10$ and $\beta = 100/19$).

See `## Formalization Notes` for two minor statement discrepancies in `main.tex` (the boundary $|m| = 1$ and a typographical repeated logarithm in the theorem display of $I(m)$) together with compiling counterexamples.

## Module Map

- `Papers/arxiv_2412_04336.lean`: top-level module importing all formalization components.
- `Papers/arxiv_2412_04336/Defs.lean`: spin weights, base product measure, Gaussian coupling disorder, Hamiltonian, partition function, phase sets $\mathrm{HT}_m$ and $\mathrm{AT}_m$, binary entropy $I(s)$, critical magnetization $m_*$, and slice-restricted partition functions.
- `Papers/arxiv_2412_04336/ErrataCounterexamples.lean`: compiling counterexamples for $|m| = 1$ and the repeated-argument logarithm typo.
- `Papers/arxiv_2412_04336/SliceConcentration.lean`: second-moment high-temperature bound, Hoeffding tail estimate, Gaussian Lipschitz concentration, Claim 1, and restricted replica-symmetric convergence.
- `Papers/arxiv_2412_04336/FreeEnergyBound.lean`: binomial entropy upper bound, slice-maximum MGF estimate, $\beta$-derivative bound on $F_{N,\beta,m}^{\le \varepsilon}$, iterated $\limsup$ upper bound, and Claim 2.
- `Papers/arxiv_2412_04336/MainTheorem.lean`: explicit supercritical interval, main theorem (Theorem 1), and concrete witness at $m = 9/10$.
