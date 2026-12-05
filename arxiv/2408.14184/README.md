# Bounds in Partition Functions of the Continuous Random Field Ising Model (`arXiv:2408.14184v1`)

Lean 4 formalization of G. O. Heymans, N. F. Svaiter, B. F. Svaiter, and A. M. S. Macêdo, *"Bounds in partition functions of the continuous random field Ising model"* (`arXiv:2408.14184v1`).

## Formalization Notes

All items below refer to the compiled source `main.tex` (`arXiv:2408.14184v1`).

1. **Sign of the derivative of the distributional zeta-function (`main.tex`, line 349)**:
   - **Compiled statement**: With $\Psi(s) = \int [dh]\,P(h)\,Z(j,h)^{-s}$ (`main.tex`, line 341) and $W(j,h) = \ln Z(j,h)$ (`main.tex`, line 304), line 349 writes
     $$\mathbb{E}\bigl[W(j,h)\bigr] = (d/ds)\Psi(s)\big|_{s=0^+}.$$
   - **Note**: Differentiating $Z(j,h)^{-s} = \exp(-s \ln Z(j,h))$ with respect to $s$ at $s = 0$ yields $-\ln Z(j,h)$, so $(d/ds)\Psi(s)|_{s=0} = -\mathbb{E}[W(j,h)]$.
   - **Compiling counterexample & repair**: `Papers.arxiv_2408_14184.erratum_eq9_sign_counterexample` (`Papers/arxiv_2408_14184/SymmetryAndConclusions.lean`) instantiates a probability space with $Z(\omega) \equiv e > 0$, where `deriv (distributionalZeta P Z) 0 = -1` while `quenchedFreeEnergy P Z = 1`. The amended identity $\mathrm{deriv}\ (\Psi(P, Z))\ 0 = -\mathbb{E}[\ln Z]$ is proved in `Papers.arxiv_2408_14184.hasDerivAt_distributionalZeta_zero` and `Papers.arxiv_2408_14184.deriv_distributionalZeta_zero` (`Papers/arxiv_2408_14184/DistributionalZeta.lean`).

2. **Sign of the Euler–Mascheroni constant in the distributional zeta-function series (`main.tex`, label `eq:zeta`, line 357)**:
   - **Compiled statement**: With $R(c,j) = -\int [dh]\,P(h)\int_c^\infty \frac{dt}{t} e^{-Z(j,h)t} = -\mathbb{E}[E_1(c Z(j,h))]$ (`main.tex`, line 363), label `eq:zeta` writes
     $$\mathbb{E}\bigl[W(j,h)\bigr] = \sum_{k=1}^{\infty} \frac{(-1)^{k+1}c^k}{k k!}\,\mathbb{E}\bigl[Z^k(j,h)\bigr] - \ln(c) + \gamma + R(c,j).$$
   - **Note**: For $x = c Z(j,h) > 0$, the exponential integral satisfies $E_1(x) = -\gamma - \ln(x) + \sum_{k=1}^\infty \frac{(-1)^{k+1} x^k}{k \cdot k!}$. Solving for $\ln Z(j,h)$ gives $-\gamma$ rather than $+\gamma$:
     $$\mathbb{E}\bigl[W(j,h)\bigr] = \sum_{k=1}^{\infty} \frac{(-1)^{k+1}c^k}{k k!}\,\mathbb{E}\bigl[Z^k(j,h)\bigr] - \ln(c) - \gamma + R(c,j).$$
   - **Compiling counterexample & repair**: `Papers.arxiv_2408_14184.erratum_eq10_gamma_sign_counterexample` (`Papers/arxiv_2408_14184/SymmetryAndConclusions.lean`) evaluates both expressions at $Z(\omega) \equiv 1$ and $c = 1$, where $\mathbb{E}[\ln Z] = 0$ whereas the $+\gamma$ formula evaluates to $2\gamma > 1 \ne 0$. The repaired expansion is proved in `Papers.arxiv_2408_14184.quenchedFreeEnergy_eq_tsum_add_remainder` (`Papers/arxiv_2408_14184/DistributionalZeta.lean`).

## Source & Attribution

- **Title**: *Bounds in partition functions of the continuous random field Ising model*
- **Author(s)**: G. O. Heymans, N. F. Svaiter, B. F. Svaiter, A. M. S. Macêdo
- **Copyright**: Copyright © 2024 G. O. Heymans, N. F. Svaiter, B. F. Svaiter, A. M. S. Macêdo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14184 (`arXiv:2408.14184v1`); arXiv cond-mat.dis-nn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms:

- **Discrete RFIM & Gaussian disorder moments**: Hamiltonian $H(\sigma, h)$, partition function $Z(\beta, h) > 0$, centered i.i.d. product Gaussian disorder measure $P_\sigma$, covariance $\mathbb{E}[h_i h_j] = \sigma^2 \delta_{ij}$, and moment generating function.
- **Distributional zeta-function & series representation**: derivative identity $\Psi'(0) = -\mathbb{E}[\ln Z]$, alternating series + remainder expansion $\mathbb{E}[\ln Z] = \sum_{n=0}^\infty \frac{(-1)^n c^{n+1}}{(n+1)(n+1)!}\mathbb{E}[Z^{n+1}] - \ln c - \gamma + R(c)$ (see `## Formalization Notes` for the two sign corrections in the source preprint), exponential tail bound $|R(c)| \le \mathbb{E}[e^{-cZ}/(cZ)]$, and $\lim_{c \to \infty} R(c) = 0$.
- **Disorder integration & free-theory orthogonal diagonalization**: integrating out Gaussian disorder on a finite spatial domain $\Lambda$ to obtain the $k$-field effective action $S_{\mathrm{eff},\Lambda}^{(k)}$, explicit construction of an orthogonal diagonalizing matrix $O \in \mathcal{O}(k)$ conjugating $(-\Delta + m_0^2)I_k - \sigma^2 J_k$ to $\mathrm{diag}(-\Delta + m_0^2 - k\sigma^2, -\Delta + m_0^2, \dots, -\Delta + m_0^2)$ in both continuum $\mathbb{R}^d$ and lattice settings, $|\det O| = 1$, and Lebesgue measure preservation under orthogonal field rotations.
- **Quartic norm bounds, $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ symmetry & partition function bounds**: finite-dimensional $\ell^1/\ell^2/\ell^4$ norm inequalities, cubic anisotropic vs. $\mathcal{O}(k)$-symmetric quartic bounds, two-sided action bounds $S_{\mathrm{L}}^{(k)} \le S_{\mathrm{eff}}^{(k)} \le S_{\mathrm{U}}^{(k)}$, $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ symmetry of the diagonalized bounding actions, and two-sided partition function bounds $Z_{\mathrm{L},\Lambda}^{(k)}(j) \le \mathbb{E}_h[Z_\Lambda(j, h)^k] \le Z_{\mathrm{U},\Lambda}^{(k)}(j)$.
- **Symmetry-breaking stabilizers & Guerra interpolation**: stabilizer characterizations for the channels $\mathbb{Z}_2 \times \mathcal{O}(k-1) \to \mathcal{O}(k-1)$ and $\mathbb{Z}_2 \times \mathcal{O}(k-1) \to \mathcal{O}(k-2)$, and endpoint identities for the Guerra-type interpolation matrix $A(t)$ connecting the diagonal ansatz ($t = 0$) with the full multiplet ($t = 1$).

## Module Structure

- `Papers/arxiv_2408_14184.lean`: root umbrella module re-exporting all submodules.
- `Papers/arxiv_2408_14184/Defs.lean`: core mathematical definitions and evaluation APIs.
- `Papers/arxiv_2408_14184/DistributionalZeta.lean`: Gaussian disorder moments, distributional zeta-function derivative and series expansion, and $k$-field disorder integration.
- `Papers/arxiv_2408_14184/FreeDiagonalization.lean`: orthogonal diagonalization of the free replica kernel and Lebesgue measure preservation.
- `Papers/arxiv_2408_14184/PartitionBounds.lean`: $\ell^1/\ell^2/\ell^4$ norm comparisons, action sandwich inequalities, $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ symmetry, and effective-action partition bounds.
- `Papers/arxiv_2408_14184/SymmetryAndConclusions.lean`: partition function moment sandwich theorem, symmetry-breaking stabilizer characterizations, Guerra interpolation identities, intended-domain instantiation, and discrepancy counterexamples.
- `## Formalization Notes`: statement discrepancies and formalization notes for `arXiv:2408.14184v1`.
