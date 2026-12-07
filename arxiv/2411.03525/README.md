# On the Calculus of the Spectrum of the Laplacian for Functions in Lens Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gedeana Pantoja da Silva, Alexandre Casassola Gonçalves, and Ferreira da
Silva Rafael, *"On the Calculus of the spectrum of the Laplacian for functions in Lens Spaces"*
(`arXiv:2411.03525`, 2025-03-12 revision), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All compiled statements in `article-Gede-v5_4-3-2025.tex`
(2025-03-12 revision) hold as stated under the paper's standing conventions for lens spaces
$L(p; q_1, \dots, q_m)$ of dimension $2m - 1 \ge 3$ (namely $m \ge 2$, positive modulus $p \ge 1$,
and $\gcd(q_r, p) = 1$ for every $r \in \{1, \dots, m\}$).

## Source & Attribution

- **Title**: *On the Calculus of the Spectrum of the Laplacian for functions in Lens Spaces*
- **Author(s)**: Gedeana Pantoja da Silva, Alexandre Casassola Gonçalves, Ferreira da Silva Rafael
- **Copyright**: Copyright © 2025 Gedeana Pantoja da Silva, Alexandre Casassola Gonçalves, Ferreira da Silva Rafael (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03525 (`arXiv:2411.03525v2`); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every compiled definition, claim, lemma, proposition, theorem, and corollary in
`article-Gede-v5_4-3-2025.tex` (through `\end{document}`, line 372) is
formalized unconditionally inside `namespace Papers.arxiv_2411_03525` under standard Lean axioms:

- **Section 1 (`\label{dim-auto-esp}`, Eq. (1))**: Identifies the lens space
  $L(p; q_1, \dots, q_m) = S^{2m-1} / \Gamma$ ($m \ge 2$, $p \ge 1$, $\gcd(q_r, p) = 1$) via
  `TauCeti.LensSpace` and proves that the dimension of the $\Gamma$-invariant degree-$i$ spherical
  harmonic eigenspace of the Laplace–Beltrami operator $\Delta_L^0$ equals
  $$\sum_{s = 0}^{\lfloor i/2 \rfloor} \binom{s + m - 2}{m - 2} N_{\mathcal{L}}(i - 2s).$$
- **Section 2 (Definitions, Claims 1–3, Proposition 2.2)**: Defines the congruence lattices
  $\mathcal{L}(U) = \{x \in \mathbb{Z}^U : \sum_{i \in U} x_i q_i \equiv 0 \pmod{p}\}$,
  $\ell^1$-norm slices $\Omega(U, k)$ and $C(U, k)$, counting invariants
  $N_{\mathcal{L}}(U, k)$, $N_{\mathcal{L}}(k)$, and $\gamma(U, k)$, and negative-$p$-multiple
  slices $\Omega_N(k + n p)$, proving pairwise disjointness and the disjoint-union decomposition
  $\Omega(M, k + n p) = \bigsqcup_{N \subseteq M} \Omega_N(k + n p)$.
- **Section 3 (Lemma 3.1 & Theorem 3.2)**: Defines the signed residue reduction $\overline{x_i}$
  and the reduction maps $f_N$ and $f$, proves well-definedness, surjectivity onto
  $\bigsqcup_{t=0}^{n - |N|} C(\overline{N}, k + t p)$, and exact fiber cardinality
  $\binom{n - t + |\overline{N}| - 1}{m - 1}$ via an explicit bijection with weak compositions,
  and deduces
  $$N_{\mathcal{L}}(k + n p) = \sum_{t = 0}^{m - 1} \sum_{U \subseteq M} \binom{n + |U| - (t + 1)}{m - 1} \gamma(U, k + t p).$$
- **Section 4 (Corollary 4.1)**: Proves that when $p$ is even and $i$ is odd,
  $N_{\mathcal{L}}(s)$ is even for every odd $s \ge 1$ and $\dim(\lambda_i)$ is even.

## Module Map

- [`Papers/arxiv_2411_03525.lean`](Papers/arxiv_2411_03525/): Root umbrella importing all modules.
- [`Papers/arxiv_2411_03525/CongruenceLattice.lean`](Papers/arxiv_2411_03525/CongruenceLattice.lean): Congruence lattices
  $\mathcal{L}(U)$, $\ell^1$-norm slices $\Omega(U, k)$ and $C(U, k)$, counting invariants
  $N_{\mathcal{L}}(U, k)$, $N_{\mathcal{L}}(k)$, $\gamma(U, k)$, vanishing, and involution parity.
- [`Papers/arxiv_2411_03525/NegMultSlices.lean`](Papers/arxiv_2411_03525/NegMultSlices.lean): Negative-$p$-multiple slices
  $\Omega_N(k + n p)$, Claims 1–3, Proposition 2.2, and benchmark checks on $L(3; 1, 1)$.
- [`Papers/arxiv_2411_03525/MainFormula.lean`](Papers/arxiv_2411_03525/MainFormula.lean): Signed residue reduction
  $\overline{x_i}$, reduction maps $f_N$ and $f$, Lemma 3.1, and Theorem 3.2.
- [`Papers/arxiv_2411_03525/LensSpaceSpectrum.lean`](Papers/arxiv_2411_03525/LensSpaceSpectrum.lean): Lens space quotient
  action on spherical harmonics on $S^{2m-1}$ and proof of Equation (1).
- [`Papers/arxiv_2411_03525/Applications.lean`](Papers/arxiv_2411_03525/Applications.lean): Corollary 4.1 on parity of
  eigenspace dimensions for even-order lens spaces and concrete checks on $L(4; 1, 1)$.
