# Another Topological Proof of the Infinitude of Prime Numbers (`arXiv:2402.03356`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jhixon Macías, *Another Topological Proof of the Infinitude of Prime Numbers* (`arXiv:2402.03356`, published in *INTEGERS* 24 (2024)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Another Topological Proof of the Infinitude of Prime Numbers*
- **Author(s)**: Jhixon Macías
- **Copyright**: Copyright © 2024 Jhixon Macías (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03356 (`arXiv:2402.03356v3`); DOI: https://doi.org/10.5281/zenodo.11221653; INTEGERS 24 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, remarks, equations `(1)`–`(4)`, lemmas, and theorems in `main.tex` under standard Lean axioms:

1. **The Coprime Topology on $\mathbb{N}_+$**: Defines $\sigma_n = \{m \in \mathbb{N}_+ : \gcd(n, m) = 1\}$ on `PNat` (`ℕ+`), verifies that $\beta = \{\sigma_n : n \in \mathbb{N}_+\}$ is a topological basis generating $\tau$, proves the arithmetic-progression decomposition and infinitude of each $\sigma_n$, proves that $\tau$ is strictly coarser than Golomb's topology, and establishes that $\mathbf{X} = (\mathbb{N}_+, \tau)$ is non-$T_0$, hyperconnected (`IrreducibleSpace`), and ultraconnected.
2. **Closures of Singletons**: Characterizes $\mathrm{cl}_{\mathbf{X}}(\{p\}) = \mathbf{M}_p$ for prime $p$ and $\mathrm{cl}_{\mathbf{X}}(\{n\}) = \bigcap_{p \mid n} \mathbf{M}_p$ for $n > 1$, along with $\mathrm{cl}_{\mathbf{X}}(\{1\}) = \mathbb{N}_+$ and $1 \notin \mathrm{cl}_{\mathbf{X}}(\{n\})$ for $n > 1$.
3. **Density of Primes & Infinitude of Primes**: Proves $\#\mathbf{P} = \aleph_0 \iff \mathbf{P}$ is dense in $\mathbf{X}$, proves equivalence of density of $\mathbf{P}$ in the subspace $\mathbf{X}_1 = (\mathbb{N}_+ \setminus \{1\}, \tau_1)$ and in $\mathbf{X}$, deduces the density of $\mathbf{P}$ in $\mathbf{X}_1$ from the fundamental theorem of arithmetic and singleton closures, and concludes the infinitude of prime numbers as well as the characterization that a non-empty subset $A \subseteq \mathbf{P}$ is dense in $\mathbf{X}$ if and only if $\#A = \aleph_0$.

## Module Structure

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_03356/CoprimeTopology.lean` | `main.tex:79–88`, `104–119` (basis theorem, Remark on $\sigma_n$ & Golomb's topology, non-$T_0$, hyperconnectedness, ultraconnectedness) | `sigma`, `coprimeBasis`, `coprimeTopology`, `isTopologicalBasis_coprimeBasis`, `sigma_eq_biUnion_arithProg`, `sigma_infinite`, `golombTopology_lt_coprimeTopology`, `not_t0Space_coprimeTopology`, `irreducibleSpace_coprimeTopology`, `ultraconnected_coprimeTopology` |
| `Papers/arxiv_2402_03356/SingletonClosure.lean` | `main.tex:120–142` (Equation `(1)` `\label{e1}`, Lemma `\label{lm1}`, Remark on $\{1\}$) | `multiplesOf`, `closure_singleton_prime`, `closure_singleton_eq_iInter_multiples`, `closure_singleton_one`, `one_notMem_closure_singleton` |
| `Papers/arxiv_2402_03356/InfinitudeOfPrimes.lean` | `main.tex:150–228` (Theorem `\label{th1}`, Lemma `\label{lm2}`, Theorem `\label{th2}` & Equations `(2)`–`(4)`, Theorem `\label{th3}`, Theorem `\label{thf}`) | `primesSet`, `primesSet_infinite_iff_dense`, `cardinal_primesSet_eq_aleph0_iff_dense`, `N1`, `subspaceBasis`, `isTopologicalBasis_subspaceBasis`, `dense_primesSubSet_iff_dense_primesSet`, `dense_primesSubSet`, `primesSet_infinite`, `cardinal_primesSet_eq_aleph0`, `nat_primes_infinite`, `subset_primesSet_dense_iff_cardinal_eq_aleph0`, `dense_or_isNowhereDense` |
| `Papers/arxiv_2402_03356.lean` | Umbrella export module | Re-exports all modules above under `Papers.arxiv_2402_03356` |
