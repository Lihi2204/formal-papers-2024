# A Note on the No-$(d+2)$-on-a-Sphere Problem (`arXiv:2412.02866v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All main results of `arXiv:2412.02866v1` (Theorem 1.1, Lemma 2.2, Lemma 3.3, the Section 3 sphere-crossing Observation, Theorem 4.1, and the Section 4 sphere-only planar bound) hold as stated. Below we record two minor boundary-hypothesis omissions in cited auxiliary results from the literature; neither affects any downstream proof in `arXiv:2412.02866v1`.

### 1. Theorem 2.1 (`\label{bipVC}`, `main.tex` lines 108–116, `arXiv:2412.02866v1`): Omitted $d_0 \ge 2$ Hypothesis in Explicit Constant

- **Source location**: `main.tex`, Section 2, Theorem 2.1 (`\label{bipVC}`, lines 108–116 of `arXiv:2412.02866v1`), citing J. Fox, J. Pach, A. Sheffer, A. Suk, and J. Zahl, *"A semi-algebraic version of Zarankiewicz's problem"*, *J. Eur. Math. Soc.* **19** (2017), 1785–1810, Theorem 2.1.
- **Note**: Theorem 2.1 in `arXiv:2412.02866v1` states that if $G = (P, Q, E)$ is a $K_{t, t}$-free bipartite graph with $|P| = m$, $|Q| = n$, and primal shatter function $\pi_{\mathcal{F}_1}(z) \le c z^{d_0}$, then $|E(G)| \le c_1 (m n^{1 - 1 / d_0} + n)$ with $c_1 \le 10 \cdot c t^{2 d_0 + 1} (d_0 \log_2 d_0)^{d_0}$, without restricting to $d_0 \ge 2$ (in Fox et al. 2017, Theorem 2.1 explicitly assumes $d_0 > 1$). When $d_0 = 1$, the base-$2$ logarithm $\log_2 1 = 0$ causes the explicit constant $10 \cdot c t^{2 d_0 + 1} (d_0 \log_2 d_0)^{d_0}$ to evaluate to $0$, whereas a nonempty $K_{t, t}$-free bipartite graph with VC-dimension $1$ can have $n > 0$ edges. (In addition, $\pi_{\mathcal{F}_1}(0) = 1$ whenever $Q \neq \emptyset$, so the polynomial shatter hypothesis $\pi_{\mathcal{F}_1}(z) \le c z^{d_0}$ naturally applies to $z \ge 1$.)
- **Formalized counterexample**: `Papers.arxiv_2412_02866.not_bipVC_explicit_at_d0_eq_one` in `Papers/arxiv_2412_02866/BipartiteVC.lean` constructs, for every $N \ge 2$, the perfect-matching bipartite graph `matchingBipartiteGraph N` on `Fin N ⊕ Fin N`, proves that it is $K_{2, 2}$-free with left-neighborhood VC-dimension $1$, satisfies $\pi_{\mathcal{F}}(z) \le 2 z^1$ for all $z \ge 1$, and has $N$ edges, exceeding the $d_0 = 1$ right-hand side $0$.
- **Formalized statement**: `Papers.arxiv_2412_02866.bipVC_explicit` and `Papers.arxiv_2412_02866.exists_bipVC_const` in `Papers/arxiv_2412_02866/BipartiteVC.lean` include the hypothesis `2 ≤ d₀` (and restrict $\pi_{\mathcal{F}_1}(z) \le c z^{d_0}$ to `1 ≤ z`). In Section 3 (`main.tex` line 263), Theorem 2.1 is invoked with $d_0 = d + 1 \ge 4$, where $2 \le d_0$ holds.

### 2. Lemma 3.4 (`\label{simplepoorCircles}`, `main.tex` lines 201–204, `arXiv:2412.02866v1`): Omitted $k \ge 1$ Hypothesis for $k$-Spheres

- **Source location**: `main.tex`, Section 3, Lemma 3.4 (`\label{simplepoorCircles}`, lines 201–204 of `arXiv:2412.02866v1`), citing A. Sheffer, *"Lower bounds for incidences with hypersurfaces"*, *Discrete Analysis* (2016), Lemma 3.2.
- **Note**: Lemma 3.4 in `arXiv:2412.02866v1` states that for $d \ge 2$ and $k \le d - 1$, there exists $c = c(d) > 0$ such that every $k$-sphere in $\mathbb{R}^d$ contains at most $n^{k - 1 + c / \log_2 \log_2 n}$ points from $[n]^d$, omitting the lower bound $k \ge 1$ assumed in Sheffer (2016, Lemma 3.2). By the paper's explicit convention (`main.tex` line 65), a $0$-sphere in $\mathbb{R}^d$ is a pair of distinct points. At $k = 0 \le d - 1$, any two distinct lattice points in $[n]^d$ ($n \ge 2$) form a $0$-sphere containing $2$ points of $[n]^d$, whereas for any fixed $c > 0$ and all $n \ge 2^{2^{\lceil c \rceil}}$, $n^{0 - 1 + c / \log_2 \log_2 n} \le 1 < 2$.
- **Formalized counterexample**: `Papers.arxiv_2412_02866.not_isKSphere_zero_latticeCube_bound` in `Papers/arxiv_2412_02866/SphereLattice.lean` exhibits, for every $d \ge 2$, every $c > 0$, and every $n \ge 2^{2^{\lceil c \rceil}}$, the $0$-sphere $\{(1, \dots, 1), (2, \dots, 2)\} \subset \mathbb{R}^d$ (`IsKSphere d 0 S`) intersecting `latticeCube d n` in $2$ points while $n^{-1 + c / \log_2 \log_2 n} \le 1$.
- **Formalized statement**: `Papers.arxiv_2412_02866.exists_isKSphere_latticeCube_bound` in `Papers/arxiv_2412_02866/SphereLattice.lean` includes `1 ≤ k` alongside `k ≤ d - 1` (and the standard iterated-logarithm domain `3 ≤ n` where $\log_2 \log_2 n > 0$). In `main.tex`, Lemma 3.4 is applied at line 240 with $k = d - 2 \ge 1$ (for $d \ge 3$) and in line 379 with $k = 1$, so all applications in the paper satisfy $1 \le k$.

## Source & Attribution

- **Title**: *A note on the no-$(d+2)$-on-a-sphere problem*
- **Author(s)**: Andrew Suk, Ethan Patrick White
- **Copyright**: Copyright © 2024 Andrew Suk, Ethan Patrick White (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.02866 (`arXiv:2412.02866v1`, formalized version `arXiv:2412.02866v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2412.02866v1` in Lean 4 (`Papers.arxiv_2412_02866`) on genuine Euclidean geometry carriers (`EuclideanSpace ℝ (Fin d)`, `Metric.sphere`, `AffineSubspace ℝ`, `SimpleGraph`, and product Bernoulli probability measures).

- **Open conjecture**: Conjecture 1.2 (`\label{mainconj}`, asserting the existence of $\Omega(n^{d/(d+1)})$ subsets of $[n]^d$ with no $d + 2$ points on a sphere or hyperplane for $d \ge 3$) is formalized as a `Prop` predicate (`SukWhiteSphereConjectureAt`, `SukWhiteSphereConjecture`) and is not assumed by any proved theorem.
- **Statement discrepancies**: two boundary-hypothesis omissions in cited auxiliary lemmas (`2 ≤ d₀` in Theorem 2.1 and `1 ≤ k` in Lemma 3.4, neither affecting the main results) are documented with counterexamples and sharp amended statements in `## Formalization Notes`. Routine domain guards for iterated base-$2$ logarithms (`3 ≤ n`, ensuring $\log_2 \log_2 n > 0$) are made explicit in quantitative $\log_2 \log_2 n$ statements.

## Mathematical Overview & Module Map

For fixed $d \ge 3$, Suk and White construct subsets $P \subseteq [n]^d \subset \mathbb{R}^d$ of cardinality $n^{3/(d+1) - o(1)}$ (quantitatively $n^{3/(d+1) - c(d) / \log_2 \log_2 n}$) such that no $d + 2$ points of $P$ lie on a common $(d - 1)$-sphere or affine hyperplane, improving Thiele's 1995 bound of $\Omega(n^{1/(d-1)})$.

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | §1, §4 | Euclidean lattice cube `latticeCube d n`, spheres `IsSphere`, $k$-spheres `IsKSphere`, hyperplanes `IsHyperplane`, slice/intersection dichotomies, `NoSphereOrHyperplane`, upper bounds $(d+1)n$ (`card_le_of_noKOnHyperplane_latticeCube`) and $d(d+1)n^2$ (`card_le_of_noKOnSphere_latticeCube`), and Conjecture 1.2 (`SukWhiteSphereConjecture`). |
| `BipartiteVC.lean` | §2 | Bipartite neighborhood systems, `primalShatter`, Sauer–Shelah (`\label{sauer}`, `primalShatter_le_sum_vcDim`), Fox–Pach–Sheffer–Suk–Zahl bipartite VC bound (`\label{bipVC}`, `bipVC_explicit`, `exists_bipVC_const`), and $d_0 = 1$ counterexample (`not_bipVC_explicit_at_d0_eq_one`). |
| `SphereVC.lean` | §2, §3 | Maximal spherical family $\mathcal{S}_{n,d}$, VC-dimension bound $\mathrm{vcDim}(\mathcal{S}_{n,d}) \le d + 1$ (`vcDim_maximalSphericalFamily_le`), subcube partition `subcube`, and $O(D^{d-1})$ sphere-crossing Observation (`card_crossedSubcubes_le`, `exists_sphere_crossesSubcube_bound`). |
| `ChernoffAndQuadratic.lean` | §3 | Multiplicative Chernoff bounds (`chernoff_bounds`), product Bernoulli random subset API (`bernoulliSubsetMeasure`, `sampledFinset`), and the $16 \tau(M)^2$ / $n^{c / \log_2 \log_2 n}$ bounds on integer solutions to $v^2 + D u^2 = M$ (`card_quadNormSolutions_le_sixteen_mul_sq_divisors`, `exists_quadNormSolutions_rpow_bound`). |
| `HyperplaneLattice.lean` | §3 | Balogh–White lattice hyperplane bound (`card_intHyperplaneCube_le`), symmetric-box spanning bound (`card_intSymmHyperplane_mul_intSupNorm_le`), and $O(n^{d^2 + d - 1})$ co-hyperplanar $(d+2)$-subset and $(d+2)$-tuple bounds (`exists_cohyperplanarSubsets_bound`, `exists_cohyperplanarTuples_bound`). |
| `SphereLattice.lean` | §3 | Sheffer's $n^{k - 1 + c / \log_2 \log_2 n}$ bound on $[n]^d \cap S$ for $k$-spheres with $1 \le k \le d - 1$ (`exists_isKSphere_latticeCube_bound`), finite spherical trace covers, and the $k = 0$ counterexample (`not_isKSphere_zero_latticeCube_bound`). |
| `MainTheorem.lean` | §1, §3 | Two-stage random sampling, subcube incidence partitioning, dyadic $r$-rich sphere summation, first-moment deletion (`exists_subset_avoiding_family`), quantitative $n^{3/(d+1) - c / \log_2 \log_2 n}$ bound (`exists_noSphereOrHyperplane_rpow_logb_bound`), and Theorem 1.1 (`exists_subset_latticeCube_noSphereOrHyperplane`, `eventually_exists_noSphereOrHyperplane_rpow`). |
| `MomentCurve.lean` | §4 | Modular moment curve $(x, x^2, \dots, x^d) \bmod p$ and Bertrand's postulate yielding $\Omega(n)$ subsets of $[n]^d$ ($d \ge 2$) with no $d + 1$ points on a hyperplane and no $2 d$ points on a sphere (`exists_modularMoment_omega_bound`, `exists_subset_latticeCube_noKOnHyperplane_noKOnSphere`). |
| `SphereOnlyBound.lean` | §1, §4 | Hyperplane-covering corollary (`card_le_of_noSphereOrHyperplane_latticeCube`), asymptotic characterization of Conjecture 1.2 (`sukWhiteSphereConjectureAt_iff_eventually`), and the planar $[n]^2 \subset [n]^d$ construction of size $n^{2 - 4/(d+1) - o(1)}$ with no $d + 2$ points on a sphere (`exists_planarSubcube_noKOnSphere_sub_o_one`). |
