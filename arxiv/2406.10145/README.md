# Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev Expansions Over Lower Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, algorithms, and
appendix results of `arXiv:2406.10145v2`
(`file_constructive_approx.tex`) in `namespace Papers.arxiv_2406_10145`.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing the compiled
manuscript `file_constructive_approx.tex` (`arXiv:2406.10145v2`,
*Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev Expansions Over Lower
Sets*, by Abdelqoddous Moussa and Moulay Abdellah Chkifa), together with compiling counterexamples
and amended theorems proved under standard Lean axioms in `namespace Papers.arxiv_2406_10145`.

---

### 1. Intra-Orbit Non-Identity Sign-Flip Collisions in Table 1 (`arXiv:2406.10145v2`, Section 2.2)

- **Source location**: `file_constructive_approx.tex`,
  Section 2.2, Table 1 (row 4, line 623) of `arXiv:2406.10145v2`.
- **Note**: Row 4 of Table 1 states the incremental condition separating Plan A
  admissibility from Plan B admissibility as
  $$\sigma'(h') \cdot z \not\equiv_n \sigma(h) \cdot z \quad \text{for } h' \neq h \in \Lambda,\;
  \sigma \in \mathcal{S}_h^*,\; \sigma' \in \mathcal{S}_{h'}^*.$$
  When a multi-index $h \in \Lambda$ has support size $\lvert h \rvert_0 \ge 2$, the non-identity
  sign-flip set $\mathcal{S}_h^* = \mathcal{S}_h \setminus \{\mathrm{id}\}$ contains at least three
  elements, and Plan A admissibility (injectivity of $x \mapsto x \cdot z \bmod n$ on all of
  $\mathcal{M}(\Lambda)$) also requires distinct non-identity sign flips
  $\sigma \neq \sigma' \in \mathcal{S}_h^*$ of the *same* $h \in \Lambda$ to have incongruent dot
  products modulo $n$ (consistent with the $V^*$ uniqueness check in Section 5.2, Algorithm 2, line
  1589, and Table 3, line 1609).
- **Lean counterexample**: `Papers.arxiv_2406_10145.planB_and_inter_signFlips_not_planA_blockSet`
  (`Papers/arxiv_2406_10145/NecessaryConditions.lean`): on the two-dimensional lower block
  $\Lambda = \mathcal{B}_{(1,1)} \subset \mathbb{N}_0^2$ with modulus $n = 8$ and generator
  $z = (1, 5)$, $(8, z)$ is Plan B admissible and satisfies
  $\sigma(h) \cdot z \not\equiv_8 \sigma'(h') \cdot z$ for all distinct $h \neq h' \in \Lambda$ and
  $\sigma \in \mathcal{S}_h^*, \sigma' \in \mathcal{S}_{h'}^*$, yet $(8, z)$ is not Plan A
  admissible because $(-1, 1) \cdot z = 4 \equiv_8 -4 = (1, -1) \cdot z$ within
  $\mathcal{S}_{(1,1)}^*$.
- **Formalized statement**: `Papers.arxiv_2406_10145.isAdmissible_planA_iff_planB_and_other`
  (`Papers/arxiv_2406_10145/NecessaryConditions.lean`) proves that $(n, z)$ is Plan A admissible on
  $\Lambda$ if and only if $(n, z)$ is Plan B admissible, distinct non-identity sign flips within
  each $\mathcal{S}_h^*$ ($h \in \Lambda$) have incongruent dot products modulo $n$, and
  non-identity sign flips of distinct $h \neq h' \in \Lambda$ have incongruent dot products modulo
  $n$.

---

### 2. Constant Term `+ 1` in the 2D Cross-Set Node-Count Gap (`arXiv:2406.10145v2`, Section 3.2)

- **Source location**: `file_constructive_approx.tex`,
  Section 3.2, line 864 of `arXiv:2406.10145v2`.
- **Note**: For the two-dimensional cross set $\mathcal{C}_k \subset \mathbb{N}_0^2$ with
  $k = (k_1, k_2) \in \mathbb{N}^2$ ($k_1, k_2 \ge 1$), Section 3.2 and Proposition A.3 establish
  $n^*_A(\mathcal{C}_k) = \#\mathcal{B}_k + 1 = (k_1 + 1)(k_2 + 1) + 1$, while
  $l^*_A(\mathcal{C}_k) = \#\mathcal{M}(\mathcal{C}_k) = 2(k_1 + k_2) + 1$ since
  $\mathbf{0} \in \mathcal{C}_k$. Subtracting the two gives
  $$n^*_A(\mathcal{C}_k) - l^*_A(\mathcal{C}_k) = (k_1 + 1)(k_2 + 1) + 1 - (2k_1 + 2k_2 + 1)
  = k_1 k_2 - (k_1 + k_2) + 1 = (k_1 - 1)(k_2 - 1),$$
  whereas line 864 writes $n^*_A(\mathcal{C}_k) - l^*_A(\mathcal{C}_k) = k_1 k_2 - (k_1 + k_2)$,
  omitting $+ 1$.
- **Lean counterexample**: `Papers.arxiv_2406_10145.nStar_sub_lStarA_crossFinset_one_one_ne`
  (`Papers/arxiv_2406_10145/NecessaryConditions.lean`): for $k = (1, 1)$,
  $n^*_A(\mathcal{C}_{(1,1)}) = 5$ and $l^*_A(\mathcal{C}_{(1,1)}) = 5$, so
  $n^*_A(\mathcal{C}_{(1,1)}) - l^*_A(\mathcal{C}_{(1,1)}) = 0 \neq 1 \cdot 1 - (1 + 1) = -1$.
- **Amended statements**: `Papers.arxiv_2406_10145.nStar_sub_lStarA_crossFinset_two` and
  `Papers.arxiv_2406_10145.nStar_sub_lStarA_crossFinset_two_factored`
  (`Papers/arxiv_2406_10145/NecessaryConditions.lean`).

---

### 3. Sign Retention on the Mismatch Vector in Remark 4.5 (`arXiv:2406.10145v2`, Section 4.1)

- **Source location**: `file_constructive_approx.tex`,
  Section 4.1, Remark 4.5 (lines 1074–1079) of `arXiv:2406.10145v2`.
- **Note**: For a lower set $\Lambda \subset \mathbb{N}_0^d$, odd $n \in \mathbb{N}$, and
  distinct $h = \sigma(k), h' = \sigma'(k) \in \mathcal{M}(\Lambda)$ in the same sign-flip orbit
  $\mathcal{S}_k$ ($k \in \Lambda$), Remark 4.5 states that $h' \cdot z \equiv_n h \cdot z$ is
  equivalent to $\widetilde{h} \cdot z \equiv_n 0$, where $\widetilde{h}_j = k_j$ if $h'_j = -h_j$
  and $\widetilde{h}_j = 0$ otherwise. Because $h_j - h'_j = 2 h_j = 2 \sigma_j \widetilde{h}_j$ on
  the mismatch coordinates $\{j \mid h'_j = -h_j\}$, the difference $h - h'$ retains the coordinate
  signs $\widetilde{\sigma} \in \mathcal{S}_{\widetilde{h}}$ of $h$, so $h' \cdot z \equiv_n h \cdot z$
  is equivalent to $\widetilde{\sigma}(\widetilde{h}) \cdot z \equiv_n 0$ rather than the unsigned
  congruence $\widetilde{h} \cdot z \equiv_n 0$. Since Plan C admissibility on a lower set excludes
  $\tau(\widetilde{h}) \cdot z \equiv_n 0$ for *every* $\tau \in \mathcal{S}_{\widetilde{h}}$
  (testing against $\mathbf{0} \in \Lambda$), the conclusion of Remark 4.5 and Table 2 hold without
  modification.
- **Lean counterexample**: `Papers.arxiv_2406_10145.remark45_unflipped_tilde_counterexample`
  (`Papers/arxiv_2406_10145/PlanEquivalence.lean`): on the lower set
  $\Lambda = \mathcal{B}_{(1,1)}$, odd modulus $n = 5$, $z = (1, 1)$, $k = (1, 1) \in \Lambda$,
  $h = (1, -1) \in \mathcal{S}_k$, and $h' = (-1, 1) \in \mathcal{S}_k$, one has
  $h' \cdot z = 0 \equiv_5 0 = h \cdot z$, whereas $\widetilde{h} = (1, 1)$ satisfies
  $\widetilde{h} \cdot z = 2 \not\equiv_5 0$.
- **Amended statements**: `Papers.arxiv_2406_10145.sameOrbit_modEq_iff_tilde_of_odd`,
  `Papers.arxiv_2406_10145.not_modEq_sameOrbit_of_planC_of_odd`, and
  `Papers.arxiv_2406_10145.isAdmissible_planA_iff_planC_and_diffAbs_of_odd`
  (`Papers/arxiv_2406_10145/PlanEquivalence.lean`).

---

### 4. Even-Modulus Self-Sign-Flip Collisions in Equations (4.7) and (4.8) (`arXiv:2406.10145v2`, Section 4.2)

- **Source location**: `file_constructive_approx.tex`,
  Section 4.2, Equations (4.7) and (4.8) (lines 1181–1193) of `arXiv:2406.10145v2`.
- **Note**: Equations (4.7) and (4.8) state that on the isotropic simplex
  $\Lambda = \mathcal{S}_{\mathbf{1},k}$, $(n, z)$ is Plan A admissible if and only if
  $h' \cdot z \not\equiv_n \sigma(h) \cdot z$ for all $h' \neq h \in \Lambda$ and
  $\sigma \in \mathcal{S}_h$ with $\|h'\|_{\ell_1} = k$ (respectively
  $\|h'\|_{\ell_1} - \|h\|_{\ell_1} \in \{0, 1\}$), without restricting $n$ to be odd. When $n$ is
  even, restricting to $h' \neq h \in \Lambda$ omits same-index sign-flip collisions
  $h \cdot z \equiv_n \sigma(h) \cdot z$ with $\sigma(h) \neq h$.
- **Lean counterexample**: `Papers.arxiv_2406_10145.simplex_planA_even_counterexample`
  (`Papers/arxiv_2406_10145/SimplexEquivalence.lean`): in dimension $d = 2$ with degree $k = 1$,
  $\Lambda = \mathcal{S}_{\mathbf{1},1} = \{(0, 0), (1, 0), (0, 1)\}$, even modulus
  $n = 6 > \#\mathcal{M}(\mathcal{S}_{\mathbf{1},1}) = 5$, and generator $z = (3, 1)$, both literal
  conditions (4.7) and (4.8) hold for all distinct $h' \neq h \in \mathcal{S}_{\mathbf{1},1}$ and
  $\sigma \in \mathcal{S}_h$, yet $(6, (3, 1))$ is not Plan A admissible because
  $(1, 0) \cdot z = 3 \equiv_6 -3 = (-1, 0) \cdot z$.
- **Amended statements**: In `Papers/arxiv_2406_10145/SimplexEquivalence.lean`, both
  characterizations (along with their at-most-one support-overlap refinements) are proved literally
  as written when $n$ is odd (`isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd`,
  `isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd_support_le_one`,
  `isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd`,
  `isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd_support_le_one`), and proved for all $n > 0$
  when $h' \neq h$ is replaced by $\sigma(h) \neq h'$
  (`isAdmissible_planA_isoSimplexSet_iff_maximal`,
  `isAdmissible_planA_isoSimplexSet_iff_maximal_support_le_one`,
  `isAdmissible_planA_isoSimplexSet_iff_adj_deg`,
  `isAdmissible_planA_isoSimplexSet_iff_adj_deg_support_le_one`).

## Source & Attribution

- **Title**: *Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev Expansions Over Lower Sets*
- **Author(s)**: Abdelqoddous Moussa, Moulay Abdellah Chkifa
- **Copyright**: Copyright © 2024 Abdelqoddous Moussa, Moulay Abdellah Chkifa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10145 (`arXiv:2406.10145v2`, `file_constructive_approx.tex`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, tables, algorithmic soundness and termination
guarantees, and appendix theorems from the compiled manuscript `file_constructive_approx.tex`
(`arXiv:2406.10145v2`) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

- **Analytical and measure-theoretic carriers**: Multivariate Fourier, cosine, and Chebyshev spaces
  and truncated subspaces are formalized over product Lebesgue measure on $[0, 1]^d$ and the
  product normalized arcsine probability measure $\pi^{-d} \prod_{j=1}^d (1 - x_j^2)^{-1/2}\,dx$ on
  $[-1, 1]^d$ built from Mathlib's `Polynomial.Chebyshev.measureT` and `Polynomial.Chebyshev.T`.
- **Empirical timing plots (Section 6.2)**: Section 6.2 reports wall-clock timing and efficiency
  ratio plots (Figures 2–4) on single-core hardware; the three-dimensional hyperbolic cross,
  isotropic simplex, and anisotropic simplex benchmark domains of Section 6.1 and end-to-end exact
  Chebyshev integration and coefficient reconstruction guarantees for the component-by-component
  search procedures are formalized in `CBCConstruction.lean`.
- **Statement discrepancies**: Four minor statement discrepancies in Table 1, Section 3.2,
  Remark 4.5, and Equations (4.7)–(4.8) are documented with compiling counterexamples and repaired
  theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`file_constructive_approx.tex`, `arXiv:2406.10145v2`) | Lean module | Summary of formalized content |
|:--- |:--- |:--- |
| Section 2 (Preliminaries: multi-indices, sign flips $\mathcal{S}_k, \mathcal{S}_k^*$, mirrored sets $\mathcal{M}(\Lambda)$, admissibility plans $\mathcal{P}_0, \mathcal{P}_A, \mathcal{P}_B, \mathcal{P}_C$, lower-set families, $\mathcal{E}_{\le}(\Lambda), \mathcal{E}(\Lambda)$) | `Papers/arxiv_2406_10145/Basic.lean` | Natural/integer multi-indices, supports, weighted $\ell_1$ norms, sign flips, mirrored sets and exact cardinality formula $\sum_{k \in \Lambda} 2^{\lvert k \rvert_0}$, block/cross/simplex/hyperbolic-cross sets, maximal and extremal sets, modular and integer admissibility |
| Section 2.1 & Section 3.1 (Approximation spaces, complete orthonormal bases, cubature exactness, non-aliasing, bi-orthonormality, weighted measurement matrices) | `Papers/arxiv_2406_10145/FunctionSpaces.lean` | Product Lebesgue and Chebyshev measures, 1D and $d$D complete orthonormal Fourier/cosine/Chebyshev `HilbertBasis` systems, $L^2$ coefficient recovery and uniqueness, cosine–Chebyshev truncation equivalence, cubature exactness/reconstruction equivalences, rank bound $\#\Lambda \le m$ |
| Section 2.2 & Section 3.1 (Lemmas 2.1–2.3: Fourier/tent/Chebyshev rank-1 lattice rules, node symmetry, dual cosine basis, Plans A/B/C coefficient formulas) | `Papers/arxiv_2406_10145/Rank1Lattices.lean` | Rank-1 lattice points, tent and cosine transformations, unique node bound $\lfloor n / 2 \rfloor + 1$, discrete character orthogonality, dual cosine bi-orthonormality, exact integration and Plan A/B/C coefficient reconstruction equivalences |
| Section 2.3 & Appendix A.1 (Definition 2.4, block decompositions, hyperbolic-cross union, Proposition A.1 on Minkowski sums) | `Papers/arxiv_2406_10145/LowerSets.lean` | Coordinate-decrement characterization, block union decompositions, downward closure of standard families, hyperbolic cross as union of lower sets of size $\le N$, Minkowski sum closure and $\mathcal{M}(\Lambda \oplus \Lambda') = \mathcal{M}(\Lambda) \oplus \mathcal{M}(\Lambda')$ |
| Section 5.3 & Appendices A.2–A.3 (Proposition A.2 `#M(Λ) ≤ #(Λ ⊕ Λ)`, block equality iff, $(\#\Lambda)^{\log 3 / \log 2}$ bound, maximal/extremal formulas) | `Papers/arxiv_2406_10145/LowerSetBounds.lean` | Injection $h \mapsto 2\lvert h \rvert - \mathbf{1}_{h < 0}$, lexicographic proof of equality iff $\Lambda = \mathcal{B}_k$, dimension-free mirrored cardinality bound, and explicit $\mathcal{E}_{\le}$ and $\mathcal{E}$ characterizations |
| Section 2.2 (Table 1, $n^*_\square, p^*_\square$), Section 3.1–3.2 ($l^*_\square$, block & 2D simplex/Padua sharpness), Appendix A.4 (Proposition A.3 on 2D crosses) | `Papers/arxiv_2406_10145/NecessaryConditions.lean` | Incremental Plan C/B/A characterizations, prime upper bounds $p^*_\square(\Lambda)$, lower bounds $l^*_A, l^*_B, l^*_C \le n^*_\square(\Lambda)$, closed-form $n^*_A$ for $\mathcal{B}_k$, 2D $\mathcal{S}_{\mathbf{1},k}$, and 2D $\mathcal{C}_k$ |
| Section 4.1 (Propositions 4.1–4.3, Remarks 4.4–4.5, Table 2: general lower-set equivalences) | `Papers/arxiv_2406_10145/PlanEquivalence.lean` | $\mathcal{P}_A(\Lambda) = \mathcal{P}_0(\Lambda \oplus \Lambda)$, one-to-one dot products vs. Plan 0, Plan B vs. Plan C via $\mathcal{E}(\Lambda) \setminus \{0\}$, odd-$n$ Plan B = Plan C, $n^*_C(\{0,1\}) = 2 < 3 = n^*_B(\{0,1\})$, odd-$n$ same-orbit sign-flip analysis |
| Section 4.2 (Proposition 4.6, Equations (4.7)–(4.9): isotropic simplex equivalences, reduced characterizations, measurement matrices $\Phi_\alpha, \Phi_\beta$) | `Papers/arxiv_2406_10145/SimplexEquivalence.lean` | Disjointification and greedy coordinate-shifting infrastructure, isotropic simplex Plan 0/A/B/C equivalences, maximal-degree and adjacent-degree Plan A characterizations (general $n > 0$ and odd $n$), 2D even-modulus counterexample, Gram matrix equivalences |
| Section 4.3 (Proposition 4.7, Equations (4.10)–(4.11): anisotropic weighted simplices $\mathcal{S}_{w,u}$) | `Papers/arxiv_2406_10145/AnisotropicSimplex.lean` | Pairwise support maximum weight $\alpha_{h,h'}$, anisotropic simplex Plan A vs. Plan C equivalences (general and odd $n$), maximal-element and weighted-norm-difference characterizations, 2D non-vacuity and sharpness witnesses |
| Sections 5.1–5.2 (Definition 5.1, Lemma 5.2, Algorithm 2, Table 3, Remark 5.3: prefix projections, dictionaries, admissibility verification) | `Papers/arxiv_2406_10145/PrefixProjections.lean` | Prefix restrictions $\Lambda_{[j]}$, hierarchical admissibility chain rule, 1D admissibility formulas, sign-flip dot-product dictionaries $\mathcal{D}_j(\Lambda)$, incremental dictionary updates, soundness/completeness of `admissibilityVerification`, residue set sizes |
| Sections 5.2–5.3 & Section 6.1 (Algorithms 1, 3, 4, 5: dimensionwise and two-step CBC search, termination bounds, 3D Chebyshev benchmarks) | `Papers/arxiv_2406_10145/CBCConstruction.lean` | Explicit modulus bound $2 \max_{h \in \mathcal{M}(\Lambda)} \lvert h \cdot z \rvert + 1$ and coordinate-extension bound, `dimensionwiseGeneratorConstruction`, `admissibleVectorSearch`, `checkModulus`, `modulusSearch`, `twoStepSearch`, end-to-end exact Chebyshev integration/reconstruction, and 3D hyperbolic-cross/simplex benchmarks |
| Umbrella export | `Papers/arxiv_2406_10145.lean` | Re-exports all modules of `Papers.arxiv_2406_10145` |
