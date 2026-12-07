# Formalization of `arXiv:2404.01348v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Markov chains and mappings of distributions on compact spaces** by David J. Aldous and Shi Feng.

## Formalization Notes

The notes below record a minor hypothesis omission in an inline auxiliary lemma in `main.tex` (`arXiv:2404.01348v1`), together with a formal counterexample and the amended statement used in the proof of Theorem `\ref{Conj}`.

---

### 1. Full-Support Hypothesis in the Inline Centroid Lemma (`main.tex:641–646`)

- **Source location**: `main.tex` (`arXiv:2404.01348v1`), Section 6, inline unnumbered `Lemma` at lines 641–646 inside the proof of Theorem `\ref{Conj}`.
- **Note**: The inline Lemma is stated for an arbitrary probability distribution $\theta$ on a BTL space $S$:
  > For any probability distribution $\theta$ on a BTL space $S$, either (i) $\theta(s_0) > \frac{1}{2}$ for some $s_0 \in S$ or (ii) there exists a centroid, that is a branchpoint such that the associated partition $S = \cup_{i=1}^3 A_i$ of leaves satisfies $0 < \theta(A_i) \le \frac{1}{2}$ for all $i$.

  In the surrounding proof of Theorem `\ref{Conj}` (line 630), $\theta$ is assumed to have **full support** on $S$ (and $|S| \ge 3$), which ensures that every non-empty leaf sector $A_i$ satisfies $\theta(A_i) > 0$. Without full support, the strict lower bound $0 < \theta(A_i)$ in (ii) can fail even when no single leaf has mass exceeding $1/2$: for example, on the 3-leaf binary star tree with leaves $\{s_1, s_2, s_3\}$ and a single degree-3 branchpoint, the uniform two-point distribution $\theta = \frac{1}{2}(\delta_{s_1} + \delta_{s_2})$ has $\max_s \theta(\{s\}) = \frac{1}{2}$ (so (i) fails) while the third leaf sector has $\theta(A_3) = \theta(\{s_3\}) = 0$ (so (ii) also fails).
- **Formal counterexample**:
  `Papers.arxiv_2404_01348.not_exists_leaf_gt_half_or_centroid_of_nonFullSupport` (`Papers/arxiv_2404_01348/BinaryTreeLeaves.lean`).
- **Formalized statement**:
  `Papers.arxiv_2404_01348.exists_leaf_gt_half_or_centroid_of_fullSupport` (`Papers/arxiv_2404_01348/BinaryTreeLeaves.lean`) explicitly includes the full-support hypothesis `∀ s : TreeLeaf G, 0 < θ {s}` (with `3 ≤ Fintype.card (TreeLeaf G)`), which suffices for its application in Theorem `\ref{Conj}` (`no_fullSupport_finTwo_zero_invariant_of_btl` and `no_fullSupport_finTwo_one_invariant_of_btl`).

## Source & Attribution

- **Title**: *Markov chains and mappings of distributions on compact spaces*
- **Authors**: David J. Aldous, Shi Feng
- **Copyright**: Copyright © 2024 David J. Aldous, Shi Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01348 (`arXiv:2404.01348v1`, `main.tex`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2404_01348.lean` and `Papers/arxiv_2404_01348/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, and theorems in `arXiv:2404.01348v1` (`main.tex`):

1. **Section 1**: The nearest-$j$-of-$k$ transition kernel $K^{\theta, j, k}$ (`nearestOrderKernel`), equivalence of index-order tie-breaking with uniform random tie-breaking under i.i.d. sampling (`nearestOrderKernel_apply_perm`), invariance of the omnipresent one-point ($\delta_s$) and uniform two-point ($\delta_{s_1, s_2} = \frac{1}{2}(\delta_{s_1} + \delta_{s_2})$) distributions, and equivariance under isometries.
2. **Section 2 (Theorem `\ref{T:1}`)**: The partition convexity lower bound $\sum_i \theta(B_i)^k \ge k^{-(k-1)}$, existence and uniqueness of the stationary distribution $\pi_{j,k}(\theta)$ (`nearestOrderStatDist`), geometric convergence in total variation distance $D(2t) \le (1 - k^{-(k-1)})^t$, the two-sided bounds $\theta(A)^k \le \pi_{j,k}(\theta)(A) \le k \theta(A)$, mutual absolute continuity, and equality of topological supports.
3. **Section 3 (, Theorem `\ref{T:3}`)**: The exact binomial tail formula for $\pi_{j,k}(p)$ on a two-point space, omnipresent fixed points $p \in \{0, 1/2, 1\}$, and the classification showing that on a three-point space $\{a, b, c\}$ with $d(a, b) < d(a, c) < d(b, c)$ the only $\pi_{1,2}$-invariant distributions are the omnipresent ones. (Informal numerical observations citing the companion simulation preprint `arXiv:2403.18153` in Section 3.1 are descriptive remarks rather than formal theorems.)
4. **Section 4 (Theorem `\ref{P:k=2}`)**: Characterization of $\pi_{1,2}$- and $\pi_{2,2}$-invariance via Radon–Nikodym integral identities and proof that for every compact metric space $S$, the set of $\pi_{1,2}$-invariant distributions coincides with the set of $\pi_{2,2}$-invariant distributions.
5. **Section 5 (Theorem `\ref{P:0122}`, Lemmas `\ref{L:0122}` and `\ref{L:0123}`)**: Non-existence of $\pi_{2,2}$-invariant distributions on $[0,1]$ with $0 \in \mathrm{supp}(\theta)$ and $\theta(\{0\}) = 0$, uniqueness of $\delta_{0,1}$ among $\pi_{2,2}$-invariant distributions with $\theta(\{0\}) > 0$ and $\theta(\{1\}) > 0$, and complete classification of all $\pi_{2,2}$- and $\pi_{1,2}$-invariant distributions on $[0,1]$ as $\delta_s$ or $\delta_{s_1, s_2}$.
6. **Section 6 (Theorem `\ref{Conj}`)**: Weighted geodesic tree distance on binary tree leaf (BTL) spaces, the centroid branchpoint partition lemma under full support, non-existence of full-support $\pi_{1,2}$- and $\pi_{2,2}$-invariant distributions on BTL spaces with $|S| \ge 3$ and distinct leaf distances, and a concrete 3-leaf binary star witness (`btlThreeStar_exists`).

Every declaration in `Papers.arxiv_2404_01348` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. A minor hypothesis note on the inline centroid lemma at `main.tex:641–646` is documented with a concrete counterexample in `## Formalization Notes`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex:86–152`, `260–269`) | `Papers/arxiv_2404_01348/Kernel.lean` | `nthNearestIdx`, `nthNearest`, `nearestOrderKernel`, `twoPointMeasure`, `nearestOrderKernel_apply_perm`, `nearestOrderKernel_invariant_dirac`, `nearestOrderKernel_invariant_twoPoint`, `map_nearestOrderKernel_isometryEquiv`, `invariant_map_isometryEquiv_of_invariant` |
| Section 2 (, Eqs. `\eqref{kk}`, `\eqref{VD}`, `\eqref{tkA}`) | `Papers/arxiv_2404_01348/Stationarity.lean` | `sum_measure_pow_ge_inv`, `nearestOrderKernel_isPseudoMinorized_sq`, `existsUnique_invariant_nearestOrderKernel`, `nearestOrderStatDist`, `nearestOrderStatDist_invariant`, `tvDist_div_two_pow_comp_nearestOrderStatDist_le`, `pow_le_nearestOrderStatDist`, `nearestOrderStatDist_le_mul`, `nearestOrderStatDist_absolutelyContinuous`, `absolutelyContinuous_nearestOrderStatDist`, `support_nearestOrderStatDist_eq` |
| Section 3.1 (, Eq. `\eqref{Bin:FP}`) | `Papers/arxiv_2404_01348/TwoAndThreePoints.lean` | `bernoulliTwoPoint`, `nearestOrderKernel_twoPoint_apply_singleton_b`, `nearestOrderKernel_twoPoint_apply_singleton_a`, `nearestOrderStatDist_twoPoint_apply_singleton_a`, `nearestOrderStatDist_twoPoint_apply_singleton_a_half` |
| Section 3.2 (, Theorem `\ref{T:3}`, Eq. `\eqref{abc}`) | `Papers/arxiv_2404_01348/TwoAndThreePoints.lean` | `no_fullSupport_finTwo_zero_invariant_of_three`, `eq_dirac_or_twoPointMeasure_of_invariant_three` |
| Section 4 (Theorem `\ref{P:k=2}`, Eqs. `\eqref{1222}`–`\eqref{1224}`) | `Papers/arxiv_2404_01348/CaseKEqTwo.lean` | `nearestOrderKernel_finTwo_zero_invariant_iff_ae`, `nearestOrderKernel_finTwo_one_invariant_iff_ae`, `nearestOrderKernel_finTwo_zero_invariant_iff_one` |
| Section 5 (Theorem `\ref{P:0122}`, Lemmas `\ref{L:0122}`, `\ref{L:0123}`) | `Papers/arxiv_2404_01348/UnitInterval.lean` | `no_invariant_finTwo_one_zero_mem_support_measure_zero`, `eq_twoPointMeasure_zero_one_of_invariant_finTwo_one`, `eq_twoPointMeasure_zero_one_of_invariant_finTwo_one_of_zero_one_mem_support`, `eq_dirac_or_twoPointMeasure_of_invariant_finTwo_one_unitInterval`, `eq_dirac_or_twoPointMeasure_of_invariant_finTwo_zero_unitInterval` |
| Section 6 (Theorem `\ref{Conj}`, inline centroid Lemma, Eq. `\eqref{distinct}`) | `Papers/arxiv_2404_01348/BinaryTreeLeaves.lean` | `treePathDist`, `treeMetricSpace`, `TreeLeaf`, `IsBinaryTree`, `HasDistinctLeafDistances`, `exists_leaf_gt_half_or_centroid_of_fullSupport`, `no_fullSupport_finTwo_zero_invariant_of_btl`, `no_fullSupport_finTwo_one_invariant_of_btl`, `btlThreeStar_exists`, `not_exists_leaf_gt_half_or_centroid_of_nonFullSupport` |

## Verification

- Build: `lake build`
- Lint: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2404_01348'`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2404_01348'`
