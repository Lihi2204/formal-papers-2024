# Quotient of Topological Ternary Semigroup

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quotient of Topological Ternary Semigroup* (`arXiv:2408.09747v1`).

## Formalization Notes

All notes below refer to the compiled source `main.tex` (`arXiv:2408.09747v1`, lines 1–446 before `\end{document}`).

### 1. Characterization of Hausdorff $k_w$ Rees Quotients (`main.tex` lines 305–309 and 313–318)

#### Source statements
- **Theorem [Behnam] (`main.tex` lines 305–309)** and **Theorem (`\label{T: th2}`, `main.tex` lines 313–318)** assert that for a topological (ternary) semigroup $S$ and a closed ideal $I$ of $S$, the following are equivalent:
  - `(a)` $S/I$ is a Hausdorff $k_w$-space;
  - `(b)` $I$ is regular in $S$ and $S = I \oplus \left(\sum_{n \in J} K'_n\right)$, where $J \subseteq \mathbb{N}$ and either $K'_n \cap I = \emptyset$ with $K'_n$ compact in $S$ or $K'_n = I \cup K_n$ with $K_n$ compact in $S_I := (S \setminus I^0, \tau)$.

#### Note
The `(b) → (a)` implication holds unconditionally (`reesQuotient_isKwSpace_of_hasKwDecomposition` in `ReesQuotient.lean`). However, without an additional separation or coherence assumption on $S$ (such as regularity or the $k$-space property), `(a)` does not imply `(b)`. Specifically, even if $S/I = \sum_{n \in J} \tilde{K}_n$ is a Hausdorff $k_w$-space and $A \subseteq S$ meets $I$ and each preimage $K'_n = \pi_I^{-1}(\tilde{K}_n)$ in closed sets, a point $x \in I \setminus A$ can lie in $\overline{A \setminus I}$ in $S$ while each $(A \setminus I) \cap K'_n$ accumulates only at $A \cap I$ when $x$ and $A \cap I$ cannot be separated by disjoint open sets in $S$ and $S$ is not a $k$-space.

#### Formal counterexample (`Papers/arxiv_2408_09747/Errata.lean`)
Let $S := \{0\} \sqcup \{p_n : n \in \mathbb{N}\} \sqcup (\mathbb{N} \times \mathbb{N})$ (`ErrataFanPoint`) with isolated points $(n, k)$, neighborhoods $\{p_n\} \cup \{(n, k) : k \ge k_0\}$ at $p_n$, neighborhoods $\{0\} \cup \{(n, k) : n \ge N,\, k \ge f(n)\}$ at $0$, constant ternary multiplication $abc = 0$ (and binary multiplication $ab = 0$), and $I := \{0\} \cup \{p_n : n \in \mathbb{N}\}$ (`errataFanIdeal`). Then:
- $S$ is a Hausdorff topological ternary and binary semigroup (`instTopologicalTernarySemigroupErrataFanPoint`, `instContinuousMulErrataFanPoint`),
- $I$ is a regular closed ternary and two-sided binary ideal (`errataFanIdeal_isRegularIdeal`, `errataFanIdeal_isBinaryRegularIdeal`),
- $S/I$ is a Hausdorff $k_w$-space homeomorphic to the countable sequential fan (`t2Space_reesQuotient_errataFan`, `isKwSpace_reesQuotient_errataFan`),
- yet $S$ fails condition `(b)` for every countable family $\{K'_n\}_{n \in J}$, witnessed by $A := S \setminus \{0\}$ (`not_hasKwDecomposition_errataFan`, `behnam_counterexample_errataFan`).

#### Sharp amended statements (`Papers/arxiv_2408_09747/ReesQuotient.lean`)
Adding either `[RegularSpace S]` or `[CompactlyCoherentSpace S]` restores `(a) ↔ (b)` for both ternary and binary topological semigroups:
- `reesQuotient_isKwSpace_iff_hasKwDecomposition_of_regularSpace`
- `reesQuotient_isKwSpace_iff_hasKwDecomposition_of_compactlyCoherentSpace`
- `behnam_reesQuotient_isKwSpace_iff_hasKwDecomposition_of_regularSpace`
- `behnam_reesQuotient_isKwSpace_iff_hasKwDecomposition_of_compactlyCoherentSpace`

---

### 2. Rees Quotient Topological Ternary Semigroup Theorem (`main.tex` lines 320–324)

#### Source statement
The theorem at `main.tex` lines 320–324 asserts that if $S$ is a topological ternary semigroup, $I$ is a regular closed ideal of $S$, and $S = I \oplus \left(\sum_{n \in Y} K'_n\right)$ as in condition `(b)` above, then $S/I$ is a topological ternary semigroup.

#### Note
The proof at line 323 infers from Theorem `\ref{T: th2}` that $S/I$ is a Hausdorff $k_w$-space, and then invokes Theorem `\ref{T: th3}` to conclude that $\pi_I \times \pi_I \times \pi_I : S^3 \to (S/I)^3$ is a quotient map. However, Theorem `\ref{T: th3}` requires the *domain* $S$ (not the codomain $S/I$) to be a $k_w$-space. Without knowing that $S$ is a $k_w$-space (or that $\pi_I \times \pi_I \times \pi_I$ is a quotient map), the induced ternary multiplication on $S/I$ need not be continuous, even when $S$ is regular Hausdorff and $S/I$ is compact metrizable.

#### Formal counterexample (`Papers/arxiv_2408_09747/Errata.lean`)
Let $f : \mathbb{N} \to \mathbb{N}$ (`swapEvenOdd`) be the involution $2k \leftrightarrow 2k+1$. By transfinite induction over infinite subsets of $\mathbb{N}$, there exists a family $\mathcal{I}$ of non-principal ultrafilters on $\mathbb{N}$ (`errataUltrafilterSet`) meeting every infinite $A \subseteq \mathbb{N}$ such that $\mathcal{I} \cap f_*''\mathcal{I} = \emptyset$. On $S' := \mathcal{I} \sqcup \{z_0\} \sqcup (\mathbb{N} \cup \{0\})$ (`ErrataUSpace errataUltrafilterSet`) where $\{z_0\}$, $0$, and each $k \in \mathbb{N}$ are isolated and neighborhoods of $u \in \mathcal{I}$ are $\{u\} \cup A$ ($A \in u$), define $xyz := 0$ when $(x, y, z) = (k, f(k), k)$ for $k \in \mathbb{N}$ and $xyz := z_0$ otherwise, and let $I' := \mathcal{I} \cup \{z_0\}$ (`errataUltrafilterIdeal errataUltrafilterSet`). Then:
- $S'$ is a zero-dimensional regular Hausdorff topological ternary semigroup (`instRegularSpaceErrataUSpace`, `instTopologicalTernarySemigroupErrataUSpace`),
- $I'$ is a regular closed ternary ideal (`isRegularIdeal_errataUltrafilterIdeal`),
- $S'/I'$ is compact Hausdorff (`compactSpace_reesQuotient_errataUltrafilter`, `isKwSpace_reesQuotient_errataUltrafilter`) and satisfies `HasKwDecomposition S' I'` (`hasKwDecomposition_errataUltrafilter`),
- yet $\pi_{I'}(k) \to [I']$ in $S'/I'$ while $\pi_{I'}(k) \cdot \pi_{I'}(f(k)) \cdot \pi_{I'}(k) = \pi_{I'}(0) \neq [I']$ is isolated, so the induced ternary multiplication on $S'/I'$ is discontinuous (`not_continuous_tmul_reesQuotient_errataUltrafilter`, `not_topologicalTernarySemigroup_reesQuotient_errataUltrafilter`).

#### Sharp amended statements (`Papers/arxiv_2408_09747/ReesQuotient.lean`)
Assuming either that $\pi_I \times \pi_I \times \pi_I$ is a quotient map or that $S$ itself is a $k_w$-space yields a topological ternary semigroup structure on $S/I$:
- `reesQuotientTopologicalTernarySemigroupOfIsRegularIdealOfIsQuotientMap`
- `reesQuotientTopologicalTernarySemigroupOfIsRegularIdealOfIsKwSpace`
(Note that the subsequent theorem at `main.tex` lines 326–330, where $S$ is a $k$-space and $S \setminus I^0$ is a $k_w$-space, holds unconditionally and is formalized as `reesQuotientTopologicalTernarySemigroupOfKSpaceComplInteriorKwSpace`.)

---

### 3. Proof Step Note on Line 286 (`\ref{ch6:t:locally comp}`, `main.tex` lines 274–287)

In the direct proof of Theorem `\ref{ch6:t:locally comp}` (locally compact $\sigma$-compact quotient topological ternary semigroup), lines 280–286 start from a subset $Q \subseteq (S/\rho)^3$ whose preimage $(\pi_\rho \times \pi_\rho \times \pi_\rho)^{-1}(Q)$ is open and containing $(\pi_\rho(a), \pi_\rho(b), \pi_\rho(c))$, and construct open $\pi_\rho$-saturated sets $U, V, W \subseteq S$ such that
$$(\pi_\rho(a), \pi_\rho(b), \pi_\rho(c)) \in \pi_\rho(U) \times \pi_\rho(V) \times \pi_\rho(W) \subseteq Q.$$
This directly establishes that $Q$ is open in $(S/\rho)^3$ and hence that $\pi_\rho \times \pi_\rho \times \pi_\rho$ is a quotient map (`isQuotientMap_prod3_of_locallyCompact_sigmaCompact` in `QuotientSemigroup.lean`), which is all the theorem requires. The remark at line 286 that $\pi_\rho \times \pi_\rho \times \pi_\rho$ is an *open mapping* does not hold in general: on the locally compact $\sigma$-compact topological ternary semigroup $S = [0, \infty)$ under addition (`NonnegReal`) modulo the closed ideal $I = [1, \infty)$ (`nonnegRealIdeal`), the open product set $(2, 3)^3 \subseteq (1, \infty)^3$ projects to the singleton $\{([I], [I], [I])\}$ whose preimage $[1, \infty)^3$ is not open in $[0, \infty)^3$ (`not_isOpenMap_prod3_nonnegReal` in `Errata.lean`). The formalized theorem `locallyCompactSigmaCompactQuotientTopologicalTernarySemigroupDirect` avoids this intermediate openness claim and concludes continuity directly from `isQuotientMap_prod3_of_locallyCompact_sigmaCompact`.

## Source & Attribution

- **Title**: *Quotient of Topological Ternary Semigroup*
- **Author(s)**: S. Samanta, S. Jana, S. Kar
- **Copyright**: Copyright © 2024 S. Samanta, S. Jana, S. Kar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09747 (`arXiv:2408.09747v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, and corollaries in the compiled source (`main.tex`, `arXiv:2408.09747v1`, lines 1–446 before `\end{document}`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Two statements in Section 3 of `arXiv:2408.09747v1` omit hypotheses needed for validity in full generality (see `## Formalization Notes`), and one proof step in Section 3 relies on an openness claim that does not hold in general even though its conclusion holds:
1. In the characterization of when a Rees quotient $S/I$ is a Hausdorff $k_w$-space (lines 305–309 and 313–318), the `(b) → (a)` implication holds unconditionally, while the `(a) → (b)` implication requires `S` to be either regular (`RegularSpace S`) or a $k$-space (`CompactlyCoherentSpace S`); both repaired equivalences are proved alongside a formal counterexample when neither holds.
2. In the subsequent Rees quotient theorem (lines 320–324), assuming $S/I$ is a Hausdorff $k_w$-space does not make $\pi_I \times \pi_I \times \pi_I$ a quotient map when $S$ itself is not a $k_w$-space; amended statements (assuming either `IsKwSpace S` or `Topology.IsQuotientMap (π_I × π_I × π_I)`) are proved alongside a regular Hausdorff counterexample.
3. In the proof of the locally compact $\sigma$-compact quotient theorem (`\ref{ch6:t:locally comp}`, lines 274–287), the intermediate claim at line 286 that $\pi_\rho \times \pi_\rho \times \pi_\rho$ is an open map fails on `([0, ∞), +)` modulo `[1, ∞)`, though the direct compact-tower construction already proves directly that $\pi_\rho \times \pi_\rho \times \pi_\rho$ is a quotient map.

## Module-to-Section Mapping

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [Algebra.lean](Papers/arxiv_2408_09747/Algebra.lean) | §2 (ternary semigroups, inverses, ternary groups, normal ternary subgroups, ideals, congruences, Rees quotient) and §3 (commuting quotient diagram, kernel pair, quotient ternary group $S/H$) | `TernarySemigroup`, `TernaryGroup`, `tinv`, `IsTernarySubgroup`, `IsNormalTernarySubgroup`, `isNormalTernarySubgroup_tfae`, `IsTernaryIdeal`, `IsTernaryCongruence`, `isTernaryCongruence_iff_triple`, `quotientTernarySemigroup`, `quotient_tmul_comm`, `rel_eq_preimage_diagonal`, `reesSetoid`, `isTernaryCongruence_reesSetoid`, `ReesQuotient`, `cosetSetoid`, `quotientTernaryGroup` |
| [TopologyPrereqs.lean](Papers/arxiv_2408_09747/TopologyPrereqs.lean) | §2 ($k$-spaces, $k_w$-spaces, closed equivalence relations) and §3 (compact saturation, compact Hausdorff closed-quotient properties, compact exhaustion, 3-factor tube lemma, $k_w$-space quotient product theorem) | `IsKSpace`, `IsKwSpace`, `IsKwSpace.of_compactSpace`, `IsKwSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace`, `IsClosedRel`, `isClosed_saturation_of_isCompact`, `isClosedMap_quotientMk_of_compact`, `isOpen_kernImage_quotientMk`, `exists_isOpen_isClosed_saturated_between_of_compact`, `t2Space_quotient_of_compact`, `exists_compact_exhaustion`, `exists_open_prod3_subset`, `t2Space_quotient_of_isKwSpace`, `isQuotientMap_prod3_of_isKwSpace` |
| [QuotientSemigroup.lean](Papers/arxiv_2408_09747/QuotientSemigroup.lean) | §2 (Definition 2.16: topological ternary semigroup) and §3 (lines 206–296: general quotient criterion, compact, $k_w$-space, and locally compact $\sigma$-compact quotient and Rees quotient theorems, plus the direct compact-tower proof) | `TopologicalTernarySemigroup`, `continuous_quotient_tmul_of_isQuotientMap`, `quotientTopologicalTernarySemigroupOfIsQuotientMap`, `compactQuotientTopologicalTernarySemigroup`, `compactReesQuotientTopologicalTernarySemigroup`, `kwSpaceQuotientTopologicalTernarySemigroup`, `locallyCompactSigmaCompactQuotientTopologicalTernarySemigroup`, `locallyCompactSigmaCompactReesQuotientTopologicalTernarySemigroup`, `isQuotientMap_prod3_of_locallyCompact_sigmaCompact`, `locallyCompactSigmaCompactQuotientTopologicalTernarySemigroupDirect` |
| [ReesQuotient.lean](Papers/arxiv_2408_09747/ReesQuotient.lean) | §3 (lines 297–331: weak topologies, regular closed ideals, exterior space $S_I$, Behnam's binary theorem, Rees quotient $k_w$-characterization repairs, $k$-space Rees quotient theorem, and `[0, ∞)` modulo `[1, ∞)` instantiation) | `HasWeakTopologyBy`, `HasBinaryWeakTopology`, `IsRegularIdeal`, `saturatedIdealTopology`, `ReesExteriorSpace`, `HasKwDecomposition`, `t2Space_reesQuotient_of_isRegularIdeal`, `reesQuotient_isKwSpace_of_hasKwDecomposition`, `reesQuotient_isKwSpace_iff_hasKwDecomposition_of_regularSpace`, `reesQuotient_isKwSpace_iff_hasKwDecomposition_of_compactlyCoherentSpace`, `reesQuotientTopologicalTernarySemigroupOfIsRegularIdealOfIsQuotientMap`, `reesQuotientTopologicalTernarySemigroupOfIsRegularIdealOfIsKwSpace`, `reesQuotientTopologicalTernarySemigroupOfKSpaceComplInteriorKwSpace`, `IsBinaryIdeal`, `IsBinaryRegularIdeal`, `behnam_reesQuotient_isKwSpace_of_hasKwDecomposition`, `behnam_reesQuotient_isKwSpace_iff_hasKwDecomposition_of_regularSpace`, `behnam_reesQuotient_isKwSpace_iff_hasKwDecomposition_of_compactlyCoherentSpace`, `hasKwDecomposition_nonnegReal`, `nonnegRealReesQuotientTopologicalTernarySemigroup` |
| [QuotientGroup.lean](Papers/arxiv_2408_09747/QuotientGroup.lean) | §2 (Definition 2.17: topological ternary group) and §3 (lines 332–387: translation and inversion homeomorphisms, open triple products, closedness of open ternary subgroups, quotient topological ternary group $S/H$, and `(ℝ, +)` modulo `ℤ` instantiation) | `TopologicalTernaryGroup`, `continuous_tinv_iff_nhds`, `leftTranslationHomeomorph`, `rightTranslationHomeomorph`, `lateralTranslationHomeomorph`, `inversionHomeomorph`, `isOpen_ternaryMulSet_right`, `isOpen_ternaryMulSet_mid`, `isOpen_ternaryMulSet_left`, `IsTernarySubgroup.isClosed_of_isOpen`, `quotientTopologicalTernaryGroup`, `realAddQuotientIntTopologicalTernaryGroup`, `intQuotientEvenTopologicalTernaryGroup` |
| [Errata.lean](Papers/arxiv_2408_09747/Errata.lean) | Formal counterexamples to the un-repaired Section 3 statements (lines 286 and 305–324) | `ErrataFanPoint`, `errataFanIdeal_isBinaryRegularIdeal`, `not_hasKwDecomposition_errataFan`, `behnam_counterexample_errataFan`, `ErrataUSpace`, `not_continuous_tmul_reesQuotient_errataUltrafilter`, `not_topologicalTernarySemigroup_reesQuotient_errataUltrafilter`, `not_isOpenMap_prod3_nonnegReal` |
| [Papers/arxiv_2408_09747.lean](Papers/arxiv_2408_09747/) | Top-level umbrella re-exporting all submodules | `Papers.arxiv_2408_09747` |
