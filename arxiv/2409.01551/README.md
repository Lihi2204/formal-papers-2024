# $\omega$-Well-Filtered Spaces, Revisited (`arXiv:2409.01551v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Hualin Miao, Xiaodong Jia, Ao Shen, and
Qingguo Li, *$\omega$-well-filtered spaces, revisited* (`arXiv:2409.01551v1`), built in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and
reusable leaf modules `PaperLib.Topology.DomainTopology.{OmegaWellFiltered,Skula}` and
`PaperLib.Topology.QuasiMetric.Wilson`.

## Formalization Notes

Verified statement discrepancies found during the formalization of
Hualin Miao, Xiaodong Jia, Ao Shen, and Qingguo Li,
*$\omega$-well-filtered spaces, revisited* (`arXiv:2409.01551v1`, source file
`w-well-filtered-spaces,_revisited.tex`).

### 1. Remark 2.3 — Order of $\mathrm{WD}$ / $\mathrm{WD}_\omega$ inclusions and second-countable collapse

- **Source location**: Section 2.5, Remark 2.3 (`w-well-filtered-spaces,_revisited.tex`, lines
  203–205, `arXiv:2409.01551v1`).
- **Note**: Remark 2.3 states:
  > "In a topological space $X$, all tapered sets are $\mathrm{WD}$ sets, $\mathrm{WD}$ sets are
  > $\mathrm{WD}_\omega$ sets, and $\mathrm{WD}_\omega$ are irreducible sets. If $X$ is second
  > countable, then they all coincide."

  Two claims in this remark do not hold as stated:
  1. **Reversed inclusion between $\mathrm{WD}$-sets and $\mathrm{WD}_\omega$-sets**: Because every
     well-filtered space is $\omega$-well-filtered (not conversely), quantifying over all
     continuous maps into $\omega$-well-filtered spaces is *stronger* than quantifying over all
     continuous maps into well-filtered spaces. Thus every $\mathrm{WD}_\omega$-set is a
     $\mathrm{WD}$-set (`Papers.arxiv_2409_01551.isHDetermined_kfOmega_implies_isHDetermined_kf`),
     while a $\mathrm{WD}$-set (and even a tapered closed set) need not be a
     $\mathrm{WD}_\omega$-set. Indeed, Example 4.1 (`arXiv:2409.01551v1`, Figure 4 vs. Figure 5)
     exhibits $X^{\omega-w} \subsetneq X^w = X^s$.
  2. **Failure of tapered sets to coincide with $\mathrm{WD}$/irreducible sets under second
     countability**: In a second-countable $T_0$ space, $\mathrm{WD}_\omega$-sets,
     $\mathrm{WD}$-sets, and irreducible sets coincide, whereas tapered sets remain strictly
     smaller (as noted in the paper itself on line 331 for $S_1$).
- **Counterexamples in Lean** (`Papers/arxiv_2409_01551/Defs.lean`):
  1. `Papers.arxiv_2409_01551.remark_2_3_wd_not_wdOmega_counterexample` constructs
     `OmegaOneScottSpace` ($[0, \omega_1)$ with the Scott topology), proves it is $T_0$ and
     $\omega$-well-filtered (`isOmegaWellFilteredSpace_omegaOneScottSpace`), and proves that
     `Set.univ` is closed, tapered, and a $\mathrm{WD}$-set, yet not a $\mathrm{WD}_\omega$-set
     (via the identity map into `OmegaOneScottSpace`).
  2. `Papers.arxiv_2409_01551.remark_2_3_secondCountable_irreducible_not_tapered_counterexample`
     shows that in $S_1 = \mathrm{CofiniteTopology}\ \mathbb{N}$ (which is second-countable and
     $T_0$), `Set.univ` is closed, irreducible, $\mathrm{WD}_\omega$, and $\mathrm{WD}$, yet not
     tapered.
- **Sharp amended statements** (`Papers/arxiv_2409_01551/Defs.lean`):
  - Every tapered set is a $\mathrm{WD}$-set (`IsTapered.isHDetermined_kf`), every
    $\mathrm{WD}_\omega$-set is a $\mathrm{WD}$-set
    (`isHDetermined_kfOmega_implies_isHDetermined_kf`), and every $\mathrm{WD}$-set is
    irreducible (`isHDetermined_kf_implies_isIrreducible`).
  - When $X$ is second-countable and $T_0$, $\mathrm{WD}_\omega$-sets, $\mathrm{WD}$-sets, and
    irreducible sets coincide (`isHDetermined_kfOmega_iff_isHDetermined_kf_of_secondCountable`,
    `isHDetermined_kfOmega_iff_isIrreducible`, `isHDetermined_kf_iff_isIrreducible`).

### 2. Corollary 3.7 and Theorem 6.4 — Characterization of $X^d$ in second-countable $T_0$ spaces

- **Source location**: Section 3, Corollary 3.7 (`w-well-filtered-spaces,_revisited.tex`, lines
  331–334) and Section 6, Theorem 6.4 (`w-well-filtered-spaces,_revisited.tex`, lines 682–684),
  `arXiv:2409.01551v1`.
- **Note**: Corollary 3.7 asserts that for every second-countable $T_0$ space $X$,
  $$X^d = \{\downarrow_X x \mid x \in X\} \cup \{A \in \Gamma(X) \mid A = \mathrm{cl}_X(B),\; B \cong S_D\},$$
  and Theorem 6.4 asserts the same equality with $B$ additionally required to be a $\Pi^0_2$-Cauchy
  subset. The reverse inclusion ($\supseteq$) holds, and the right-hand side coincides precisely
  with the closures of directed subsets of $X$
  (`Papers.arxiv_2409_01551.directed_closures_eq_pi0TwoCauchy_withScott_closures`). However, the
  forward inclusion ($\subseteq$) fails in general because $X^d$ is the $d$-closure (closure under
  directed suprema, or equivalently under countable ascending chains in the second-countable
  setting) of $\eta_X^d(X)$ inside $X^s$, and an element of $X^d$ can arise at stage $\ge 2$ as a
  directed supremum of closures of copies of $S_D$ without itself being the closure of any single
  copy of $S_D$.
- **Counterexamples in Lean** (`Papers/arxiv_2409_01551/ForbiddenSubspaces.lean`,
  `Papers/arxiv_2409_01551/QuasiMetricSobriety.lean`):
  - `Papers.arxiv_2409_01551.DoubleColumnSpace` /
    `Papers.arxiv_2409_01551.corollary_3_7_counterexample` (and
    `Papers.arxiv_2409_01551.exists_secondCountable_not_theorem_6_4` with Wilson's compatible
    $T_0$-quasi-metric): let $X = \mathbb{N} \times \mathbb{N}$ endowed with the topology generated by
    the countable basis
    $$B(m_0, n_1, n_0) = \{(m, n) \mid (m = m_0 \land n_1 \le n) \lor (m_0 < m \land n_0 \le n)\},$$
    the countable analogue of Example 4.1. This space is countable, second-countable, and $T_0$
    (hence admits a compatible quasi-metric), with specialization order $(m_1, n_1) \le (m_2, n_2)
    \iff m_1 = m_2 \land n_1 \le n_2$. Every continuous map into a $T_0$ $d$-space has a
    supremum obtained by taking the columnwise suprema $y_m = \sup_n f(m, n)$ (which form an
    ascending sequence $y_0 \le y_1 \le \dots$) and then $\sup_m y_m$, so $\mathrm{Set.univ}$ is
    closed and tapered (`Set.univ ∈ X^d`). Because specialization preserves the first coordinate,
    $\mathrm{Set.univ}$ is neither a point closure nor the closure of any subspace homeomorphic to
    $S_D = (\mathbb{N}, \sigma(\mathbb{N}))$ (every $S_D$-subspace stays inside a single column
    $\{m\} \times \mathbb{N}$, whose closure omits column $m + 1$).
- **Sharp amended statements**:
  - `Papers.arxiv_2409_01551.closed_tapered_superset` and
    `Papers.arxiv_2409_01551.pi0TwoCauchy_withScott_closures_subset_dCompletion`: the inclusion
    $\{\downarrow_X x \mid x \in X\} \cup \{A \in \Gamma(X) \mid A = \mathrm{cl}_X(S),\, S \in
    \Pi^0_2(CX),\, S \cong S_D\} \subseteq X^d$ holds.
  - `Papers.arxiv_2409_01551.directed_closures_eq_pi0TwoCauchy_withScott_closures` and
    `Papers.arxiv_2409_01551.directed_closures_eq_pi0TwoCauchy_withScott_closures_exists`: the
    right-hand side of Corollary 3.7 and Theorem 6.4 coincides with the family of closures of
    directed subsets of $X$.
  - `Papers.arxiv_2409_01551.closed_tapered_eq_sInter_natChain_closed`: in any second-countable
    $T_0$ space $X$, $X^d$ is the smallest collection of closed subsets of $X$ containing all point
    closures $\downarrow_X x$ and closed under $\mathrm{cl}_X\bigl(\bigcup_{n \in \mathbb{N}} F_n\bigr)$
    for monotone sequences $(F_n)_{n \in \mathbb{N}}$ in the collection.

### 3. Formalization Note on Remark 5.3 — Ambient $\omega$-well-filteredness hypothesis

- **Source location**: Section 5, Remark 5.3 (`w-well-filtered-spaces,_revisited.tex`, lines
  624–626, `arXiv:2409.01551v1`), immediately following Theorem 5.2.
- **Note**: Remark 5.3 states that "the strong topology is coarser than the strong$_*$ topology."
  In the context of Theorem 5.2 (where $X$ is $\omega$-well-filtered) and Theorem 5.4 (inside
  the sober space $X^s$), this holds (`Papers.arxiv_2409_01551.strongStarTopology_le_skulaTopology`).
  Without assuming that the ambient $T_0$ space $X$ is $\omega$-well-filtered, the inclusion can
  fail: `Papers.arxiv_2409_01551.exists_t0Space_not_strongStarTopology_le_skulaTopology`
  (`Papers/arxiv_2409_01551/StrongStarTopology.lean`) exhibits a $T_0$ topology on
  $\mathbb{N} \cup \{\infty\}$ where $\mathbb{N}$ is closed (hence Skula-closed) and homeomorphic
  to $S_D \in \mathrm{KF}_\omega(\mathbb{N})$ with $\sup_X \mathbb{N} = \infty \notin \mathbb{N}$,
  so $\mathbb{N}$ is not $\mathrm{strong}_*$-closed.

## Source & Attribution

- **Title**: $\omega$-well-filtered spaces, revisited
- **Authors**: Hualin Miao, Xiaodong Jia, Ao Shen, Qingguo Li
- **Source**: <https://arxiv.org/abs/2409.01551> (`arXiv:2409.01551v1`, 2024-09-02)
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication),
  <http://creativecommons.org/publicdomain/zero/1.0/> (legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The underlying preprint is dedicated to the public domain under
  CC0 1.0 without warranties (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation
  with the original authors is implied.

## Scope

- **Complete coverage**: All formalizable compiled definitions, examples, remarks, lemmas,
  theorems, corollaries, and the open problem resolution from Sections 1–6 of
  `w-well-filtered-spaces,_revisited.tex` are formalized,
  including self-contained proofs of cited domain-topology results (first-countability of
  $X^{\omega-w}$ from Miao–Wang–Li, Wilson's quasi-metrization theorem from Goubault-Larrecq,
  and the countable $T_D$ cofinite-open dichotomy).
- **Discrepancies & repairs**: Verified statement discrepancies in Remark 2.3, Corollary 3.7, and
  Theorem 6.4 (along with the ambient $\omega$-well-filteredness sharpness note on Remark 5.3) are
  documented with compiling Lean counterexamples and sharp repaired characterizations in
  `## Formalization Notes`.

## Module Overview

| Section | Source Items | Lean Module |
|:--- |:--- |:--- |
| Reusable foundations | $\mathrm{KF}_\omega$-sets, $\omega$-well-filtered spaces, tapered sets, Skula topology, $T_D$/perfect spaces, cofinite-open dichotomy, $T_0$-quasi-metrics, Wilson's quasi-metrization & Definition 2.1 (`IsCompletelyQuasiMetrizable`) | `PaperLib.Topology.DomainTopology.{OmegaWellFiltered,Skula}`, `PaperLib.Topology.QuasiMetric.Wilson` |
| Sections 1–2, Example 3.1 | Definition 2.2 (Borel hierarchy $\Sigma^0_\alpha, \Pi^0_\alpha, \Delta^0_\alpha$), Remark 2.3 (inclusions & counterexamples), $X^s, X^w, X^{\omega-w}, X^d$, $S_1$ and $S_D$ | [Defs.lean](Papers/arxiv_2409_01551/Defs.lean) |
| Section 3 | Lemma 3.2, Theorems 3.3–3.4, Corollaries 3.5–3.7 (`DoubleColumnSpace` counterexample & sharp characterization of $X^d$) | [ForbiddenSubspaces.lean](Papers/arxiv_2409_01551/ForbiddenSubspaces.lean) |
| Section 4, Problem 1.1 | Problem 1.1 (Xu's Rudin-space question) and Example 4.1 (`[0, \omega_1) \times \mathbb{N}`) | [RudinCounterexample.lean](Papers/arxiv_2409_01551/RudinCounterexample.lean) |
| Section 5 | Lemma 5.1 (`strongStarTopology`), Theorem 5.2, Remark 5.3 (+ sharpness witness), Theorem 5.4 ($\mathbf{WD}_\omega(X) = \mathrm{cl}_{s_*}(\eta_X^{\omega-w}(X))$) | [StrongStarTopology.lean](Papers/arxiv_2409_01551/StrongStarTopology.lean) |
| Section 6 | Definitions 2.1 & 6.1, Lemma 6.2, Theorems 6.3–6.5, Corollary 6.6 (counterexample & directed-closure repair for Theorem 6.4, quasi-Polish sobriety) | [QuasiMetricSobriety.lean](Papers/arxiv_2409_01551/QuasiMetricSobriety.lean) |
| Paper entry-point module | Re-exports all paper modules | [arxiv-2409.01551.lean](Papers/arxiv_2409_01551/) |
