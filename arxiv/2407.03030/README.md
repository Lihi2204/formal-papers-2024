# Formalization of *An isometric extensor of metrics* (`arXiv:2407.03030v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Yoshito Ishiki's preprint *An isometric extensor
of metrics* (`arXiv:2407.03030v4`), constructing a simultaneous isometric extension operator
$E \colon \mathrm{Met}(A) \to \mathrm{Met}(X)$ for compatible metrics (both bounded and unbounded)
from any closed subset $A$ of an arbitrary metrizable space $X$, together with its unique isometric
extension $\widetilde{E} \colon \mathrm{CPM}(A) \to \mathrm{CPM}(X)$ to continuous pseudometrics.

## Formalization Notes

The notes below record four statement discrepancies and two proof-level formalization notes
encountered while formalizing Yoshito Ishiki, *An isometric extensor of metrics*,
`arXiv:2407.03030v4` (`extmet.tex`), under standard Lean axioms. Each
statement discrepancy is accompanied by a compiling Lean 4 counterexample satisfying the standing
hypotheses of the source statement, together with the amended theorem proved in
`Papers.arxiv_2407_03030`.

---

### 1. Completeness Preservation in Theorem 1.1(4)

- **Source location**: `arXiv:2407.03030v4`, `extmet.tex` lines 905–957 (Theorem 1.1(4),
  lines 941–944) and lines 5662–5937, 5992–6051 (Proposition 4.9 and Proof of Theorem 1.1).
- **Source statement**: For any metrizable space $X$ and closed subset $A \subseteq X$, Theorem 1.1
  asserts the existence of an extensor $E \colon \mathrm{Met}(A) \to \mathrm{Met}(X)$ satisfying,
  among (1)–(4), item (4): $E(\mathrm{Comp}(A)) \subseteq \mathrm{Comp}(X)$.
- **Note**: As noted in `extmet.tex` lines 866–870, $\mathrm{Comp}(X) \neq \emptyset$ if and
  only if $X$ is completely metrizable. A metrizable space $X$ that is not completely metrizable
  can still contain a nonempty closed subset $A$ that is completely metrizable (for instance, an
  infinite closed discrete subset). For such $(X, A)$, $\mathrm{Comp}(A) \neq \emptyset$ whereas
  $\mathrm{Comp}(X) = \emptyset$, so no map $E \colon \mathrm{Met}(A) \to \mathrm{Met}(X)$ can
  satisfy $E(\mathrm{Comp}(A)) \subseteq \mathrm{Comp}(X)$. Correspondingly, Proposition 4.9
  assumes that $X$ is completely metrizable and chooses a complete ambient
  metric $w \in \mathrm{Comp}(X)$ extending $m \in \mathrm{Comp}(A)$ via Bacon's complete-metric
  extension theorem (`extmet.tex` lines 4398–4416).
- **Lean counterexample**: `Papers.arxiv_2407_03030.not_exists_extensor_completeSet_subset_rat_intRange`
  (in `MainTheorem.lean`) takes $X = \mathbb{Q}$ and $A = \mathbb{Z} \subseteq \mathbb{Q}$
  (`ratIntRange`), proving that $\mathbb{Q}$ is metrizable, $A$ is nonempty and closed,
  $\mathrm{Comp}(A)$ is nonempty (`completeSet_ratIntRange_nonempty`), $\mathrm{Comp}(\mathbb{Q}) = \emptyset$
  (`completeSet_rat_eq_empty`, via the Baire category theorem), and no map
  $E \colon \mathrm{Met}(A) \to \mathrm{Met}(\mathbb{Q})$ maps $\mathrm{Comp}(A)$ into
  $\mathrm{Comp}(\mathbb{Q})$.
- **Formalized resolution**: `metricExtensor` and `pseudometricExtensor` are constructed in full
  generality for every `[MetrizableSpace X]` and `(hA : IsClosed A)`, proving Theorem 1.1(1)–(3) and
  the entire continuous-pseudometric / closed-image part unconditionally (`exists_isometric_extensor`),
  while proving $E(\mathrm{Comp}(A)) \subseteq \mathrm{Comp}(X)$ under `[IsCompletelyMetrizableSpace X]`
  (`isComplete_metricExtensor`, `image_metricExtensor_completeSet_subset`, and
  `exists_isometric_extensor_of_isCompletelyMetrizableSpace`).

---

### 2. Class Domain in Proposition 2.12(1)

- **Source location**: `arXiv:2407.03030v4`, `extmet.tex` lines 2851–2888 (Proposition 2.12(1)).
- **Source statement**: After fixing a metrizable space $Z$ and a finite-distance class
  $\mathfrak{C} \in \mathbf{M}_{<\infty}(Z)$ (determining $\mathrm{W}_1(Z) = \mathrm{W}_1^{\mathfrak{C}}(Z)$),
  item (1) writes the domain of $d \mapsto \mathrm{W}_1[d]$ as $\mathrm{Met}(Z) \to \mathrm{Met}(\mathrm{W}_1(Z))$
  and quantifies over all pairs $d, e \in \mathrm{Met}(Z)$.
- **Note**: Because membership $\mu \in \mathrm{W}_1^{\mathfrak{C}}(Z)$ only requires finite
  first moment with respect to metrics in $\mathfrak{C}$ (`extmet.tex` lines 1474–1509), for a
  compatible metric $e \in \mathrm{Met}(Z) \setminus \mathfrak{C}$ the integral defining
  $\mathrm{W}_1[e] (\mu, \delta_p)$ can equal $+\infty$, so $\mathrm{W}_1[e]$ need not define a
  real-valued metric on $\mathrm{W}_1^{\mathfrak{C}}(Z)$. Consistently with Proposition 2.12(2)
  ($d \in \mathfrak{C}$) and Subsection 2.5 `(O2)`–`(O3)` (`extmet.tex` lines 3700–3736), the
  intended domain of $d \mapsto \mathrm{W}_1[d]$ is the fixed class $\mathfrak{C}$.
- **Lean counterexample**: `Papers.arxiv_2407_03030.exists_compatibleMetric_wasserstein1EDist_eq_top_nat`
  (in `WassersteinOsmotic.lean`) takes $Z = \mathbb{N}$ with $\mathfrak{C} = [d_{\mathrm{std}}]$ for
  $d_{\mathrm{std}}(m, n) = |m - n|$, constructs the compatible metric
  $e(m, n) = |2^m - 2^n| \notin \mathfrak{C}$ and the dyadic measure
  $\mu = \sum_{k \ge 0} 2^{-(k+1)} \delta_k \in \mathrm{W}_1^{\mathfrak{C}}(\mathbb{N})$, and proves
  `wasserstein1EDist e μ.1 (wasserstein1Emb ℕ ℭ 0).1 = ⊤`.
- **Formalized resolution**: `edist_wasserstein1CompatibleMetric` and
  `isometry_wasserstein1CompatibleMetric` (in `WassersteinOsmotic.lean`) prove that
  $d \mapsto \mathrm{W}_1[d]$ is an isometric embedding $\mathfrak{C} \to \mathrm{Met}(\mathrm{W}_1^{\mathfrak{C}}(Z))$.

---

### 3. Domain of Pointwise Attainment in Lemma 4.1(3)

- **Source location**: `arXiv:2407.03030v4`, `extmet.tex` lines 4451–4499 (Lemma 4.1).
- **Source statement**: Given a Whitney–Dugundji collection $\mathcal{WD}_s$ for $(X, A, w)$, Lemma
  4.1 asserts the existence of continuous functions $\{\sigma_{O, s} \colon X \to [0, 1]\}_{O \in \mathcal{O}_s}$
  such that (1) $\sigma_{O, s}(X) \subseteq [0, 1]$, (2) $\mathrm{supp}(\sigma_{O, s}) = \mathrm{supp}(\varphi_{O, s})$
  for every $O \in \mathcal{O}_s$, and (3) for every $x \in X$ there exists $O \in \mathcal{O}_s$
  with $\sigma_{O, s}(x) = 1$.
- **Note**: By Definition 3.1 (`extmet.tex` lines 3918–3968), every
  $O \in \mathcal{O}_s$ is a subset of $X \setminus A$ and
  $\mathrm{supp}(\varphi_{O, s}) \subseteq O \subseteq X \setminus A$. Condition (2) therefore
  forces $\sigma_{O, s}(x) = 0$ for every $O \in \mathcal{O}_s$ and every $x \in A$, so condition
  (3) cannot hold at any point $x \in A$ when $A \neq \emptyset$. In the proof of Lemma 4.1
  (`extmet.tex` lines 4485–4497), $\Phi(x) = \sup_{O \in \mathcal{O}_s} \varphi_{O, s}(x) > 0$ is
  defined on $X \setminus A$, and Lemma 4.2 (`extmet.tex` lines 4647–4680) only
  invokes condition (3) at points $x \in X \setminus A$.
- **Lean counterexamples**: `Papers.arxiv_2407_03030.not_exists_supPartition_forall_univ_real_Icc`
  and `Papers.arxiv_2407_03030.exists_wdCollection_real_Icc_counterexample` (in
  `WhitneyDugundji.lean`) exhibit $X = \mathbb{R}$ and $A = [0, 1]$ with a Whitney–Dugundji
  collection, proving that no family $\{\sigma_O\}$ can simultaneously satisfy (2) and
  $\forall x \in \mathbb{R},\, \exists O,\, \sigma_O(x) = 1$.
- **Formalized resolution**: `Papers.arxiv_2407_03030.WDCollection.exists_supPartition` (in
  `WhitneyDugundji.lean`) proves conditions (1) and (2) together with sharp attainment
  $\forall x \in A^{\mathrm{c}},\, \exists O \in \mathcal{O}_s,\, \sigma_{O, s}(x) = 1$.

---

### 4. Ambient vs. Image Boundedness in Lemma 4.4

- **Source location**: `arXiv:2407.03030v4`, `extmet.tex` lines 4839–4895 (Lemma 4.4).
- **Source statement**: After proving $\mathrm{L}\$\mathrm{W}_1[m] (\mathbf{J}(x), \mathbf{J}(y)) \le 4 w(x, y) + 1$
  for $x \in X$ and $y \in A$, the final sentence of Lemma 4.4 (`extmet.tex` lines 4853–4857) states
  that if $w$ is bounded, then $\mathrm{L}\$\mathrm{W}_1[m]$ is bounded.
- **Note**: On the full ambient space $\mathrm{L}\$\mathrm{W}_1(A)$, each stage coordinate
  belongs to $\mathrm{W}_1(A) \times S$, where
  $S = \mathbf{L}_{\mathrm{fin}}^\infty(\coprod_{s \in \mathbb{N}} \mathcal{O}_s \times \{s\})$ is
  an $\mathbb{R}$-vector space of finitely supported functions taking arbitrarily large real values
  whenever $A \neq X$ (so $\mathcal{O}_0 \neq \emptyset$). Consequently,
  $\mathrm{L}\$\mathrm{W}_1[m]$ is unbounded on $\mathrm{L}\$\mathrm{W}_1(A)$ whenever $A \neq X$,
  even when $w$ is bounded. What the estimate in Lemma 4.4 establishes — and what Theorem 1.1(3)
  uses when pulling back along $\mathbf{J}$ — is boundedness on the image
  $\mathbf{J}(X)$.
- **Lean counterexamples**: `Papers.arxiv_2407_03030.not_isBounded_univ_lldwCompatibleMetric_unitInterval`
  and `Papers.arxiv_2407_03030.exists_unitInterval_wdCollection_not_isBounded_univ` (in
  `Stage3JMap.lean`) construct a strong Whitney–Dugundji family for $X = [0, 1]$ and $A = \{0\}$
  with bounded Euclidean metric $w$, proving that `(lldwCompatibleMetric D hm).IsBounded Set.univ` is
  false.
- **Formalized resolution**: `isBounded_range_jMap_of_isBounded_w` and
  `isBounded_range_jMap_of_isBounded_d` (in `Stage3JMap.lean`) prove boundedness of
  $\mathrm{L}\$\mathrm{W}_1[d]$ on `Set.range jMap` whenever $w$ (respectively $d \in \mathfrak{C}$)
  is bounded, yielding `isBounded_extClassMetric` (`EmbeddingJ.lean`) and `isBounded_metricExtensor`
  (`MainTheorem.lean`) even when the chosen ambient extension $w$ is unbounded.

---

### Proof-Level Formalization Notes (Statements Unchanged)

- **Lemma 4.2(3) (`extmet.tex` lines 4606–4628)**: Line 4612 of
  `arXiv:2407.03030v4` has a duplicate typo $\xi_N(y) = \xi_N(y) = 1$. In `WhitneyDugundji.lean`,
  `exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one` proves the conclusion from the single-point
  hypothesis `cutoffXi w A N y = 1` (with the two-point corollary
  `exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one_of_eq_one` immediately following).
- **Proposition 4.7 (`extmet.tex` lines 5363–5578)**: In proving continuity
  of $\mathbf{J}^{-1}$ at $\mathbf{J}(p)$, Case 1 ($p \in X \setminus A$) uses the single-point
  cutoff form $\xi_N(p) = 1$ (avoiding circularly assuming proximity of $z$ to $p$ in $X$ before
  continuity of $\mathbf{J}^{-1}$ is established), and Case 2 ($p \in A$) chooses $\eta > 0$ with
  $2^{N+1} \eta < \min(1, \varepsilon / 2)$ to account for the dyadic weight $2^{-(N+1)}$ at index
  $s = N$. The proposition statement (`isEmbedding_jMap` in `EmbeddingJ.lean`) holds as stated.

## Source & Attribution

- **Title**: *An isometric extensor of metrics*
- **Author(s)**: Yoshito Ishiki
- **Copyright**: Copyright © 2024 Yoshito Ishiki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03030 (`arXiv:2407.03030v4`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open conjecture & questions in Section 5**: Conjecture 5.1, asserting
  that $\mathrm{Met}(D_{\aleph_1})$ is not completely metrizable for a discrete space $D_{\aleph_1}$
  of cardinality $\aleph_1$, is an open conjecture formalized as the `Prop` definition
  `TopologicalSpace.CompatibleMetric.UncountableDiscreteConjecture` in
  `PaperLib/Topology/MetricSpace/CompatibleMetric/HomeomorphInvariance.lean`. Its Section 5 consequence —
  that complete metrizability of $\mathrm{Met}(X)$ implies separability of $X$ for any metrizable
  space $X$ — is proved conditionally in
  `separableSpace_of_isCompletelyMetrizableSpace_compatibleMetric` with
  `(hconj : CompatibleMetric.UncountableDiscreteConjecture.{u})` as an explicit hypothesis.
  Questions 5.2–5.5 in Section 5 are open research questions without theorem claims.
- **Statement discrepancies**: Four minor statement discrepancies in `arXiv:2407.03030v4` (that
  $E(\mathrm{Comp}(A)) \subseteq \mathrm{Comp}(X)$ in Theorem 1.1(4) requires $X$ to be completely
  metrizable when $\mathrm{Comp}(A) \neq \emptyset$, that the $1$-Wasserstein operator in
  Proposition 2.12(1) acts on the fixed finite-distance class $\mathfrak{C}$ rather than all of
  $\mathrm{Met}(Z)$, that Lemma 4.1(3) holds on $X \setminus A$ rather than all of $X$, and that
  Lemma 4.4 bounds $\mathrm{L}\$\mathrm{W}_1[d]$ on $\mathbf{J}(X)$ rather than on all of
  $\mathrm{L}\$\mathrm{W}_1(A)$) are documented with compiling Lean counterexamples and sharp
  amended statements in `## Formalization Notes`.

## Shared Upstream Foundations (`PaperLib/Topology/MetricSpace/CompatibleMetric/`)

- `PaperLib/Topology/MetricSpace/CompatibleMetric/Defs.lean`: canonical `TopologicalSpace.CompatibleMetric X`
  carrier, supremum extended metric `supEDist`, subspace restriction, boundedness, and completeness.
- `PaperLib/Topology/MetricSpace/CompatibleMetric/ContinuousPseudometric.lean`: `boundedSet`, `completeSet`,
  truncation `minConst`, finite-distance equivalence classes `CompatibleMetric.FiniteDistClass X`
  (clopenness, path-connectedness, existence of complete representatives), the complete space
  `TopologicalSpace.ContinuousPseudometric X`, dense isometric inclusion of `CompatibleMetric X`,
  and Hausdorff–Bing–Toruńczyk / Bacon metric extension from closed subsets.
- `PaperLib/Topology/MetricSpace/CompatibleMetric/HomeomorphInvariance.lean`: homeomorphism-induced
  isometries `Homeomorph.compatibleMetricIsometryEquiv`, finite/subsingleton boundary cases, and
  `TopologicalSpace.CompatibleMetric.UncountableDiscreteConjecture`.

## Paper Module Overview (`namespace Papers.arxiv_2407_03030`)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `RadonKantorovich.lean` | $\ell^1$-product compatible metrics (Proposition 2.1), Radon probability measures `RadonProbMeasure Z` on arbitrary metrizable spaces, $\sigma$-compact full-measure supports (Proposition 2.7), subspace measure extensions (Definition 2.1), and Radon couplings. |
| `WassersteinDuality.lean` | $1$-Wasserstein spaces `WassersteinSpace1 Z ℭ` over finite-distance classes, Kantorovich–Rubinstein duality (Theorem 2.2), convex-combination estimates (Lemmas 2.3–2.4), isometric Dirac embedding (Corollary 2.5), and completion invariance (Proposition 2.8). |
| `MeasurableMapSpace.lean` | Borel measurable map spaces and $\mu$-a.e. quotients (`MeasurableMapSpace`), isometric constant embeddings (Proposition 2.13), uniform compact continuity (Lemma 2.14), Bogachev separability and Lusin topology independence (Proposition 2.15), and the dyadic sequence model `DyadicSeqSpace`. |
| `WassersteinOsmotic.lean` | `MetricPlusConst`, McShane–Whitney Lipschitz approximation (Proposition 2.9), Portmanteau-type characterization of $1$-Wasserstein convergence on incomplete spaces (Theorems 2.6 and 2.10, Corollary 2.11), completeness and supremum-isometry (Proposition 2.12), and osmotic constructions (Theorem 2.16). |
| `WhitneyDugundji.lean` | Finite-support supremum spaces `FinSuppLInf`, Whitney–Dugundji collections `WDCollection` (Definition 3.1, Lemma 3.1), strong existence theorem (Theorem 3.2), supremum partitions of unity (Lemma 4.1), and the right-hand partition map `hrMap` (Lemma 4.2). |
| `Stage3JMap.lean` | Stage spaces `wdSupSpace` and `lldwSpace`, the Wasserstein partition map `hlMap` (Lemma 4.3), and the map `jMap` with its boundedness and extension properties (Lemma 4.4, Proposition 4.5). |
| `EmbeddingJ.lean` | Continuity (Lemma 4.6), topological embedding (Proposition 4.7), classwise metric extension `extClassMetric` (Lemma 4.8), completeness preservation, and closedness of `jMap` (Proposition 4.9). |
| `MainTheorem.lean` | Global metric extensor `metricExtensor` and continuous pseudometric extensor `pseudometricExtensor` (Theorem 1.1), closedness of `Set.range (metricExtensor hA)`, counterexample on $X = \mathbb{Q}$ with $A = \mathbb{Z}$, joint witness on $X = \mathbb{R}$ with $A = [0, \infty)$, and conditional separability consequence of Conjecture 5.1. |
