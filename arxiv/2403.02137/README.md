# Are Giants in Random Digraphs `Almost' Local? (`arXiv:2403.02137v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Remco van der Hofstad and Manish Pandey, *"Are giants in random digraphs `almost' local?"*, `arXiv:2403.02137v1` (compiled source: `arxiv_submission_version.tex`, lines 1–1494). All definitions, intermediate lemmas, main theorems, Section 6.2 weak-component and bow-tie results, joint non-vacuity checks, and source-discrepancy counterexamples are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatized pillars.

## Formalization Notes

The notes below record five discrepancies encountered when formalizing the compiled source `arxiv_submission_version.tex` (`arXiv:2403.02137v1`, Remco van der Hofstad & Manish Pandey, *"Are giants in random digraphs `almost' local?"*) in Lean 4 under standard Lean axioms. Every entry below is paired with a compiling counterexample on genuine `Digraph` carriers in [`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean) satisfying all standing and local assumptions of the corresponding theorem, together with the amended theorem proved in the formalization.

---

### 1. Theorem 1.3, Part 2 (`thm: given degree vertices in giant`, lines 375–378 & eq. (4.8) `eq: edges`, line 757)

- **Compiled statement**: Equation (1.13) (`eq: second`, line 377) and Equation (4.8) (`eq: edges`, line 757) state
  $$\frac{|E(\mathscr{C}_{\max})|}{n} = \frac{1}{2n}\sum_{k, l} (k + l) v_1(k, l) \overset{\mathbb{P}}{\longrightarrow} \frac{1}{2}\mathbb{E}_\mu\!\left[(D_o^- + D_o^+)\mathbbm{1}_{\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty\}}\right],$$
  where $v_1(k, l)$ is the number of vertices $v \in \mathscr{C}_{\max}$ whose ambient degrees in $G_n$ satisfy $(d_v^-, d_v^+) = (k, l)$ (line 370).
- **Note**: For an induced subdigraph $\mathscr{C}_{\max} = G_n[V(\mathscr{C}_{\max})]$, internal arcs contribute $2$ to $\sum_{v \in \mathscr{C}_{\max}} (d_v^- + d_v^+)$, whereas boundary arcs entering or leaving $\mathscr{C}_{\max}$ contribute $1$. Consequently, $\frac{1}{2}\sum_{v \in \mathscr{C}_{\max}} (d_v^- + d_v^+)$ equals $|E(\mathscr{C}_{\max})| + \frac{1}{2}\bigl(|\partial^- \mathscr{C}_{\max}| + |\partial^+ \mathscr{C}_{\max}|\bigr)$, which generally exceeds $|E(\mathscr{C}_{\max})|$ even asymptotically.
- **Counterexample ([`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean))**:
  - `erratum_thm13_line757_refutation`: on `hairyCycleDigraph 4` (a directed 2-cycle on $\{0, 1\}$ with pendant out-leaves $0 \to 2$ and $1 \to 3$), $|E(\mathscr{C}_{\max})| = 2 \neq 3 = \frac{1}{2}\sum_{v \in \mathscr{C}_{\max}} (d_v^- + d_v^+)$.
  - `erratum_thm13_part2_refutation`: the deterministic sequence `hairyCycleModel n` satisfies `IsRandomDigraph`, `TendstoFBLocalInProb` to `hairyMixMeasure`, `AlmostLocalGiantCond`, and `UniformIntegrable` for both $D_{o_n}^-$ and $D_{o_n}^+$ (since degrees are bounded by $2$), yet $|E(\mathscr{C}_{\max})| / n \to_{\mathbb{P}} 1/2$ while $\frac{1}{2}\mathbb{E}_\mu[(D_o^- + D_o^+)\mathbbm{1}_{\{|\mathscr{C}_o^-|=|\mathscr{C}_o^+|=\infty\}}] = 3/4$.
- **Repairs**:
  - [`giantHalfDegSum_prop_tendstoInProb`](Papers/arxiv_2403_02137/GiantLocalLimit.lean) proves the limit $\frac{1}{2}\mathbb{E}_\mu[(D_o^- + D_o^+)\mathbbm{1}_{\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty\}}]$ for the half-degree sum $\frac{1}{2n}\sum_{v \in \mathscr{C}_{\max}}(d_v^- + d_v^+)$.
  - [`giantInduceArcCount_prop_tendstoInProb`](Papers/arxiv_2403_02137/GiantLocalLimit.lean) proves the exact internal arc-density limit $|E(\mathscr{C}_{\max})| / n \to_{\mathbb{P}} \mathbb{E}_\mu[D_{\mathscr{C}^+}^+(o)\mathbbm{1}_{\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty\}}]$, where $D_{\mathscr{C}^+}^+(o) = |\{w \in \mathscr{N}^+(o) : |\mathscr{C}_w^+| = \infty\}|$ (`giantOutDegSpace` in [`GiantOutDeg.lean`](Papers/arxiv_2403_02137/GiantOutDeg.lean)).

---

### 2. Theorem 1.4, Part 2 (`thm: local limit of giant scc`, eq. (1.15) `eq: local convergence of complement of giant`, line 390)

- **Compiled statement**: Equation (1.15) (`eq: local convergence of complement of giant`, line 390) writes
  $$\frac{1}{n}\sum_{v \notin \mathscr{C}_{\max}} \mathbbm{1}_{\{B_r^{(G_n)}(v) \cong H_\star\}} \overset{\mathbb{P}}{\longrightarrow} \mu\!\left(|\mathscr{C}_o^-| = |\mathscr{C}_o^+| < \infty,\; B_r^{(G)}(o) \cong H_\star\right).$$
- **Note**: In the complement of $\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| = \infty\}$, at least one directional component is finite ($\{|\mathscr{C}_o^-| < \infty\} \cup \{|\mathscr{C}_o^+| < \infty\}$), not both finite and equal ($\{|\mathscr{C}_o^-| = |\mathscr{C}_o^+| < \infty\}$). Vertices lying in infinite in-only or out-only regions outside $\mathscr{C}_{\max}$ belong to $\{|\mathscr{C}_o^-| = \infty,\, |\mathscr{C}_o^+| < \infty\}$ or $\{|\mathscr{C}_o^-| < \infty,\, |\mathscr{C}_o^+| = \infty\}$, which the literal condition $|\mathscr{C}_o^-| = |\mathscr{C}_o^+| < \infty$ omits.
- **Counterexample ([`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean))**:
  - `erratum_thm14_part2_refutation`: on `hairyCycleModel` (which satisfies all hypotheses of Theorem 1.4) at radius $r = 2$ and $H_\star = B_2(\text{leafRoot})$ (a pendant out-leaf on the infinite bi-infinite spine, having $|\mathscr{C}_o^-| = \infty$ and $|\mathscr{C}_o^+| = 1$), the complement ball proportion `giantComplBallProp` converges in probability to $1/2$, whereas $\mu(|\mathscr{C}_o^-| = |\mathscr{C}_o^+| < \infty,\, B_2^{(G)}(o) \cong H_\star) = 0$.
- **Formalization**: [`giantComplBallProp_tendstoInProb`](Papers/arxiv_2403_02137/GiantSubsetLimit.lean) states the limit with $\{|\mathscr{C}_o^-| < \infty \lor |\mathscr{C}_o^+| < \infty\}$ (`infInOutSetᶜ`), matching the complement deduction on lines 787–791 and Theorem 1.5 (line 400).

---

### 3. Definition 2.2 (`def: Metric Space on Marked rooted graphs`, lines 489–500) & Remark 2.1 (lines 501–504)

- **Compiled statement**: Definition 2.2 defines $d_{\mathscr{G}_\star}((G_1, o_1), (G_2, o_2)) = 1 / (R^\star + 1)$ where $R^\star = \sup\{r \ge 0 : B_r^{(G_1)}(o_1) \cong B_r^{(G_2)}(o_2)\}$ over the space $\mathscr{G}_\star$ of *all* rooted digraphs, and Remark 2.1 states that $d_{\mathscr{G}_\star}$ defines a metric on isomorphism classes of rooted digraphs.
- **Note**: On unrestricted rooted digraphs, $d_{\mathscr{G}_\star}((G_1, o_1), (G_2, o_2)) = 0$ (all finite-radius forward-backward balls pointed-isomorphic) does not imply $(G_1, o_1) \cong (G_2, o_2)$ unless both forward-backward connectedness (`IsFBConnected`) and ball-finiteness (`IsBallFinite`) are imposed:
  1. Without connectedness, vertices unreachable from the root are invisible to all balls $B_r(o)$.
  2. Even among forward-backward connected rooted digraphs, infinitely branching roots allow every $r$-ball to be isomorphic while global rooted digraphs differ.
- **Counterexamples ([`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean))**:
  - `erratum_metric_disconnected_counterexample`: `(⊥ : Digraph (Fin 1), 0)` and `(⊥ : Digraph (Fin 2), 0)` have pointed-isomorphic $r$-balls for all $r \ge 1$ ($d_{\mathscr{G}_\star} = 0$) yet are not pointed-isomorphic.
  - `erratum_metric_connected_nonBallFinite_counterexample`: `hairyRayD₁` (root `none` with finite directed chains of lengths $k = 0, 1, 2, \dots$) and `hairyRayD₂` (`hairyRayD₁` together with one additional infinite forward ray) are both forward-backward connected (`IsFBConnected`) and have pointed-isomorphic $r$-balls for all $r \ge 1$, yet are not globally pointed-isomorphic because only `hairyRayD₂` contains an infinite forward ray.
- **Formalization**: [`RootedDigraphSpace`](Papers/arxiv_2403_02137/RootedCountable.lean) restricts to ball-finite, forward-backward connected rooted digraphs modulo pointed isomorphism, where König compactness ([`exists_pointedDigraphIso_of_forall_fbBall_iso`](Papers/arxiv_2403_02137/BallFiniteness.lean)) yields identity of indiscernibles and [`instPolishSpaceRootedDigraphSpace`](Papers/arxiv_2403_02137/LocalMetric.lean) constructs the complete separable ultrametric space.

---

### 4. Theorem 1.2 (`thm: strong giant is local`) Necessity Proof (line 665)

- **Compiled statement**: Assuming $\limsup_{k\to\infty}\limsup_{n\to\infty} n^{-2}\mathbb{E}[N_n^k] = \kappa > 0$ (eq. `eq: giant condition failure`, line 661), line 665 asserts the existence of a subsequence $(n_l)_{l\ge 1}$ such that
  $$\lim_{l\to\infty} \limsup_{k\to\infty} \frac{1}{n_l^2}\mathbb{E}[N_{n_l}^k] = \kappa.$$
- **Note**: On any finite digraph $G_n$ with $|V(G_n)| = n$, every vertex satisfies $|\mathscr{C}_v^-| \le n$, so $N_n^k = 0$ deterministically whenever $k > n$. Hence for every fixed $n_l$, $\limsup_{k\to\infty} n_l^{-2}\mathbb{E}[N_{n_l}^k] = 0$, and the iterated limit at line 665 equals $0$ rather than $\kappa > 0$.
- **Counterexample ([`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean))**:
  - `erratum_thm12_necessity_limsup_zero`: proves for every random digraph sequence $G_n$ on `Fin n` and every subsequence $\varphi(l)$ that `largePairCount (G n ω) k = 0` for all $k > n$ and therefore $\lim_{l\to\infty}\limsup_{k\to\infty} \varphi(l)^{-2}\mathbb{E}[N_{\varphi(l)}^k] = 0$.
- **Formalization**: [`almostLocalGiantCond_of_maxSCCSize_tendstoInProb`](Papers/arxiv_2403_02137/StrongGiant.lean) extracts a strictly increasing diagonal subsequence $(n_l)_{l\ge 1}$ with $n_l^{-2}\mathbb{E}[N_{n_l}^l] > \kappa/2$ and applies antitonicity in $k$ ($N_{n_l}^k \ge N_{n_l}^l$ for $k \le l$) to obtain $n_l^{-2}\mathbb{E}[N_{n_l}^k] > \kappa/2$ for all $l \ge k$, yielding $\limsup_{l\to\infty} n_l^{-2}\mathbb{E}[|\mathscr{C}_{\max}|^2] \le \zeta^2 - \kappa/2 < \zeta^2$.

---

### 5. Definition 5.1 (`def: Strongly isolated vertices`, line 915) & Lemma 5.1 (`lem: Upper bound strongly isolated vertices`, line 939)

- **Compiled statement**: Definition 5.1 (line 915) sets $\alpha_1(n) = |V_1(G)|$, while Lemma 5.1 (line 934) states $\mathbb{P}(\alpha_1(n) \le 1 - \zeta + \varepsilon) \to 1$ and its proof (line 939) asserts $\alpha_1(n) \le n - |\mathscr{C}_{\max}|$ because vertices in $\mathscr{C}_{\max}$ cannot be strongly isolated.
- **Note**:
  1. Line 915 omits the $1/n$ normalization in $\alpha_1(n)$ (unlike Lemma 5.1, eq. (5.23) `eq: bounds no. scc` on line 1160, and the adjacent comment).
  2. When $|\mathscr{C}_{\max}| = 1$, every vertex of $G$ is strongly isolated, so $|V_1(G)| = n > n - 1 = n - |\mathscr{C}_{\max}|$ (and $|V_1(G)| / n = 1 > 1 - |\mathscr{C}_{\max}| / n$).
- **Counterexamples ([`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean))**:
  - `erratum_isolated_upper_bound_counterexample`: for every $n \ge 1$, `(⊥ : Digraph (Fin n))` has `maxSCCSize = 1` and `stronglyIsolatedCount = n > n - 1`, `stronglyIsolatedProp = 1 > 1 - 1 / n`.
  - `erratum_isolated_seq_counterexample`: the constant sequence $G_n = (\perp : \mathrm{Digraph}(\mathrm{Fin}\ n))$ satisfies all hypotheses of Lemma 5.1 (`IsRandomDigraph`, `TendstoFBLocalInProb`, `AlmostLocalGiantCond`) while violating $|V_1(G_n)| \le n - |\mathscr{C}_{\max}|$ for every $n \ge 1$.
- **Repairs**: [`stronglyIsolatedCount_le_card_sub_maxSCCSize_add_one`](Papers/arxiv_2403_02137/PairAndWeakCounts.lean) proves $|V_1(D)| \le |V| - |\mathscr{C}_{\max}| + 1$ unconditionally on nonempty finite digraphs (with `stronglyIsolatedCount_le_card_sub_maxSCCSize` recovering $|V_1(D)| \le |V| - |\mathscr{C}_{\max}|$ when $2 \le |\mathscr{C}_{\max}|$), and [`stronglyIsolatedProp_prob_ge_add_tendsto_zero`](Papers/arxiv_2403_02137/ComponentCount.lean) proves the asymptotic upper bound for the normalized proportion $\alpha_1(n) = |V_1(G_n)| / n$.

## Source & Attribution

- **Title**: *Are giants in random digraphs `almost' local?*
- **Author(s)**: Remco van der Hofstad, Manish Pandey
- **Copyright**: Copyright © 2024 Remco van der Hofstad, Manish Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02137 (`arXiv:2403.02137`); DOI: https://doi.org/10.1214/25-ECP694; Electron. Commun. Probab. 30: 1-13 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target version**: `arXiv:2403.02137v1` (`arxiv_submission_version.tex`, excluding `%`-commented text and `\begin{comment}...\end{comment}` blocks that do not appear in the compiled article).
- **Scope notes**:
  - The formalization repairs five minor discrepancies in the compiled article (detailed with compiling counterexamples in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean)).
  - Remark 1.4 (`Applications of Theorem 1.2`, lines 354–358) briefly remarks on future applications to the directed configuration model and directed Erdős–Rényi digraph without proofs ("We do not provide more details"); Section 6.1 poses open problems without claiming theorems. Both are faithfully reflected as non-theorem remarks / deductions.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv-2403.02137.lean`](Papers/arxiv_2403_02137/) | Public root umbrella exporting all 18 modules of `Papers.arxiv_2403_02137` |
| [`Defs.lean`](Papers/arxiv_2403_02137/Defs.lean) | Induced subdigraphs, SCCs (`Digraph.SCC`), in-/out-components, $K_n$ reciprocal identity, $\lvert\mathscr{C}_{\max}\rvert$, $\lvert\mathscr{C}_{(2)}\rvert$ |
| [`PairAndWeakCounts.lean`](Papers/arxiv_2403_02137/PairAndWeakCounts.lean) | $Z_{\ge k}$, $N_n^k$, $N_n^k(2)$, Lemma 3.2, strongly isolated vertices ($V_1(G)$), Figure 1 witness, GKM weak components |
| [`BallAndLocality.lean`](Papers/arxiv_2403_02137/BallAndLocality.lean) | Rooted digraphs (`RootedDigraph`), pointed isomorphisms, forward-backward & directional neighborhoods/boundaries, distance localization |
| [`LocalityInvariants.lean`](Papers/arxiv_2403_02137/LocalityInvariants.lean) | Ball-locality of component thresholds, small SCCs, vertex degrees, boundaries, and strong isolation (Lemma 5.2 core) |
| [`BallFiniteness.lean`](Papers/arxiv_2403_02137/BallFiniteness.lean) | `IsBallFinite`, `IsFBConnected`, reachable subdigraph `fbReachDigraph`, König compactness uniqueness |
| [`RootedCountable.lean`](Papers/arxiv_2403_02137/RootedCountable.lean) | `RootedDigraphSpace` quotient, `ballClass`, lifted observables, `IsAcyclicSpace`, countability of finite classes |
| [`LocalMetric.lean`](Papers/arxiv_2403_02137/LocalMetric.lean) | Agreement radius $R^\star$, ultrametric `MetricSpace`, `CompleteSpace`, `SeparableSpace`, `PolishSpace`, `BorelSpace` |
| [`LocalConvergence.lean`](Papers/arxiv_2403_02137/LocalConvergence.lean) | `TendstoInProb`, `IsRandomDigraph`, `TendstoFBLocalInProb`, `TendstoFBLocalWeak`, $\zeta$, $o_{k,\mathbb{P}}$, `AlmostLocalGiantCond`, `IsLocallyTreeLike` |
| [`StrongGiant.lean`](Papers/arxiv_2403_02137/StrongGiant.lean) | Theorem 1.1 upper bound, Lemma 3.1 cluster-square sum, Theorem 1.2 characterization & $\lvert\mathscr{C}_{(2)}\rvert/n \to_{\mathbb{P}} 0$, Remark 1.5 |
| [`ComponentCount.lean`](Papers/arxiv_2403_02137/ComponentCount.lean) | Theorem 1.5 general SCC limit, Lemma 5.1 asymptotic bound, Lemma 5.2 & Theorem 1.6 locally tree-like limits, $\zeta' \le \zeta$, $\lvert\mathscr{C}_{\max}^+\rvert/n$ bound |
| [`UniformRootUI.lean`](Papers/arxiv_2403_02137/UniformRootUI.lean) | Canonical uniform-root product law (`rootLaw`), $D_{o_n}^-$, $D_{o_n}^+$, `UniformIntegrable` tail and limit-integrability lemmas |
| [`GiantSubsetLimit.lean`](Papers/arxiv_2403_02137/GiantSubsetLimit.lean) | General giant observable transfer, uniqueness of $\mathscr{C}_{\max}$, Theorem 1.4 (`giantBallProp`, `giantComplBallProp`) |
| [`GiantOutDeg.lean`](Papers/arxiv_2403_02137/GiantOutDeg.lean) | Giant-restricted out-degree $D_{\mathscr{C}^+}^+(o)$, finite-radius approximations, internal-arc bounds |
| [`GiantLocalLimit.lean`](Papers/arxiv_2403_02137/GiantLocalLimit.lean) | Theorem 1.3: giant degree proportions $v_1(l,m)/n$, half-degree sum limit, exact internal arc density $\lvert E(\mathscr{C}_{\max})\rvert/n$ |
| [`HairyLineAndCycle.lean`](Papers/arxiv_2403_02137/HairyLineAndCycle.lean) | Acyclic hairy-line limit measure `hairyMixMeasure` ($\zeta' = 0 < 1/2 = \zeta$) and finite `hairyCycleDigraph` invariants |
| [`HairyCycleExample.lean`](Papers/arxiv_2403_02137/HairyCycleExample.lean) | Proof that `hairyCycleModel` satisfies all hypotheses of Theorems 1.2, 1.3, 1.4, 1.5, and 1.6 jointly |
| [`WeakAndGiantExamples.lean`](Papers/arxiv_2403_02137/WeakAndGiantExamples.lean) | Eq. (1.5) (`TendstoFBLocalWeak`), Section 6.2 bow-tie identity (Figure 2), $\lvert\mathscr{C}_{\max}^-\rvert/n$ bound, $\max\mathrm{SCC} \le \max\mathrm{WCC}$, joint non-vacuity |
| [`ErrataWitnesses.lean`](Papers/arxiv_2403_02137/ErrataWitnesses.lean) | Compiling genuine-carrier counterexamples for all five discrepancies in `## Formalization Notes` |

## Main Source Mapping

- **Section 1.3.1 (Strong giant is 'almost' local)**:
  - Theorem 1.1 (`thm: Upper bound strong giant`): `maxSCCSize_prop_prob_ge_add_tendsto_zero`
  - Lemma 3.1 (`lem: sum of squares cluster sizes`): `largeClusterSqSum_isLittleOInProbK_sub`
  - Theorem 1.2 (`thm: strong giant is local`) & Remark 1.5 / Lemma 3.2: `strongGiant_iff_almostLocalGiantCond`, `secondSCCSize_prop_tendstoInProb_zero_of_almostLocalGiantCond`, `strongGiant_iff_oneWayAlmostLocalGiantCond`
  - Remark 1.2 (`rem-limiting-giant`): `sccInfProb_le_survivalProb`, `hairyCycle_strongGiant_limit`
- **Section 1.3.2 (Local limit of the giant)**:
  - Theorem 1.3 (`thm: given degree vertices in giant`): `giantDegCount_prop_tendstoInProb`, `giantHalfDegSum_prop_tendstoInProb`, `giantInduceArcCount_prop_tendstoInProb`
  - Theorem 1.4 (`thm: local limit of giant scc`): `giantBallProp_tendstoInProb`, `giantComplBallProp_tendstoInProb`
- **Section 1.3.3 & Section 5 (Number of strongly connected components)**:
  - Theorem 1.5 (`thm: limiting number of scc`): `sccCount_prop_tendstoInProb`
  - Definition 1.7, Theorem 1.6 (`thm: Number of scc in locally tree-like graph`) & Lemma 5.2: `IsLocallyTreeLike`, `sccCount_prop_tendstoInProb_of_isLocallyTreeLike`, `stronglyIsolatedProp_tendstoInProb_of_isLocallyTreeLike`
  - Lemma 5.1 & Remarks 1.7–1.8: `stronglyIsolatedCount_le_card_sub_maxSCCSize_add_one`, `stronglyIsolatedProp_prob_ge_add_tendsto_zero`, `sccCount_prop_prob_ge_add_tendsto_zero`, `integral_sccRecipSpace_eq_one_sub_survivalProb_of_isAcyclic`
- **Section 2 & Section 6.2 (Local topology and weak components)**:
  - Eq. (1.5)–(1.6), Definition 2.1, Definition 2.2 / Remark 2.1, Definition 2.3: `TendstoFBLocalWeak.tendsto_prob_uniformRoot_ballClass`, `RootedDigraph`, `instPolishSpaceRootedDigraphSpace`, `exists_pointedDigraphIso_of_forall_fbBall_iso`, `TendstoFBLocalInProb`
  - Section 6.2 (weak components & bow-tie): `exists_acyclic_linear_in_out_unit_scc`, `bowtie_maxSCC_eq_inter`, `outCompMaxSCC_limit_le_inCompInfProb`, `inCompMaxSCC_limit_le_outCompInfProb`, `maxSCCSize_le_maxWCCSize`, `gkm_collapse_fin_three`
