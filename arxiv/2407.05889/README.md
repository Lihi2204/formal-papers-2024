# Dirac's Theorem for Graphs of Bounded Bandwidth (`arXiv:2407.05889`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of:

- **Title**: *Dirac's theorem for graphs of bounded bandwidth*
- **Authors**: Alberto Espuny Díaz, Pranshu Gupta, Domenico Mergoni Cecchelli, Olaf Parczyk, and Amedeo Sgueglia
- **Publication**: *The Electronic Journal of Combinatorics* (2026), DOI `10.37236/13474`
- **Source**: `main.tex` (`arXiv:2407.05889v1`)

---

## Formalization Notes

Two small-parameter boundary edge cases in `main.tex`
(*Dirac's theorem for graphs of bounded bandwidth*, Alberto Espuny Díaz, Pranshu Gupta,
Domenico Mergoni Cecchelli, Olaf Parczyk, and Amedeo Sgueglia) require minor clarification for
full machine-checked precision. Both are documented below with (1) exact source location,
(2) mathematical explanation, (3) compiling Lean 4 boundary witnesses satisfying all remaining
original hypotheses, and (4) sharp formalized theorems.

---

### 1. Rootedness *"at its two vertices of degree $k$"* in Theorem 3 fails for $\ell + 2 \le n \le k + 1$ (Section 1, Theorem 3, lines 85–88)

1. **Source location**: `main.tex`, Section 1, Theorem 3 (lines 85–88):
   > Let $n$, $k$ and $\ell$ be integers with $k \ge \ell \ge 1$ and $n \ge \ell + 2$. Any $n$-vertex
   > graph $G$ with $\delta_{\mathrm{e}}^k(G) \ge k + \ell$ contains a spanning subdivision of
   > $K_{2,\ell}$ rooted at its two vertices of degree $k$.
2. **Mathematical explanation**: The hypotheses $k \ge \ell \ge 1$ and $n \ge \ell + 2$ permit
   the regime $\ell + 2 \le n \le k + 1$, in which an $n$-vertex graph $G$ with
   $\delta_{\mathrm{e}}^k(G) \ge k + \ell$ need not have *two* vertices of degree $k$ (in fact,
   every vertex of $P_n^k$ has degree $\le n - 1 \le k < k + \ell$, forcing $G \cong P_n^k$):
   - When $\ell + 2 \le n \le k$ (minimal concrete witness $(n, k, \ell) = (3, 3, 1)$), $P_n^k$
     is complete $K_n$, so every vertex has degree $n - 1 < k$ and there are **zero** vertices of
     degree $k$.
   - When $n = k + 1$ with $\ell + 1 \le k$ (minimal concrete witness $(n, k, \ell) = (3, 2, 1)$),
     $P_{k+1}^k$ is complete $K_{k+1}$, so **all $k + 1 \ge 3$** vertices have degree $k$; hence
     no pair $\{u, v\}$ equals $\{w \in V(G) : \deg_G(w) = k\}$.
   Nevertheless, whenever $n \ge \ell + 2$ and $k \ge \ell \ge 1$, the endpoint pair $\{v_1, v_n\}$
   under any witnessing bandwidth-$k$ ordering hosts a rooted spanning subdivision of $K_{2,\ell}$,
   and once $n \ge k + 2$, the vertices of degree $k$ are uniquely $v_1$ and $v_n$.
3. **Compiling Lean boundary witnesses** (`Papers/arxiv_2407_05889/MainTheorems.lean`):
   - `Papers.arxiv_2407_05889.ncard_neighborSet_graphPower_pathGraph_ne_of_le` (`ℓ + 2 ≤ n ≤ k`: zero vertices of degree `k`)
   - `Papers.arxiv_2407_05889.erratum_one_concrete_disproof_three_three_one` (`(n, k, ℓ) = (3, 3, 1)` concrete witness)
   - `Papers.arxiv_2407_05889.ncard_neighborSet_graphPower_pathGraph_all_eq_of_succ` (`n = k + 1`, `ℓ + 1 ≤ k`: all `k + 1 ≥ 3` vertices have degree `k`)
   - `Papers.arxiv_2407_05889.erratum_one_concrete_disproof_three_two_one` (`(n, k, ℓ) = (3, 2, 1)` concrete witness)
4. **Sharp formalized theorems** (`Papers/arxiv_2407_05889/MainTheorems.lean`):
   - **Full source range** ($1 \le \ell \le k$, $n \ge \ell + 2$, existential endpoints):
     - `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_fin_of_hasEffectiveMinDegree`
     - `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree`
     - `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_of_le_bandwidthEffectiveMinDegree`
     - `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_fin_of_hasBandwidthEffectiveMinDegree`
   - **Unique degree-$k$ endpoints** ($n \ge k + 2$):
     - `Papers.arxiv_2407_05889.exists_deg_eq_isRootedKTwoLSpanningSubdivision`
     - `Papers.arxiv_2407_05889.exists_deg_eq_isRootedKTwoLSpanningSubdivision_of_le`

---

### 2. Claim *"only two vertices of degree $k$, which are $v_1$ and $v_n$"* in Example 4 fails for $\ell = 1$ (Section 1, Example 4, line 100)

1. **Source location**: `main.tex`, Section 1, Example 4 (lines 93–103), specifically line 100:
   > Let $k \ge \ell \ge 1$ and $n \ge 2k + \ell + 1$ ... Moreover, clearly there are only two
   > vertices of degree $k$, which are $v_1$ and $v_n$.
2. **Mathematical explanation**: In the construction $G = G_1 \cup G_2$ with
   $G_1 = (v_1 \dots v_{k+\ell})^k$ and $G_2 = (v_{k+2} \dots v_n)^k$, vertices
   $v_1, \dots, v_k$ have degree $\deg_{G_1}(v_i) = (i - 1) + \min\{k + \ell - i, k\}$ in $G_1$
   (and zero neighbors in $G_2$). When $\ell = 1$ (so $k \ge 1$ and $n \ge 2k + 2$), $G_1$ is the
   complete graph $K_{k+1}$ on $\{v_1, \dots, v_{k+1}\}$ disconnected from
   $G_2 = P_{n-k-1}^k$ on $\{v_{k+2}, \dots, v_n\}$. Therefore **every** vertex in
   $\{v_1, v_2, \dots, v_{k+1}\} \cup \{v_n\}$—a total of $k + 2 \ge 3$ vertices, including $v_2$
   (index `1` in `Fin n`)—has degree $k$, so uniqueness does not hold at $\ell = 1$. Uniqueness
   $\deg_G(v) = k \iff v \in \{v_1, v_n\}$ holds precisely for $\ell \ge 2$, while every remaining
   property of Example 4 ($\mathrm{bw}(G) \le k$,
   $\delta_{\mathrm{e}}^k(G) = k + \ell - 1$, and Menger obstruction to rooted $K_{2,\ell}$
   subdivisions at $\{v_1, v_n\}$) holds for all $\ell \ge 1$.
3. **Compiling Lean boundary witness** (`Papers/arxiv_2407_05889/Constructions.lean`):
   - `Papers.arxiv_2407_05889.exists_nonEndpoint_degree_eq_extremalConstructionGraph_one` (for `ℓ = 1`, `1 ≤ k`, `2 * k + 2 ≤ n`, vertex `1` satisfies `1 ≠ 0`, `1 ≠ n - 1`, and `deg(1) = k`)
4. **Sharp formalized theorems** (`Papers/arxiv_2407_05889/Constructions.lean`, `Papers/arxiv_2407_05889/MainTheorems.lean`):
   - `Papers.arxiv_2407_05889.ncard_neighborSet_extremalConstructionGraph_eq_iff` (`2 ≤ ℓ`, `ℓ ≤ k`, `2 * k + ℓ + 1 ≤ n`: uniqueness `deg(v) = k ↔ v = 0 ∨ v = n - 1`)
   - `Papers.arxiv_2407_05889.extremalConstructionGraph_effectiveMinDegree_eq`
   - `Papers.arxiv_2407_05889.extremalConstructionGraph_bandwidthEffectiveMinDegree_eq`
   - `Papers.arxiv_2407_05889.not_isRootedKTwoLSpanningSubdivision_extremalConstructionGraph`
   - `Papers.arxiv_2407_05889.general_optimality_extremalConstructionGraph`
   - `Papers.arxiv_2407_05889.cycle_optimality_extremalConstructionGraph`

---

### Technical Boundary & Proof-Remark Notes

The following four informal remarks in `main.tex` do not affect any theorem statement (each
formalized theorem statement holds unconditionally under its stated hypotheses), but exhibit fine
boundary structure that is explicitly analyzed and formalized in Lean:

1. **Pósa degree-sequence remark (`main.tex:73`)**: Line 73 remarks that for
   $2k + 1 \le n \le 2k + 4$, Theorem 2 holds via Pósa's criterion. This holds
   unconditionally for all $k \ge 4$ (`Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree_posa`),
   whereas for $k \in \{2, 3\}$ the host graph $P_n^k$ itself violates Pósa's condition at
   $(n, k) \in \{(6, 2), (7, 2), (8, 2), (10, 3)\}$ (`Papers.arxiv_2407_05889.graphPower_pathGraph_fails_posa_counterexamples`).
   Theorem 2 itself remains unconditionally true for all $k \ge 2$ and $n \ge 4$.
2. **Degree comparison threshold (`main.tex:116`)**: Line 116 compares Theorem 3 and
   Theorem 5 under $n \ge k + \ell - 1$. In fact,
   $\deg(v_i) = k + i - 1$ for $i \in [\ell]$ and the Theorem 5 inequality require
   $n \ge k + \ell$ (failing at $(n, k, \ell) = (5, 4, 2)$), and $\deg(v_i) \ge k + \ell$ on
   $i \in [k] \setminus [\ell]$ requires $n \ge k + \ell + 1$ (failing at $(n, k, \ell) = (6, 4, 2)$),
   as proved in `Papers.arxiv_2407_05889.hasEffectiveMinDegree_degree_comparison` and the two boundary
   witnesses in `Papers/arxiv_2407_05889/MainTheorems.lean`.
3. **1D RGG proof-sketch note (`main.tex:134`)**: Line 134 states as a corollary of Theorems 2
   and 3 that a.a.s.\ every $H \subseteq G(n, r)$ with
   $\delta_{\mathrm{e}}^{G(n,r)}(H) \ge (1 + \varepsilon)nr$ contains a spanning $K_{2,\ell}$-subdivision
   (and Hamilton cycle for $\ell = 2$). While a direct appeal to $P_n^{k_1} \subseteq G \subseteq P_n^{k_2}$
   alone could only yield $\delta_{\mathrm{e}}^{k_2}(H) \ge k_2 + 2$ away from $[0, r] \cup [1 - r, 1]$
   (since boundary vertices in $G(n, r)$ have degree near $nr < k_2$), boundary vertices actually
   retain all of their $G(n, r)$-neighbors in $H$, so the stated theorem itself is unconditionally
   true and is proved completely in `Papers.arxiv_2407_05889.rgg_local_resilience_subdivision_aas` and
   `Papers.arxiv_2407_05889.rgg_local_resilience_isHamiltonian_aas`.
4. **Pointwise implication Conjecture 6 vs Theorem 2 (`main.tex:245`)**: On
   $n \ge 1$, the pointwise hypothesis implication
   $\delta_{\mathrm{e}}^k(G) \ge k + 2 \implies \forall v,\; 2\deg_G(v) \ge \deg_{P_n^k}(v) + 4$
   holds iff $n \ge 5$ and $k \ge 4$ (`Papers.arxiv_2407_05889.hasEffectiveMinDegree_imp_halfDegree_iff`),
   while the global implication from Conjecture 6 to Theorem 2
   (`Papers.arxiv_2407_05889.thm_cycle_of_pathPowerHalfDegreeConjecture`) holds for all $n \ge 4$, $k \ge 2$
   (using Theorem 2 on $n = 4$ and $k \le 3$).

## Source & Attribution

- **Title**: *Dirac's theorem for graphs of bounded bandwidth*
- **Author(s)**: Alberto Espuny Díaz, Pranshu Gupta, Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia
- **Copyright**: Copyright © 2024 Alberto Espuny Díaz, Pranshu Gupta, Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05889v1 (`arXiv:2407.05889v1`, submitted 2024-07-08, updated 2026-02-17); DOI: https://doi.org/10.37236/13474
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open conjectures**: Conjectures discussed or related in the paper are formulated as `Prop` predicates rather than axioms:
  - `SimpleGraph.CyclePowerHamiltonianConjecture` (Conjecture 1, Espuny Díaz–Lichev–Wesolek Conjecture 1.13) and `SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture` (Conjecture 6) are defined canonically in `PaperLib.Combinatorics.SimpleGraph.Bandwidth.Conjectures`.
  - `Papers.arxiv_2407_05889.MirroredDegSeqConjecture` (`main.tex:248`) is defined in `Papers/arxiv_2407_05889/MainTheorems.lean`.
  - All conditional results (`Papers.arxiv_2407_05889.thm_cycle_of_pathPowerHalfDegreeConjecture`, `Papers.arxiv_2407_05889.rgg_local_resilience_half_plus_eps_of_pathPowerHalfDegreeConjecture`, `Papers.arxiv_2407_05889.mirroredDegSeqConjecture_imp_pathPowerHalfDegree`, and `Papers.arxiv_2407_05889.mirroredDegSeqConjecture_imp_cyclePower_add_two`) take the respective conjecture explicitly as a `Prop` hypothesis under standard Lean axioms.

---

## Architecture & Module Summary

### Layer 3 — `PaperLib.Combinatorics.SimpleGraph.Bandwidth` (`2,142` LOC)

| Module | LOC | Scope |
|:--- | ---: |:--- |
| `PaperLib/Combinatorics/SimpleGraph/Bandwidth.lean` | 43 | Umbrella re-export |
| `PaperLib/Combinatorics/SimpleGraph/Bandwidth/DistancePowers.lean` | 280 | Distances on `cycleGraph n`, adjacency & degrees in `(pathGraph n).graphPower k` and `(cycleGraph n).graphPower k` |
| `PaperLib/Combinatorics/SimpleGraph/Bandwidth/Basic.lean` | 626 | `HasBandwidthLe`, `bandwidth`, `HasEffectiveMinDegree`, `effectiveMinDegree`, `HasBandwidthEffectiveMinDegree`, `bandwidthEffectiveMinDegree` (in `ℕ∞`), basic API & witnesses |
| `PaperLib/Combinatorics/SimpleGraph/Bandwidth/SpanningSubdivision.lean` | 878 | `IsSpanningTopologicalMinorModel`, `IsSpanningTopologicalMinor`, `IsRootedKTwoLSpanningSubdivision`, Hamilton path (`ℓ = 1`) / cycle (`ℓ = 2`) bridges, Menger obstruction, path-splitting constructor |
| `PaperLib/Combinatorics/SimpleGraph/Bandwidth/Conjectures.lean` | 315 | Canonical Layer 3 open conjecture predicates (Conjecture 1, Conjecture 6), universe-polymorphic `Fintype` characterizations, unconditional Dirac base cases & witnesses |

Stacks-Project-style outline: `PaperLib/Combinatorics/SimpleGraph/Bandwidth` (registered in `PaperLib/Combinatorics/`).

### Layer 4 — `Papers.arxiv_2407_05889`

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2407_05889.lean` | Umbrella module exporting all paper modules |
| `Papers/arxiv_2407_05889/GreedyState.lean` | `HasLeftUmbrella`, `GreedyState`, `greedyStarts`, `greedyStep`, `greedyStateSeq`, `greedyRun`, termination, and frozen-path invariants (Algorithm 1) |
| `Papers/arxiv_2407_05889/GreedyAlgorithm.lean` | Crash-freeness (Claim 7), gap-filling (Claim 8), and degree-sequence theorem (Theorem 5) |
| `Papers/arxiv_2407_05889/Constructions.lean` | `extremalConstructionGraph` (Example 4, Note #2 witness & refinement), `degSeqSharpnessGraph` (`main.tex:117`), and strictness / incomparability witnesses |
| `Papers/arxiv_2407_05889/MainTheorems.lean` | Theorem 3 (Note #1 witnesses & refinements), Theorem 2 + Dirac/Pósa/`n = 3`/optimality remarks, comparisons, Conjecture 6 & mirrored remark, and joint non-vacuity |
| `Papers/arxiv_2407_05889/RandomGeometricGraphConcentration.lean` | Sorted 1D geometry (`HasLeftUmbrella`), interval-grid criteria, Chernoff grid bounds, and path-power sandwich concentration (`main.tex:133`) |
| `Papers/arxiv_2407_05889/RandomGeometricGraphGreedy.lean` | Sub-regime greedy core, large-radius Pósa criterion, and half-degree sandwich reduction (`main.tex:134, 137, 148`) |
| `Papers/arxiv_2407_05889/RandomGeometricGraph.lean` | 1D RGG local resilience (`main.tex:134`), greedy local resilience (`main.tex:137`), conjecture implication (`main.tex:148`), and finite/probabilistic witnesses |

---

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Conjecture 1 (lines 44–46) | `SimpleGraph.CyclePowerHamiltonianConjectureAt`, `SimpleGraph.CyclePowerHamiltonianConjecture` (`Bandwidth/Conjectures.lean`) |
| Bandwidth & effective minimum degree (lines 49–62) | `SimpleGraph.HasBandwidthLe`, `SimpleGraph.bandwidth`, `SimpleGraph.HasEffectiveMinDegree`, `SimpleGraph.effectiveMinDegree`, `SimpleGraph.HasBandwidthEffectiveMinDegree`, `SimpleGraph.bandwidthEffectiveMinDegree` (`Bandwidth/Basic.lean`) |
| Theorem 2 (lines 66–69) | `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree`, `Papers.arxiv_2407_05889.isHamiltonian_of_le_bandwidthEffectiveMinDegree` (`MainTheorems.lean`) |
| Remarks on Theorem 2 (lines 73–77) | `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree_dirac`, `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree_posa`, `Papers.arxiv_2407_05889.graphPower_pathGraph_fails_posa_counterexamples`, `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree_three`, `Papers.arxiv_2407_05889.cycle_optimality_extremalConstructionGraph` (`MainTheorems.lean`) |
| Rooted `K_{2,\ell}` spanning subdivisions (lines 80–83) | `SimpleGraph.IsSpanningTopologicalMinorModel`, `SimpleGraph.IsSpanningTopologicalMinor`, `SimpleGraph.IsRootedKTwoLSpanningSubdivision` (`Bandwidth/SpanningSubdivision.lean`) |
| Theorem 3 & `ℓ ∈ {1, 2}` (lines 85–90, **Note #1**) | Witnesses `Papers.arxiv_2407_05889.ncard_neighborSet_graphPower_pathGraph_ne_of_le`, `Papers.arxiv_2407_05889.ncard_neighborSet_graphPower_pathGraph_all_eq_of_succ`; Sharp theorems `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree`, `Papers.arxiv_2407_05889.exists_deg_eq_isRootedKTwoLSpanningSubdivision`, `Papers.arxiv_2407_05889.hasHamiltonianPath_of_hasBandwidthEffectiveMinDegree` (`MainTheorems.lean`) |
| Example 4 (lines 93–103, **Note #2**) | `Papers.arxiv_2407_05889.extremalConstructionGraph`, `Papers.arxiv_2407_05889.extremalConstructionGraph_bandwidthEffectiveMinDegree_eq`, `Papers.arxiv_2407_05889.exists_nonEndpoint_degree_eq_extremalConstructionGraph_one`, `Papers.arxiv_2407_05889.ncard_neighborSet_extremalConstructionGraph_eq_iff`, `Papers.arxiv_2407_05889.not_isRootedKTwoLSpanningSubdivision_extremalConstructionGraph`, `Papers.arxiv_2407_05889.not_isSpanningTopologicalMinor_extremalConstructionGraph_one`, `Papers.arxiv_2407_05889.not_isSpanningTopologicalMinor_extremalConstructionGraph_two`, `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_extremalConstructionGraph_three_three_ten`, `Papers.arxiv_2407_05889.general_optimality_extremalConstructionGraph` (`Constructions.lean`, `MainTheorems.lean`) |
| Theorem 5 (lines 109–114) | `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_fin_of_degree_seq`, `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_of_degree_seq` (`GreedyAlgorithm.lean`) |
| Comparison & sharpness (lines 116–117) | `Papers.arxiv_2407_05889.hasEffectiveMinDegree_degree_comparison`, `Papers.arxiv_2407_05889.degSeqSharpnessGraph`, `Papers.arxiv_2407_05889.ncard_neighborSet_degSeqSharpnessGraph_at`, `Papers.arxiv_2407_05889.le_ncard_neighborSet_degSeqSharpnessGraph_of_ne`, `Papers.arxiv_2407_05889.not_isRootedKTwoLSpanningSubdivision_degSeqSharpnessGraph` (`Constructions.lean`, `MainTheorems.lean`) |
| 1D RGG concentration (line 133) | `Papers.arxiv_2407_05889.rgg_graphPower_sandwich_aas`, `Papers.arxiv_2407_05889.rgg_graphPower_sandwich_measure_aas` (`RandomGeometricGraphConcentration.lean`) |
| 1D RGG local resilience (lines 134, 137) | `Papers.arxiv_2407_05889.rgg_local_resilience_subdivision_aas`, `Papers.arxiv_2407_05889.rgg_local_resilience_isHamiltonian_aas`, `Papers.arxiv_2407_05889.rgg_greedy_local_resilience_subdivision_aas`, `Papers.arxiv_2407_05889.rgg_greedy_local_resilience_isHamiltonian_aas` (`RandomGeometricGraph.lean`) |
| 1D RGG half-degree implication (line 148) | `Papers.arxiv_2407_05889.rgg_local_resilience_half_plus_eps_of_pathPowerHalfDegreeConjecture` (`RandomGeometricGraph.lean`) |
| Conjecture 6 & comparisons (lines 150–154, 244–248) | `SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture` (`Bandwidth/Conjectures.lean`); `Papers.arxiv_2407_05889.hasEffectiveMinDegree_imp_halfDegree_iff`, `Papers.arxiv_2407_05889.thm_cycle_of_pathPowerHalfDegreeConjecture`, `Papers.arxiv_2407_05889.degSeq_incomparable_pathPowerHalfDegree`, `Papers.arxiv_2407_05889.MirroredDegSeqConjecture`, `Papers.arxiv_2407_05889.mirroredDegSeqConjecture_imp_pathPowerHalfDegree`, `Papers.arxiv_2407_05889.mirroredDegSeqConjecture_imp_cyclePower_add_two` (`MainTheorems.lean`) |
| Algorithm 1, Claim 7, Claim 8 (lines 254–370) | `Papers.arxiv_2407_05889.greedyRun`, `Papers.arxiv_2407_05889.greedyStateSeq_no_crash_lt`, `Papers.arxiv_2407_05889.greedyRun_no_crash_lt`, `Papers.arxiv_2407_05889.greedyRun_exists_right_gap`, `Papers.arxiv_2407_05889.greedyRun_visited_eq_univ`, `Papers.arxiv_2407_05889.greedyRun_isRootedKTwoLSpanningSubdivision`, `Papers.arxiv_2407_05889.greedyAlgorithm_no_crash_le`, `Papers.arxiv_2407_05889.greedyAlgorithm_gap_has_right_neighbor_gap` (`GreedyState.lean`, `GreedyAlgorithm.lean`) |
