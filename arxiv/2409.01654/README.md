# Uniquely Colorable Hypergraphs (`arXiv:2409.01654v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming Zhu, *Uniquely colorable
hypergraphs*, `arXiv:2409.01654v1` (`arXiv:2409.01654v1`, submitted 2024-09-03).

## Source & Attribution

- **Title**: *Uniquely colorable hypergraphs*
- **Author(s)**: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming Zhu
- **Copyright**: Copyright © 2024 Xizhi Liu, Jie Ma, Tianhen Wang, Tianming Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01654 (`arXiv:2409.01654v1` / `arXiv:2409.01654v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, corollary, claim, fact, remark, open-problem constant, and conjecture
predicate in the compiled LaTeX source (`main.tex`, lines `1–3416`)
is formalized in `Papers/arxiv_2409_01654/` (with general partite-shadow prerequisites in
`PaperLib/Combinatorics/Hypergraph/PartiteShadow.lean`) **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems:

- **Main positive-codegree threshold (Theorem 1.2)**: For all integers
  $k \ge r \ge 2$ and $n \ge k$, every $n$-vertex $k$-partite $r$-uniform hypergraph without
  isolated vertices satisfying
  $$\delta_{r-1}^+(\mathcal{H}) > \max\left\{\frac{k - r + 1}{k + 2},\ \frac{3k - 3r + 1}{3k - 2}\right\} n$$
  is uniquely $k$-colorable (`main_theorem`, `isUniquelyKColorable_of_piecewise_codegree_gt`,
  `isUniquelyKColorable_of_mainCodegreeThresholdVal_lt`), and the threshold constant equals
  $$\Phi_{k,r} = \max\left\{\frac{k - r + 1}{k + 2},\ \frac{3k - 3r + 1}{3k - 2}\right\}$$
  (`phiCodegree_eq_mainCodegreeThresholdVal`, `phiCodegree_eq_max`), exhibiting a phase transition
  at $k = \frac{4r - 2}{3}$.
- **Bollobás's clique-coloring theorem (Theorem 1.1)**: Recovered
  for $r = 2$ on `SimpleGraph` (`bollobas_clique_theorem`, `bollobas_unique_colorable`,
  `bollobas_unique_coloring`, `phiCodegree_two_eq`) alongside optimality via weighted blowups
  (`bollobas_threshold_optimal`).
- **Extremal constructions $\mathcal{H}_{k,r}(\alpha, m)$ and necessity of no isolated vertices**:
  Explicit construction of $\mathcal{H}_{k,r}(\alpha, m)$ (`extremalHypergraph`) with two
  inequivalent $k$-colorings (`extremalColoring₁`, `extremalColoring₂`,
  `not_isUniquelyKColorable_extremalHypergraph`), exact positive $i$-degree and codegree formulas,
  and an explicit isolated-vertex counterexample (`isolated_vertex_counterexample`).
- **Positive minimum $i$-degree thresholds (Theorem 1.3, Corollary 1.4, Theorem 3.1)**: The
  $k$-partite Kruskal–Katona shadow inequality (`k_partite_kruskal_katona`, derived from the
  Frankl–Füredi–Kalai colored shadow theorem proved under standard Lean axioms in
  `PaperLib.Combinatorics.Hypergraph.PartiteShadow`), normalized root monotonicity of
  $\Phi_{k,r,i}$ (`phiIDegree_ratio_rpow_le`), the general upper bound
  $$\Phi_{k,r,i} \le \binom{k - i}{r - i} \left(\frac{\Phi_{k,i+1}}{k - i}\right)^{r - i}$$
  (`phiIDegree_le_choose_mul_pow`), and the exact tight value
  $$\Phi_{k,r,i} = \binom{k - i}{r - i} \left(\frac{1}{k + 2}\right)^{r - i}$$
  whenever $k \le \frac{4i + 2}{3}$ (`phiIDegree_eq_choose_mul_pow_of_le`).
- **Concluding remarks (Section 4)**: Surjective odd-cycle unique colorability and optimality of
  $\frac{1}{k + 1}$ (`lai_odd_cycle_unique_surj_colorable`, `lai_odd_cycle_optimal`), the
  tight-cycle threshold constant $\Psi_{k,r,i}$ (`psiTightCycle`) and open $i$-degree conjecture
  predicate (`PosIDegreeConjecture`), the exact threshold $\Phi_{3,3,1} = \frac{1}{18}$
  (`phiIDegree_three_three_one_eq`), and uniqueness up to isomorphism of the extremal $3$-graph
  $\mathcal{H}_{3,3}(2, m)$ (`phi331_extremal_unique`, `phi331_extremal_unique_minPosDegree`).

Three minor statement discrepancies in Proposition 2.2(ii), Proposition 2.19(i), and Theorem 4.1
are documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Canonical Carriers

- `TauCeti.UniformHypergraph r V`, `TauCeti.UniformHypergraph.complete r V`,
  `TauCeti.UniformHypergraph.IsHom`, `TauCeti.UniformHypergraph.Iso`, `TauCeti.UniformHypergraph.tightCycle`,
  and `SimpleGraph.toUniformHypergraph` (`TauCeti.Combinatorics.Hypergraph.Basic`,
  `PaperLib.Combinatorics.Hypergraph.TightTree`).
- `TauCeti.UniformHypergraph.neighborhood`, `TauCeti.UniformHypergraph.minPosCodegree`, and
  `TauCeti.UniformHypergraph.shadowHypergraph` (`PaperLib.Combinatorics.Hypergraph.CodegreeTuran`).
- `TauCeti.UniformHypergraph.iterShadowHypergraph`, `TauCeti.UniformHypergraph.setLink`,
  `TauCeti.UniformHypergraph.IsKPartite`, and `TauCeti.UniformHypergraph.frankl_furedi_kalai_iterShadow`
  (`PaperLib.Combinatorics.Hypergraph.PartiteShadow`).
- `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.Colorable`, and `SimpleGraph.cycleGraph`
  (`Mathlib.Combinatorics.SimpleGraph`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `PaperLib/Combinatorics/Hypergraph/PartiteShadow.lean` | Reusable $k$-partite uniform hypergraph iterated shadows, set links, shadow-link commutation, `IsKPartite`, and elementary inductive proof of the Frankl–Füredi–Kalai Kruskal–Katona theorem |
| `Papers/arxiv_2409_01654/Defs.lean` | Isolated-vertex-free predicate, positive minimum $i$-degrees, vertex link graphs, automorphisms, equivalence, unique $k$-colorability, surjective $\mathcal{G}$-colorability, good/large color classes, and threshold constants $\Phi_{k,r}$, $\Phi_{k,r,i}$, $\Psi_{k,r,i}$ |
| `Papers/arxiv_2409_01654/Preliminaries.lean` | Threshold algebra and Propositions 2.1, 2.2, 2.3, and 2.18 (`PROP:Prelim-A`, `PROP:Prelim-B`, `PROP:Prelim-D`, `PROP:Prelim-C`) |
| `Papers/arxiv_2409_01654/ExtremalConstruction.lean` | Extremal hypergraphs $\mathcal{H}_{k,r}(\alpha, m)$, inequivalent colorings, exact positive $i$-degree/codegree evaluations, threshold lower bounds, and `PosIDegreeConjecture` (`CONJ:i-degree`) |
| `Papers/arxiv_2409_01654/QuasiSunflower.lean` | $r$-uniform quasi-sunflowers $\mathcal{S}^r(v_1, \dots, v_m)$ (`FACT:quasi-sunflower-2-covered`, `CLAIM:find-quasi-sunflower`, `CLAIM:quasi-sunflower-M`, `Claim:colors-in-V-I`) and two-color fiber bound when all homomorphisms are small |
| `Papers/arxiv_2409_01654/CyclicStructure.lean` | Cyclic fiber-image pairs for inequivalent $k$-colorings and cycle-length lower bound $t \ge 3$ (`PROP:cyclic-structure`) |
| `Papers/arxiv_2409_01654/EquivalenceCertificate.lean` | Equivalence certificate when $|\vartheta(\varphi^{-1}(i))| \le 2$ for all $i \in [k]$ (`PROP:Final-compute`) |
| `Papers/arxiv_2409_01654/LargeKRegime.lean` | All-small homomorphism proposition (`PROP:case-all-small`), Bollobás's theorem (`THM:Bollobas-clique`), and inductive proof in the large-$k$ regime $k \ge \frac{4r - 2}{3}$ (`PROP:case-k-large`) |
| `Papers/arxiv_2409_01654/OddCycleAndPhi331.lean` | Repaired odd-cycle unique surjective colorability theorem (`THM:Lai-odd-cycle-1`), 12-vertex counterexample, optimality of $\frac{1}{k + 1}$, and upper bound $\Phi_{3,3,1} \le \frac{1}{18}$ |
| `Papers/arxiv_2409_01654/PositiveIDegree.lean` | $k$-partite Kruskal–Katona inequality (`THM:k-partite-kruskal-katona`), normalized $i$-degree monotonicity (`THM:s-degree-beta`), exact value $\Phi_{3,3,1} = \frac{1}{18}$ (`THM:Phi-331`), and uniqueness of $\mathcal{H}_{3,3}(2, m)$ |
| `Papers/arxiv_2409_01654/MainTheorem.lean` | Small-$k$ regime $k < \frac{4r - 2}{3}$ (`PROP:case-k-small`), main positive-codegree theorem (`THM:main`), exact $\Phi_{k,r}$ evaluation, and unconditional $i$-degree corollary (`CORO:i-degree-tight-bound`) |
| `Papers/arxiv_2409_01654.lean` | Umbrella module re-exporting all modules of the formalization |

## Formalization Notes

This file records minor statement discrepancies observed while formalizing the compiled source of
Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming Zhu, *Uniquely colorable hypergraphs*,
`arXiv:2409.01654v1` (`arXiv:2409.01654v1`, submitted 2024-09-03; `main.tex`,
lines `1–3416`). None of these items affect the validity of the paper's main theorems, thresholds,
or proofs once stated in their intended form. Each item is accompanied by a machine-checked
counterexample on canonical hypergraph/graph carriers satisfying all standing and local assumptions,
together with the repaired theorem used downstream.

---

### 1. Exclusion $i \notin I$ in Proposition 2.2(ii)

- **Source location**: `main.tex`, lines `546–547`
  (Proposition 2.2(ii), `\label{PROP:Prelim-B}` / `\label{PROP:Prelim-B-2}`), in `arXiv:2409.01654v1`.
- **Compiled statement**: For $\varphi \in \mathrm{Hom}(\mathcal{H}, K_k^r)$, $i \in \overline{J_\varphi}$,
  and $v \in \varphi^{-1}(i)$, for every $(r - 1 - |J_\varphi|)$-set $I \subseteq \overline{J_\varphi}$
  there exists an edge $e \in \mathcal{H}$ containing $v$ such that
  $\varphi(e) = J_\varphi \cup I \cup \{i\}$.
- **Observation**: Because $i \in \overline{J_\varphi}$, the condition $I \subseteq \overline{J_\varphi}$
  allows $i \in I$ whenever $r - 1 - |J_\varphi| \ge 1$. When $i \in I$, the union
  $J_\varphi \cup I \cup \{i\} = J_\varphi \cup I$ has cardinality $|J_\varphi| + (r - 1 - |J_\varphi|) = r - 1$,
  whereas every edge $e \in \mathcal{H}$ is rainbow under $\varphi \in \mathrm{Hom}(\mathcal{H}, K_k^r)$
  and therefore satisfies $|\varphi(e)| = r$.
- **Formalized counterexample**: `Papers.arxiv_2409_01654.prelim_B_two_literal_counterexample`
  (`Papers/arxiv_2409_01654/Preliminaries.lean`) instantiates $\mathcal{H}$ as the complete
  $3$-partite $3$-graph $K_{2,2,2}^{(3)}$ (`completePartite3_222`) on $n = 6$ vertices with
  $k = r = 3$, no isolated vertices, $\delta_2^+(\mathcal{H}) = 2 > \frac{6}{5}$,
  $J_\varphi = \emptyset$, $i = 0 \in \overline{J_\varphi}$, and $I = \{0, 1\} \subseteq \overline{J_\varphi}$
  of size $r - 1 - |J_\varphi| = 2$, showing that no edge $e \in \mathcal{H}$ satisfies
  $\varphi(e) = J_\varphi \cup I \cup \{i\}$.
- **Formalized repair**: `Papers.arxiv_2409_01654.prelim_B_small_color` proves the exact equality
  $\varphi(e) = J_\varphi \cup I \cup \{i\}$ for every $(r - 1 - |J_\varphi|)$-subset
  $I \subseteq \overline{J_\varphi} \setminus \{i\}$, and
  `Papers.arxiv_2409_01654.prelim_B_small_color_subset` proves the inclusion
  $J_\varphi \cup I \cup \{i\} \subseteq \varphi(e)$ for every $(r - 1 - |J_\varphi|)$-subset
  $I \subseteq \overline{J_\varphi}$ without requiring $i \notin I$.

---

### 2. Inequivalence Hypothesis $\vartheta \not\cong \varphi$ in Proposition 2.19(i)

- **Source location**: `main.tex`, lines `2202–2211`
  (Proposition 2.19(i), `\label{PROP:cyclic-structure}` / `\label{PROP:cyclic-structure-1}`), in
  `arXiv:2409.01654v1`.
- **Compiled statement**: Let $n \ge k \ge r \ge 2$ and let $\mathcal{H}$ be an $n$-vertex $r$-graph
  satisfying Condition (**b**) (`\label{assume:2}`, `main.tex`, lines `415–420`). Suppose
  $\varphi, \vartheta \in \mathrm{Hom}(\mathcal{H}, K_k^r)$ satisfy $|\vartheta(\varphi^{-1}(i))| \le 2$
  for every $i \in [k]$. Then there exist $t \ge 2$ and $t$-sets $T \subseteq [k]$ and
  $\{k_1, \dots, k_t\} \subseteq [k]$ such that $\vartheta(V_i) = \{k_i, k_{i+1}\}$ ($k_{t+1} := k_1$).
- **Observation**: The displayed proposition omits the hypothesis $\vartheta \not\cong \varphi$,
  which the proof explicitly invokes on line `2217` (*"which is ensured by the assumption that
  $\vartheta \ncong \varphi$"*). When $\vartheta \cong \varphi$ (for example $\vartheta = \varphi$),
  every nonempty color fiber $\varphi^{-1}(i)$ has $|\vartheta(\varphi^{-1}(i))| = 1 \le 2$, so no
  fiber has a $2$-element image $\{k_i, k_{i+1}\}$ with distinct $k_i, k_{i+1}$.
- **Formalized counterexample**: `Papers.arxiv_2409_01654.cyclic_structure_literal_counterexample`
  (`Papers/arxiv_2409_01654/CyclicStructure.lean`) verifies that `completePartite3_222`
  ($K_{2,2,2}^{(3)}$ on $n = 6$ vertices, $k = r = 3$) with
  $\varphi = \vartheta = \text{`completePartite3_222_coloring`}$ satisfies Condition (**b**) and
  $|\vartheta(\varphi^{-1}(i))| \le 2$ for all $i$, while admitting no cyclic fiber-image structure
  of length $t \ge 2$.
- **Formalized repair**: `Papers.arxiv_2409_01654.cyclic_structure_exists` and
  `Papers.arxiv_2409_01654.cyclic_structure_exists_pair` prove Proposition 2.19(i) with the added
  inequivalence hypothesis `¬ HomEquiv H (complete r (Fin k)) ϑ φ` ($\vartheta \not\cong \varphi$),
  matching line `2217` of the proof and all downstream applications in Proposition 2.4
  (`homEquiv_of_card_image_fiber_le_two`).

---

### 3. Strict Minimum-Degree Inequality in Theorem 4.1

- **Source location**: `main.tex`, lines `3243–3250`
  (Theorem 4.1, citing H.-J. Lai, *Unique graph homomorphisms onto
  odd cycles*, Utilitas Math. 31 (1987), 199–208), in `arXiv:2409.01654v1`.
- **Compiled statement**: For integers $k \ge 2$ and $n \ge 2k + 1$, if $G$ is a surjectively
  $C_{2k+1}$-colorable $n$-vertex graph with $\delta(G) \ge \frac{n}{k + 1}$, then $G$ is uniquely
  surjectively $C_{2k+1}$-colorable; moreover, the constant $\frac{1}{k + 1}$ is optimal.
- **Observation**: At equality $\delta(G) = \frac{n}{k + 1}$, unique surjective $C_{2k+1}$-colorability
  need not hold (consistent with the strict threshold convention $\delta(G) > c \cdot n$ in
  Theorem 1.1 and Theorem 1.2, under which $\frac{1}{k + 1}$ is the optimal infimum constant).
- **Formalized counterexample**: `Papers.arxiv_2409_01654.lai_odd_cycle_non_strict_counterexample`
  (`Papers/arxiv_2409_01654/OddCycleAndPhi331.lean`) constructs the $12$-vertex graph
  `laiCounterexampleGraph` for $k = 3$ and $n = 12$ (a weighted blowup of eight vertices in
  $C_7 \times C_7$ with weights $(1, 3, 1, 1, 2, 2, 1, 1)$), proving that $G$ is surjectively
  $C_7$-colorable with $\delta(G) = 3 = \frac{12}{3 + 1}$ yet admits two inequivalent surjective
  homomorphisms to $C_7$.
- **Formalized repair**: `Papers.arxiv_2409_01654.lai_odd_cycle_unique_surj_colorable` proves
  unique surjective $C_{2k+1}$-colorability under the strict bound $\delta(G) > \frac{n}{k + 1}$
  for all $k \ge 2$ (where $n \ge 2k + 1$ follows automatically from surjective
  $C_{2k+1}$-colorability), and `Papers.arxiv_2409_01654.lai_odd_cycle_optimal` establishes
  optimality of the constant $\frac{1}{k + 1}$ for every $k \ge 2$.
