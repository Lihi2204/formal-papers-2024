# Independent [$k$]-Roman Domination on Graphs (`arXiv:2406.11688v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Independent [$k$]-Roman Domination on Graphs* by Atílio Gomes Luiz and
Francisco Anderson Silva Vieira (`arXiv:2406.11688v1`, 2024-06-17), isolated inside
`namespace Papers.arxiv_2406_11688` and exported via `Papers/arxiv_2406_11688.lean`.

## Formalization Notes

**Source**: Atílio Gomes Luiz, Francisco Anderson Silva Vieira,
*Independent [$k$]-Roman Domination on Graphs*, `arXiv:2406.11688v1` (2024-06-17),
https://arxiv.org/abs/2406.11688.

All headline results of `arXiv:2406.11688v1` — Propositions 1–2, Lemma 3, Propositions 4–5,
Theorems 8–9, Proposition 10, Lemma 11, Theorem 12, Corollary 13, Theorems 14–16, Lemmas 17–18,
Theorems 19–21, Corollary 22, and Theorems 23–27 — hold as stated. Two auxiliary intermediate
lemmas in Section 2 (`Lemma 6` and `Lemma 7`, used in the proof of `Theorem 8`) state universal
quantifiers over *every* minimum $[k]$-Roman dominating function ($\gamma_{[kR]}$-function) of the
gadget graph $F$ where either explicit normalization hypotheses or an existential quantifier is
needed; neither affects `Theorem 8` or `Theorem 9`.

---

### 1. Lemma 6 (`\label{lemma:aux1}`, `main.tex:277–287`, `arXiv:2406.11688v1`)

#### Statement in `arXiv:2406.11688v1`
For $k \ge 2$ and any $2$-connected planar $3$-regular graph $G$ with edge-gadget graph $F$,
*any* $\gamma_{[kR]}$-function $f$ of $F$ satisfies
$(f(x_6^e), f(x_7^e)) \in \{(0, k+1), (k, 0)\}$ and
$(f(x_9^e), f(x_{10}^e)) \in \{(k+1, 0), (0, k)\}$ for every edge $e = uv \in E(G)$.

#### Observation
The proof invokes Lemma 3 and Proposition 5,
which guarantee that *there exists* a $\gamma_{[kR]}$-function avoiding label $1$ and assigning
labels in $\{0, k\}$ to leaf vertices ("no vertex / leaf vertex needs to be assigned ..."), rather
than that *every* $\gamma_{[kR]}$-function has these properties. Without restricting $f$ to such
normalized $\gamma_{[kR]}$-functions, an unnormalized $\gamma_{[kR]}$-function can assign
$(f(x_6^e), f(x_7^e)) = (1, k)$ on an edge whose endpoints both carry label $k + 1$.

#### Counterexample on Genuine Carriers (`Papers/arxiv_2406_11688/GadgetDomination.lean`)
Take $G = K_4$ (`SimpleGraph.completeGraph (Fin 4)`), which is $2$-vertex-connected
(`Papers.arxiv_2406_11688.isVertexConnected_two_completeGraph_fin4`), Wagner-planar
(`Papers.arxiv_2406_11688.isWagnerPlanar_completeGraph_fin4`), and $3$-regular
(`Papers.arxiv_2406_11688.isRegularOfDegree_three_completeGraph_fin4`), with $k = 3$ and
$\gamma_{[3R]}(F) = 81$ (`Papers.arxiv_2406_11688.kRomanDomNum_gadgetGraph_completeGraph_fin4`).
Giving original vertices $\{0, 1, 2\}$ label $4$ and vertex $3$ label $3$, setting
$(f(x_1^{e_0}), \dots, f(x_{10}^{e_0})) = (0, 0, 3, 0, 0, 1, 3, 0, 4, 0)$ on the edge
$e_0 = \{0, 1\}$ (`k4Dart01`), and assigning weight $11$ on the remaining five gadgets yields a
minimum $[3]$-RDF `Papers.arxiv_2406_11688.k4CounterexampleFn1` of weight $15 + 11 + 5 \cdot 11 = 81$
with $(f(x_6^{e_0}), f(x_7^{e_0})) = (1, 3) \notin \{(0, 4), (3, 0)\}$, verified in
`Papers.arxiv_2406_11688.counterexample_lemma6_k4`.

#### Amended Statements
- **Normalized universal form** (`Papers.arxiv_2406_11688.gadget_leaf_pair_of_normalized`):
  for $k \ge 2$, every $\gamma_{[kR]}$-function $f$ of `gadgetGraph G` satisfying
  $\forall w,\, f(w) \ne 1$ and $\forall w,\, \deg_F(w) = 1 \to f(w) \in \{0, k\}$ satisfies
  $(f(x_6^d), f(x_7^d)) \in \{(0, k+1), (k, 0)\}$ and
  $(f(x_9^d), f(x_{10}^d)) \in \{(k+1, 0), (0, k)\}$ on every dart $d$.
- **Existential form** (`Papers.arxiv_2406_11688.exists_isMinKRomanDomFn_gadget_aux1_aux2`):
  for $k \ge 2$, there exists a minimum $[k]$-RDF of `gadgetGraph G` satisfying the dichotomy on
  every gadget.

---

### 2. Lemma 7 (`\label{lemma:aux2}`, `main.tex:290–322`, `arXiv:2406.11688v1`)

#### Statement in `arXiv:2406.11688v1`
For $k \ge 3$ and any $2$-connected planar $3$-regular graph $G$ with edge-gadget graph $F$ and
core set $U_e = \{x_2^e, x_3^e, x_4^e, x_6^e, x_7^e, x_8^e, x_9^e, x_{10}^e\}$, in *any*
$\gamma_{[kR]}$-function $f$ of $F$, the restriction of $f$ to $U_e$ is a $[k]$-RDF of $F[U_e]$
with weight $f(U_e) = 3k + 2$, and $(f(x_2^e), f(x_4^e)) \in \{(0, 0), (k+1, 0), (0, k+1)\}$.

#### Observation
Even when $f$ is normalized so that $\forall w,\, f(w) \ne 1$ and every leaf takes values in
$\{0, k\}$, global weight minimality of $f$ on $F$ only forces the lower bound
$f(U_e) \ge 3k + 2$ on each gadget (`core_weight_ge_of_normalized`), not the exact equality
$f(U_e) = 3k + 2$: when a minimum vertex cover $C$ of $G$ is not independent, a non-cover edge
$e = uv$ (with $u, v \notin C$) can occur in $G \setminus C$ when an oversized vertex cover of size
$\tau(G) - 1$ is compensated by $+1$ extra weight inside $U_e$. Specifically, in Case 3 of the
proof (`main.tex:313`), global minimality of $f$ does not force $f(U_e) = 3k + 2$ on a single
gadget when $f(u) = f(v) = k$ and the extra unit of weight inside $U_e$ allows both $x_1^e$ and
$x_5^e$ to be dominated from $\{u, x_2^e\}$ and $\{x_4^e, v\}$ simultaneously.

#### Counterexample on Genuine Carriers (`Papers/arxiv_2406_11688/GadgetDomination.lean`)
Again take $G = K_4$ (`SimpleGraph.completeGraph (Fin 4)`) and $k = 3$ ($\gamma_{[3R]}(F) = 81$).
Assign label $4$ to original vertices $\{0, 1\}$ (only two vertices rather than a $3$-vertex cover)
and label $3$ to $\{2, 3\}$; on the uncovered edge $e_1 = \{2, 3\}$ (`k4Dart23`), set
$(f(x_1^{e_1}), \dots, f(x_{10}^{e_1})) = (0, 2, 0, 3, 0, 0, 4, 0, 0, 3)$, and on the remaining
five edges (each incident to $\{0, 1\}$) assign standard gadget weight $11$ avoiding label $1$ and
giving leaves labels in $\{0, 3\}$. The resulting labeling
`Papers.arxiv_2406_11688.k4CounterexampleFn2` has total weight $(4 + 4 + 3 + 3) + 12 + 5 \cdot 11 = 81 = \gamma_{[3R]}(F)$,
never uses label $1$, and assigns every leaf of $F$ a label in $\{0, 3\}$, yet on $e_1 = \{2, 3\}$
it has $f(U_{e_1}) = 12 \ne 11 = 3k + 2$ and $(f(x_2^{e_1}), f(x_4^{e_1})) = (2, 3) \notin \{(0, 0), (4, 0), (0, 4)\}$.
This is verified in `Papers.arxiv_2406_11688.counterexample_lemma7_k4`.

#### Amended Statements and Impact on Theorem 8
- **Normalized core lower bound** (`Papers.arxiv_2406_11688.core_weight_ge_of_normalized` and
  `Papers.arxiv_2406_11688.not_gadget_both_leaves_eq_k_of_isMinKRomanDomFn`): for $k \ge 3$,
  every normalized $\gamma_{[kR]}$-function satisfies $f(U_d) \ge 3k + 2$ and excludes the
  $(k, 0) / (0, k)$ leaf configuration on every gadget.
- **Universal per-gadget accounting** (`Papers.arxiv_2406_11688.internalGadget_sum_ge`): for
  $k \ge 2$ and *every* $[k]$-RDF $f$ of `gadgetGraph G`, whenever a gadget on $e = uv$ with
  $f(u) \le k$ and $f(v) \le k$ leaves neither endpoint at $k + 1$, its internal $10$-vertex
  weight is at least $3k + 3$ (compensating for omitting both $u$ and $v$ from the vertex cover),
  preserving $\gamma_{[kR]}(F) = i_{[kR]}(F) = \tau(G) + k|V(G)| + (3k + 2)|E(G)|$ (`Theorem 8`,
  `kRomanDomNum_gadgetGraph` and `indepKRomanDomNum_gadgetGraph`) and `Theorem 9` verbatim.
- **Existential form** (`Papers.arxiv_2406_11688.exists_isMinKRomanDomFn_gadget_aux1_aux2`):
  for $k \ge 2$, there exists a minimum $[k]$-RDF (indeed a minimum $[k]$-IRDF) of `gadgetGraph G`
  whose restriction to $U_d$ is a $[k]$-RDF of $F[U_d]$ of weight $3k + 2$ with
  $(f(x_2^d), f(x_4^d)) \in \{(0, 0), (k+1, 0), (0, k+1)\}$ on every gadget.

## Source & Attribution

- **Title**: *Independent [k]-Roman Domination on Graphs*
- **Author(s)**: Atílio Gomes Luiz, Francisco Anderson Silva Vieira
- **Copyright**: Copyright © 2024 Atílio Gomes Luiz, Francisco Anderson Silva Vieira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.11688 (`arXiv:2406.11688v1`, 2024-06-17); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every definition, construction, lemma, proposition, theorem, and corollary in the compiled source
(`main.tex`, `arXiv:2406.11688v1`) is formalized.

- **Source statement notes (`## Formalization Notes`)**:
  Auxiliary Lemmas 6 and 7 in Section 2 quantify universally over every minimum $[k]$-RDF of the
  gadget graph $F$ where explicit leaf/label-$1$ normalization (or existential quantification) is
  needed; `GadgetDomination.lean` proves both the normalized/existential repairs and concrete
  counterexamples on $G = K_4$ (`k = 3`), while proving Theorem 8 and Theorem 9 unchanged. See
  `## Formalization Notes`.

---

## Reusable `PaperLib` Foundations

Three general, paper-independent `PaperLib` leaf modules support the formalization:

- `PaperLib.Combinatorics.Domination.Roman`: $[k]$-Roman dominating functions
  (`SimpleGraph.IsKRomanDomFn`), active sets and neighborhoods (`SimpleGraph.activeSet`,
  `SimpleGraph.activeNeighborFinset`), weight (`SimpleGraph.kRomanWeight`), $[k]$-Roman domination
  number (`SimpleGraph.kRomanDomNum`), label-$1$ avoidance for $k \ge 2$
  (`SimpleGraph.exists_isMinKRomanDomFn_forall_ne_one`), and the degree lower bound
  $\gamma_{[kR]}(G) \ge \lceil \frac{k|V|}{\Delta(G)+1} \rceil$ (`SimpleGraph.div_le_kRomanDomNum`).
- `PaperLib.Computability.Complexity.VertexCover`: canonical Vertex Cover decision language
  (`Computability.vertexCoverLanguage`), Gallai complement duality
  (`Computability.mem_vertexCoverLanguage_iff_independentSet`), Karp equivalence with Independent
  Set, and graph-class-restricted decision problem infrastructure
  (`Computability.RestrictedGraphParam`, `Computability.encodeRestrictedGraphParam`,
  `Computability.restrictGraphLanguage`).
- `PaperLib.Computability.Complexity.PlanarVertexCover`: $2$-connected Wagner-planar cubic
  graphs (`SimpleGraph.IsTwoConnectedPlanarCubic`), `1`-regular Vertex Cover in $\mathrm{P}$,
  planarity and $2$-connectivity separation witnesses ($K_{3,3}$ and $K_4 \oplus_g K_4$), and
  Mohar's (2001, Corollary 3.3) 3-SAT reduction megatheorem and $\mathrm{NP}$-completeness
  corollaries.

---

## Section-by-Section Module Map (`namespace Papers.arxiv_2406_11688`)

| Paper Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| **Section 1**: Introduction & Preliminaries (`main.tex:64–199`) | `Defs.lean` | `levelFinset`, `IsIndepKRomanDomFn`, `indepKRomanDomNum`, `IsMinIndepKRomanDomFn`, `IsIndepKRomanGraph` (built on `SimpleGraph.IsIndepDominatingSet` and `SimpleGraph.indepDominationNumber`); **Prop. 1** (`kRomanDomNum_le_indepKRomanDomNum`); **Prop. 2** (`levelFinset_eq_empty_of_isIndepKRomanDomFn`, `apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn`, `kRomanWeight_eq_of_isIndepKRomanDomFn`); Fig. 2 exact values on $P_2$ and $C_6$ (`indepKRomanDomNum_pathGraph_two`, `indepKRomanDomNum_cycleGraph_six`). |
| **Section 2**: Leaf Normalization & Edge Gadget (`main.tex:225–288`) | `GadgetGraph.lean` | **Lemma 3** (`exists_isMinKRomanDomFn_ne_one`); **Prop. 4** (`exists_isMinKRomanDomFn_leaf_ne_succ`); **Prop. 5** (`exists_isMinKRomanDomFn_leaf_eq_zero_or_eq`, `exists_isMinKRomanDomFn_normalized`); `GadgetVert`, `gadgetGraph` (Fig. 3), `isBipartite_gadgetGraph`, `maxDegree_gadgetGraph`, `connected_gadgetGraph`, `isWagnerPlanar_gadgetGraph_iff`. |
| **Section 2**: Gadget Domination Formula (`main.tex:277–344`) | `GadgetDomination.lean` | **Thm. 8** (`kRomanDomNum_gadgetGraph`, `indepKRomanDomNum_gadgetGraph`, `kRomanDomNum_gadgetGraph_eq_indepKRomanDomNum`); repaired **Lemmas 6 & 7** (`gadget_leaf_pair_of_normalized`, `not_gadget_both_leaves_eq_k_of_isMinKRomanDomFn`, `core_weight_ge_of_normalized`, `exists_isMinKRomanDomFn_gadget_aux1_aux2`) and $K_4$ counterexamples (`counterexample_lemma6_k4`, `counterexample_lemma7_k4`). |
| **Section 2**: $\mathrm{NP}$-Completeness (`main.tex:206–226, 346–354`) | `Complexity.lean` | `kRomanDomLanguage`, `indepKRomanDomLanguage`, `IsPlanarBipartiteMaxDegThree`, `kRomanDomLanguage_inNP`, `indepKRomanDomLanguage_inNP`, `finGadgetGraph`, `gadgetReduction`, `computableInPolyTime_gadgetReduction`, **Thm. 9** (`planarBipartiteMaxDegThreeKRomanDomLanguage_isNPComplete`, `planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPComplete`), and $K_4$ gadget yes/no witnesses. |
| **Section 3** & **Section 4** Cubic Lemmas (`main.tex:359–495, 1464–1496`) | `Bounds.lean` | **Prop. 10** (`bounds_indepKRomanDomNum_indepDomNum`, `mul_indepDomNum_eq_indepKRomanDomNum_bot`); **Lemma 11** (`isIndepKRomanGraph_iff_exists_levelFinset_eq_empty`); **Thm. 12** & **Cor. 13** (`div_le_kRomanDomNum_of_le_maxDegree`, `div_le_indepKRomanDomNum_of_le_maxDegree`); **Thm. 14** (`dischargingFinal`, `div_le_indepKRomanDomNum_of_connected`, `isIndepKRomanGraph_of_indepKRomanDomNum_eq_div`); **Thm. 15** (`div_le_indepKRomanDomNum_of_three_le_maxDegree`); prism tightness on $P_2 \mathbin{\square} C_{4p}$ (`indepKRomanDomNum_pathGraph_two_boxProd_cycleGraph`); **Lemma 17** (`card_levelFinset_k_le_div_of_isRegularOfDegree_three`, `div_le_card_levelFinset_succ_of_isRegularOfDegree_three`); **Lemma 18** (`card_levelFinset_succ_le_sub_mul_indepDomNum`, `sub_indepKRomanDomNum_le_card_levelFinset_k`). |
| **Section 4**: Generalized Blanuša Snarks (`main.tex:499–1560`) | `BlanusaConstruction.lean`, `Blanusa.lean` | `IsSnark`, `BlanusaVert`, `blanusaBlock0`, `blanusaBlockL`, `blanusaLinkGraph`, `blanusaSnark`, `isRegularOfDegree_blanusaSnark`, `connected_blanusaSnark`; **Thm. 16** (`indepKRomanDomNum_blanusaSnark_le`); **Thm. 19** (`dominationNumber_blanusaSnark`, `indepDomNum_blanusaSnark`); **Thm. 20** (`lower_bound_indepKRomanDomNum_blanusaSnark_odd`); **Thm. 21** (`indepKRomanDomNum_blanusaSnark_eq`); **Cor. 22** (`isIndepKRomanGraph_blanusaSnark`). |
| **Section 5**: Loupekine Snarks (`main.tex:1564–2293`) | `LoupekineConstruction.lean`, `Loupekine.lean` | `loupekineBlock`, `LoupekineVert`, `LoupekineLP1`, `LoupekineLP1.IsLP0`, Figs. 14–15 witnesses (`lp1FiveNotLP0`, `lp0FiveExample`); **Thm. 23** (`indepKRomanDomNum_loupekineLP1_le`); **Thm. 24** (`indepKRomanDomNum_loupekineLP0_le`); **Thm. 25** (`kRomanDomNum_loupekineLP0_le`); **Thm. 26** (`dominationNumber_loupekineLP0_ge`); **Thm. 27** (`div_add_one_le_indepKRomanDomNum_loupekineLP0`, `lower_bound_indepKRomanDomNum_loupekineLP0`). |
