# Formalization of "An improved upper bound for the domination number of a graph" (`arXiv:2401.02765v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All observations below apply to the compiled source
`Domination.tex` (`arXiv:2401.02765v2`, S. Arumugam, S. M. Hegde,
and S. Kulamarva, *An improved upper bound for the domination number of a graph*).

### Statement Discrepancies in Definition 2.2 and Theorem 2.3

#### 1. Restriction of `S` to $V(H_2^I)$ in Condition `(C)` (`Domination.tex`, lines 142–158, 221–223, 238–252)

**Source text**:
In Definition 2.2 (`Domination.tex:146, 156-158`), for each
$I \subseteq \{1, \dots, k\}$,
\[
  H_2^I = H_2\!\left[\Bigl(\bigcup_{i \in I} V_i\Bigr) \cup \bigl\{v \in V_{k+1}: N(v) \cap \{v_i: i \notin I\} = \emptyset\bigr\}\right],
\]
and Condition `(C)` asks that for every subset $I$ of cardinality $s$, if $S$ is a dominating set
of $H_2^I$ with $|S| \le s - 1$, then $|N_{H_1}(S) \cup N_{H_1^I}(\overline{I})| \le s - 1$.
Theorem 2.3 (`Domination.tex:221-223`) asserts that a connected graph $G$ of order
$n \ge 4$ satisfies $\gamma(G) = \lfloor\sqrt{n}\rfloor$ if and only if $G \in \mathscr{F}$.

**Discrepancy**:
Because a dominating set of the induced subgraph $H_2^I$ must satisfy $S \subseteq V(H_2^I)$, the
proof claim at `Domination.tex:238` that $S = D \setminus \{v_i : i \notin I\} = D \cap V(H_2)$
is a dominating set of $H_2^I$ does not hold in general: vertices of $D$ lying in $V_j$ ($j \notin I$)
or in $V_{k+1} \setminus V(H_2^I)$ can dominate $V(H_2^I)$ from outside $V(H_2^I)$. Consequently,
membership in the literal family $\mathscr{F}$ does not prevent $\gamma(G) < \lfloor\sqrt{n}\rfloor$.

**Compiling counterexample** (`Papers/arxiv_2401_02765/CharacterizationWitnesses.lean`):
Let $G = \mathrm{literalErratumGraph}$ on `Fin 3 ⊕ Fin 6` ($n = 9 \ge 4$, $k = 3$), constructed
from $H_1 = K_3$, $V_1 = \{0, 1\}$, $V_2 = \{2, 3\}$, $V_3 = \{4, 5\}$, $V_4 = \emptyset$, and
$H_2 = \mathrm{literalErratumH2}$ in which vertex $0 \in V_1$ is adjacent to $\{2, 3, 4, 5\}$ and
vertex $1 \in V_1$ is isolated:
- `Papers.arxiv_2401_02765.literalErratumGraph_connected` proves $G$ is connected.
- `Papers.arxiv_2401_02765.literalErratumGraph_isLiteralSqrtDomFamily` proves $G$ satisfies every
  requirement of Definition 2.2 literally (including $6 \le |V(H_2)| \le 12$,
  nonempty parts $V_1, V_2, V_3$, and Condition `(C)` for all subsets $I \subseteq \{0, 1, 2\}$).
- `Papers.arxiv_2401_02765.literalErratumGraph_dominationNumber` and
  `Papers.arxiv_2401_02765.not_dominationNumber_eq_sqrt_literalErratumGraph` prove
  $\gamma(G) = 2 \ne 3 = \lfloor\sqrt{9}\rfloor$ (witnessed by the dominating set
  $\{v_1, u_1\} = \{\mathrm{inl}\; 0, \mathrm{inr}\; 0\}$).

#### 2. Restriction of $N_{H_1}(S)$ to $V(H_1^I)$ when $S \subseteq V(H_2)$ (`Domination.tex`, lines 152, 266–276)

**Discrepancy**:
Once Condition `(C)` is widened (matching `Domination.tex:238`) so that $S$ ranges over all subsets
$S \subseteq V(H_2)$ dominating $V(H_2^I)$ inside $H_2$, a vertex $w \in S \cap V_j$ with
$j \notin I$ contributes $v_j \notin V(H_1^I)$ to $N_{H_1}(S)$. In the converse proof
(`Domination.tex:270`), the inequality $|N_{H_1}(S) \cup N_{H_1^I}(\overline{I})| \ge s = |I|$
only implies $V(H_1^I) \subseteq N_{H_1}(S) \cup N_{H_1^I}(\overline{I})$ if $N_{H_1}(S)$ is
restricted to $V(H_1^I)$, i.e., replaced by $N_{H_1}(S) \cap V(H_1^I)$.

**Compiling example** (`Papers/arxiv_2401_02765/CharacterizationWitnesses.lean`):
Let `Papers.arxiv_2401_02765.converseProofGapGraph` be the 9-vertex connected graph obtained from
$\mathrm{literalErratumGraph}$ by replacing $H_1 = K_3$ with the single-edge graph $0 \sim 1$ on
`Fin 3`. Then:
- `Papers.arxiv_2401_02765.converseProofGapGraph_connected` proves connectedness and
  `Papers.arxiv_2401_02765.converseProofGapGraph_dominationNumber` proves
  $\gamma(G) = 3 = \lfloor\sqrt{9}\rfloor$.
- `Papers.arxiv_2401_02765.converseProofGapGraph_gap_witness` verifies on the decomposition
  induced by the canonical $\gamma$-set $\{v_1, v_2, v_3\}$ (indexed in Lean by `Fin 3` as
  $\{0, 1, 2\}$, so that $v_1, v_2, v_3$ correspond to `0, 1, 2` and
  $V_1 = \{0, 1\} \subseteq \mathrm{Fin}\;6$) that taking $I = \{1, 2\} \subseteq \mathrm{Fin}\;3$
  (representing $\{v_2, v_3\}$, with complement $\overline{I} = \{0\}$ representing $\{v_1\}$) and
  $S = \{0\} \subseteq V_1$ dominates $V(H_2^I)$ in $H_2$ with $|S| = 1 < 2 = |I|$, giving
  $|N_{H_1}(S) \cup N_{H_1^I}(\overline{I})| = |\{v_1, v_2\}| = 2 = |I|$ without the
  intersection with $I$, whereas $|(N_{H_1}(S) \cap I) \cup N_{H_1^I}(\overline{I})| = |\{v_2\}| = 1 < |I|$.

#### Amended Statement

Replacing Condition `(C)` with the requirement that for every $I \subseteq \{1, \dots, k\}$ and
every $S \subseteq V(H_2)$ dominating $V(H_2^I)$ in $H_2$ with $|S| < |I|$,
\[
  \bigl|(N_{H_1}(S) \cap I) \cup N_{H_1^I}(\overline{I})\bigr| < |I|
\]
(`Papers.arxiv_2401_02765.IsSqrtDomConstruction`, `Papers.arxiv_2401_02765.IsSqrtDomFamily` in
`Papers/arxiv_2401_02765/SqrtDomFamily.lean`) restores the full equivalence
`Papers.arxiv_2401_02765.connected_dominationNumber_eq_sqrt_iff` (in
`Papers/arxiv_2401_02765/Characterization.lean`): for any finite connected graph $G$ of order
$n \ge 4$, $\gamma(G) = \lfloor\sqrt{n}\rfloor \iff G \in \mathscr{F}$.

## Source & Attribution

- **Title**: *An improved upper bound for the domination number of a graph*
- **Author(s)**: Subramanian Arumugam, Suresh Manjanath Hegde, and Shashanka Kulamarva
- **Copyright**: Copyright © 2024 Subramanian Arumugam, Suresh Manjanath Hegde, and Shashanka
  Kulamarva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02765v2 (`arXiv:2401.02765v2`, submitted 2024-01-16,
  updated 2025-12-09; formalized from `Domination.tex`); DOI:
  https://doi.org/10.1007/s12044-025-00850-5; *Proceedings - Mathematical Sciences*, 135(2),
  (2025), 42.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2401_02765.lean` and
  `Papers/arxiv_2401_02765/*.lean`) and companion `README.md` constitute an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This project formalizes every mathematical definition, observation, theorem, sharpness example, and
open conjecture compiled in `Domination.tex` (`arXiv:2401.02765v2`),
Sections 1 and 2:

- **Characterization repair**: Theorem 2.3 characterizing connected graphs of order
  $n \ge 4$ with $\gamma(G) = \lfloor\sqrt{n}\rfloor$ is proved under a sharpened Condition `(C)`
  (`Papers.arxiv_2401_02765.IsSqrtDomConstruction`,
  `Papers.arxiv_2401_02765.IsSqrtDomFamily`). Both the literal compiled Condition `(C)`
  (`Papers.arxiv_2401_02765.IsLiteralSqrtDomFamily`) and compiling counterexamples
  (`Papers.arxiv_2401_02765.literalErratumGraph` and
  `Papers.arxiv_2401_02765.converseProofGapGraph`) are included and documented in
  `## Formalization Notes`.
- **Open conjectures**: The paper's two conjectures—Conjecture 2.8 stating $\gamma(G),
  \gamma(\overline{G}) \le \lceil\sqrt{n}\rceil$ for $G \in \mathrm{SCC}(2)$
  (`Papers.arxiv_2401_02765.SccTwoDominationConjecture`) and the abstract's conjecture on
  polynomial-time solvability of domination-type assignment for arbitrary finite graphs
  (`Papers.arxiv_2401_02765.DomTypeDecisionPolyTimeConjecture`)—are formalized as `Prop`
  predicates rather than assumed as axioms, accompanied by the unconditional verification on
  $C_5 \in \mathrm{SCC}(2)$ (`Papers.arxiv_2401_02765.cycleGraphFive_sccTwo_ceil_sqrt`).

## Module Overview & Source Correspondence

| Source item (`Domination.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 & Definition 1.5: $\gamma$, $\gamma_t$, $\gamma_c$, $\mathrm{pn}[v,S]$, $\mathrm{epn}[v,S]$ | `PaperLib.Combinatorics.Domination.Basic`, `.StepDomination`, `.TotalDomination.Basic`, `.Irredundance.Basic` | `SimpleGraph.IsDominatingSet`, `dominationNumber`, `IsTotalDominatingSet`, `totalDominationNumber`, `IsConnectedDominatingSet`, `connectedDominationNumber`, `privateNeighborSet`, `extPrivateNeighborSet` |
| Section 1: $1 \le \gamma \le n$, $\gamma = n \iff G = \overline{K_n}$ | `PaperLib.Combinatorics.Domination.Basic`, `.Bounds` | `SimpleGraph.one_le_dominationNumber_of_nonempty`, `dominationNumber_le_card`, `dominationNumber_eq_card_iff_eq_bot` |
| Theorem 1.1: Ore (1962), $\gamma(G) \le n/2$ | `PaperLib.Combinatorics.Domination.Bounds` | `SimpleGraph.two_mul_dominationNumber_le_card` |
| Theorem 1.2: Jaeger–Payan $\gamma(G)\gamma(\overline{G}) \le n$ | `PaperLib.Combinatorics.Domination.Bounds` | `SimpleGraph.dominationNumber_mul_compl_le_card` |
| Observation 1.3: $\gamma(G) \le \lfloor\sqrt{n}\rfloor \lor \gamma(\overline{G}) \le \lfloor\sqrt{n}\rfloor$ | `Papers.arxiv_2401_02765.Preliminaries` | `Papers.arxiv_2401_02765.dominationNumber_le_sqrt_or_compl` |
| Theorem 1.4: Berge–Walikar $\lceil n/(1+\Delta)\rceil \le \gamma \le n - \Delta$ | `PaperLib.Combinatorics.Domination.Independent`, `.Bounds` | `SimpleGraph.ceil_card_div_one_add_maxDegree_le_dominationNumber`, `dominationNumber_le_card_sub_maxDegree` |
| Theorem 1.6: Ore's minimal dominating set theorem | `PaperLib.Combinatorics.Domination.Bounds`, `.SuperDomination.Basic` | `SimpleGraph.IsMinimalDominatingSet`, `isMinimalDominatingSet_iff_forall_privateNeighborSet_nonempty`, `extPrivateNeighborSet_nonempty_of_isMinimalDominatingSet` |
| Theorem 1.7: Brigham–Chinn–Dutton | `PaperLib.Combinatorics.Domination.Bounds` | `SimpleGraph.ediam_le_two_of_three_le_compl_dominationNumber`, `connected_of_three_le_compl_dominationNumber`, `diam_le_two_of_three_le_compl_dominationNumber` |
| Theorem 2.1: $\Delta(G) \ge \lceil\sqrt{n}\rceil - 1$ and $C_5$ sharpness | `Papers.arxiv_2401_02765.Preliminaries` | `Papers.arxiv_2401_02765.nat_ceil_sqrt_sub_one_le_maxDegree`, `cycleGraphFive_dominationNumber`, `cycleGraphFive_maxDegree`, `cycleGraphFive_maxDegree_eq_ceil_sqrt_sub_one`, `exists_sharp_ceil_sqrt_sub_one_eq_maxDegree` |
| Definition 2.2 & Figure 1: family $\mathscr{F}$ & Figure 1 witness | `Papers.arxiv_2401_02765.SqrtDomFamily`, `.CharacterizationWitnesses` | `Papers.arxiv_2401_02765.sqrtDomGlue`, `IsSqrtDomConstruction`, `IsSqrtDomFamily`, `IsLiteralSqrtDomConstruction`, `IsLiteralSqrtDomFamily`, `figureOneExampleGraph`, `figureOneExampleGraph_isSqrtDomConstruction` |
| Theorem 2.3: connected $\gamma(G) = \lfloor\sqrt{n}\rfloor \iff G \in \mathscr{F}$ (repaired) & witnesses | `Papers.arxiv_2401_02765.Characterization`, `.CharacterizationWitnesses` | `Papers.arxiv_2401_02765.sqrtDomGlue_dominationNumber_eq_sqrt`, `connected_dominationNumber_eq_sqrt_iff`, `isSqrtDomFamily_pathGraph_four`, `literalErratumGraph`, `converseProofGapGraph` |
| Theorem 2.4: sufficient conditions ($\overline{G}$ disconnected or $\mathrm{diam}(\overline{G}) \ge 3$) | `Papers.arxiv_2401_02765.SufficiencyAndDecision` | `Papers.arxiv_2401_02765.dominationNumber_le_sqrt_of_not_connected_compl_or_three_le_diam`, `isDomTypeI_of_not_connected_compl_or_three_le_diam`, `isDomTypeII_of_not_connected_or_three_le_diam`, `isDomTypeI_of_three_le_ediam_compl` |
| Definitions 2.5–2.6: $\mathrm{SCC}(t)$ and Domination Type-I / Type-II | `PaperLib.Combinatorics.SimpleGraph.WienerIndex`, `.Domination.Bounds`, `Papers.arxiv_2401_02765.Preliminaries` | `SimpleGraph.IsSelfCentered`, `SimpleGraph.IsCompSelfCentered`, `Papers.arxiv_2401_02765.IsDomTypeI`, `IsDomTypeII`, `isDomTypeI_or_isDomTypeII` |
| Theorem 2.7: polynomial-time decision outside $\mathrm{SCC}(2)$ | `PaperLib.Computability.Complexity.GraphMetric`, `Papers.arxiv_2401_02765.SufficiencyAndDecision` | `Papers.arxiv_2401_02765.domTypeDeciderBool`, `computableInPolyTime_domTypeDeciderBool`, `domTypeDeciderBool_sound`, `exists_polyTime_domTypeDecider` |
| Abstract & Conjecture 2.8: Conjectures and $C_5 \in \mathrm{SCC}(2)$ witness | `Papers.arxiv_2401_02765.SufficiencyAndDecision` | `Papers.arxiv_2401_02765.SccTwoDominationConjecture`, `DomTypeDecisionPolyTimeConjecture`, `cycleGraphFive_sccTwo_ceil_sqrt` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2401_02765
```
