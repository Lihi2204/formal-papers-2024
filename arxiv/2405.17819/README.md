# An Optimal Chromatic Bound for $(P_2 + P_3, \text{gem})$-Free Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arnab Char and T. Karthick, *"An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs"* (`arXiv:2405.17819v1`).

## Formalization Notes

Formalization notes for Arnab Char and T. Karthick, *"An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs"*, `arXiv:2405.17819v1` (`P2P3-Gem-27-05-Final.tex`). All main theorems and corollaries of the preprint hold as stated; two minor typographical discrepancies in the introductory definitions and in an extremal parameter range were noted during formalization.

### 1. Complement Formula for the Diamond Graph (`Section 1`, line 88)

- **Compiled source (`arXiv:2405.17819v1`, `P2P3-Gem-27-05-Final.tex`, line 88)**:
  > *"A diamond is the complement graph of a $P_1+P_3$, a gem is the complement graph of a $P_1+P_4$..."*
- **Note**: The disjoint union $P_1 + P_3$ on $4$ vertices has $2$ edges, so its complement $\overline{P_1 + P_3}$ has $\binom{4}{2} - 2 = 4$ edges (the paw graph). The diamond graph $K_4 - e$ used in Section 2 (`P2P3-Gem-27-05-Final.tex`, line 203, $V(D) = \{v_1, v_2, v_3, x\}$ with $E(D) = \{v_1v_2, v_2v_3, v_3v_1, xv_2, xv_3\}$) has $5$ edges and is isomorphic to $\overline{P_1 + \overline{P_3}} = \overline{K_1 + K_1 + K_2}$.
- **Lean verification (`Defs.lean`)**:
  - Non-isomorphism witness: `Papers.arxiv_2405_17819.not_complP1PlusP3IsoDiamondGraph` proves `IsEmpty ((pathGraph 1 ⊕g pathGraph 3)ᶜ ≃g diamondGraph)`.
  - Corrected isomorphism: `Papers.arxiv_2405_17819.complP1PlusP3ComplIsoDiamondGraph` constructs `(pathGraph 1 ⊕g (pathGraph 3)ᶜ)ᶜ ≃g diamondGraph`, and Section 2 uses `SimpleGraph.diamondGraph` ($K_4 - e$) directly.

### 2. Parameter Index $t$ in the Proof of Theorem 3(ii) (`Section 1`, line 172)

- **Compiled source (`arXiv:2405.17819v1`, `P2P3-Gem-27-05-Final.tex`, line 172)**:
  > *"For $t\in \{3,4\}$, consider the graph $H\cong G^*\langle K_{t-1}, K_1, K_{t-1}, K_1, K_1, K_1\rangle$. Clearly $H$ is a ($P_2+ P_3$, gem)-free graph, $H\notin {\cal C}$, and it is easy verify that $\omega(H) = t$ and $\chi(H)=t+1$."*
- **Note**: Theorem 3(ii) asserts the existence of a $(P_2 + P_3, \mathrm{gem})$-free graph $H \notin \mathcal{C}$ with $\omega(H) \in \{4, 5\}$ and $\chi(H) = \lceil(5\omega(H) - 1)/4\rceil$. For $H = G^*\langle K_{t-1}, K_1, K_{t-1}, K_1, K_1, K_1\rangle$, the maximum clique size is indeed $\omega(H) = (t - 1) + 1 = t$, so $t = 3$ gives $\omega(H) = 3 \notin \{4, 5\}$; taking $t \in \{4, 5\}$ yields $\omega(H) = t \in \{4, 5\}$ and $\chi(H) = t + 1 = \lceil(5t - 1)/4\rceil$. Theorem 3(ii) itself holds without modification.
- **Lean verification (`ExtremalGraphs.lean`)**:
  - Witness at $t = 3$: `Papers.arxiv_2405_17819.cliqueNum_gStarBlowup_three_notMem` proves `(gStarBlowup 3).cliqueNum = 3 ∧ (gStarBlowup 3).cliqueNum ∉ ({4, 5} : Set ℕ)` alongside `isP2P3GemFree_gStarBlowup` and `not_inClassC_gStarBlowup 3`.
  - Theorem 3(ii) for $t \in \{4, 5\}$: `Papers.arxiv_2405_17819.forall_mem_four_five_exists_extremal_not_inClassC` and `Papers.arxiv_2405_17819.exists_p2p3GemFree_extremal_not_inClassC`.

## Source & Attribution

- **Title**: *An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs*
- **Author(s)**: Arnab Char, T. Karthick
- **Copyright**: Copyright © 2024 Arnab Char, T. Karthick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17819 (`arXiv:2405.17819v1`, version `arXiv:2405.17819v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, structural decompositions, extremal constructions, theorems, and corollaries of `arXiv:2405.17819v1` (Sections 1–4) are formalized on `SimpleGraph` in `namespace Papers.arxiv_2405_17819`.

- **Axiom foundation**: Proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one imported external theorem from `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph`:
  - `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` — the **Strong Perfect Graph Theorem** (M. Chudnovsky, N. Robertson, P. Seymour, and R. Thomas, *"The strong perfect graph theorem"*, *Annals of Mathematics* **164** (2006), 51–229, cited as `[4]` in the paper), used to establish perfection of $C_5$-free $(P_2 + P_3, \text{gem})$-free graphs.
- **Cited results proved directly under standard Lean axioms**:
  - Lovász's perfection theorem on $P_4$ clique blowups and cographs (`Defs.lean`, `ClassC.lean`).
  - Geißer's chromatic bound $\chi(G) \le \lceil(5\omega(G) - 1)/4\rceil$ for graphs in $\mathcal{C}$ (`InClassC.chromaticNumber_le` in `ClassC.lean`).
  - Randerath–Schiermeyer–Tewes's $4$-colorability bound for $(P_2 + P_3, K_3)$-free graphs (`chromaticNumber_le_four_of_p2PlusP3_free_cliqueFree_three` in `DiamondBound.lean`).
  - The $6$-colorability bound for diamond-free $(P_2 + P_3, \text{gem})$-free graphs with $\omega(G) \le 3$ (`colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free` in `CliqueThreeBound.lean`).
  - Properties of the Grötzsch graph ($\omega = 2, \chi = 4$), the $27$-vertex Co-Schläfli graph ($\omega = 3, \chi = 6$), the Table 1 $C_5$ clique blowups ($\omega = k \ge 4, \chi = \lceil(5k-1)/4\rceil$), and the $G^*$ blowups outside $\mathcal{C}$ (`CoSchlafli.lean`, `ExtremalGraphs.lean`).

## Main Formalized Results

1. **Chromatic bound at $\omega(G) = 3$** (Theorem 1, `CliqueThreeBound.lean`):
   `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_eq_three` — every finite $(P_2 + P_3, \text{gem})$-free graph $G$ with $\omega(G) = 3$ satisfies $\chi(G) \le 6$.
2. **Structural dichotomy for $\omega(G) \ge 4$** (Theorem 2, `MainResults.lean`):
   `inClassC_or_chromaticNumber_le_of_four_le_cliqueNum` — every finite $(P_2 + P_3, \text{gem})$-free graph $G$ with $\omega(G) \ge 4$ satisfies either $G \in \mathcal{C}$ (`InClassC G`, isomorphic to $\ell K_1 + C_5\langle K_{t_1}, \dots, K_{t_5}\rangle$) or $\chi(G) \le \omega(G) + 1$.
3. **Chromatic bound for $\omega(G) \ge 4$** (Corollary 1, `MainResults.lean`):
   `chromaticNumber_le_ceil_of_four_le_cliqueNum` — every finite $(P_2 + P_3, \text{gem})$-free graph $G$ with $\omega(G) \ge 4$ satisfies $\chi(G) \le \lceil(5\omega(G) - 1)/4\rceil$.
4. **Optimal $\chi$-binding function** (Corollary 2, `MainResults.lean`):
   `isSmallestChiBindingFunction_optChiBound` and `sSup_chromaticNumber_eq_optChiBound` — the function $\phi$ (`optChiBound`) given by $\phi(1) = 1$, $\phi(2) = 4$, $\phi(3) = 6$, and $\phi(x) = \lceil(5x - 1)/4\rceil$ for $x \ge 4$ is the smallest $\chi$-binding function for the class of finite $(P_2 + P_3, \text{gem})$-free graphs.
5. **Characterization of extremal graphs** (Theorem 3, `MainResults.lean`):
   - Part (i): `chromaticNumber_eq_ceil_iff_inClassCAt` — for $\omega(G) \ge 6$, a finite $(P_2 + P_3, \text{gem})$-free graph satisfies $\chi(G) = \lceil(5\omega(G) - 1)/4\rceil$ if and only if $G \in \mathcal{C}_{\omega(G)}$ (`InClassCAt G.cliqueNum G`).
   - Part (ii): `exists_extremal_cliqueNum_mem_four_five_not_inClassC` and `forall_mem_four_five_exists_extremal_not_inClassC` — for $\omega(H) \in \{4, 5\}$, there exist finite $(P_2 + P_3, \text{gem})$-free graphs $H \notin \mathcal{C}$ attaining $\chi(H) = \lceil(5\omega(H) - 1)/4\rceil$.

## Section-to-Module Mapping

| Paper Section | Module | Summary |
|:--- |:--- |:--- |
| Section 1 (Preliminaries & SPGT bridge) | `Defs.lean` | `p2PlusP3Graph`, `gemGraph`, `IsP2P3GemFree`, observations (a)–(b) on $P_3$-free and gem-free graphs, odd holes/antiholes of length $\ge 7$, and Berge/perfection bridge for $C_5$-free $(P_2+P_3,\text{gem})$-free graphs. |
| Section 1, Figure 1 | `SpecialGraphs.lean` | Dihedral symmetries of $C_5$ and definitions/embeddings of the special graphs $F_1$, $F_1'$, $F_1''$, $F_2$, and $F_3$. |
| Section 1 ($\mathcal{C}$, $\phi$, $\chi$-binding) | `ClassC.lean` | Clique blowups `cliqueBlowup`, class `InClassC` and `InClassCAt`, Geißer's bound, `optChiBound`, `IsChiBindingFunction`, and `IsSmallestChiBindingFunction`. |
| Section 1 (Co-Schläfli extremal graph) | `CoSchlafli.lean` | Explicit $27$-line construction of the $16$-regular Schläfli graph and $10$-regular Co-Schläfli graph with $\omega = 3$, $\chi = 6$, and $(P_2 + P_3, \text{gem})$-freeness. |
| Section 1 (Table 1 & $G^*$ extremal graphs) | `ExtremalGraphs.lean` | Extremal witnesses for $\omega = 1$ ($\ell K_1$), $\omega = 2$ (Grötzsch graph), $\omega \ge 4$ (`tableOneGraph`), and non-$\mathcal{C}$ extremal blowups `gStarBlowup` for $\omega \in \{4, 5\}$. |
| Section 2 (Proof of Theorem 1: diamond case & $\omega \le 2$) | `DiamondBound.lean` | $(P_2 + P_3, K_3)$-free $4$-colorability and Section 2 Claims 1–3 proving $6$-colorability when $G$ contains a diamond. |
| Section 2 | `CliqueThreeBound.lean` | Diamond-free $6$-colorability when $\omega(G) \le 3$ and the combined Section 2 bound $\chi(G) \le 6$ for $\omega(G) = 3$. |
| Section 3 (Lemmas 1–3) | `CycleFiveParts.lean` | The $26$-part neighborhood partition $C \cup A \cup B \cup X \cup Y \cup Z \cup T$ around an induced $C_5$, properties $(\mathbb{O}1)$–$(\mathbb{O}4)$, and properties $(\mathbb{M}1)$–$(\mathbb{M}8)$. |
| Section 3 (Lemmas 4–7) | `CycleFiveBounds.lean` | Properties $(\mathbb{L}1)$–$(\mathbb{L}3)$, expanded cliques $R_i = Y_i \cup \{v_i\}$ for $\lvert W\rvert \in \{4, 5\}$, $F_1$-free consequences, and $\omega(G) \le 3$ for $(F_1, F_2, F_3)$-free graphs with an induced $C_5$. |
| Section 4.1 (Lemmas 8–9) | `ContainsF1Prime.lean` | Structural dichotomy $G \in \mathcal{C} \lor \chi(G) \le \omega(G) + 1$ for $(P_2 + P_3, \text{gem})$-free graphs containing $F_1'$ or $F_1''$. |
| Section 4.1 (Theorem 4) | `ContainsF1.lean` | Structural dichotomy $G \in \mathcal{C} \lor \chi(G) \le \omega(G) + 1$ for $(P_2 + P_3, \text{gem})$-free graphs containing $F_1$. |
| Sections 4.2–4.3 (Theorems 5–6) | `ContainsF2F3.lean` | Upper bound $\chi(G) \le \omega(G) + 1$ for $F_1$-free graphs containing $F_2$ and $\chi(G) \le 5 \le \omega(G) + 1$ for $(F_1, F_2)$-free graphs containing $F_3$. |
| Sections 1 & 4.4 (Theorem 2, Corollaries 1–2 & Theorem 3) | `MainResults.lean` | Assembly of the structural dichotomy for $\omega(G) \ge 4$, optimal $\chi$-binding function $\phi$, characterization of extremal graphs for $\omega(G) \ge 6$, and joint non-vacuity checks. |
