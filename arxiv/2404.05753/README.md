# On a Useful Lemma That Relates Quasi-Nonexpansive and Demicontractive Mappings in Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Vasile Berinde**, *"On a useful lemma that relates quasi-nonexpansive and demicontractive mappings in Hilbert spaces"*, `arXiv:2404.05753v1` (2024).

## Formalization Notes

The notes below document three statement discrepancies encountered while formalizing Section 2 of Vasile Berinde, *"On a useful lemma that relates quasi-nonexpansive and demicontractive mappings in Hilbert spaces"*, `arXiv:2404.05753v1` (`CMI_2024_1_Lemma.tex`). All results in Section 1 and Section 3 (Lemma 1, Lemma 2, Definition 2, Moore's Hilbert-space identity, the equivalence between (4) and (7), and Mărușter's and Moudafi's averaging bounds) hold as stated.

---

### 1. Self-Mapping Domain in Example 1 (`CMI_2024_1_Lemma.tex`, lines 167–169, `arXiv:2404.05753v1`)

- **Compiled source statement**: Under the standing assumption (`CMI_2024_1_Lemma.tex`, line 110) that $C \subset H$ is closed and convex and $T : C \to C$ is a self-mapping, Example 1 sets $H = \mathbb{R}$, $C = [0, 1]$, and $T_1 x = 1 + x$ for $x \in [0, 1]$, stating: 1) $T_1 \in \mathcal{NE}$; 2) $\mathrm{Fix}(T_1) = \emptyset$; 3) $T_1 \notin \mathcal{QNE}$, in order to witness $\mathcal{NE} \not\subseteq \mathcal{QNE}$.
- **Note**: On $C = [0, 1]$, $T_1(x) = 1 + x$ does not map $C$ into $C$ (for instance $T_1(1) = 2 \notin [0, 1]$). More generally, on any nonempty compact interval $[a, b] \subseteq \mathbb{R}$, every nonexpansive (or strictly pseudocontractive) self-mapping $T : [a, b] \to [a, b]$ is continuous and therefore admits a fixed point in $[a, b]$ by the intermediate value theorem, so $\mathcal{NE}([a, b]) \subseteq \mathcal{QNE}([a, b])$ and $\mathcal{SPC}([a, b]) \subseteq \mathcal{DC}([a, b])$.
- **Formal disproofs (`MappingClasses.lean`)**:
  - `Papers.arxiv_2404_05753.not_mapsTo_unitShiftMap_Icc` and `Papers.arxiv_2404_05753.unitShiftMap_notMem_nonexpansiveClass_Icc` prove that $T_1(x) = 1 + x$ is not a self-mapping on $[0, 1]$.
  - `Papers.arxiv_2404_05753.nonexpansiveClass_Icc_subset_quasiNonexpansiveClass_Icc` and `Papers.arxiv_2404_05753.strictlyPseudocontractiveClass_Icc_subset_demicontractiveClass_Icc` prove that no self-mapping of a nonempty compact interval $[a, b] \subseteq \mathbb{R}$ can belong to $\mathcal{NE} \setminus \mathcal{QNE}$ or $\mathcal{SPC} \setminus \mathcal{DC}$.
- **Amended statement (`MappingClasses.lean`)**:
  - Replacing the compact interval $[0, 1]$ by the closed convex half-line $C = [0, \infty)$ (`Set.Ici (0 : ℝ)`) makes $T_1(x) = 1 + x$ a self-mapping $C \to C$ satisfying $T_1 \in \mathcal{NE}(C)$, $\mathrm{Fix}(T_1) = \emptyset$, and $T_1 \notin \mathcal{QNE}(C)$, establishing $\mathcal{NE} \not\subseteq \mathcal{QNE}$ (`Papers.arxiv_2404_05753.unitShiftMap_mem_nonexpansiveClass_Ici`, `Papers.arxiv_2404_05753.fixedPointsOn_unitShiftMap_Ici`, `Papers.arxiv_2404_05753.unitShiftMap_notMem_quasiNonexpansiveClass_Ici`, and `Papers.arxiv_2404_05753.not_nonexpansiveClass_subset_quasiNonexpansiveClass_Ici`). The nonself metric properties of $T_1$ on $[0, 1]$ are also recorded in `isNonexpansiveOn_unitShiftMap_Icc`, `fixedPointsOn_unitShiftMap_Icc`, and `not_isQuasiNonexpansiveOn_unitShiftMap_Icc`.

---

### 2. Strict Pseudocontractivity of $T_4$ in Example 4 (`CMI_2024_1_Lemma.tex`, lines 218–243, `arXiv:2404.05753v1`)

- **Compiled source statement**: On $H = \mathbb{R}$ and $C = [0, 2]$, Example 4 defines the self-mapping $T_4(x) = \frac{x^2 + 2}{x + 1}$ and asserts: 1) $\mathrm{Fix}(T_4) \neq \emptyset$; 2) $T_4 \in \mathcal{QNE}$; 3) $T_4 \notin \mathcal{NE}$; 4) $T_4 \notin \mathcal{SPC}$. In part 4) (lines 238–242), testing $(x, y) = (0, \frac{1}{3})$ in (3) gives $(\frac{5}{12})^2 \le (\frac{1}{3})^2 + k (\frac{3}{4})^2$, from which a contradiction is inferred via $\frac{5}{12} > \frac{1}{3}$ and $k > 0$.
- **Note**: Because $+ k (\frac{3}{4})^2$ increases the right-hand side for $k > 0$, the inequality $(\frac{5}{12})^2 \le (\frac{1}{3})^2 + k (\frac{3}{4})^2$ holds for every $k \in [\frac{1}{9}, 1)$. Moreover, for $k = \frac{1}{3} \in (0, 1)$ and all $x, y \ge 0$,
  $$|x - y|^2 + \frac{1}{3}|x - y - T_4(x) + T_4(y)|^2 - |T_4(x) - T_4(y)|^2 = \frac{6(xy + x + y)}{(x + 1)^2 (y + 1)^2}(x - y)^2 \ge 0,$$
  so $T_4$ is $\frac{1}{3}$-strictly pseudocontractive on $[0, 2]$ (and on $[0, \infty)$), whence $T_4 \in \mathcal{SPC}$.
- **Formal disproof (`MappingClasses.lean`)**:
  - `Papers.arxiv_2404_05753.isStrictlyPseudocontractiveOn_rationalMap` and `Papers.arxiv_2404_05753.rationalMap_mem_strictlyPseudocontractiveClass` prove that $T_4 \in \mathcal{SPC}([0, 2])$ with $k = \frac{1}{3}$, and `Papers.arxiv_2404_05753.not_isStrictlyPseudocontractiveOn_rationalMap_of_lt` proves that $\frac{1}{3}$ is the sharp minimal constant on $[0, 2]$. Claims 1)–3) for $T_4$ hold and are proved in `fixedPointsOn_rationalMap_nonempty`, `rationalMap_mem_quasiNonexpansiveClass`, and `rationalMap_notMem_nonexpansiveClass`.
- **Amended statement (`MappingClasses.lean`)**:
  - To witness the intended separation $\mathcal{QNE} \not\subseteq \mathcal{SPC}$ on the same space $H = \mathbb{R}$ and closed convex interval $C = [0, 2]$, `stepHalfMap` ($T(x) = 0$ for $x < 1$ and $T(x) = \frac{1}{2}$ for $x \ge 1$) satisfies $\mathrm{Fix}(T) = \{0\} \neq \emptyset$, $T \in \mathcal{QNE}([0, 2])$, $T \notin \mathcal{NE}([0, 2])$, and $T \notin \mathcal{SPC}([0, 2])$ (`Papers.arxiv_2404_05753.fixedPointsOn_stepHalfMap_Icc`, `Papers.arxiv_2404_05753.stepHalfMap_mem_quasiNonexpansiveClass_Icc`, `Papers.arxiv_2404_05753.stepHalfMap_notMem_nonexpansiveClass_Icc`, `Papers.arxiv_2404_05753.stepHalfMap_notMem_strictlyPseudocontractiveClass_Icc`, and `Papers.arxiv_2404_05753.not_quasiNonexpansiveClass_subset_strictlyPseudocontractiveClass_Icc`).

---

### 3. Region Placement and Class Overlaps in Figure 1 (`CMI_2024_1_Lemma.tex`, lines 285–314, `arXiv:2404.05753v1`)

- **Compiled source diagram**: Figure 1 depicts four axis-aligned rectangles for $\mathcal{NE}$, $\mathcal{SPC}$, $\mathcal{QNE}$, and $\mathcal{DC}$, placing $T_3(x) = \frac{1}{x}$ (Example 3, on $[\frac{1}{2}, 2]$) in $\mathcal{SPC} \setminus \mathcal{DC}$ (`(-2.3, -1)` outside `[-1, 6] × [-3, 1]`), placing $T_4$ (Example 4) outside $\mathcal{SPC}$, and leaving a nonempty visual overlap for $(\mathcal{NE} \cap \mathcal{DC}) \setminus \mathcal{QNE}$.
- **Note**:
  1. Every mapping $T \in \mathcal{NE}$ with $T \in \mathcal{DC}$ satisfies $\mathrm{Fix}(T) \neq \emptyset$ and hence $\|T x - y\| = \|T x - T y\| \le \|x - y\|$ for all $y \in \mathrm{Fix}(T)$, so $\mathcal{NE} \cap \mathcal{DC} = \mathcal{NE} \cap \mathcal{QNE}$ and $(\mathcal{NE} \cap \mathcal{DC}) \setminus \mathcal{QNE} = \emptyset$.
  2. Every $T \in \mathcal{SPC}$ with $\mathrm{Fix}(T) \neq \emptyset$ belongs to $\mathcal{DC}$ (setting $y \in \mathrm{Fix}(T)$ in (3) yields (4)). Because $\mathrm{Fix}(T_3) = \{1\} \neq \emptyset$ and $T_3$ is $\frac{3}{5}$-strictly pseudocontractive on $[\frac{1}{2}, 2]$, $T_3$ belongs to $(\mathcal{SPC} \cap \mathcal{DC}) \setminus (\mathcal{NE} \cup \mathcal{QNE})$ rather than $\mathcal{SPC} \setminus \mathcal{DC}$, while $T_4$ belongs to $(\mathcal{SPC} \cap \mathcal{QNE} \cap \mathcal{DC}) \setminus \mathcal{NE}$.
- **Formal disproofs & repaired classification (`MappingClasses.lean`)**:
  - `Papers.arxiv_2404_05753.nonexpansiveClass_inter_demicontractiveClass_eq`, `Papers.arxiv_2404_05753.mem_demicontractiveClass_of_mem_strictlyPseudocontractiveClass`, `Papers.arxiv_2404_05753.invMap_mem_demicontractiveClass`, and `Papers.arxiv_2404_05753.invMap_notMem_quasiNonexpansiveClass` prove $\mathcal{NE} \cap \mathcal{DC} = \mathcal{NE} \cap \mathcal{QNE}$ and $T_3 \in (\mathcal{SPC} \cap \mathcal{DC}) \setminus (\mathcal{NE} \cup \mathcal{QNE})$.
  - `Papers.arxiv_2404_05753.exists_hasClassProfile_Ici_iff` and `Papers.arxiv_2404_05753.exists_hilbert_hasClassProfile_iff` establish the complete Boolean Venn characterization: a membership profile $(b_{\mathrm{NE}}, b_{\mathrm{SPC}}, b_{\mathrm{QNE}}, b_{\mathrm{DC}}) \in \{0, 1\}^4$ is realized by a self-mapping of a nonempty closed convex subset of a real Hilbert space (and already on $[0, \infty) \subseteq \mathbb{R}$) if and only if $b_{\mathrm{NE}} \implies b_{\mathrm{SPC}}$, $b_{\mathrm{QNE}} \implies b_{\mathrm{DC}}$, and $(b_{\mathrm{NE}} \land b_{\mathrm{DC}}) \implies b_{\mathrm{QNE}}$, witnessing all $8$ realizable regions explicitly (including `piecewiseLinearShiftMap` in $\mathcal{SPC} \setminus (\mathcal{NE} \cup \mathcal{QNE} \cup \mathcal{DC})$).

## Source & Attribution

- **Title**: *On a useful lemma that relates quasi-nonexpansive and demicontractive mappings in Hilbert spaces*
- **Author(s)**: Vasile Berinde
- **Copyright**: Copyright © 2024 Vasile Berinde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05753 (`arXiv:2404.05753v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, example, algebraic identity, equivalence, and diagram relation in `arXiv:2404.05753v1` (`CMI_2024_1_Lemma.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported custom axioms and no open-conjecture hypotheses. All paper-specific declarations are placed in `namespace Papers.arxiv_2404_05753`, building on subset fixed-point and Krasnoselskii-averaging definitions from `PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging`.

Three statement discrepancies in Section 2 of `arXiv:2404.05753v1` (in Example 1, Example 4, and Figure 1) are accompanied by formal disproofs on genuine real Hilbert space carriers together with sharp amended statements; see `## Formalization Notes` for complete details.

## Section-to-Module Mapping

| Paper section (`CMI_2024_1_Lemma.tex`, `arXiv:2404.05753v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1 (Definition 1, (1)–(4)) | `Papers.arxiv_2404_05753.MappingClasses` | Self-mapping classes `nonexpansiveClass` ($\mathcal{NE}$), `quasiNonexpansiveClass` ($\mathcal{QNE}$), `strictlyPseudocontractiveClass` ($\mathcal{SPC}$), and `demicontractiveClass` ($\mathcal{DC}$ via `IsKDemicontractiveOn`), plus parameter-range invariance equivalences. |
| Section 2 (Lemma 1, (5)–(6), Examples 1–5, Figure 1) | `Papers.arxiv_2404_05753.MappingClasses` | Inclusions $\mathcal{NE} \subseteq \mathcal{SPC}$ and $\mathcal{QNE} \subseteq \mathcal{DC}$; structural identity $\mathcal{NE} \cap \mathcal{DC} = \mathcal{NE} \cap \mathcal{QNE}$; continuity of strictly pseudocontractive maps; concrete mappings `unitShiftMap` ($T_1$), `twoSubMap` ($T_2$), `invMap` ($T_3$), `rationalMap` ($T_4$), `stepHalfMap`, and `piecewiseConstMap` ($T_5$); and complete $16$-atom Boolean Venn classification (`exists_hasClassProfile_Ici_iff`, `exists_hilbert_hasClassProfile_iff`). |
| Section 3 (Lemma 2, Definition 2, (7), Moore's identity, Mărușter & Moudafi derivations) | `Papers.arxiv_2404_05753.AveragedEmbedding` | Inner-product characterizations and step quadratic bounds; `krasnoselskiiAvg_mem_quasiNonexpansiveClass` for $\lambda \in (0, 1 - k)$ and Moudafi's closed endpoint $\lambda \in (0, 1 - k]$; sharpness of $1 - k$ on `piecewiseConstMap`; Mărușter's condition (A) (`IsMarusterConditionAOn`, `marusterConditionAClass`), `moore_hilbert_identity`, and `demicontractiveClass_eq_marusterConditionAClass`. |
| Sections 3–4 (Krasnoselskii–Mann reduction, Browder–Petryshyn counterpart, $\ell^2$ benchmark) | `Papers.arxiv_2404_05753.AveragedEmbedding` | Rescaling identity `mannIter_eq_mannIter_krasnoselskiiAvg` and fixed-point distance antitonicity `antitone_norm_mannIter_sub_of_isKDemicontractiveOn`; Browder–Petryshyn embedding `krasnoselskiiAvg_mem_nonexpansiveClass`; and infinite-dimensional real Hilbert space benchmark `l2UnitBallMap` on the closed unit ball of $\ell^2(\mathbb{N}, \mathbb{R})$. |
