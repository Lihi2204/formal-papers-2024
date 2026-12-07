# The Convex Peano Curve Does Exist (`arXiv:2407.03016v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Paszkiewicz, *"The Convex Peano Curve Does Exist"* (`arXiv:2407.03016v1`).

## Formalization Notes

The mathematical argument and main theorems of Adam Paszkiewicz, *"The Convex Peano Curve Does Exist"* (`arXiv:2407.03016v1`, `main.tex`) hold in full under standard Lean axioms. During formalization, four minor notational discrepancies in intermediate definitions and lemma statements were identified, verified with compiling planar counterexamples in `namespace Papers.arxiv_2407_03016`, and aligned with the formulations used in the author's proofs:

1. **Support orthogonality vs. pointwise set disjointness for $\mathbf{r} \perp \mathbf{s}$ (`main.tex` line 791 vs. line 1603;  line 950 and  line 1124)**
   - *Source text*: In Section 3.2 (`main.tex` line 791, `arXiv:2407.03016v1`), $\mathbf{r} \perp \mathbf{s}$ is introduced as $r(i) \cap s(i) = \emptyset$ for all $1 \le i \le n$, whereas Section 3.3 (`main.tex` line 1603) recalls $\mathbf{r} \perp \mathbf{s}$ as support disjointness $r(i) = \emptyset \vee s(i) = \emptyset$ for all $1 \le i \le n$.
   - *Discrepancy & counterexample*: Under pointwise set disjointness $r(i) \cap s(i) = \emptyset$ alone, two nonempty disjoint sets $A, B \subseteq \mathbb{R}^2$ at the same sequence index merge into $A \cup B$ in $\mathbf{s}_1 \oplus \mathbf{s}_2$, falsifying both the additivity rule F of  ($\mathbf{r}' \prec_{\mathbf{t}} (\mathbf{s}_1 \oplus \mathbf{s}_2) \implies \mathbf{r}' \prec_{\mathbf{t}} \mathbf{s}_1$) and the split self-precedence implication of . This is formalized on `Plane` in `errata_pointwiseDisjoint_refutes_additivity_and_lem3_2_12` (`Papers/arxiv_2407_03016/OffspringConsistency.lean`).
   - *Formalization*: `SeqOrthogonal` (`Papers/arxiv_2407_03016/Offspring.lean`) adopts the support-disjointness formulation $r(i) = \emptyset \vee s(i) = \emptyset$ of line 1603 (`SeqPointwiseDisjoint` retains $r(i) \cap s(i) = \emptyset$), under which `seqPrec_rule_F` and `lem3_2_12` hold unconditionally.

2. **Second argument in dust core-invariance ( item 4), `main.tex` line 813)**
   - *Source text*: Item 4) of Definition 3.2.1 (`main.tex` line 813, `arXiv:2407.03016v1`) prints $(t \setminus t_1) \otimes \mathbf{s}(t, t_1) \equiv (\bar{t} \setminus \bar{t}_1) \otimes \mathbf{s}(\bar{t}, \bar{t})$ for $(t, t_1), (\bar{t}, \bar{t}_1) \in \tau$ with $t \setminus t_1 = \bar{t} \setminus \bar{t}_1$, writing $\mathbf{s}(\bar{t}, \bar{t})$ in place of $\mathbf{s}(\bar{t}, \bar{t}_1)$ (compare `main.tex` line 1088, where $\mathbf{s}(\bar{t}, \bar{t}_1)$ is used).
   - *Discrepancy & counterexample*: Because $\bar{t} \setminus \bar{t} = \emptyset \notin \mathcal{T}$, the diagonal pair $(\bar{t}, \bar{t})$ never belongs to the space of souls $\tau_0$, and extending a valid dust map by $\emptyset$ outside $\tau_0$ gives a counterexample to the printed equivalence; see `errata_diagonal_dust_refutes_df3_2_1_item4` (`Papers/arxiv_2407_03016/OffspringConsistency.lean`).
   - *Formalization*: `IsDust` (`Papers/arxiv_2407_03016/Offspring.lean`) states item 4) with $\mathbf{s}(\bar{t}, \bar{t}_1)$, matching line 1088 and downstream applications.

3. **Forward-difference operator $\Delta_1$ on the second factor in  part A.3) (`main.tex` line 1741)**
   - *Source text*: In Corollary 3.3.15 ( part A.3), `main.tex` line 1741, `arXiv:2407.03016v1`), the first orthogonality relation for $\mathbf{t}^{\#}(t, t_1) = \hat{\mathbf{t}}^\ast(t, t_1) \oplus \doublehat{\mathbf{t}}^+(t, t_1)$ is printed as $(t_1 \otimes \Delta_1 \mathbf{t}^{\#}(t, t_1)) \perp ((t \setminus t_1) \otimes \mathbf{t}^{\#}(t, t_1))$, omitting $\Delta_1$ on the second factor (whereas  item 4) on line 1695 and Step III on line 1802 include $\Delta_1$ on both factors).
   - *Discrepancy & counterexample*: Whenever $t_1 \ne \emptyset$, the station $\hat{\mathbf{t}}^\ast(t, t_1)$ has at least one positive forward difference, while at every index $k$ the set $(t \setminus t_1) \cap \mathbf{t}^{\#}(k) = \doublehat{\mathbf{t}}^+(k) \in \mathcal{F}_{\beta'}$ is nonempty, so the unedited relation fails (`not_seqOrthogonal_seqInter_forwardDiff_seqAdd` and `erratum_glued_net_orthogonal_counterexample` in `Papers/arxiv_2407_03016/StretchAndGlue.lean`).
   - *Formalization*: `glued_net_and_antiNet_properties` and `exists_glued_net_and_antiNet` (`Papers/arxiv_2407_03016/StretchAndGlue.lean`) prove $(t_1 \otimes \Delta_1 \mathbf{t}^{\#}(t, t_1)) \perp ((t \setminus t_1) \otimes \Delta_1 \mathbf{t}^{\#}(t, t_1))$, matching  item 4) and Step III of .

4. **Supremum vs. minimum in the definition of $\delta(\varrho, \bar{\varrho})$ (`main.tex` line 2130;  and )**
   - *Source text*: In Section 3.3.D (`main.tex` line 2130, `arXiv:2407.03016v1`), $\delta(\varrho, \bar{\varrho})$ is described as the *smallest* positive number $\delta$ for which $\|\mathbf{z}\| \ge \gamma' / 3 - \delta$ and $d(\mathbf{z}, B((0, -\varrho), \varrho)) \le \delta$ imply $\mathbf{z} \in B((0, -\bar{\varrho}), \bar{\varrho})$ for all $\mathbf{z} \in \mathbb{R}^2$.
   - *Discrepancy & counterexample*: Decreasing $\delta > 0$ strengthens both premises $\|\mathbf{z}\| \ge \gamma' / 3 - \delta$ and $d(\mathbf{z}, B((0, -\varrho), \varrho)) \le \delta$, so the set of admissible positive radii is nonempty and downward-closed on $(0, \infty)$ with infimum $0$, and therefore admits no smallest positive element (`erratum_cutStepRadius_no_least_pos` and `erratum_cutStepRadius_concrete_no_least_pos` in `Papers/arxiv_2407_03016/CutPerturbation.lean`).
   - *Formalization*: `cutStepRadius` (`Papers/arxiv_2407_03016/CutPerturbation.lean`) defines $\delta(\varrho, \bar{\varrho})$ via `sSup` (the *largest* positive admissible radius), which is strictly positive and admissible (`cutStepRadius_pos`, `isAdmissibleCutStep_cutStepRadius`) and yields  and  as stated.

## Source & Attribution

- **Title**: *The Convex Peano Curve Does Exist*
- **Author(s)**: Adam Paszkiewicz
- **Copyright**: Copyright © 2024 Adam Paszkiewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03016 (`arXiv:2407.03016v1`, `arXiv:2407.03016v1`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, lemmas, corollaries, and theorems in `main.tex` (`arXiv:2407.03016v1`) are formalized in `namespace Papers.arxiv_2407_03016` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses. Four minor notational slips in intermediate definitions and statements are documented with compiling planar counterexamples and amended formulations in `## Formalization Notes`.

Key formalized results include:

- **Main Theorem**: `exists_convexPeanoCurve` (and `exists_nonResting_convexPeanoCurve_of_mem_compactConvexBodies`) proves that every nonempty closed bounded convex subset $T \subseteq \mathbb{R}^2$ admits a convex Peano curve $f : [0, 1] \to T$ mapping every subinterval of $[0, 1]$ onto a convex subset of $T$, which is non-resting whenever $\mathrm{int}(T) \ne \emptyset$.
- **Fundamental Construction**: `exists_refining_setPopulations` constructs, for any compact convex body $T \in \mathcal{T}$, a refining hierarchy of set populations $\mathbf{t}(j) \in \mathcal{T}^{M(j)}$ whose maximum cell diameter converges to $0$.
- **Convex Surjections on Topological Vector Spaces**: `exists_continuous_convex_surjection_of_nonconstant_clm` constructs continuous surjections $h : X \to T$ from any real or complex topological vector space $X$ carrying a continuous linear functional non-constant on a convex set $K \subseteq X$ onto any nonempty compact convex planar set $T$, with $h(K) = T$ and $h(L)$ convex for every convex $L \subseteq K$ (instantiated on $\mathbb{C}$ in `exists_nonAffine_continuous_convex_surjection_complex`).
- **Offspring of Strictly Convex Souls**: `exists_offspringOfSouls_diamX_le` and `exists_offspringOfSouls_diamY_le` establish uniform even-length offspring of souls from $\tau_{\beta\gamma}$ into $\tau_{\beta'\gamma'}$ with directional diameters at most $11\gamma$.
- **Global $\varrho$-Convexity, Packs, Nets, and Anti-Order**: `IsSoulPopulation.isSetPopulation`, `isSoulPopulation_antiOrder`, `IsPack.mem_rhoConvexFamily`, `rhoConvexFamily_tfae`, and `exists_station_uniform`.

## Module Map

| Module | Contents & Source Sections |
|:--- |:--- |
| `Papers/arxiv_2407_03016/Defs.lean` | Euclidean plane $\mathbb{R}^2$, symmetries $I_{xy}, I_x$, compact convex bodies $\mathcal{T}$, separated sets, convex Peano curves, Section 1.4, $\mathcal{F}_\varrho$, souls, nets, relative nets, and stations. |
| `Papers/arxiv_2407_03016/ConditionalCurve.lean` | Section 1.2 Pach–Rogers doubling and Chapter 2 conditional construction. |
| `Papers/arxiv_2407_03016/Souls.lean` | Section 3.1 sequence difference/mask operators, regular and consistent soul sequences, soul populations, and convex-union criterion (–, ). |
| `Papers/arxiv_2407_03016/Offspring.lean` | Section 3.2 sequence orthogonality, dilation, equivalence, anti-order, block embeddings, dust, anti-dust, filling, and offspring of souls. |
| `Papers/arxiv_2407_03016/OffspringRegularity.lean` | Section 3.2 block-union recovery, regularity under anti-order, signed masks, and precedence rules F–J. |
| `Papers/arxiv_2407_03016/OffspringConsistency.lean` | Section 3.2 $\Theta$-sequences, structural lemmas (–), main anti-order theorem, and Section 3.2 counterexamples. |
| `Papers/arxiv_2407_03016/StrictConvexity.lean` | Section 3.3.C boundary components $\partial^\pm$, minimal-distance projection $P_s x$, tangent discs $B(s, x)$, excised components $E(s, x)$, $\varrho$-cuts $C(s, x)$, and –. |
| `Papers/arxiv_2407_03016/PlanarBows.lean` | Orthonormal coordinate frames, rigid motions, circular arcs, $\varrho$-bows, and bow inclusion. |
| `Papers/arxiv_2407_03016/BowsAndCuts.lean` | Disjointness of $\partial^- E(t, x)$ from $\mathrm{int}(t)$ and global cut characterization of $\mathcal{F}_\varrho$. |
| `Papers/arxiv_2407_03016/PacksAndStations.lean` | Separated intermediate bodies, Section 3.3.B six-tuple packs (, –), and stations from relative nets. |
| `Papers/arxiv_2407_03016/CutPerturbation.lean` | Section 3.3.D excised-cut distance bound, supremal admissible cut-step radius $\delta(\varrho, \bar{\varrho})$, and intermediate $\bar{\varrho}$-convex refinement. |
| `Papers/arxiv_2407_03016/NetConstruction.lean` | Section 3.3.D small-step relative nets, Hausdorff-distance advance, uniform relative nets, and uniform stations. |
| `Papers/arxiv_2407_03016/SkeletonsAndAntiNets.lean` | Section 3.3.A coordinate skeletons, anti-nets, horizontal reflection dualities, $\mathcal{F}_{\beta'}$ intersection closure, and soul populations from net/anti-net pairs. |
| `Papers/arxiv_2407_03016/StretchAndGlue.lean` | Section 3.3.A sequence stretches (–), station-net gluing, and gluing orthogonality counterexample. |
| `Papers/arxiv_2407_03016/StrictOffspring.lean` | Section 3.3.A construction of nets and anti-nets via stations and offspring of strictly convex souls. |
| `Papers/arxiv_2407_03016/MainTheorem.lean` | Section 3.4 affine normalization, refining set populations, Theorem A, Corollary 3.4.2, and concrete witnesses on $[-1, 1]^2$, $\overline{B}(0, 1)$, and $\mathbb{C}$. |
