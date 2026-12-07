# Modal Reduction Principles: A Parametric Shift to Graphs (`arXiv:2403.14026v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions, theorems, worked examples, case studies, and correspondence tables of `arXiv:2403.14026v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or unproven hypotheses.

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips encountered in the compiled LaTeX source (`MRP_graph.tex`, `arXiv:2403.14026v1`) of Willem Conradie, Krishna Manoorkar, Alessandra Palmigiano, and Mattia Panettiere, *"Modal reduction principles: a parametric shift to graphs"*, together with the repaired Lean 4 formulations and compiling counterexamples on genuine carriers under standard Lean axioms.

---

### 1. Introductory Comparison Table, Polarity-Based Row (`arXiv:2403.14026v1`, §1, `MRP_graph.tex`, line 272)

- **Compiled source text**: In the comparison table of correspondents for $\Box p \vdash \Box\Box p$ in Section 1 (`MRP_graph.tex`, line 272), the polarity-based frame row reads
  $$\forall a\forall x \, (a I x \Rightarrow \forall y \, (\forall b \, (b R_\Box x \Rightarrow b I y) \Rightarrow a I y)).$$
- **Note**: The outer premise and conclusion write $I$ in place of $R_\Box$. Unravelling the $\mathsf{PRel}_{\mathcal{L}}$-inequality $R_\Box \subseteq R_\Box \, ;_I \, R_\Box$ established in Section 6.4 (`MRP_graph.tex`, line 2580) and Table 3 (`MRP_graph.tex`, line 2623) gives
  $$\forall a\forall x \, (a R_\Box x \Rightarrow \forall y \, (\forall b \, (b R_\Box x \Rightarrow b I y) \Rightarrow a R_\Box y)).$$
- **Lean formalization and counterexample** (`Papers/arxiv_2403_14026/PolarityLifting.lean`):
  - Repaired equivalence: `Papers.arxiv_2403_14026.PolarityBasedFrame.modelsPRelLe_relBox_compIAX_iff` and `Papers.arxiv_2403_14026.validSequent_box_le_box_box_polarity_iff`.
  - Literal display predicate and counterexample: `Papers.arxiv_2403_14026.IsPolBoxTransLiteral` and `Papers.arxiv_2403_14026.not_isPolBoxTransLiteral_ofGraphBasedFrame_univ_fin2` (the lifted polarity frame $\mathbb{P}_{\mathbb{F}}$ of the two-element universal Kripke frame $(\mathrm{Fin}\,2, \mathrm{Fin}\,2 \times \mathrm{Fin}\,2)$ satisfies $\Box p \vdash \Box\Box p$ and $R_\Box \subseteq R_\Box \, ;_I \, R_\Box$ since $R_\Box^{\mathbb{P}} = \varnothing$, whereas the literal formula with outer $I = \Delta^c$ fails at $(a, x, y) = (0, 1, 0)$).

---

### 2. Introductory Comparison Table, Graph-Based Row (`arXiv:2403.14026v1`, §1, `MRP_graph.tex`, line 273)

- **Compiled source text**: In the same comparison table (`MRP_graph.tex`, line 273), the graph-based frame correspondent of $\Box p \vdash \Box\Box p$ reads
  $$\forall z_1\forall z_2\forall z_3 \, ((\forall z_4 \, (z_3 E z_4 \Rightarrow z_4 R_\Box z_1) \;\&\; z_2 R_\Box z_3) \Rightarrow z_2 R_\Box z_1).$$
- **Note**: Because $E^{[1]}[B] = \{z_3 \in Z \mid \forall z_4 \in B, \, (z_4, z_3) \notin E\}$ (`MRP_graph.tex`, §2.1, equation `(1)`), membership $z_3 \in E^{[1]}[R_\Box^{[0]}[\{z_1\}]]$ contraposes to $\forall z_4 \, (z_4 E z_3 \Rightarrow z_4 R_\Box z_1)$ rather than $z_3 E z_4 \Rightarrow z_4 R_\Box z_1$. The two orientations agree when $E$ is symmetric, but differ on directed reflexive graphs.
- **Lean formalization and counterexample** (`Papers/arxiv_2403_14026/HyperConstructivistSpaces.lean`):
  - Repaired equivalence and symmetric-graph agreement: `Papers.arxiv_2403_14026.GraphBasedFrame.compBox_relBox_subset_iff_forall` and `Papers.arxiv_2403_14026.GraphBasedFrame.compBox_relBox_subset_iff_forall_of_isSymm`.
  - Counterexample on a directed reflexive graph: `Papers.arxiv_2403_14026.pentagonPawlakFrame_not_transposed_box_four` (`pentagonPawlakFrame` on $\mathrm{Fin}\,3$ with $R_\Diamond = D$ and $R_\Box = E$ validates $\Box p \vdash \Box\Box p$ and satisfies $R_\Box \;;_\Box\; R_\Box \subseteq R_\Box$, while the $z_3 E z_4$ orientation fails at $(z_1, z_2, z_3) = (2, 0, 1)$).

---

### 3. Generalized Fuzzy Approximation Space Conditions (`arXiv:2403.14026v1`, §2.3, Definition 9, `MRP_graph.tex`, lines 634–635)

- **Compiled source text**: In the paper's Definition 9 reviewing generalized fuzzy approximation spaces $\mathbb{X} = (W, U, R)$ with $U = W$ (`MRP_graph.tex`, §2.3, lines 625–638, citing Wu–Zhang (2004, *Information Sciences* 159, Definition 4)), items 2 and 3 read:
  - Line 634: *"symmetric if $R(x, y) = R(y, z)$ for all $x, y \in U$."*
  - Line 635: *"transitive if $R(x, z) \ge \bigvee_{y \in U} (R(x, y) \wedge R(y, x))$ for all $x, z \in U$."*
- **Note**: Both displays in the paper's Definition 9 contain minor variable-name slips relative to Wu–Zhang (2004, Definition 4) and Proposition 2 (§2.3, `MRP_graph.tex`, lines 652–660): symmetry should read $R(x, y) = R(y, x)$ for all $x, y \in W$, and max-min transitivity should read $\bigvee_{y \in W} (R(x, y) \wedge R(y, z)) \le R(x, z)$ for all $x, z \in W$. Quantifying $R(x, y) = R(y, z)$ universally forces $R$ to be constant, while $\bigvee_y (R(x, y) \wedge R(y, x)) \le R(x, z)$ holds vacuously for every asymmetric relation even when $\overline{R}(\overline{R}(A)) \le \overline{R}(A)$ fails.
- **Lean formalization and counterexamples** (`Papers/arxiv_2403_14026/RoughAlgebras.lean`):
  - Amended definitions and Proposition 2 correspondences: `Papers.arxiv_2403_14026.IsFuzzySymmetric`, `Papers.arxiv_2403_14026.isFuzzySymmetric_iff_fuzzyLower_compl_singleton`, `Papers.arxiv_2403_14026.isFuzzySymmetric_iff_fuzzyUpper_singleton`, `Papers.arxiv_2403_14026.IsFuzzyTransitive`, `Papers.arxiv_2403_14026.isFuzzyTransitive_iff_fuzzyUpper_fuzzyUpper_le`, and `Papers.arxiv_2403_14026.isFuzzyTransitive_iff_fuzzyLower_le_fuzzyLower`.
  - Literal predicates and counterexamples: `Papers.arxiv_2403_14026.IsFuzzySymmetricLiteral`, `Papers.arxiv_2403_14026.IsFuzzySymmetricLiteral.const_rel`, `Papers.arxiv_2403_14026.crispIdFuzzyRel_fuzzyLower_and_fuzzyUpper_symm`, and `Papers.arxiv_2403_14026.not_isFuzzySymmetricLiteral_crispIdFuzzyRel` on $\mathrm{Fin}\,2$; `Papers.arxiv_2403_14026.IsFuzzyTransitiveLiteral`, `Papers.arxiv_2403_14026.isFuzzyTransitiveLiteral_chainFuzzyRel`, and `Papers.arxiv_2403_14026.not_fuzzyUpper_idempotent_chainFuzzyRel` on $\mathrm{Fin}\,3$.

---

### 4. Round-Trip Frame Isomorphism Hypotheses (`arXiv:2403.14026v1`, §2.4, Proposition 5, `MRP_graph.tex`, lines 848–856)

- **Compiled source text**: Proposition 5 (§2.4, `MRP_graph.tex`, lines 848–856) states: *"For any graph-based frame $\mathbb{F}$, and any Kripke frame $\mathbb{X}$, $\mathbb{F}_{\mathbb{X}_{\mathbb{F}}} \cong \mathbb{F}$ and $\mathbb{X}_{\mathbb{F}_{\mathbb{X}}} \cong \mathbb{X}$."*
- **Note**: In the immediately preceding Definition 11 (§2.4, `MRP_graph.tex`, lines 837–840), $\mathbb{X}_{\mathbb{F}} = (Z, R_\Box)$ is defined specifically for graph-based frames $\mathbb{F} = ((Z, E), R_\Diamond, R_\Box)$ satisfying $E = \Delta$ and $R_\Diamond = R_\Box$. Proposition 5 leaves those two domain conditions implicit; without them, $\mathbb{F}_{\mathbb{X}}$ always has a distributive powerset-isomorphic concept lattice, whereas general graph-based frames can have non-distributive concept lattices.
- **Lean formalization and counterexample** (`Papers/arxiv_2403_14026/GraphBasedFrames.lean`):
  - Repaired round-trip identities and isomorphism: `Papers.arxiv_2403_14026.GraphBasedFrame.toKripke_ofKripke`, `Papers.arxiv_2403_14026.GraphBasedFrame.ofKripke_toKripke`, and `Papers.arxiv_2403_14026.GraphBasedFrame.nonempty_iso_ofKripke_toKripke` (under `F.edge = SetRel.id` and `F.relDia = F.relBox`).
  - Counterexample without $E = \Delta$: `Papers.arxiv_2403_14026.GraphBasedFrame.isEmpty_iso_ofKripke_pentagonFrame` (proving `IsEmpty (Iso (ofKripke R) pentagonFrame)` for every Kripke frame $(S, R)$, since `pentagonFrame` on $\mathrm{Fin}\,3$ has concept lattice $N_5$).

---

### 5. Blue-Arrow Assignments in the *Rashomon* Hasse Diagrams (`arXiv:2403.14026v1`, §3.2, `MRP_graph.tex`, lines 1364–1511)

- **Compiled source text**: Section 3.2 (`MRP_graph.tex`, lines 1364–1511) presents three Hasse diagrams for the modalities of the bandit ($b$), wife ($\ell$), and samurai ($s$) on the nine-element *Rashomon* concept lattice, stating that red descending arrows represent $\Box_u$ and blue ascending arrows represent $\Diamond_u$.
- **Note**: While the red descending arrows match $\Box_b$, $\Box_\ell$, and $\Box_s$, the blue ascending arrows drawn in the first diagram ($s \mapsto bs$, $\ell s \mapsto b\ell s$), second diagram ($b \mapsto b\ell$, $bs \mapsto b\ell s$), and third diagram ($b \mapsto bs$, $b\ell \mapsto b\ell s$) are not left adjoints to $\Box_b$, $\Box_\ell$, and $\Box_s$: the first and third diagrams interchange $\Diamond_b$ ($b \mapsto bs$, $b\ell \mapsto b\ell s$) and $\Diamond_s$ ($s \mapsto bs$, $\ell s \mapsto b\ell s$), and the second diagram shifts the moved elements of $\Diamond_\ell$ ($\ell \mapsto b\ell$, $\ell s \mapsto b\ell s$) to $\{b, bs\}$. All algebraic properties stated in lines 1513–1517 hold verbatim for the true adjoint operators $\Diamond_u \dashv \Box_u$.
- **Lean formalization and counterexamples** (`Papers/arxiv_2403_14026/CaseStudies.lean`):
  - True operator tables, adjunctions, and collective recovery identities: `Papers.arxiv_2403_14026.rashomonBoxB_values` through `Papers.arxiv_2403_14026.rashomonDiaS_values`, `Papers.arxiv_2403_14026.RashomonMainChar.gc_dia_box`, `Papers.arxiv_2403_14026.rashomonBoxB_sup_rashomonBoxL_sup_rashomonBoxS`, and `Papers.arxiv_2403_14026.rashomonDiaB_inf_rashomonDiaL_inf_rashomonDiaS`.
  - Non-adjunction counterexamples for the literal TikZ blue-arrow maps: `Papers.arxiv_2403_14026.not_galoisConnection_tikzBlueB_rashomonBoxB`, `Papers.arxiv_2403_14026.not_galoisConnection_tikzBlueL_rashomonBoxL`, and `Papers.arxiv_2403_14026.not_galoisConnection_tikzBlueS_rashomonBoxS`.

---

### 6. Two-Sided $E$-Compatibility in Homogeneous and $\ast$-Compositions (`arXiv:2403.14026v1`, §5.1, Lemma 8(2), `MRP_graph.tex`, lines 1741 and 1750–1758)

- **Compiled source text**: Lemma 8, item 2 (§5.1, `MRP_graph.tex`, line 1741) states: *"if $R$ is $E$-compatible, then so are $R \;;_\Diamond\; T$, $R \;;_\Box\; T$, and $R \ast T$"*, and its proof (lines 1750–1758) verifies only the left-polar singleton Galois-stability identity $((R \;;_\Diamond\; T)^{[0]}[\{a\}])^{[10]} = (R \;;_\Diamond\; T)^{[0]}[\{a\}]$.
- **Note**: Full $E$-compatibility in Definition 10 (§2.4, `MRP_graph.tex`, lines 774–776) is two-sided, requiring Galois stability of both lower polars $S^{[0]}[\{y\}]$ and upper polars $S^{[1]}[\{b\}]$. Compatibility of $R$ alone guarantees left-polar singleton Galois stability of $R \;;_\Diamond\; T$, $R \;;_\Box\; T$, and $R \ast T$, and compatibility of both $R$ and $T$ guarantees full two-sided compatibility of $R \;;_\Diamond\; T$ and $R \;;_\Box\; T$ (which suffices for the monoid structure and for Lemma 8, items 3–4). However, upper-polar stability can fail for $R \;;_\Diamond\; T$ when $T$ is not compatible, and fails for $R \ast T$ even when $R = T = E$.
- **Lean formalization and counterexamples** (`Papers/arxiv_2403_14026/RelationalCompositions.lean`):
  - One-sided singleton stability from $R$ alone and two-sided closure of $\;;_\Diamond$ and $\;;_\Box$: `Papers.arxiv_2403_14026.ReflexiveGraph.IsDiaCompatible.cl01_relSqLower_compDia_singleton`, `Papers.arxiv_2403_14026.ReflexiveGraph.IsDiaCompatible.cl01_relSqLower_compAst_singleton`, `Papers.arxiv_2403_14026.ReflexiveGraph.IsBoxCompatible.cl10_relSqLower_compBox_singleton`, `Papers.arxiv_2403_14026.ReflexiveGraph.IsBoxCompatible.cl10_relSqLower_compAst_singleton`, `Papers.arxiv_2403_14026.ReflexiveGraph.IsDiaCompatible.compDia`, and `Papers.arxiv_2403_14026.ReflexiveGraph.IsBoxCompatible.compBox`.
  - Counterexamples on `pentagonGraph` ($\mathrm{Fin}\,3$): `Papers.arxiv_2403_14026.not_isBoxCompatible_compAst_pentagonEdge`, `Papers.arxiv_2403_14026.not_isDiaCompatible_compAst_pentagonEdge`, and `Papers.arxiv_2403_14026.not_forall_isDiaCompatible_compDia_pentagon`.

---

### 7. Heterogeneous Composition Order and Adjoint Constants in $\mathsf{PRel}_{\mathcal{L}}$ (`arXiv:2403.14026v1`, §6.4, `MRP_graph.tex`, lines 2522–2526)

- **Compiled source text**: Section 6.4 (`MRP_graph.tex`, lines 2522–2526) recalls the four-sorted grammar of $\mathsf{PRel}_{\mathcal{L}}$ as
  $$\mathsf{T}_{A\times X} \ni \beta ::= I \mid R_\Box \mid \beta \, ;_I \, \beta \mid \rho ; \beta \mid \beta ; \lambda, \qquad \mathsf{T}_{A\times A} \ni \rho ::= \delta ; \beta,$$
  $$\mathsf{T}_{X\times A} \ni \delta ::= J \mid R_\Diamond \mid \delta \, ;_I \, \delta \mid \lambda ; \delta \mid \delta ; \rho, \qquad \mathsf{T}_{X\times X} \ni \lambda ::= \beta ; \delta.$$
- **Note**: Two minor slips appear relative to the sorted polarity compositions in Conradie et al. (2022) and the subsequent formulas in Section 6.4 (lines 2538–2539) and Table 3 (`MRP_graph.tex`, lines 2613–2651):
  1. Because $\beta \subseteq A \times X$ and $\delta \subseteq X \times A$, heterogeneous composition $M ; N = \{(u, v) \mid u \in M^{(0)}[N^{(0)}[\{v\}]]\}$ yields $\beta ; \delta \subseteq A \times A$ (`PRelTerm .obj .obj`) and $\delta ; \beta \subseteq X \times X$ (`PRelTerm .attr .attr`), reversing the factor orders printed in lines 2523 and 2525; even when $A = X$, $\beta ; \delta$ and $\delta ; \beta$ define distinct relations in general.
  2. Lines 2522 and 2524 omit the $\mathcal{L}^*$ adjoint relation constants $R_{\blacksquare} \in \mathsf{T}_{A \times X}$ and $R_{\Diamondblack} \in \mathsf{T}_{X \times A}$, which are required to form $R_{\mathsf{LA}(\psi)}$, $R_{\mathsf{RA}(\varphi)}$, $R_{\chi[\mathsf{LA}(\alpha)/p]}$, and $R_{\zeta[\mathsf{RA}(\delta)/p]}$ in lines 2538–2539 and appear explicitly throughout Table 3.
- **Lean formalization and counterexample** (`Papers/arxiv_2403_14026/PolarityLifting.lean` and `Papers/arxiv_2403_14026/ParametricCorrespondenceTable.lean`):
  - Repaired sort-indexed syntax and correspondence theorems: `Papers.arxiv_2403_14026.PRelSort`, `Papers.arxiv_2403_14026.PRelTerm` (with constructors `.relBlackBox : PRelTerm .obj .attr`, `.relBlackDia : PRelTerm .attr .obj`, and `.compHet : PRelTerm s₁ s₂ → PRelTerm s₂ s₃ → PRelTerm s₁ s₃`), `Papers.arxiv_2403_14026.InductiveMRPTypeA.validSequent_polarityBasedFrame_iff`, `Papers.arxiv_2403_14026.InductiveMRPTypeB.validSequent_polarityBasedFrame_iff`, and `Papers.arxiv_2403_14026.table3_reflDia_typeB`–`Papers.arxiv_2403_14026.table3_denseBox_typeA`.
  - Witness separating $\beta ; \delta$ from $\delta ; \beta$ when $A = X$: `Papers.arxiv_2403_14026.polCompHet_relBox_relDia_ne_on_fin2` (exhibiting a lifted `PolarityBasedFrame (Fin 2) (Fin 2)` with `polCompHet P.relBox P.relDia ≠ polCompHet P.relDia P.relBox`).

## Source & Attribution

- **Title**: *Modal reduction principles: a parametric shift to graphs*
- **Author(s)**: Willem Conradie, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere
- **Copyright**: Copyright © 2024 Willem Conradie, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14026 (`arXiv:2403.14026v1`, 2024-03-20); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2403_14026` and are exported by `Papers/arxiv_2403_14026.lean`, building on `Mathlib` formal concept lattices (`Concept`, `upperPolar`, `lowerPolar`), binary relations (`SetRel`), Galois connections (`GaloisConnection`), and `PaperLib` modal correspondence and complete-lattice foundations:

1. **`Papers/arxiv_2403_14026/RelationalApproximation.lean`** (§2.1–§2.2):
   Relational round and square polar brackets $T^{(1)}, T^{(0)}, T^{[1]}, T^{[0]}$, contravariant Galois adjunctions, union-to-intersection laws, semantic modal operators $\langle T \rangle$ and $[T]$ (Lemmas 1–2), Pawlak and generalized approximation spaces, and crisp Sahlqvist frame correspondences (Proposition 1).
2. **`Papers/arxiv_2403_14026/RoughAlgebras.lean`** (§2.3):
   Topological quasi-Boolean algebras (`tqBa`, `tqBa5`, `IA1`–`IA3`, pre-rough and rough algebras), rough lattices, rough Heyting algebras, abstract and concrete conceptual rough algebras (`acra`, `cra`), Cattaneo abstract approximation spaces, Yao rough membership and probabilistic $(\alpha, \beta)$-approximations, and Wu–Zhang fuzzy approximation spaces and correspondences (Proposition 2).
3. **`Papers/arxiv_2403_14026/GraphBasedFrames.lean`** (§2.4, Part 1):
   Syntax and minimal sequent logic $\mathbf{L}$ of basic normal non-distributive modal logic $\mathcal{L}$ and its adjoint expansion $\mathcal{L}^*$, algebraic soundness over normal lattice expansions, reflexive graphs $\mathbb{G} = (Z, E)$ and their concept lattices $\mathbb{G}^+$ (Lemma 3, Proposition 3), $\Box$- and $\Diamond$-$E$-compatibility characterizations (Lemma 4), graph-based $\mathcal{L}$-frames and complex-algebra adjoint pairs $\langle R_{\Diamondblack} \rangle \dashv [R_\Box]$ and $\langle R_\Diamond \rangle \dashv [R_{\blacksquare}]$ (Lemma 5), and the Kripke-to-graph embedding $\mathbb{F}_{\mathbb{X}}$ (Propositions 4–5).
4. **`Papers/arxiv_2403_14026/GraphBasedModels.lean`** (§1 Figure 1, §2.4, Part 2):
   Graph-based $\mathcal{L}$-models $\mathbb{M} = (\mathbb{F}, V)$, simultaneous relational satisfaction $\Vdash$ and refutation $\succ$ on $\mathcal{L}^*$, extent/intent characterization and complex-algebra sequent equivalence $\mathbb{F} \models \varphi \vdash \psi \iff \mathbb{F}^+ \models \varphi \le \psi$ (Lemma 6), soundness of $\mathbf{L}$, failure of meta-linguistic excluded middle on the three-state pentagon model, and Kripke $\mathcal{L}$-frame semantics equivalence.
5. **`Papers/arxiv_2403_14026/InductiveMRP.lean`** (§2.5):
   Unary modal word grammars over $\mathcal{L}$ and $\mathcal{L}^*$, syntactic left and right adjoints $\mathsf{LA}$ and $\mathsf{RA}$ with complete-lattice Galois connections, type (a), type (b), and analytic inductive modal reduction principles, sound and equivalent ALBA reductions on complete lattices, graph-based frames, and Kripke $\mathcal{L}$-frames, and worked ALBA reductions (Example 1).
6. **`Papers/arxiv_2403_14026/CaseStudies.lean`** (§3.1–§3.2):
   Follower/source equilibrium laws on social-media information networks (§3.1) and the four-agent *Rashomon* reflexive graph (§3.2), proving that its concept lattice is a nine-element distributive lattice, constructing the compatible testimony relations $R_b, R_\ell, R_s$, verifying all six rough-approximation axioms and the collective recovery laws $\Box_b c \vee \Box_\ell c \vee \Box_s c = c$ and $\Diamond_b c \wedge \Diamond_\ell c \wedge \Diamond_s c = c$, and analyzing the Hasse diagrams.
7. **`Papers/arxiv_2403_14026/RelationalCompositions.lean`** (§5.1–§5.2, §6.1–§6.2 term maps):
   $E$-mediated compositions $\;;_\Diamond$, $\;;_\Box$ and heterogeneous composition $\ast$, discrete collapse to standard relational composition (Lemma 7), unit, polar, compatibility, monoid, and non-associativity results (Lemma 8, Remarks 2–3), relation algebras $\mathbb{F}^\ast$ and $\mathbb{X}^\ast$, relational languages $\mathsf{GRel}_{\mathcal{L}}$ and $\mathsf{KRel}_{\mathcal{L}}$, translation $\tau : \mathsf{GRel}_{\mathcal{L}} \to \mathsf{KRel}_{\mathcal{L}}$ (Lemma 9), and syntactic word-to-relation maps $R_\varphi, R_\psi, R_\chi, R_\zeta$.
8. **`Papers/arxiv_2403_14026/InductiveCorrespondents.lean`** (§6.1–§6.3):
   Concept-level and Kripke-level evaluation of modal words via relational terms (Lemmas 10–11), pure relational inclusion correspondents for all type (a), type (b), and analytic inductive MRPs (Proposition 6, equations `(3)`–`(12)`), shifting of $\mathsf{KRel}_{\mathcal{L}}$-inequalities to $\mathsf{GRel}_{\mathcal{L}}$-inequalities (`IsShifting`, Proposition 7), the main shifting theorem for all inductive MRPs (Theorem 1), and Examples 2–8.
9. **`Papers/arxiv_2403_14026/PolarityLifting.lean`** (§6.4, §1 line 272):
   Polarity-based $\mathcal{L}$-frames $\mathbb{P} = (A, X, I, R_\Diamond, R_\Box)$, $I$-compatibility and lifting $\mathbb{P}_{\mathbb{F}}$ of graph-based frames (Lemma 12), complex-algebra coincidence $\mathbb{P}_{\mathbb{F}}^+ = \mathbb{F}^+$, polarity compositions $;_I$ and $;$, the four-sorted relational language $\mathsf{PRel}_{\mathcal{L}}$ (including the $\mathcal{L}^*$ adjoint relation symbols $R_{\blacksquare}, R_{\Diamondblack}$ and well-sorted heterogeneous compositions $\beta ; \delta \in \mathsf{T}_{A \times A}$ and $\delta ; \beta \in \mathsf{T}_{X \times X}$), polarity frame correspondence, $I$- and $J$-lifting (`IsILifting`, `IsJLifting`), Theorem 2, and worked lifting examples (Example 9).
10. **`Papers/arxiv_2403_14026/HyperConstructivistSpaces.lean`** (§4, §7 Part 1, §1 line 273):
    Hyper-constructivist (evidentialist) approximation spaces ($E \subseteq R_\Box \;;_\Box\; R_{\blacksquare}$), $E$-reflexive, $E$-symmetric, $E$-transitive, and Pawlak subclasses, the full Section 4 seriality equivalence chain from $\Box a \le \Diamond a$, collapse to classical generalized approximation spaces when $E = \Delta$, Examples 10–12, all ten algebraic approximation laws on Pawlak hyper-constructivist approximation spaces (Proposition 8), and a concrete five-state Pawlak space on $\mathrm{Fin}\,3 \oplus \mathrm{Fin}\,2$ with non-symmetric non-transitive $E$, non-distributive concept lattice, and strict chain $\bot < \Box c < c < \Diamond c < \top$.
11. **`Papers/arxiv_2403_14026/ParametricCorrespondenceTable.lean`** (§7 Part 2, §8 Figure 2):
    Elementary frame classes $\mathbf{K}(s(p) \le t(p))$, $\mathbf{G}(s(p) \le t(p))$, and $\mathbf{P}(s(p) \le t(p))$, composite Kripke-to-polarity lifting via shifting followed by graph-to-polarity lifting, and all 13 Sahlqvist modal reduction principles (26 type-(a)/type-(b) rows) of Table 3 verified across $\mathsf{KRel}_{\mathcal{L}}$, $\mathsf{GRel}_{\mathcal{L}}$, and $\mathsf{PRel}_{\mathcal{L}}$ together with their shifting and lifting relationships.

Minor statement discrepancies and typographical slips noted during formalization (with compiling counterexamples) are documented in `## Formalization Notes`.
