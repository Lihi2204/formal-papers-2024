# On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of `arXiv:2402.08572v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axiom pillars or conditional hypotheses.

## Formalization Notes

**Source**: Murad Özkoç and Büşra Köstel, *"On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces"*, `arXiv:2402.08572v1` (2024-02-13), https://arxiv.org/abs/2402.08572.

Every definition, theorem, corollary, remark, and counterexample in Sections 2–4 of `arXiv:2402.08572v1` holds as stated and is formalized without additional hypotheses. We record one inline justification discrepancy in Section 3:

### 1. Inline Justification in Corollary 3.0.1 (`\label{15}`, `main.tex:130–132`, `arXiv:2402.08572v1`)

- **Compiled source text**:
  > *"Since the family of all open sets and the family of all regular open sets are the same in regular topological spaces, the sets $A_R^{\diamond}$ and $A^{\diamond}$ coincide in that spaces."*
- **Mathematical note**:
  - The stated conclusion $A_R^{\diamond} = A^{\diamond}$ in regular topological spaces holds as written, with no additional assumptions needed. More generally, $A_R^{\diamond} = A^{\diamond}$ holds in every semiregular topological space: for each open neighborhood $U$ of $x$, semiregularity (and in particular regularity, taking $V = \mathrm{int}(\overline{W})$ for an open neighborhood $W$ of $x$ with $\overline{W} \subseteq U$) provides a regular open neighborhood $V$ of $x$ with $V \subseteq U$, and downward closure of the primal $\mathcal{P}$ transfers $A^c \cup V^c \in \mathcal{P}$ to $A^c \cup U^c \subseteq A^c \cup V^c \in \mathcal{P}$.
  - However, the inline premise asserting that every open subset of a regular topological space is regular open does not hold in general, even on nonempty compact Hausdorff (hence normal and regular) metric spaces: in $[0, 2] \subseteq \mathbb{R}$, the punctured interval $[0, 2] \setminus \{1\} = [0, 1) \cup (1, 2]$ is open and dense, so $\mathrm{int}(\overline{[0, 2] \setminus \{1\}}) = [0, 2] \neq [0, 2] \setminus \{1\}$ (and similarly $\mathbb{R} \setminus \{0\}$ in $\mathbb{R}$ has $\mathrm{int}(\overline{\mathbb{R} \setminus \{0\}}) = \mathbb{R} \neq \mathbb{R} \setminus \{0\}$). Rather than open and regular open sets coinciding, what coincides with $\tau$ in every regular (or semiregular) space is the family $\tau_\delta$ of $\delta$-open sets, i.e., regular open sets form a topological base for $\tau$.
- **Lean 4 counterexamples to the inline premise (satisfying all standing assumptions)**:
  - `Papers.arxiv_2402_08572.exists_isOpen_not_isRegularOpen_Icc_zero_two` (`Papers/arxiv_2402_08572/RegularDiamond.lean`): exhibits an open subset of the nonempty compact Hausdorff (hence regular) space `Set.Icc (0 : ℝ) 2` that is not regular open.
  - `Papers.arxiv_2402_08572.exists_isOpen_not_isRegularOpen_real` (`Papers/arxiv_2402_08572/RegularDiamond.lean`): exhibits an open subset of Euclidean $\mathbb{R}$ that is not regular open.
- **Lean 4 proofs of the unaltered conclusion and its semiregular generalization**:
  - `Papers.arxiv_2402_08572.primalRegularDiamond_eq_localFun_of_regularSpace` (`Papers/arxiv_2402_08572/RegularDiamond.lean`)
  - `Papers.arxiv_2402_08572.primalRegularDiamond_eq_localFun_of_isSemiregularSpace` (`Papers/arxiv_2402_08572/RegularDiamond.lean`)

## Source & Attribution

- **Title**: On the Topology $\tau^{\diamond}_R$ of Primal Topological Spaces
- **Authors**: Murad Özkoç and Büşra Köstel
- **Source**: https://arxiv.org/abs/2402.08572 (formalized version: `arXiv:2402.08572v1`, submitted 2024-02-13; arXiv `math.GN`)
- **Copyright**: Copyright © 2024 Murad Özkoç, Büşra Köstel (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2402_08572.lean` and `Papers/arxiv_2402_08572/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the `arXiv:2402.08572v1` preprint, translating its definitions, theorems, corollaries, remarks, and counterexamples into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled sections, definitions, theorems, corollaries, remarks, and counterexamples of `arXiv:2402.08572v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Preliminaries (Section 2)**:
   - Regular open and regular closed subsets (`IsRegularOpen`, `TopologicalSpace.IsRegularClosed`), Stone–Veličko $\delta$-interior and $\delta$-closure (`TopologicalSpace.deltaInterior`, `TopologicalSpace.deltaClosure`), $\delta$-open and $\delta$-closed sets (`TopologicalSpace.IsDeltaOpen`, `TopologicalSpace.IsDeltaClosed`), Veličko's neighborhood characterizations and De Morgan dualities, and the semiregularization topology `TopologicalSpace.deltaTopology` ($\tau_\delta$).
   - Acharjee–Özkoç–Issaka set-theoretic primals (`Primal`), dual non-membership characterization (`Primal.iff_notMem`), order isomorphisms with filters and dual subset ideals (`Primal.orderIsoFilter`, `Primal.orderIsoIdealOp`), and the primal local function `Primal.localFun` ($A^{\diamond}$), primal closure `Primal.closure` ($\mathrm{cl}^{\diamond}$), and primal topology `Primal.topology` ($\tau^{\diamond}$).
2. **The $(\cdot)^{\diamond}_R$ Operator and Its Fundamental Properties (Section 3)**:
   - Defines `Papers.arxiv_2402_08572.primalRegularDiamond` ($A^{\diamond}_R = \{x \in X \mid \forall U \in RO(X, x),\, A^c \cup U^c \in \mathcal{P}\}$) and identifies it with `Primal.localFun` and `TopologicalSpace.localFunction` on the semiregularization $(X, \tau_\delta)$.
   - Proves $A^{\diamond}_R = A^{\diamond}$ on semiregular, regular, and compact Hausdorff spaces (see `## Formalization Notes` for a note on the inline justification in Corollary 3.0.1).
   - Proves all eight parts of Theorem 3.1 ($A^{\diamond} \subseteq A^{\diamond}_R$, $A^{\diamond}_R \subseteq A$ for $\delta$-closed $A$, $\emptyset^{\diamond}_R = \emptyset$, $\delta$-closedness of $A^{\diamond}_R$, $(A^{\diamond}_R)^{\diamond}_R \subseteq A^{\diamond}_R$, monotonicity, finite-union additivity, and binary-intersection inclusion), the $\delta$-open mixed-intersection inclusion $A \cap B^{\diamond}_R \subseteq (A \cap B)^{\diamond}_R$ (Theorem 3.2), the three-way characterization of $X^{\diamond}_R = X$ (Theorem 3.3), the nonemptiness criterion $A^{\diamond}_R \neq \emptyset \implies A^c \in \mathcal{P}$ and its contrapositive (Theorem 3.4 and Corollary 3.4.1), the set-difference identity $A^{\diamond}_R \setminus B^{\diamond}_R = (A \setminus B)^{\diamond}_R \setminus B^{\diamond}_R$ (Theorem 3.5), and invariance $(A \cup B)^{\diamond}_R = A^{\diamond}_R = (A \setminus B)^{\diamond}_R$ when $B^c \notin \mathcal{P}$ (Theorem 3.6).
   - Formalizes Examples 3.1–3.3 and Remarks 3.1–3.2 on genuine three-point topological spaces (`Fin 3`), establishing in particular that $(\cdot)^{\diamond}_R$ is neither a Čech nor a Kuratowski closure operator.
3. **The $\mathrm{cl}^{\diamond}_R$ Operator and $\tau^{\diamond}_R$ Topology (Section 4)**:
   - Defines `Papers.arxiv_2402_08572.primalRegularClosure` ($\mathrm{cl}^{\diamond}_R(A) = A \cup A^{\diamond}_R$), proves coincidence with $\mathrm{cl}^{\diamond}$ on semiregular, regular, and compact Hausdorff spaces, and verifies all six Kuratowski closure properties (Theorem 4.1 and Corollary 4.1.1).
   - Constructs the induced topology `Papers.arxiv_2402_08572.primalRegularTopology` ($\tau^{\diamond}_R$), proves $\tau^{\diamond}_R = \tau^{\diamond}$ on semiregular, regular, and compact Hausdorff spaces, establishes $\tau_\delta \subseteq \tau^{\diamond}_R \subseteq \tau^{\diamond}$ and the four-arrow openness diagram (Theorem 4.2 and Corollary 4.2.1), characterizes $\tau^{\diamond}_R$-open sets via regular open neighborhoods and proves every $A \notin \mathcal{P}$ is $\tau^{\diamond}_R$-open (Theorem 4.3), evaluates $\tau^{\diamond}_R$ at $\mathcal{P} = \emptyset$ and $\mathcal{P} = \mathcal{P}(X) \setminus \{X\}$ (Theorem 4.4), proves that $\{T \cap P' \mid T \in \tau_\delta,\, P' \notin \mathcal{P}\}$ is a topological basis for $\tau^{\diamond}_R$ (Theorem 4.5), and proves antitonicity of open-set families in $\mathcal{P}$ (Theorem 4.6).
   - Formalizes all four finite counterexamples of Section 4 (Examples 4.1–4.4 and Remarks 4.1–4.3) on `Fin 3`, and additionally constructs a continuum Hausdorff witness on Smirnov's $K$-topology $(\mathbb{R}, \tau_K)$ separating $\tau_\delta$, $\tau^{\diamond}_R$, $\tau_K$, and $\tau^{\diamond}$ simultaneously.

## Module Structure

| Paper Section | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `PaperLib/Topology/GeneralizedOpen/DeltaTopology.lean`, `PaperLib/Topology/Proximity/PrimalDiamond.lean`, `Papers/arxiv_2402_08572/RegularDiamond.lean` | `deltaInterior`, `deltaClosure`, `IsDeltaOpen`, `IsDeltaClosed`, `deltaTopology`, `Primal`, `Primal.iff_notMem`, `Primal.localFun`, `Primal.closure`, `Primal.topology` |
| Section 3 (The $(\cdot)^{\diamond}_R$ operator: theory) | `Papers/arxiv_2402_08572/RegularDiamond.lean` | `primalRegularDiamond`, `primalRegularDiamond_eq_localFun_of_regularSpace`, `isDeltaClosed_primalRegularDiamond`, `inter_primalRegularDiamond_subset_of_isDeltaOpen`, `primalRegularDiamond_univ_eq_univ_tfae`, `primalRegularDiamond_sdiff_eq` |
| Section 3 (Remarks 3.1–3.2, Examples 3.1–3.3, non-Kuratowski property) | `Papers/arxiv_2402_08572/DiamondCounterexamples.lean` | `example31Topology`, `example33Topology`, `not_isKuratowskiClosureOp_primalRegularDiamond_example31`, `not_inter_primalRegularDiamond_subset_example33` |
| Section 4 (The $\mathrm{cl}^{\diamond}_R$ operator and $\tau^{\diamond}_R$ topology) | `Papers/arxiv_2402_08572/RegularPrimalTopology.lean` | `primalRegularClosure`, `isKuratowskiClosureOp_primalRegularClosure`, `primalRegularTopology`, `isOpen_primalTopology_diagram`, `isOpen_primalRegularTopology_iff`, `isTopologicalBasis_primalRegularTopology`, `primalRegularTopology_mono`, `isOpen_primalRegularTopology_antitone`, `realKTopology_primalRegularTopology_strict_separation` |
| Umbrella export | `Papers/arxiv_2402_08572.lean` | Public re-export of all paper modules |
