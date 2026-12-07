# On Ideals of Affine Semigroups and Affine Semigroups with Maximal Embedding Dimension

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the preprint `arXiv:2405.14648v1` (*On ideals of affine semigroups and affine semigroups with maximal embedding dimension*, by J. I. García-García, R. Tapia-Ramos, and A. Vigneron-Tenorio), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered when formalizing J. I. García-García, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On ideals of affine semigroups and affine semigroups with maximal embedding dimension* (`arXiv:2405.14648v1`, `main.tex`). Each entry cites the exact compiled source location, states a compiling Lean counterexample on genuine affine semigroups, and identifies the amended theorem.

---

### 1. Proposition 14 (Initial-Segment Finiteness for Non-Graded Monomial Orders)

- **Source location**: `main.tex`, Section 3, Proposition 14 (lines 267–273).
- **Note**: Proposition 14 states that for any $\mathcal{C}$-semigroup $S$, any monomial order $\preceq$ on $\mathbb{N}^p$, and any $f \in \mathcal{C}_S$ with $f \succeq \mathrm{Fb}(S)$, a subset $T \subseteq \mathbb{N}^p$ is an $I(S)$-semigroup with $\mathrm{Fb}(T) = f$ if and only if
  $$T = X \sqcup \{x \in \mathcal{C}_S \mid x \succ f\} \cup \{0\}$$
  for a subset $X \subseteq A_S(f) = \{x \in S \mid x \prec f \text{ and } f - x \notin S\}$ closed under $+ S$ strictly below $f$. For non-graded monomial orders, initial segments $\{x \in \mathcal{C}_S \mid x \preceq c\}$ can be infinite; consequently $T$ need not be finitely generated (so it is neither an affine semigroup nor an $I(S)$-semigroup) and need not have finite complement in $\mathcal{C}_S$.
- **Lean counterexample**: `Papers.arxiv_2405_14648.proposition13_converse_counterexample_lex` in [`Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean`](Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean) takes $S = \mathbb{N}^2$ ($p = 2$), the lexicographic monomial order `MonomialOrder.lex`, $f = (1, 0) \succeq \mathrm{Fb}(S) = (0, 0)$, and $X = \emptyset$. The resulting submonoid
  $$T = \{(0,0)\} \cup \{(a,b) \in \mathbb{N}^2 \mid a \ge 2 \text{ or } (a = 1 \text{ and } b \ge 1)\}$$
  contains $(1, M + 1)$ for every $M \in \mathbb{N}$ and is not finitely generated.
- **Formalized statement**: `Papers.arxiv_2405_14648.isISemigroup_and_frobeniusElem_eq_iff` in [`Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean`](Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean) adds the initial-segment finiteness hypothesis $\forall c \in \mathcal{C}_S,\, \{x \in \mathcal{C}_S \mid x \preceq c\}.\mathrm{Finite}$ (satisfied by every graded monomial order) and proves the equivalence for $\mathcal{C}$-semigroup $I(S)$-semigroups $T$ with $\mathrm{Fb}(T) = f$.

---

### 2. Algorithm 3 and Example 17 (Ray-Minimality Filter on $B$)

- **Source location**: `main.tex`, Section 3, Algorithm 3 (lines 329–338) and Example 17 (lines 340–349).
- **Note**: Given a $\mathcal{C}$-semigroup $S$ and $M = \{m_1, \dots, m_t\} \subset S \setminus \{0\}$ with $m_i \in \tau_i \setminus \{0\}$, Algorithm 3 sets $B = \mathcal{H}((M + S) \cup \{0\}) \cap S$ and returns $\{((M \sqcup X) + S) \cup \{0\} \mid X \in \mathcal{P}(B)\}$ as $\{T \mid T \text{ is a } \mathcal{C}\text{-semigroup with } \bigcup_{i \in [t]} \mathrm{mult}_i(T) = \{m_1, \dots, m_t\}\}$. Whenever $B$ contains an element $x$ on an extremal ray $\tau_i$ strictly below $m_i$ (for instance $(5, 1) \in B$ when $M = \{(10, 2), (6, 2)\}$ in Example 17), adjoining $x \in X$ lowers the $i$-multiplicity of $((M \sqcup X) + S) \cup \{0\}$ strictly below $m_i$. Thus the unfiltered family over $\mathcal{P}(B)$ is a strict finite superset of the $I(S)$-semigroups with ray multiplicities $M$ (and, more broadly, arbitrary $\mathcal{C}$-semigroups with ray multiplicities $M$ need not be $I(S)$-semigroups).
- **Lean counterexample**: `Papers.arxiv_2405_14648.algorithm3_unfiltered_superset_example` in [`Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean`](Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean) takes $S = \mathbb{N}$ ($p = 1$) and $M = \{2\}$. Here $1 \in B = \mathcal{H}(2 + \mathbb{N} \cup \{0\}) \cap \mathbb{N} = \{1\}$, and choosing $X = \{1\} \in \mathcal{P}(B)$ yields $((M \sqcup X) + S) \cup \{0\} = \mathbb{N}$, whose ray multiplicity is $\{1\} \ne \{2\}$.
- **Formalized statement**: `Papers.arxiv_2405_14648.computeISemigroupsFixedMult` and `Papers.arxiv_2405_14648.mem_computeISemigroupsFixedMult_iff` in [`Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean`](Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean) filter $B$ to `fixedMultCandidateSet` (elements of $\mathcal{H}((M+S)\cup\{0\}) \cap S$ not strictly below $m_\tau$ along any extremal ray $\tau$), establishing exact membership equivalence for all $I(S)$-semigroups with $\bigcup_\tau \mathrm{mult}_\tau(T) = M$.

---

### 3. Algorithm 4 (Exclusion of $0$ from $\mathcal{A}$)

- **Source location**: `main.tex`, Section 5, Algorithm 4 (line 508).
- **Note**: Line 508 initializes $\mathcal{A} \leftarrow \bigcap_{i \in [t]} \mathrm{Ap}(S, n_i) \setminus \{0\}$ and tests whether $x - \sum_{i=1}^t \lambda_i n_i \in \mathcal{A}$ for some $(\lambda_1, \dots, \lambda_t) \in [0, v_1] \times \dots \times [0, v_t]$. For any $x \in S$ that is an $\mathbb{N}$-linear combination of the ray multiplicities $n_1, \dots, n_t$ (with $x \ne 0$), its unique Apéry remainder is $0$; excluding $0$ from $\mathcal{A}$ causes Algorithm 4 to return `False` on such elements of $S$.
- **Lean counterexample**: `Papers.arxiv_2405_14648.algorithm4_zero_exclusion_counterexample` in [`Papers/arxiv_2405_14648/MembershipCounterexamples.lean`](Papers/arxiv_2405_14648/MembershipCounterexamples.lean) takes $S = \mathbb{N}$ ($p = 1$), where $\bigcap_\tau \mathrm{Ap}(S, \mathrm{mult}_\tau(S)) = \{0\}$ so $\mathcal{A} \setminus \{0\} = \emptyset$, and shows that $x = (1) \in S$ cannot be written as $\lambda_1 \cdot 1 + a$ with $a \in \mathcal{A} \setminus \{0\}$.
- **Formalized statement**: `Papers.arxiv_2405_14648.aperyMembershipCheck` and `Papers.arxiv_2405_14648.aperyMembershipCheck_iff_mem` in [`Papers/arxiv_2405_14648/Membership.lean`](Papers/arxiv_2405_14648/Membership.lean) retain $0 \in \mathcal{A} = \bigcap_\tau \mathrm{Ap}(S, \mathrm{mult}_\tau(S))$.

---

### 4. Algorithm 4 (Omission of Simpliciality from Input Specification)

- **Source location**: `main.tex`, Section 5, Algorithm 4 (lines 505–523).
- **Note**: Although the caption of Algorithm 4 specifies "a simplicial affine semigroup", the Input specification (line 506) states only "A $\mathcal{C}$-semigroup $S$ minimally generated by $E \sqcup A$, and $x \in \mathcal{C}_S$." When $S$ is non-simplicial ($t > p$), its extremal ray multiplicities are $\mathbb{Q}$-linearly dependent, so the sequential greedy loop (lines 511–519) can exhaust cone budget shared with later rays and produce componentwise bounds $(v_1, \dots, v_t)$ whose box $[0, v_1] \times \dots \times [0, v_t]$ misses the coefficients of an element $x \in S$, even when $0$ is retained in $\mathcal{A}$.
- **Lean counterexample**: `Papers.arxiv_2405_14648.algorithm4_nonSimplicial_counterexample` in [`Papers/arxiv_2405_14648/MembershipCounterexamples.lean`](Papers/arxiv_2405_14648/MembershipCounterexamples.lean) constructs a 4-ray non-simplicial $\mathcal{C}$-semigroup `nonSimplicialExampleSemigroup` in $\mathbb{N}^3$ (with extremal ray multiplicities $(3,0,3)$, $(0,2,2)$, $(2,4,2)$, and $(2,1,1)$) and $x = (7, 8, 8) \in S \setminus \mathcal{A}$, proving that the sequential greedy loop produces $v = (1, 0, 1, 0)$ whose search box $[0,1] \times \{0\} \times [0,1] \times \{0\}$ contains no representation $x = \sum_{i=1}^4 \lambda_i n_i + a$ with $a \in \mathcal{A}$.
- **Formalized statement**: `Papers.arxiv_2405_14648.aperyMembershipCheck_iff_mem` in [`Papers/arxiv_2405_14648/Membership.lean`](Papers/arxiv_2405_14648/Membership.lean) assumes `IsLinearlyIndependentRays S`, which holds for every full-dimensional simplicial affine semigroup by `Papers.arxiv_2405_14648.IsSimplicial.isLinearlyIndependentRays`.

## Source & Attribution

- **Title**: *On ideals of affine semigroups and affine semigroups with maximal embedding dimension*
- **Author(s)**: J. I. García-García, R. Tapia-Ramos, A. Vigneron-Tenorio
- **Copyright**: Copyright © 2024 J. I. García-García, R. Tapia-Ramos, A. Vigneron-Tenorio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14648 (`arXiv:2405.14648v1`); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, propositions, lemmas, corollaries, and enumeration/membership algorithms in the Introduction and Sections 1–5 of `main.tex` (`arXiv:2405.14648v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2405_14648` and are stated on canonical `AddSubmonoid (Fin p → ℕ)`, `PointedCone ℚ (Fin p → ℚ)`, `SaturatedAddSubmonoid`, and `MonomialOrder (Fin p)` carriers.

Four statement discrepancies in Sections 3 and 5 of `arXiv:2405.14648v1`—concerning non-graded monomial orders in Proposition 14, ray-minimality filtering in Algorithm 3 and Example 17, retaining $0$ in $\mathcal{A}$ in Algorithm 4, and requiring simpliciality (linearly independent extremal rays) in Algorithm 4—are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2405_14648.lean`](Papers/arxiv_2405_14648/) | Re-exports all seven modules in `namespace Papers.arxiv_2405_14648`. |
| Introduction | [`Papers/arxiv_2405_14648/Basic.lean`](Papers/arxiv_2405_14648/Basic.lean) | Integer cones `coneOfSet` ($\mathcal{C}_B$), affine semigroups, $\mathcal{C}$-semigroups, gaps `gapSet` ($\mathcal{H}(S)$), genus `genus` ($g(S)$), minimal generators `msg`, extremal rays `ExtremalRay`, $i$-multiplicities `rayMultiplicity`, Frobenius element `frobeniusElem`, pseudo-Frobenius set `pseudoFrobeniusSet`, and simpliciality `IsSimplicial`. |
| Section 1 (Ideals of affine semigroups) | [`Papers/arxiv_2405_14648/Ideals.lean`](Papers/arxiv_2405_14648/Ideals.lean) | Partial order `LeRel` ($\le_B$), Dickson's lemma on $\mathbb{N}^p$, ideals `IsSemigroupIdeal`, $B$-incomparable sets `IsIncomparable`, bijection `thrIdealX_plus_S` (Theorem 1), `imsg_eq_minimalsLe` (Lemma 2), `isAffineSemigroup_idealSubmonoid_iff` (Lemma 3), `isAffineSemigroup_and_coneOfSet_eq_iff` (Lemma 4), `coneOfSet_eq_of_isCSemigroup_idealSubmonoid` (Lemma 5), and `isCSemigroup_idealSubmonoid_iff` (Proposition 6). |
| Section 2 ($I(S)$-semigroups and its associated tree) | [`Papers/arxiv_2405_14648/Tree.lean`](Papers/arxiv_2405_14648/Tree.lean) | $I(S)$-semigroups `IsISemigroup`, `isCSemigroup_of_isISemigroup_iff` (Corollary 7), `isISemigroup_iff_subset_pseudoFrobenius`, `imsg_sdiff_zero_eq_minimalsLe_msg` (Lemma 8), upward/downward tree steps `isISemigroup_insert_maxOrderDiff` (Lemma 9) and `isISemigroup_sdiff_singleton_iff` (Lemma 10), tree structure `isTreeChild_iff_exists_imsg` & `exists_unique_treeAncestorChain` (Theorem 11), `exists_isISemigroup_genus` (Proposition 12), and genus enumeration `mem_allISemigroupsUpToGenus_iff` (Algorithm 1). |
| Section 3 (Fixed Frobenius element and $i$-multiplicities) | [`Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean`](Papers/arxiv_2405_14648/FrobeniusAndMultiplicity.lean) | Fixed-Frobenius characterization `isISemigroup_and_frobeniusElem_eq_iff` (amended Proposition 14) and counterexample `proposition13_converse_counterexample_lex`, fixed-Frobenius enumeration `mem_computeISemigroupsFixedFb_iff` (Algorithm 2), finiteness & non-emptiness `finite_and_nonempty_isISemigroup_fixedMult` (Lemma 16), and fixed-multiplicity enumeration `mem_computeISemigroupsFixedMult_iff` (repaired Algorithm 3) with counterexample `algorithm3_unfiltered_superset_example`. |
| Section 4 (Ideals and affine MED-semigroups) | [`Papers/arxiv_2405_14648/MED.lean`](Papers/arxiv_2405_14648/MED.lean) | Apéry sets `aperySet` ($\mathrm{Ap}(S, m)$) and finiteness `finite_iInter_aperySet`, MED affine semigroups `IsMEDSemigroup` (Definition 18), `isMEDSemigroup_iff_nonRay_add_sub_mem` (Proposition 19), `isMEDSemigroup_idealSubmonoid_range` & `gapSet_idealSubmonoid_range` (Lemma 20), `isCSemigroup_idealSubmonoid_range_iff` & `coe_idealSubmonoid_range_eq_sdiff` (Proposition 21), box generators `closure_iUnion_add_gammaBoxSet_eq` (Lemma 22), `isMEDSemigroup_iff_rayIdeal_eq_sdiff` (Theorem 25), decomposition `eq_decompBaseSet_union_iUnion` (Lemma 26) & `exists_isIncomparable_eq_decompBaseSet_union` (Corollary 27), and `isMEDSemigroup_of_raySub_mem_cone_and_submonoid` (Proposition 28). |
| Section 5 (Apéry sets and membership problem) | [`Papers/arxiv_2405_14648/Membership.lean`](Papers/arxiv_2405_14648/Membership.lean) | Characterization `iInter_aperySet_eq_filter_gammaBoxSet` (Lemma 30), ray-Apéry decomposition `mem_iff_exists_rayCombo_add_aperySet`, linear independence of simplicial rays `IsSimplicial.isLinearlyIndependentRays`, and correctness of the repaired membership algorithm `aperyMembershipCheck_iff_mem` (Algorithm 4). |
| Section 5 (Apéry sets, counterexamples) | [`Papers/arxiv_2405_14648/MembershipCounterexamples.lean`](Papers/arxiv_2405_14648/MembershipCounterexamples.lean) | Compiling counterexamples `algorithm4_zero_exclusion_counterexample` and `algorithm4_nonSimplicial_counterexample` showing the necessity of retaining $0 \in \mathcal{A}$ and requiring simpliciality in Algorithm 4. |
