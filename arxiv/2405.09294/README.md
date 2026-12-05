# Strong Forms of Weakly $e$-continuous Functions (`arXiv:2405.09294v1`)

This directory contains a Lean 4 formalization of **B. S. Ayhan**, *Strong Forms of Weakly
$e$-continuous Functions* (`arXiv:2405.09294v1`, `sample-BSPM.tex`).

All definitions, lemmas, propositions, theorems, corollaries, remarks, and examples are formalized
inside `namespace Papers.arxiv_2405_09294` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` topological carriers.

**Upfront Scope Note on Theorem 4.5 (`sample-BSPM.tex:748-750`)**: Every compiled definition,
lemma, theorem, corollary, remark, and example of `arXiv:2405.09294v1` is formalized and proved
under standard Lean axioms except the arbitrary-product claim of **Theorem 4.5**
(`sample-BSPM.tex:748-750`), whose proof relies on the intermediate assertion (`sample-BSPM.tex:780`) that
cylinder products of $e$-regular sets are $e$-regular in the product topology. For index sets with
at least two elements, products of $e$-regular sets need not even be $e$-open in the product
topology, and the product map of a family of $eR$-continuous (hence weakly $eR$-continuous)
functions can fail to be weakly $eR$-continuous. We formalize public disproof theorems
(`Papers.arxiv_2405_09294.not_forall_isEOpen_prod_of_isERegular`,
`Papers.arxiv_2405_09294.not_forall_isWeaklyERContinuous_piMap`, and
`Papers.arxiv_2405_09294.exists_family_isERContinuous_not_isWeaklyERContinuous_piMap`), a
standing-hypothesis non-vacuity theorem
(`Papers.arxiv_2405_09294.exists_family_isWeaklyERContinuous`), and two adjusted formulations
(`Papers.arxiv_2405_09294.isWeaklyERContinuous_piMap_of_subsingleton` for subsingleton index sets
and `Papers.arxiv_2405_09294.isWeaklyERContinuous_piMap_of_isWeaklyClopen` for families of weakly
clopen maps). No downstream theorem in the paper depends on Theorem 4.5. See `## Refuted Key
Results` below and `## Formalization Notes` for details.

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of
**B. S. Ayhan**, *Strong Forms of Weakly $e$-continuous Functions* (`arXiv:2405.09294v1`,
`sample-BSPM.tex`), together with the corresponding Lean 4
counterexample and repair declarations in `namespace Papers.arxiv_2405_09294`.

---

### 1. Example 3.1 (`sample-BSPM.tex:147-149`, `arXiv:2405.09294v1`)

- **Compiled location**: Section 3, Example 3.1 (`sample-BSPM.tex:147-149`, `arXiv:2405.09294v1`).
- **Source statement**: On $X = \{a, b, c, d, e\}$ equipped with
  $\tau = \{\emptyset, \{a\}, \{c\}, \{a, c\}, \{c, d\}, \{a, c, d\}, X\}$ and
  $\sigma = \{\emptyset, X, \{b, c, d\}\}$, the function
  $f : (X, \tau) \to (X, \sigma)$ defined by
  $f = \{(a, e), (b, b), (c, c), (d, d), (e, a)\}$ is stated to be weakly $eR$-continuous, "Yet,
  $f$ is not strongly $\theta$-$e$-continuous."
- **Note**: For $f$ to fail to be strongly $\theta$-$e$-continuous at $b \in X$ with respect
  to the open neighborhood $V = \{b, c, d\} \in \sigma$, there would have to be no $U \in eO(X)$
  containing $b$ such that $f(e\text{-}cl(U)) \subseteq \{b, c, d\}$. However, in $(X, \tau)$, the
  subset $\{c, d\}$ is regular open (since $cl(\{c, d\}) = \{b, c, d, e\}$ and
  $int(\{b, c, d, e\}) = \{c, d\}$), so $\{c, d\} \subseteq \{b, c, d\} \subseteq cl(\{c, d\})$
  gives $\{b, c, d\} \in eO(X)$. Likewise, $\{a\}$ is regular open (since
  $cl(\{a\}) = \{a, b, e\}$ and $int(\{a, b, e\}) = \{a\}$), so
  $\{a\} \subseteq \{a, e\} \subseteq cl(\{a\})$ gives $\{a, e\} \in eO(X)$. Because $\{b, c, d\}$
  and its complement $\{a, e\}$ are both $e$-open, $U = \{b, c, d\}$ is $e$-regular in $(X, \tau)$
  (`Papers.arxiv_2405_09294.example31_isERegular_one_two_three`). In particular,
  $e\text{-}cl(U) = U = \{b, c, d\}$, and under the literal map
  $f = \{(a, e), (b, b), (c, c), (d, d), (e, a)\}$ (`example31Fun`) we have
  $f(e\text{-}cl(U)) = \{b, c, d\} \subseteq \{b, c, d\}$. Consequently, the literal map
  `example31Fun` is both weakly $eR$-continuous and strongly $\theta$-$e$-continuous.
- **Formalized counterexample**:
  - `Papers.arxiv_2405_09294.example31_isERegular_one_two_three` and
    `Papers.arxiv_2405_09294.example31_literal_isWeaklyERContinuous_and_isStronglyThetaEContinuous`
    in `Papers/arxiv_2405_09294/Examples.lean`.
- **Formalization**:
  - Transposing the values of $f$ at $c$ and $e$ on the same spaces $(X, \tau)$ and $(X, \sigma)$,
    giving $f = \{(a, e), (b, b), (c, a), (d, d), (e, c)\}$ (`example31CorrectedFun`), restores the
    intended property: every $e$-open subset $U \in eO(X, \tau)$ containing $b$ must contain either
    $a$ or $c$, whose images under `example31CorrectedFun` are $e \notin \{b, c, d\}$ and
    $a \notin \{b, c, d\}$. This is proved in
    `Papers.arxiv_2405_09294.example31_isWeaklyERContinuous_and_not_isStronglyThetaEContinuous`
    in `Papers/arxiv_2405_09294/Examples.lean`.

---

### 2. Theorem 4.5 (`sample-BSPM.tex:748-750`, proof at `sample-BSPM.tex:752-787`, `arXiv:2405.09294v1`)

- **Compiled location**: Section 4, Theorem 4.5 (`sample-BSPM.tex:748-750`, proof step at
  `sample-BSPM.tex:780`, `arXiv:2405.09294v1`).
- **Source statement**: If $f_\alpha : X_\alpha \to Y_\alpha$ is weakly $eR$-continuous for each
  $\alpha \in I$, then the product map
  $f : \prod_{\alpha \in I} X_\alpha \to \prod_{\alpha \in I} Y_\alpha$ defined by
  $f((x_\alpha)) = (f_\alpha(x_\alpha))$ is weakly $eR$-continuous. The proof (`sample-BSPM.tex:780`)
  chooses $e$-regular neighborhoods $U_{\alpha_j} \in eR(X_{\alpha_j})$ in a finite set of
  coordinates and asserts that the cylinder product
  $U = \prod_{j=1}^n U_{\alpha_j} \times \prod_{\alpha \neq \alpha_j} X_\alpha$ belongs to
  $eR(\prod_{\alpha \in I} X_\alpha)$.
- **Note**: Unlike clopen sets or regular open sets, $e$-open and $e$-regular sets are not
  preserved under finite Cartesian products in the product topology. In the definition
  $A \in eO(X) \iff A \subseteq cl(\delta\text{-}int(A)) \cup int(\delta\text{-}cl(A))$, a factor
  $U_1 \in eR(X_1)$ can satisfy $U_1 \subseteq int(\delta\text{-}cl(U_1))$ with
  $\delta\text{-}int(U_1) = \emptyset$, while a second factor $U_2 \in eR(X_2)$ can satisfy
  $U_2 \subseteq cl(\delta\text{-}int(U_2))$ with $int(\delta\text{-}cl(U_2)) \subsetneq U_2$. In
  the product $X_1 \times X_2$, the first factor forces $\delta\text{-}int(U_1 \times U_2) = \emptyset$,
  and the second factor restricts $int(\delta\text{-}cl(U_1 \times U_2))$ to
  $X_1 \times int(\delta\text{-}cl(U_2))$, which fails to cover $U_1 \times U_2$.
  Specifically (as formalized in `Papers/arxiv_2405_09294/Section4.lean:287-569`):
  1. Let $X_1 = (\mathrm{Bool}, \top)$ be the two-point indiscrete space and
     $U_1 = \{\mathrm{false}\}$. Because the only regular open subsets of $X_1$ are $\emptyset$ and
     $X_1$, we have $\delta\text{-}int(U_1) = \emptyset$ and $\delta\text{-}cl(U_1) = X_1$, so both
     $U_1$ and $U_1^c = \{\mathrm{true}\}$ belong to $eO(X_1)$ and hence $U_1 \in eR(X_1)$.
  2. Let $X_2 = (\mathrm{Fin}\ 3, \{\emptyset, \{0\}, \{1\}, \{0, 1\}, \mathrm{univ}\})$ and
     $U_2 = \{1\}^c = \{0, 2\}$. In $X_2$, $\{0\}$ is regular open with closure $\{0, 2\} = U_2$ and
     $\{1\}$ is regular open with closure $\{1, 2\} = U_2^c$, so $U_2 \in eR(X_2)$, while
     $\{0, 2\}$ is $\delta$-closed with $int(\{0, 2\}) = \{0\}$.
  3. In $X_1 \times X_2$, every non-empty open set projects onto $X_1$ in the first coordinate, so
     for any $A \subseteq U_1 \times U_2 = \{\mathrm{false}\} \times \{0, 2\}$ we have
     $\delta\text{-}int(A) = \emptyset$ and $\delta\text{-}cl(A) \subseteq X_1 \times \{0, 2\}$,
     whence $cl(\delta\text{-}int(A)) \cup int(\delta\text{-}cl(A)) \subseteq X_1 \times \{0\}$,
     missing $(\mathrm{false}, 2) \in U_1 \times U_2$.
  4. Taking $I = \mathrm{Bool}$, $X_{\mathrm{false}} = X_1$, $X_{\mathrm{true}} = X_2$, discrete
     two-point codomains $Y_i = \mathrm{Fin}\ 2$, and maps
     $f_{\mathrm{false}}(b) = (\text{if } b = \mathrm{true} \text{ then } 1 \text{ else } 0)$,
     $f_{\mathrm{true}}(j) = (\text{if } j = 1 \text{ then } 1 \text{ else } 0)$, each $f_i$ is
     $eR$-continuous (hence weakly $eR$-continuous), yet the product map `Pi.map f` is not weakly
     $eR$-continuous at $x_0 = (\mathrm{false}, 2)$, because the preimage of the clopen singleton
     $V_0 = \{y \mid y_{\mathrm{false}} = 0 \land y_{\mathrm{true}} = 0\}$ corresponds to
     $U_1 \times U_2$, which contains no $e$-open subset of $X_1 \times X_2$ containing
     $(\mathrm{false}, 2)$.
- **Formalized disproof and non-vacuity theorems**:
  - `Papers.arxiv_2405_09294.not_forall_isEOpen_prod_of_isERegular` in
    `Papers/arxiv_2405_09294/Section4.lean`: disproves the product-of-$e$-regular-sets claim on
    `sample-BSPM.tex:780`.
  - `Papers.arxiv_2405_09294.not_forall_isWeaklyERContinuous_piMap` and
    `Papers.arxiv_2405_09294.exists_family_isERContinuous_not_isWeaklyERContinuous_piMap` in
    `Papers/arxiv_2405_09294/Section4.lean`: disprove Theorem 4.5 on $I = \mathrm{Bool}$ even when
    each factor map is $eR$-continuous.
  - `Papers.arxiv_2405_09294.exists_family_isWeaklyERContinuous` in
    `Papers/arxiv_2405_09294/Section4.lean`: verifies joint non-vacuity of the standing hypotheses of
    Theorem 4.5.
- **Formalized adjusted formulations**:
  - `Papers.arxiv_2405_09294.isWeaklyERContinuous_piMap_of_subsingleton` in
    `Papers/arxiv_2405_09294/Section4.lean`: proves Theorem 4.5 for any subsingleton index type
    `[Subsingleton I]`.
  - `Papers.arxiv_2405_09294.IsWeaklyClopen.piMap` and
    `Papers.arxiv_2405_09294.isWeaklyERContinuous_piMap_of_isWeaklyClopen` in
    `Papers/arxiv_2405_09294/Section4.lean`: prove that for an arbitrary index type $I$, any
    product of weakly clopen maps $f_i : X_i \to Y_i$ is weakly clopen and hence weakly
    $eR$-continuous.
- **Downstream impact**: None (no result in `sample-BSPM.tex` cites or depends on Theorem 4.5).

## Source & Attribution

- **Title**: *Strong Forms of Weakly e-continuous Functions*
- **Author(s)**: B. S. Ayhan
- **Copyright**: Copyright © 2024 B. S. Ayhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09294 (`arXiv:2405.09294v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 4.5** (`sample-BSPM.tex:748-750`, `arXiv:2405.09294v1`) — disproved by `Papers.arxiv_2405_09294.not_forall_isWeaklyERContinuous_piMap`, `Papers.arxiv_2405_09294.exists_family_isERContinuous_not_isWeaklyERContinuous_piMap`, and `Papers.arxiv_2405_09294.not_forall_isEOpen_prod_of_isERegular`:
  - **Claimed statement**: If $f_\alpha : X_\alpha \to Y_\alpha$ is weakly $eR$-continuous for each
    $\alpha \in I$, then the product map $f : \prod_{\alpha \in I} X_\alpha \to
    \prod_{\alpha \in I} Y_\alpha$ defined by $f((x_\alpha)) = (f_\alpha(x_\alpha))$ is weakly
    $eR$-continuous.
  - **Disproof declarations**:
    - `Papers.arxiv_2405_09294.not_forall_isEOpen_prod_of_isERegular`: disproves the key step on
      `sample-BSPM.tex:780` by constructing spaces $X_1, X_2$ and $e$-regular subsets
      $U_1 \in eR(X_1)$, $U_2 \in eR(X_2)$ whose Cartesian product $U_1 \times U_2$ is not $e$-open
      (and hence not $e$-regular) in $X_1 \times X_2$.
    - `Papers.arxiv_2405_09294.not_forall_isWeaklyERContinuous_piMap` and
      `Papers.arxiv_2405_09294.exists_family_isERContinuous_not_isWeaklyERContinuous_piMap`:
      disprove Theorem 4.5 on $I = \mathrm{Bool}$ by exhibiting a two-factor family of
      $eR$-continuous (hence weakly $eR$-continuous) functions whose product map `Pi.map f` is
      not weakly $eR$-continuous.
  - **Standing-hypothesis non-vacuity declaration**:
    - `Papers.arxiv_2405_09294.exists_family_isWeaklyERContinuous`: witnesses that the hypotheses
      of Theorem 4.5 are non-vacuously satisfied on $I = \mathrm{Bool}$.
  - **Sharp amended theorems**:
    - `Papers.arxiv_2405_09294.isWeaklyERContinuous_piMap_of_subsingleton`: proves Theorem 4.5
      when `[Subsingleton I]`.
    - `Papers.arxiv_2405_09294.IsWeaklyClopen.piMap` and
      `Papers.arxiv_2405_09294.isWeaklyERContinuous_piMap_of_isWeaklyClopen`: prove that any
      arbitrary product of weakly clopen maps is weakly clopen and hence weakly $eR$-continuous.
  - **Omitted dependent labels**: None (no result in `sample-BSPM.tex` depends on Theorem 4.5).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_09294/Preliminaries.lean` | Section 2 operators and set classes (`bClosure`, `bInterior`, `IsBRegular`, `IsERegular`, `eThetaClosure`, `eThetaInterior`, `IsEThetaClosed`, `IsEThetaOpen`), Lemma 2.1 (parts 1–10), Lemma 2.2, and Lemma 3.1. |
| `Papers/arxiv_2405_09294/Defs.lean` | Definition 2.1 (parts a–l), Section 3 Definitions 3.1–3.3 (`IsWeaklyERContinuousAt`, `IsWeaklyERContinuous`, `IsERContinuous`, `IsContraEThetaContinuous`), and Section 4 space, graph, and compactness definitions (`IsEConnectedSpace`, `IsUrysohnSpace`, `IsClopenT2Space`, `IsERT1Space`, `IsERT2Space`, `functionGraph`, `graphFunction`, `HasERGraph`, `IsERCompactRelativeTo`, `IsERCompactSpace`). |
| `Papers/arxiv_2405_09294/Section3.lean` | Section 3 main results: Theorems 3.1 and 3.2, all 17 diagram implications of Remark 3.1, Theorem 3.3 (11-way cycle of characterizations and `List.TFAE`), Theorem 3.4, Theorem 3.5, Theorem 3.6, Theorem 3.7, Theorem 3.8, Theorem 3.9, and Theorem 3.10. |
| `Papers/arxiv_2405_09294/Section4.lean` | Section 4 main results: connectedness and separation results (Theorem 4.1, Remark 4.1, Theorems 4.2–4.4, Corollary 1), product and graph-function results (Theorem 4.5 disproof, non-vacuity, and adjusted formulations; Theorem 4.6), and $er$-graph and compactness results (Lemma 4.1 and Theorems 4.7–4.9). |
| `Papers/arxiv_2405_09294/Examples.lean` | Section 3 and 4 finite counterexamples (Examples 3.1, 3.2, 3.3, and 4.1) and non-degenerate witnesses on the Euclidean real line $\mathbb{R}$. |
| `Papers/arxiv_2405_09294.lean` | Top-level umbrella module re-exporting all five submodules. |

## Source-to-Lean Correspondence

| Paper Item (`sample-BSPM.tex`) | Lean Declaration(s) in `Papers.arxiv_2405_09294` |
|:--- |:--- |
| Section 2 preliminaries (`lines 39-50`) | `bClosure`, `bInterior`, `IsBRegular`, `isBRegular_bClosure`, `IsERegular`, `isERegular_eClosure`, `eThetaClosure`, `eThetaInterior`, `IsEThetaClosed`, `IsEThetaOpen`, `IsERegular.isEThetaOpen`, `IsEThetaOpen.isEOpen` |
| Lemma 2.1 (`lines 54-66`) | `subset_eClosure_and_eClosure_subset_eThetaClosure`, `isEThetaClosed_eThetaClosure`, `IsEThetaClosed.eq_eThetaClosure`, `eThetaClosure_mono`, `eThetaClosure_idem`, `eThetaClosure_compl`, `mem_eThetaClosure_iff_forall_isERegular`, `eThetaClosure_eq_sInter_isERegular_and_isEThetaClosed`, `isEThetaOpen_iff_forall_exists_isERegular`, `isEThetaClosed_sInter`, `isEThetaOpen_sUnion` |
| Lemma 2.2 (`lines 68-70`) | `IsOpen.closure_eq_thetaClosure` |
| Definition 2.1 (`lines 72-86`) | `IsEContinuous`, `IsStronglyThetaContinuous`, `IsStronglyThetaSemiContinuous`, `IsStronglyThetaPrecontinuous`, `IsStronglyThetaBContinuous`, `IsStronglyThetaEContinuous`, `IsWeaklyClopen`, `IsWeaklyBContinuous`, `IsWeaklyAContinuous`, `IsWeaklyEContinuous`, `IsWeaklyBRContinuous`, `IsBRContinuous` |
| Definition 3.1 (`lines 91-93`) | `IsWeaklyERContinuousAt`, `IsWeaklyERContinuous` |
| Definition 3.2 (`lines 95-98`) | `IsERContinuous` |
| Theorem 3.1 (`lines 100-102`) | `IsERContinuous.isWeaklyERContinuous` |
| Theorem 3.2 (`lines 124-126`) | `IsERContinuous.isEContinuous` |
| Remark 3.1 (`lines 132-145`) | `IsStronglyThetaContinuous.isStronglyThetaSemiContinuous`, `IsStronglyThetaContinuous.isStronglyThetaPrecontinuous`, `IsStronglyThetaSemiContinuous.isStronglyThetaBContinuous`, `IsStronglyThetaPrecontinuous.isStronglyThetaBContinuous`, `IsStronglyThetaPrecontinuous.isStronglyThetaEContinuous`, `IsStronglyThetaEContinuous.isWeaklyERContinuous`, `IsStronglyThetaBContinuous.isWeaklyBRContinuous`, `IsBRContinuous.isWeaklyBRContinuous`, `IsWeaklyBRContinuous.isWeaklyBContinuous`, `IsBRContinuous.isWeaklyBContinuous`, `IsWeaklyClopen.isWeaklyBRContinuous`, `IsWeaklyClopen.isWeaklyBContinuous`, `IsWeaklyClopen.isWeaklyERContinuous`, `IsWeaklyERContinuous.isWeaklyEContinuous`, `IsWeaklyClopen.isWeaklyEContinuous`, `IsERContinuous.isWeaklyEContinuous`, `IsEContinuous.isWeaklyEContinuous` |
| Example 3.1 (`lines 147-149`) | `example31DomainTopology`, `example31CodomainTopology`, `example31Fun`, `example31CorrectedFun`, `example31_isERegular_one_two_three`, `example31_literal_isWeaklyERContinuous_and_isStronglyThetaEContinuous`, `example31_isWeaklyERContinuous_and_not_isStronglyThetaEContinuous` |
| Example 3.2 (`lines 151-153`) | `example32Fun`, `example32_isWeaklyERContinuous_and_not_isERContinuous` |
| Example 3.3 (`lines 155-157`) | `example33DomainTopology`, `example33CodomainTopology`, `example33Fun`, `example33_isEContinuous_isWeaklyEContinuous_not_isERContinuous` |
| Theorem 3.3 (`lines 162-175`) | `isWeaklyERContinuous_tfae`, the 11 cyclic step theorems (`isWeaklyERContinuous_imp_exists_isEThetaOpen`, `forall_isPreopen_eThetaClosure_preimage_subset_of_exists_isEThetaOpen`, `forall_isPreopen_preimage_subset_eThetaInterior_of_eThetaClosure_subset`, `forall_eThetaClosure_preimage_interior_closure_subset_of_isPreopen_subset`, `forall_isRegularClosed_eThetaClosure_preimage_interior_subset`, `forall_isOpen_eThetaClosure_preimage_subset_of_isRegularClosed`, `forall_isOpen_preimage_subset_eThetaInterior_of_eThetaClosure_subset`, `forall_image_eThetaClosure_subset_thetaClosure_of_isOpen_preimage_subset`, `forall_eThetaClosure_preimage_subset_preimage_thetaClosure_of_image_subset`, `forall_eThetaClosure_preimage_interior_thetaClosure_subset`, `isWeaklyERContinuous_of_forall_eThetaClosure_preimage_interior_thetaClosure_subset`), and the 10 pairwise `isWeaklyERContinuous_iff_*` equivalences |
| Definition 3.3 (`lines 345-347`) | `IsContraEThetaContinuous` |
| Theorem 3.4 (`lines 349-351`) | `IsContraEThetaContinuous.isWeaklyERContinuous` |
| Theorem 3.5 (`lines 364-368`) | `isWeaklyERContinuousAt_iff_mem_eThetaInterior`, `isWeaklyERContinuousAt_iff_mem_eThetaInterior_nhds` |
| Lemma 3.1 (`lines 396-398`) | `isEOpen_inter_of_isAOpen_isEOpen` |
| Theorem 3.6 (`lines 400-402`) | `IsWeaklyERContinuousAt.exists_isEOpen_subset_eThetaClosure` |
| Theorem 3.7 (`lines 423-425`) | `isWeaklyERContinuous_of_forall_isEThetaClosed_preimage_thetaClosure` |
| Theorem 3.8 (`lines 435-439`) | `IsWeaklyERContinuous.isEThetaOpen_preimage_of_isThetaOpen`, `IsWeaklyERContinuous.isEThetaClosed_preimage_of_isThetaClosed`, `IsWeaklyERContinuous.isEThetaOpen_and_isEThetaClosed_preimage` |
| Theorem 3.9 (`lines 445-447`) | `isStronglyThetaEContinuous_iff_forall_exists_isERegular` |
| Theorem 3.10 (`lines 449-453`) | `isWeaklyERContinuous_iff_isStronglyThetaEContinuous` |
| Definition 4.1 (`lines 557-559`) | `IsEConnectedSpace` |
| Theorem 4.1 (`lines 561-563`) | `preconnectedSpace_of_isWeaklyERContinuous_surjective`, `connectedSpace_of_isWeaklyERContinuous_surjective` |
| Definition 4.2 (`lines 601-607`) | `IsUrysohnSpace`, `isUrysohnSpace_iff_t25Space`, `IsClopenT2Space`, `IsERT1Space`, `IsERT2Space` |
| Remark 4.1 (`lines 609-611`) | `IsClopenT2Space.isERT2Space` |
| Example 4.1 (`lines 613-615`) | `example41Topology`, `example41_isClopen_iff`, `example41_isERT2Space_and_not_isClopenT2Space` |
| Theorem 4.2 (`lines 617-619`) | `isEClosed_eqLocus_of_isWeaklyERContinuous_of_isWeaklyAContinuous`, `isEClosed_eqLocus_of_isWeaklyERContinuous_of_isWeaklyAContinuous_of_isUrysohnSpace` |
| Theorem 4.3 (`lines 652-654`) | `isERT1Space_of_isWeaklyERContinuous_injective` |
| Theorem 4.4 (`lines 678-680`) | `isERT2Space_of_isWeaklyERContinuous_injective`, `isERT2Space_of_isWeaklyERContinuous_injective_of_isUrysohnSpace` |
| Corollary 1 (`lines 707-709`) | `isERT2Space_of_isWeaklyClopen_injective`, `isERT2Space_of_isWeaklyClopen_injective_of_isUrysohnSpace` |
| Theorem 4.5 (`lines 748-750`) | `not_forall_isEOpen_prod_of_isERegular`, `not_forall_isWeaklyERContinuous_piMap`, `exists_family_isERContinuous_not_isWeaklyERContinuous_piMap`, `exists_family_isWeaklyERContinuous`, `isWeaklyERContinuous_piMap_of_subsingleton`, `IsWeaklyClopen.piMap`, `isWeaklyERContinuous_piMap_of_isWeaklyClopen` |
| Theorem 4.6 (`lines 791-793`) | `functionGraph`, `graphFunction`, `isWeaklyERContinuous_of_graphFunction` |
| Definition 4.3 (`lines 812-814`) | `HasERGraph` |
| Lemma 4.1 (`lines 816-818`) | `hasERGraph_iff_forall_exists_disjoint_image_closure` |
| Theorem 4.7 (`lines 824-826`) | `IsWeaklyERContinuous.hasERGraph`, `IsWeaklyERContinuous.hasERGraph_of_isUrysohnSpace` |
| Theorem 4.8 (`lines 853-855`) | `isERT2Space_of_hasERGraph_of_isWeaklyERContinuous_injective` |
| Definition 4.4 (`lines 883-885`) | `IsERCompactRelativeTo`, `IsERCompactRelativeTo.elim_finite_subfamily`, `IsERCompactSpace` |
| Theorem 4.9 (`lines 887-889`) | `HasERGraph.isThetaClosed_image_of_isERCompactRelativeTo`, `HasERGraph.isThetaClosed_range_of_isERCompactSpace` |
