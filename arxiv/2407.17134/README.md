# Distributive Decomposition of Near-Vector Spaces (`arXiv:2407.17134v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Distributive decomposition of near-vector spaces*
- **Author(s)**: Leandro Boonzaaier, Sophie Marques, Daniella Moore
- **Copyright**: Copyright © 2025 Leandro Boonzaaier, Sophie Marques, Daniella Moore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17134 (`arXiv:2407.17134`, `arXiv:2407.17134v1`); DOI: https://doi.org/10.1142/s021949882650088x; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled results and
proofs in `draft20june2024.tex` (`arXiv:2407.17134v1`), built on
canonical shared near-vector space foundations in `PaperLib.LinearAlgebra.NearVectorSpace.*`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All target-paper declarations reside strictly inside `namespace Papers.arxiv_2407_17134`. Six
compiled claims/table entries in `draft20june2024.tex` are mathematically false or misprinted under
their literal wording (Lemma 3.6(3), Lemma 3.6(4), Theorem 4.3(8), Example 4.4 additive closure,
six entries of Table 1, and Lemma 4.7); each has an explicit compiling counterexample and its sharp
mathematically sound statement proved in Lean, as documented in [Formalization Notes](#formalization-notes). Minor
purely typographical notations in `draft20june2024.tex`—namely $(F_{\delta u})^*_{\mathfrak{d}}$
for $(F_{\delta u})_{\mathfrak{d}}$ in Corollary 4.2, $Q(V)$ for $Q(V)^*$ in Theorem 4.3(5),
$Q((\mathbb{F}_{5^2}))$ for $Q((\mathbb{F}_{5^2})^2)$ in Example 4.4, and $\gamma$ for $\delta$
in the proof of Lemma 3.10(2)—are rendered with their intended mathematical meaning.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| [`NearFieldExamples.lean`](Papers/arxiv_2407_17134/NearFieldExamples.lean) | $\mathbb{F}_{5^2}$ and $\mathbb{H}_{\mathbb{Q}}$ Dickson near-fields, Table 1 check (`619` valid cells + `6` misprinted cells), non-closure witnesses, non-normality witness |
| [`Additions.lean`](Papers/arxiv_2407_17134/Additions.lean) | Sections 2–3: Definitions 2.1–2.5 (`IsRegularComponents`, unique existence), Definitions 3.1–3.9, Remarks 3.5 & 3.7, Lemmas 3.6 & 3.10 + Lemma 3.6(3)/(4) counterexamples |
| [`DistributiveModule.lean`](Papers/arxiv_2407_17134/DistributiveModule.lean) | Section 4: Lemma 4.1(1)–(4), Corollary 4.2, Theorem 4.3 (`(1)–(10)` `List.TFAE`) + `ℚ` counterexample for literal `(8)` |
| [`Examples.lean`](Papers/arxiv_2407_17134/Examples.lean) | Example 4.4 on $\mathbb{F}_{5^2}$ and $(\mathbb{F}_{5^2})^2$ (+ additive non-closure witness), Remark 4.6(1) on `RealCubicTwist`, Lemma 4.7 counterexample |
| [`DimensionAndSpan.lean`](Papers/arxiv_2407_17134/DimensionAndSpan.lean) | Corollary 4.5 (`nearDim F V = Module.rank`), Remark 4.6(2) two-level and combined direct-sum decompositions, Lemma 4.7 (sharp support repair + nonzero specialization) |

## Reusable `PaperLib` Foundations

General, paper-independent infrastructure developed in support of this formalization lives in
`PaperLib.LinearAlgebra.NearVectorSpace.*`:

- `ScalarGroup`: scalar groups, central sign involutions, left near-fields, and distributive division subrings.
- `Dickson`: Dickson couplings, subgroup-parity couplings, `DicksonNearField`, and the order-`9` witness.
- `Basic`: near-vector spaces, quasi-kernels, André's induced near-field `InducedNearField`, near-subspaces, and André's Subspace Theorem.
- `CoordinateSpace`: coordinate near-vector spaces `ι →₀ F` and `distributiveFinsupp`.
- `Homomorphism`: morphisms `NearVectorSpaceHom`, isomorphisms `NearVectorSpaceEquiv`, kernels, ranges, and division-ring module bridges.
- `Decomposition`: quasi-kernel addition fibers `quasiKernelAt`, compatibility classes, regularity, and André's Regular Decomposition Theorem (`exists_isRegularDecompFamily`, `isRegularDecompFamily_equiv_compatClass`).
- `Dimension`: scalar linear independence, scalar bases, Steinitz exchange, `nearDim`, `elemDim`, and additivity across regular decompositions.

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source
`draft20june2024.tex` (`arXiv:2407.17134v1`, Leandro Boonzaaier,
Sophie Marques, Daniella Moore, *Distributive decomposition of near-vector spaces*) during
formalization in Lean 4 under standard Lean axioms. Every entry below is accompanied by a compiling
counterexample on genuine carriers satisfying all standing paper assumptions, together with the
corresponding repaired theorem.

1. **Lemma 3.6(3) (`draft20june2024.tex:470`, label `lemma:au_equals_av`): right vs. left coset quotient in noncommutative near-fields.**
   - *Compiled statement*: "$+_{\lambda u} = +_{\gamma u}$ for all $\lambda, \gamma \in F_u^*$ if and only if $\lambda \gamma^{-1} \in (F_u)_{\mathfrak{d}}^*$."
   - *Discrepancy*: The paper's own proof (line 481) shows $+_{\lambda u} = +_{\gamma u}$ is equivalent to $\gamma^{-1} \lambda \in (F_u)_{\mathfrak{d}}^*$ (i.e., $\lambda \in \gamma (F_u)_{\mathfrak{d}}^*$, left coset). When $(F_u)_{\mathfrak{d}}^*$ is not normal in $F_u^*$, $\lambda \gamma^{-1} \in (F_u)_{\mathfrak{d}}^*$ can fail even when $+_{\lambda u} = +_{\gamma u}$.
   - *Counterexample*: `Papers.arxiv_2407_17134.lemma_3_6_3_quat_counterexample` and `Papers.arxiv_2407_17134.lemma_3_6_3_literal_counterexample` ([`Additions.lean`](Papers/arxiv_2407_17134/Additions.lean)), constructed on the quaternion Dickson near-field `QuatNearField` ([`NearFieldExamples.lean`](Papers/arxiv_2407_17134/NearFieldExamples.lean)) at $u = 1$, $\gamma = 1 + 2j$, and $\lambda = i - 2k$, where $+_\lambda = +_\gamma$ and $\gamma^{-1}\lambda = i \in (\mathbb{H}_{\mathbb{Q}})_{\mathfrak{d}}^*$ while $\lambda\gamma^{-1} = -\frac{3}{5}i - \frac{4}{5}k \notin (\mathbb{H}_{\mathbb{Q}})_{\mathfrak{d}}^*$.
   - *Formalized repair*: `Papers.arxiv_2407_17134.lemma_3_6_3` states `+_{lam u} = +_{γ u} ↔ IsDistributiveElem (InducedNearField F u hu hu0) ⟨γ⁻¹ * lam⟩`.

2. **Lemma 3.6(4) (`draft20june2024.tex:471`, label `lemma:au_equals_av`) and Theorem 4.3(8) (`draft20june2024.tex:640`, label `thm1`): missing distinct-index hypothesis $i \neq j$.**
   - *Compiled statements*: Lemma 3.6(4) states "$+_{\delta_i u} \neq +_{\delta_j u}$ for all $i, j \in J$"; Theorem 4.3(8) likewise states "Moreover, $+_{\delta_i u} \neq +_{\delta_j u}$ for all $i, j \in J$."
   - *Discrepancy*: Both statements omit the hypothesis $i \neq j$; whenever $J$ is nonempty and $i = j$, $+_{\delta_i u} = +_{\delta_i u}$ trivially holds.
   - *Counterexample*: `Papers.arxiv_2407_17134.lemma_3_6_4_rat_counterexample` and `Papers.arxiv_2407_17134.lemma_3_6_4_literal_counterexample` ([`Additions.lean`](Papers/arxiv_2407_17134/Additions.lean)); `Papers.arxiv_2407_17134.theorem_4_3_cond8_rat_witness` and `Papers.arxiv_2407_17134.theorem_4_3_cond8_literal_counterexample` ([`DistributiveModule.lean`](Papers/arxiv_2407_17134/DistributiveModule.lean)), taking $F = V = \mathbb{Q}$, $u = 1$, $J = \mathrm{Fin}\,1$, and $b(0) = 1$.
   - *Formalized repair*: `Papers.arxiv_2407_17134.lemma_3_6_4` and `Papers.arxiv_2407_17134.Thm43Cond8` (`Papers.arxiv_2407_17134.theorem_4_3`) include the side condition `i ≠ j`.

3. **Example 4.4 (`draft20june2024.tex:772`, label `5^2`): non-closure of $Q((\mathbb{F}_{5^2})^2)$ under addition.**
   - *Compiled statement*: "Also, $Q((\mathbb{F}_{5^2})^2)$ is closed under addition."
   - *Discrepancy*: Although $(1, 0) = 1 \cdot (1, 0)$ and $(0, \gamma) = \gamma \cdot (0, 1)$ both belong to $Q((\mathbb{F}_{5^2})^2)$, their sum $(1, \gamma)$ does not lie in $Q((\mathbb{F}_{5^2})^2)$ because $\gamma \notin \mathbb{F}_5$.
   - *Counterexample*: `Papers.arxiv_2407_17134.f52NearField_prod_quasiKernel_not_add_closed` ([`NearFieldExamples.lean`](Papers/arxiv_2407_17134/NearFieldExamples.lean)) and `Papers.arxiv_2407_17134.example_4_4_erratum_not_add_closed` ([`Examples.lean`](Papers/arxiv_2407_17134/Examples.lean)).
   - *Formalized treatment*: The description of $Q((\mathbb{F}_{5^2})^2)$ and the fiber decompositions of $Q_{(s, s)}((\mathbb{F}_{5^2})^2)$ are formalized unconditionally in `example_4_4_f52Sq_quasiKernel`, `example_4_4_f52Sq_quasiKernelAt_one_one`, `example_4_4_f52Sq_quasiKernelAt_rep`, `example_4_4_f52Sq_disjointUnion`, and `example_4_4_f52Sq_directSum` ([`Examples.lean`](Papers/arxiv_2407_17134/Examples.lean)).

4. **Table 1 (`draft20june2024.tex:802, 807, 809, 810, 812, 813`, label `table1`): six misprinted entries in the multiplication table of $\mathbb{F}_{5^2}$.**
   - *Discrepancy*: Checking all $625$ cells against $x \circ y$ confirms `619` entries (`table1_sound_cells_verified` in [`NearFieldExamples.lean`](Papers/arxiv_2407_17134/NearFieldExamples.lean)) and identifies `6` typographical/arithmetic errors:
     - Line 802, $(2 + 2\gamma) \circ 4\gamma$: printed $2 + 2\gamma$, actual $1 + 2\gamma$ (`table1_erratum_L802`).
     - Line 807, $(2 + 3\gamma) \circ (3 + 4\gamma)$: printed $2\gamma$, actual $\gamma$ (`table1_erratum_L807`).
     - Line 809, $(4 + 3\gamma) \circ 3$: printed $2 + 4$, actual $2 + 4\gamma$ (`table1_erratum_L809`).
     - Line 810, $4\gamma \circ (1 + 4\gamma)$: printed $2 + 4$, actual $2 + 4\gamma$ (`table1_erratum_L810`).
     - Line 812, $(2 + 4\gamma) \circ 3$: printed $1 + 4\gamma$, actual $1 + 2\gamma$ (`table1_erratum_L812`).
     - Line 813, $(3 + 4\gamma) \circ 3$: printed $4 + 2$, actual $4 + 2\gamma$ (`table1_erratum_L813`).

5. **Lemma 4.7 (`draft20june2024.tex:847–849`, label `spanfamily`): zero regular components and support cardinality notation.**
   - *Compiled statement*: "Then $\{\operatorname{span}(v_i)\}_{i \in I}$ is the regular decomposition family for $\operatorname{span}(v)$. In particular, we have $\operatorname{dim}(v) = \sum_{i \in I} \operatorname{dim}(v_i) \geq |\{v_i \mid v_i \neq 0 \text{ for all } i \in I\}|$."
   - *Discrepancy*: Whenever $v$ has a zero regular component $v_i = 0$, $\operatorname{span}(v_i) = \{0\}$ fails the nontriviality condition $W \neq \{0\}$ of maximal regularity, so $\{\operatorname{span}(v_i)\}_{i \in I}$ is not a regular decomposition family for $\operatorname{span}(v)$. In addition, the set specification $|\{v_i \mid v_i \neq 0 \text{ for all } i \in I\}|$ requires restricting the index set to the support $\{i \in I \mid v_i \neq 0\}$.
   - *Counterexample*: `Papers.arxiv_2407_17134.lemma_4_7_literal_counterexample` ([`Examples.lean`](Papers/arxiv_2407_17134/Examples.lean)), constructed on `RealCubicTwist` at $v = (1, 0, 0)$ with regular components $c = [(1, 0, 0), 0]$.
   - *Formalized repair*: `Papers.arxiv_2407_17134.lemma_4_7` ([`DimensionAndSpan.lean`](Papers/arxiv_2407_17134/DimensionAndSpan.lean)) restricts the decomposition family of `NearSubspace.span F {v}` to the support `{i : ι // c i ≠ 0}` and establishes `elemDim F v = ∑ᶠ i, elemDim F (c i) ≥ Nat.card {i : ι // c i ≠ 0} = Nat.card {x : V // ∃ i, c i = x ∧ x ≠ 0}`, while `Papers.arxiv_2407_17134.lemma_4_7_of_ne_zero` proves the unrestricted `ι`-indexed statement under the additional hypothesis `∀ i, c i ≠ 0`.
