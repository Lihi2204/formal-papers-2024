# Non-Abelian Extensions of Degree $p^3$ and $p^4$ in Characteristic $p > 2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Grant Moles's paper characterizing Galois field
extensions of degree $p^3$ and $p^4$ in odd prime characteristic $p$ via iterated Artin–Schreier
and Witt polynomial equations.

## Formalization Notes

The notes below record one mathematical statement discrepancy encountered while formalizing Grant
Moles, *"Non-Abelian extensions of degree $p^3$ and $p^4$ in characteristic $p>2$"*,
`arXiv:2403.02442v1` (`GaloisResearchPaper.tex`).

---

### 1. Compatibility Condition $a_1 b_3 = 0$ in the Converse of Theorem 3.1

- **Source location (`arXiv:2403.02442v1`)**: Section 3, Theorem 3.1 (`GaloisResearchPaper.tex`,
  lines 236–244) and its proof (`GaloisResearchPaper.tex`, lines 268, 280, 291–314).
- **Statement in the paper**: Theorem 3.1 states its forward and converse characterizations for
  parameters $a_0, a_1, b_0, b_1, b_3 \in \{0, 1\}$ and $b_2 \in \{0, 1, \alpha\}$ (where $\alpha$
  is a quadratic non-residue modulo $p$), asserting in the converse (lines 243–244 and 291–292)
  that if $K_4 / K_0$ has degree $p^4$ with $K_4 = K_0(x_1, x_2, x_3, x_4)$ satisfying
  $$\wp(x_1) = \beta_1, \quad \wp(x_2) = \beta_2, \quad
    \wp(x_3) = a_0 \beta_2 x_1 + a_1 D_1(x_1) + \beta_3,$$
  $$\wp(x_4) = b_0 \beta_2 x_1 + b_1 D_1(x_1) + b_2 D_1(x_2) +
    b_3\left(a_0 \beta_2 \binom{x_1}{2} + \beta_3 x_1\right) + \beta_4,$$
  then $K_4 / K_0$ is a Galois extension with Galois group $G_{\vec{a},\vec{b}}$.
- **Explanation of the discrepancy**:
  1. In the group presentation $G_{\vec{a},\vec{b}}$ (equation (4), lines 230–232), conjugating
     $\sigma_1^p = \sigma_3^{a_1} \sigma_4^{b_1}$ by $\sigma_1$ using
     $\sigma_3 \sigma_1 = \sigma_1 \sigma_3 \sigma_4^{b_3}$ and $\sigma_4 \in Z(G_{\vec{a},\vec{b}})$
     yields $\sigma_4^{a_1 b_3} = 1$. As noted in the proof of the forward direction on line 268,
     $|G_{\vec{a},\vec{b}}| = p^4$ forces $a_1 b_3 = 0$; when $a_1 b_3 \neq 0$ (such as
     $a_1 = b_3 = 1$), $\sigma_4 = 1$ and $G_{\vec{a},\vec{b}} \simeq G_{\vec{a}}$ has order $p^3$
     (`DegreeP4Group.natCard_of_mul_ne_zero`).
  2. In the proof of the converse (lines 294–306) and in the forward step on line 280, the text
     writes *"recalling that $a_0 b_3 = 0$"* where the algebra uses $a_1 b_3 = 0$: specifically,
     computing $\wp(b_0 x_2 + b_1 C_1(x_1) + b_3 x_3)$ produces an extra term
     $a_1 b_3 D_1(x_1)$ that vanishes if and only if $a_1 b_3 = 0$ (whereas the $a_0 b_3$ term is
     absorbed for arbitrary $a_0, b_3$ via $(\sigma_1 - 1)\binom{x_1}{2} = x_1$). When
     $a_1 = b_3 = 1$, $x_4 + b_0 x_2 + b_1 C_1(x_1) + b_3 x_3$ is no longer a root of
     $Y^p - Y = \sigma_1(\wp(x_4))$, and the degree-$p^4$ extension $K_4 / K_0$ need not even be
     normal/Galois.
  3. All nine non-abelian parameter tuples in Table 1 satisfy $a_1 b_3 = 0$
     (`IsTable1Param.mul_eq_zero`), so Theorem 1.1 and the Table 1 specialization of Theorem 3.1
     are unaffected.
- **Formalized counterexample**: In `Papers/arxiv_2403_02442/DegreeP4Counterexample.lean`,
  `Papers.arxiv_2403_02442.theorem_3_1_converse_counterexample_odd_prime` (and
  `Papers.arxiv_2403_02442.theorem_3_1_converse_counterexample_of_mul_ne_zero`) constructs, for
  every odd prime $p$, the degree-$p^4$ Artin–Schreier tower $E_4 / \mathbb{F}_p(X)$ inside
  $\overline{\mathbb{F}_p(X)}$ (`K₀ = RatFunc (ZMod p)`) with parameters
  $(a_0, a_1, b_0, b_1, b_2, b_3) = (0, 1, 0, 0, 0, 1) \in \{0, 1\}^6$ and
  $(\beta_1, \beta_2, \beta_3, \beta_4) = (X, X^{p+1}, X^{2p+1}, 0)$, proving that
  $[E_4 : \mathbb{F}_p(X)] = p^4$ and all four Artin–Schreier equations hold, yet
  `¬ IsGalois (RatFunc (ZMod p)) E₄` and
  `Nat.card (DegreeP4Group p 0 1 0 0 0 1) = p ^ 3 ≠ p ^ 4`.
- **Amended statements**:
  - Forward direction (`Papers.arxiv_2403_02442.theorem_3_1_forward` in
    `Papers/arxiv_2403_02442/DegreeP4Forward.lean`): proved without adding $a_1 b_3 = 0$ as a
    hypothesis, deriving $a_1 b_3 = 0$ internally from $|\mathrm{Gal}(K_4 / K_0)| = p^4$ via
    `DegreeP4Group.natCard_eq_pow_four_iff`.
  - Converse and equivalence (`Papers.arxiv_2403_02442.theorem_3_1_converse` and
    `Papers.arxiv_2403_02442.theorem_3_1_iff` in
    `Papers/arxiv_2403_02442/DegreeP4Extensions.lean`): proved under `(hab : a₁ * b₃ = 0)` for
    arbitrary $a_0, a_1, b_0, b_1, b_2, b_3 \in \mathrm{ZMod}\, p$ (requiring neither
    $a_0 b_3 = 0$ nor restriction to $\{0, 1, \alpha\}$), and specialized unconditionally to all
    Table 1 tuples in `Papers.arxiv_2403_02442.theorem_3_1_table1_iff`.

## Source & Attribution

- **Title**: *Non-Abelian extensions of degree $p^3$ and $p^4$ in characteristic $p>2$*
- **Author(s)**: Grant Moles
- **Copyright**: Copyright © 2024 Grant Moles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02442 (`arXiv:2403.02442v1`, submitted 2024-03-04); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and theorem in `arXiv:2403.02442v1` is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external
megatheorems, or open-conjecture hypotheses. All declarations are scoped inside
`namespace Papers.arxiv_2403_02442` and re-exported through `Papers/arxiv_2403_02442.lean`.

In addition to the paper's explicit proofs, the formalization proves:

1. **Burnside's group classifications (`p > 2`)**: every non-cyclic group of order $p^3$ is
   isomorphic to one of the four groups $G_{\vec{a}}$ (`IsTable2Param`), and every non-abelian
   group of order $p^4$ is isomorphic either to $G_{\vec{a},\vec{b}}$ for one of the nine parameter
   tuples in Table 1 (`IsTable1Param`) or to the tenth group $H$ (`TenthP4Group` /
   `TenthP4GroupFourGen`).
2. **Concrete inverse Galois realizations over $\mathbb{F}_p(X)$**: for every odd prime $p$, every
   group $G_{\vec{a}}$, every Table 1 group $G_{\vec{a},\vec{b}}$, and the tenth group $H$ is
   realized inside $\overline{\mathbb{F}_p(X)}$ over `RatFunc (ZMod p)` by an explicit
   Artin–Schreier tower satisfying all hypotheses of Proposition 2.2 and Theorems 1.1, 3.1, and
   3.3.
3. **Sharp parameter condition in Theorem 3.1**: the converse of Theorem 3.1 requires the
   compatibility condition $a_1 b_3 = 0$ (which holds for all nine parameter rows of Table 1 and is
   implied by $|G_{\vec{a},\vec{b}}| = p^4$ in the forward direction). See `## Formalization Notes`
   for details and the explicit counterexample over $\mathbb{F}_p(X)$ when $a_1 = b_3 = 1$.

## Mathematical Overview

Let $K_0$ be a field of odd prime characteristic $p$, and write $\wp(x) = x^p - x$.

- **Degree $p^3$ (`Proposition 2.2`)**: For $a_0, a_1 \in \mathbb{F}_p$, an extension
  $K_3 / K_0$ of degree $p^3$ is Galois with $\mathrm{Gal}(K_3 / K_0) \simeq G_{\vec{a}}$ if and
  only if $K_3 = K_0(x_1, x_2, x_3)$ for generators satisfying $\wp(x_1) = \beta_1$,
  $\wp(x_2) = \beta_2$, and $\wp(x_3) = a_0 \beta_2 x_1 + a_1 D_1(x_1) + \beta_3$ with
  $\beta_1, \beta_2, \beta_3 \in K_0$, where $D_1(x) = \frac{x^p + (x^p - x)^p - (x + (x^p - x))^p}{p}
  \in \mathbb{F}_p[x]$.
- **Degree $p^4$, first nine non-abelian groups (`Theorem 3.1`)**: When $a_1 b_3 = 0$ (in
  particular for all nine parameter rows of Table 1), an extension $K_4 / K_0$ of degree $p^4$ is
  Galois with $\mathrm{Gal}(K_4 / K_0) \simeq G_{\vec{a},\vec{b}}$ if and only if
  $K_4 = K_0(x_1, x_2, x_3, x_4)$ satisfies the degree-$p^3$ equations together with
  $$\wp(x_4) = b_0 \beta_2 x_1 + b_1 D_1(x_1) + b_2 D_1(x_2) + b_3\left(a_0 \beta_2 \binom{x_1}{2} + \beta_3 x_1\right) + \beta_4.$$
- **Degree $p^4$, tenth non-abelian group $H$ (`Theorem 3.3`)**: An extension $K_4 / K_0$ of
  degree $p^4$ in prime characteristic $p$ is Galois with
  $\mathrm{Gal}(K_4 / K_0) \simeq H = \langle \sigma_1, \sigma_2: \sigma_1^{p^3} = \sigma_2^p = 1,
  \sigma_2 \sigma_1 = \sigma_1^{1 + p^2} \sigma_2 \rangle$ if and only if
  $K_4 = K_0(x_1, x_2, x_3, x_4)$ satisfies $\wp(x_1) = \beta_1$, $\wp(x_2) = \beta_2$,
  $\wp(x_3) = D_1(x_1) + \beta_3$, and $\wp(x_4) = \beta_2 x_1 + D_2(x_1, x_3) + \beta_4$, where
  $D_2(x_1, x_3) \in \mathbb{F}_p[x_1, x_3]$ is the level-$2$ Witt polynomial of Lemma 3.2.
- **Full non-abelian degree-$p^4$ classification (`Theorem 1.1`)**: Combining Burnside's ten-group
  classification with Theorems 3.1 and 3.3 characterizes all non-abelian Galois extensions of
  degree $p^4$ in characteristic $p > 2$.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2403.02442v1`) | Lean Module | Key Declarations (`Papers.arxiv_2403_02442`) |
|:--- |:--- |:--- |
| §1–§2 Group presentation $G_{\vec{a}}$ and Table 2 | `DegreeP3Presentation.lean` | `DegreeP3Group`, `DegreeP3Group.normalFormEquiv`, `DegreeP3Group.natCard`, `DegreeP3Group.not_isCyclic`, `IsTable2Param` |
| §1, §3 Group presentation $G_{\vec{a},\vec{b}}$ and Table 1 | `DegreeP4Presentation.lean` | `DegreeP4Group`, `DegreeP4Group.quotientZPowersσ₄MulEquiv`, `DegreeP4Group.natCard_eq_pow_four_iff`, `IsTable1Param`, `IsTable1Param.not_isMulCommutative` |
| §1, §3 Tenth group $H$ and subgroup bridges | `GroupPresentations.lean` | `TenthP4Group`, `TenthP4GroupFourGen`, `tenthP4GroupEquivFourGen`, `TenthP4Group.quotientZPowersσ₄MulEquiv`, `DegreeP4Group.degreeP3MulEquivClosureσ₂σ₃σ₄` |
| §1–§2 Order-$p^3$ non-cyclic & class-2 order-$p^4$ groups | `BurnsideClassTwo.lean` | `exists_iso_degreeP3Group_of_not_isCyclic`, `exists_iso_of_card_eq_pow_four_of_natCard_center_eq_sq` |
| §1 Burnside's ten non-abelian groups of order $p^4$ | `BurnsideClassification.lean` | `exists_not_isSquare_zmod`, `exists_iso_table1_or_tenthP4Group`, `card_eq_pow_four_and_not_isMulCommutative_iff` |
| §1–§3 Witt polynomials $C_1, D_1, C_2, D_2$; Lemmas 2.1 & 3.2 | `WittPolynomials.lean` | `binomTwoEval`, `wittC₁Eval`, `wittD₁Eval`, `lemma_2_1`, `wittC₂Eval`, `wittD₂Eval`, `lemma_3_2`, `liftAutArtinSchreier` |
| §2–§3 Cyclic Hilbert 90 & Artin–Schreier tower degrees | `ArtinSchreierScaffold.lean` | `exists_mem_fixedField_aut_sub_eq`, `exists_fixedField_artinSchreier_gen`, `artinSchreierTower3_finrank_and_notMem`, `artinSchreierTower4_finrank_and_notMem` |
| §2 Proposition 2.2 (degree-$p^3$ extensions) | `DegreeP3Extensions.lean` | `mul_sum_range_pow_aut_x₃_eq_zero`, `proposition_2_2_forward`, `proposition_2_2_converse`, `proposition_2_2_iff`, `nonCyclic_degree_p_cube_iff` |
| §3 Subgroup lattice of $G_{\vec{a},\vec{b}}$ | `DegreeP4GroupSubgroups.lean` | `DegreeP4Group.normal_closure_σ₃_σ₄`, `DegreeP4Group.natCard_closure_σ₃_σ₄` |
| §3 Theorem 3.1 (forward direction) | `DegreeP4Forward.lean` | `theorem_3_1_forward_of_generators`, `theorem_3_1_forward` |
| §3 Theorem 3.1 (converse & Table 1 equivalence) | `DegreeP4Extensions.lean` | `theorem_3_1_converse_with_generators`, `theorem_3_1_converse`, `theorem_3_1_iff`, `theorem_3_1_table1_iff` |
| §3 Theorem 3.1 ($a_1 b_3 \neq 0$ counterexample) | `DegreeP4Counterexample.lean` | `theorem_3_1_converse_counterexample_of_mul_ne_zero`, `theorem_3_1_converse_counterexample_odd_prime` |
| §3 Theorem 3.3 (tenth group $H$ extensions) | `TenthP4Extensions.lean` | `theorem_3_3_forward`, `theorem_3_3_converse`, `theorem_3_3_iff`, `theorem_3_3_fourGen_iff` |
| §1 Theorem 1.1 & $\mathbb{F}_p(X)$ realizations | `MainClassification.lean` | `theorem_1_1_forward`, `theorem_1_1_converse_table1`, `theorem_1_1_converse_tenth`, `theorem_1_1_iff`, `nonAbelian_degree_p_pow_four_iff`, `exists_ratFunc_realization_table1`, `exists_ratFunc_realization_tenthP4Group` |
