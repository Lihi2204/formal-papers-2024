# Classification of $4$-Dimensional Complex Poisson Algebras (`arXiv:2410.07957`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the algebraic classification of $4$-dimensional complex Poisson algebras by Hani Abdelwahab and José María Sánchez (`arXiv:2410.07957`).

## Source & Attribution

- **Title**: *Classification of $4$-dimensional complex Poisson algebras*
- **Author(s)**: Hani Abdelwahab, José María Sánchez
- **Copyright**: Copyright © 2024 Hani Abdelwahab, José María Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07957v2 (`arXiv:2410.07957v2`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, remarks, prerequisite classifications (Theorem 3.1 on $4$-dimensional complex commutative associative algebras and Burde–Steinhoff Lemma 3 on $4$-dimensional complex Lie algebras), the 71 non-trivial-product Poisson algebra models $\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$, the Section 4 cocycle and automorphism orbit proofs across $\mathcal{A}_{01}$–$\mathcal{A}_{30}$, and the main classification Theorem 3.2 are proved in `namespace Papers.arxiv_2410_07957` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses.

One sharp parameter-equivalence adjustment is documented in [Formalization Notes](#formalization-notes): for the family $\mathcal{P}_{4,20}^\alpha$ over $\mathcal{A}_{03}$, the isomorphism relation is $\alpha = \beta$ (`p4_20_equiv_iff`) rather than $\alpha^2 = \beta^2$, witnessed by $\mathcal{P}_{4,20}^1 \not\cong \mathcal{P}_{4,20}^{-1}$ (`not_poissonAlgEquiv_p4_20_one_neg_one`).

## Module Map

| Module | Mathematical Contents |
| :--- | :--- |
| `Method.lean` | Section 2 framework: `PoissonRing`, `PoissonAlgebra`, `poissonDim`, `PoissonAlgHom`, `PoissonAlgEquiv`, `ZeroMulPoisson`, `IsPoissonCocycle`, `poissonTwoCocycles`, `WithPoissonBracket`, `actCocycle`, `nonempty_withPoissonBracket_equiv_iff`, exterior coordinate forms `deltaForm` and `coordForm_actCocycle`, and Remarks 2.1–2.3 (`exists_invertible_twoByTwo_row_mul_eq_one_zero`). |
| `CommAssoc4Defs.lean` | Definitions of the 30 canonical $4$-dimensional complex commutative associative algebras $\mathcal{A}_{01}$–$\mathcal{A}_{30}$ (`CommAssoc4Model`), auxiliary bases $\mathcal{A}_{05}'$ and $\mathcal{A}_{07}'$ (`a05EquivA05Prime`, `a07EquivA07Prime`), and pairwise non-isomorphism (`commAssoc4Model_nonempty_equiv_iff`). |
| `CommAssoc4Class.lean` | Classification of nilpotent (idempotent-free) $4$-dimensional complex commutative associative algebras into $\mathcal{A}_{01}$–$\mathcal{A}_{09}$. |
| `CommAssoc4Idempotent.lean` | Peirce decomposition for algebras with non-zero idempotents ($\mathcal{A}_{10}$–$\mathcal{A}_{30}$) and assembly of Theorem 3.1 (`exists_commAssoc4Model_equiv`, `existsUnique_commAssoc4Model_equiv`). |
| `LieModels.lean` | Coordinate $3$-dimensional and $4$-dimensional complex Lie algebra carriers and explicit models (`Lie3Abelian`, `Lie3Heisenberg`, `Lie3SolvableJordan`, `Lie3SolvableDiag`, `Lie3Sl2`, and the 12 `BurdeSteinhoff4` families). |
| `LieClassification3.lean` | `BurdeSteinhoff4` index, $3$-dimensional Lie invariants, and solvable $3$-dimensional Lie classification. |
| `LieClassification3Full.lean` | Semisimple $3$-dimensional case ($\mathfrak{sl}_2(\mathbb{C})$) and complete $3$-dimensional complex Lie algebra classification (`exists_lieEquiv_of_finrank_eq_three`, `lie3Model_nonempty_lieEquiv_iff`). |
| `LieClassification4Invariants.lean` | Structural invariants (derived dimension, nilpotency, solvability, center dimension, lower central series, Jordan/annihilator predicates) of the `BurdeSteinhoff4` families. |
| `LieClassification4Pairwise.lean` | Complete pairwise non-isomorphism and parameter equivalence for canonical `BurdeSteinhoff4` Lie algebras and `ZeroMulPoisson` algebras (`burdeSteinhoff4_canonical_nonempty_lieEquiv_iff`, `zeroMulPoisson_burdeSteinhoff4_equiv_iff`). |
| `LieClassification4LowDerived.lean` | Classification of $4$-dimensional complex Lie algebras with $\dim_{\mathbb{C}} [L, L] \in \{0, 1\}$. |
| `LieClassification4Dim2Derived.lean` | Classification of $4$-dimensional complex Lie algebras with $\dim_{\mathbb{C}} [L, L] = 2$. |
| `LieClassification4Jordan.lean` | $3 \times 3$ Jordan normal form over $\mathbb{C}$ and non-existence of $4$-dimensional perfect complex Lie algebras (`finrank_derivedOne_ne_four`). |
| `LieClassification4Dim3Derived.lean` | Classification of $4$-dimensional complex Lie algebras with $\dim_{\mathbb{C}} [L, L] = 3$. |
| `Models.lean` | Construction of all 71 non-Lie $4$-dimensional complex Poisson algebras $\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$, unified `PoissonModel4` index, and cross-base / Lie-vs-non-Lie non-isomorphism (`poissonModel4_baseIndex_eq_of_equiv`, `not_poissonAlgEquiv_zeroMulPoisson_poissonModel4`). |
| `OrbitsA02.lean` | Section 4 orbit classification and parameter equivalence over $\mathcal{A}_{02}$ ($\mathcal{P}_{4,1}$–$\mathcal{P}_{4,12}$, `p4_4_equiv_iff`). |
| `OrbitsA03.lean` | Section 4 orbit classification and parameter equivalence over $\mathcal{A}_{03}$ ($\mathcal{P}_{4,13}^\alpha$–$\mathcal{P}_{4,20}^\alpha$, `p4_13_equiv_iff`, `p4_16_equiv_iff`, `p4_20_equiv_iff`, and counterexample `not_poissonAlgEquiv_p4_20_one_neg_one`). |
| `OrbitsA07.lean` | Section 4 orthogonal-similarity orbit classification over $\mathcal{A}_{07} \simeq \mathcal{A}_{07}'$ ($\mathcal{P}_{4,29}$–$\mathcal{P}_{4,31}^\alpha$, `p4_31_equiv_iff`). |
| `OrbitsNilpotentRest.lean` | Section 4 orbit classifications over $\mathcal{A}_{04}$, $\mathcal{A}_{05} \simeq \mathcal{A}_{05}'$, $\mathcal{A}_{06}$, $\mathcal{A}_{08}$, and $\mathcal{A}_{09}$ ($\mathcal{P}_{4,21}$–$\mathcal{P}_{4,28}^\alpha$ and $\mathcal{P}_{4,32}$–$\mathcal{P}_{4,34}$). |
| `OrbitsIdempotentA10A18.lean` | Section 4 orbit classifications over $\mathcal{A}_{10}$–$\mathcal{A}_{18}$ ($\mathcal{P}_{4,35}$–$\mathcal{P}_{4,50}^\alpha$, `p4_41_equiv_iff`, `p4_50_equiv_iff`). |
| `OrbitsIdempotentA19A26.lean` | Section 4 orbit classifications over $\mathcal{A}_{19}$–$\mathcal{A}_{26}$ and $\mathcal{A}_{30}$ ($\mathcal{P}_{4,51}$–$\mathcal{P}_{4,61}$ and $\mathcal{P}_{4,71}$). |
| `OrbitsIdempotentA27A29.lean` | Section 4 orbit classifications over $\mathcal{A}_{27}$–$\mathcal{A}_{29}$ ($\mathcal{P}_{4,62}^\alpha$–$\mathcal{P}_{4,70}$, `p4_62_equiv_iff`, `p4_67_equiv_iff`). |
| `Classification.lean` | Assembly of Burde–Steinhoff Lemma 3 (`exists_burdeSteinhoff4_of_finrank_eq_four`), Theorem 3.2 (`exists_fourDim_complex_poissonAlgebra_model`, `poissonModel4_nonempty_equiv_iff`), and unified `FullPoissonModel4` (`exists_fullPoissonModel4_equiv`, `fullPoissonModel4_canonical_nonempty_equiv_iff`). |

## Formalization Notes

### Statement Notes and Errata (`arXiv:2410.07957`)

Source: Hani Abdelwahab and José María Sánchez, *"Classification of $4$-dimensional complex Poisson algebras"*, `arXiv:2410.07957` (`Poisson_algebras.tex`).

### 1. Isomorphism Criterion for the Family $\mathcal{P}_{4,20}^\alpha$

- **Source location**: Theorem 3.2 (Main Theorem, `Poisson_algebras.tex`, lines 809–810) and Section 4, branch $(\mathcal{P}, \cdot) = \mathcal{A}_{03}$ (`Poisson_algebras.tex`, lines 1387–1389).
- **Source statement**: For the family $\mathcal{P}_{4,20}^\alpha$ over $\mathcal{A}_{03}$ ($e_1^2 = e_3$, $e_2^2 = e_3$) with non-zero Lie brackets
  $$[e_1, e_2] = \alpha e_3, \qquad [e_1, e_4] = e_4, \qquad [e_2, e_4] = i e_4,$$
  the source states that $\mathcal{P}_{4,20}^\alpha \cong \mathcal{P}_{4,20}^\beta$ if and only if $\alpha^2 = \beta^2$.
- **Mathematical analysis**: Every associative algebra automorphism $\varphi \in \mathrm{Aut}(\mathcal{A}_{03})$ acts on $\mathrm{span}_{\mathbb{C}}\{e_1, e_2\}$ mod $\mathrm{span}_{\mathbb{C}}\{e_3, e_4\}$ by a matrix
  $$\begin{pmatrix} a_{11} & \sigma a_{21} \\ a_{21} & -\sigma a_{11} \end{pmatrix} \quad\text{or equivalently}\quad \varphi(e_1) \equiv a_{11} e_1 + a_{21} e_2,\quad \varphi(e_2) \equiv -\sigma a_{21} e_1 + \sigma a_{11} e_2 \pmod{e_3, e_4}$$
  with $\sigma \in \{1, -1\}$, $a_{11}^2 + a_{21}^2 \neq 0$, and $\varphi(e_3) = (a_{11}^2 + a_{21}^2) e_3$, $\varphi(e_4) = a_{34} e_3 + a_{44} e_4$ ($a_{44} \neq 0$). Preserving $[e_1, e_4] = e_4$ and $[e_2, e_4] = i e_4$ under $\theta^\alpha * \varphi = \theta^\beta$ gives:
  1. $a_{34} = 0$ and $(a_{11} + i a_{21}) a_{44} = a_{44}$, so $a_{11} + i a_{21} = 1$;
  2. $\sigma (-a_{21} + i a_{11}) a_{44} = i a_{44}$, and since $-a_{21} + i a_{11} = i (a_{11} + i a_{21}) = i$, cancelling $i a_{44} \neq 0$ forces $\sigma = 1$.

  With $\sigma = 1$ and $a_{34} = 0$, the $e_3$-component of $[\varphi(e_1), \varphi(e_2)] = \varphi([e_1, e_2]_\beta)$ becomes $(a_{11}^2 + a_{21}^2) \alpha = (a_{11}^2 + a_{21}^2) \beta$, which cancels by $a_{11}^2 + a_{21}^2 \neq 0$ to give $\alpha = \beta$ (the orientation-reversing branch $\sigma = -1$ that sends $\alpha \mapsto -\alpha$ on $\mathcal{P}_{4,13}^\alpha$ and $\mathcal{P}_{4,16}^\alpha$ reverses the relative sign between $[e_1, e_4]$ and $[e_2, e_4]$ on $\mathcal{P}_{4,20}^\alpha$).
- **Formalized sharp statement and counterexample (`OrbitsA03.lean`, `Classification.lean`)**:
  - Sharp isomorphism criterion: `Papers.arxiv_2410_07957.p4_20_equiv_iff` and `Papers.arxiv_2410_07957.PoissonModel4.parametersEquiv_p4_20_iff` prove `Nonempty (P4_20 α ≃ₚₐ[ℂ] P4_20 β) ↔ α = β`.
  - Explicit counterexample: `Papers.arxiv_2410_07957.not_poissonAlgEquiv_p4_20_one_neg_one` proves `(1 : ℂ) ^ 2 = (-1 : ℂ) ^ 2 ∧ (1 : ℂ) ≠ -1 ∧ IsEmpty (P4_20 1 ≃ₚₐ[ℂ] P4_20 (-1))` on the $4$-dimensional complex Poisson algebras $\mathcal{P}_{4,20}^1$ and $\mathcal{P}_{4,20}^{-1}$.
