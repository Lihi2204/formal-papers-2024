# Non-Vanishing Elements and Complex Group Algebras (`arXiv:2410.11313v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies encountered while formalizing Mahdi Ebrahimi,
*Non-vanishing elements and complex group algebras* (`arXiv:2410.11313v1`,
`main.tex`).

### 1. Multiplicity collisions in Theorem 2.1 (`main.tex:74-79`)

- **Compiled source statement (`main.tex:74-79`, `arXiv:2410.11313v1`)**:
  Theorem 2.1 states that the eigenvalues of a normal Cayley graph $\mathrm{Cay}(G, S)$ are given
  by $\eta_\chi = \frac{1}{\chi(1)} \sum_{a \in S} \chi(a)$ as $\chi$ ranges over
  $\mathrm{Irr}(G)$, and adds: *"Moreover, the multiplicity of $\eta_\chi$ is $\chi(1)^2$."*
- **Note**:
  Each irreducible character $\chi \in \mathrm{Irr}(G)$ contributes an isotypic block of dimension
  $\chi(1)^2$ on which the adjacency operator acts as scalar multiplication by $\eta_\chi$.
  Consequently, the characteristic polynomial factors unconditionally as
  $$\chi_{A(\mathrm{Cay}(G, S))}(X) = \prod_{\chi \in \mathrm{Irr}(G)} (X - \eta_\chi)^{\chi(1)^2},$$
  and the spectrum multiset is $\sum_{\chi \in \mathrm{Irr}(G)} \chi(1)^2 \cdot \{\eta_\chi\}$.
  However, distinct irreducible characters $\chi \ne \psi$ can yield the same scalar value
  $\eta_\chi = \eta_\psi$; when that happens, the total algebraic multiplicity of $\eta_\chi$ as an
  eigenvalue of $\mathrm{Cay}(G, S)$ is the sum
  $$\mathrm{mult}(\eta_\chi) = \sum_{\substack{\psi \in \mathrm{Irr}(G) \\ \eta_\psi = \eta_\chi}} \psi(1)^2,$$
  which strictly exceeds $\chi(1)^2$.
- **Counterexample (standard Lean axioms)**:
  `Papers.arxiv_2410_11313.exists_eigenvalueMultiplicity_rightCayley_ne_characterDegree_sq_perm_fin_four`
  (in `Papers/arxiv_2410_11313/CayleyEnergy.lean`) exhibits $G = S_4$ (`Equiv.Perm (Fin 4)`) and
  $S = \mathrm{cl}((0\,1)(2\,3))$, which satisfies all hypotheses of Theorem 2.1 (and even all
  hypotheses of Theorem 2.2: $x = (0\,1)(2\,3) \ne 1$ is rational and non-vanishing). Both the
  trivial character and the sign character take the value $1$ on the even permutation $x$, so both
  produce $\eta_\chi = 3$; thus the trivial character has $\chi(1)^2 = 1$ while the total
  multiplicity of $\eta_\chi = 3$ is at least $2$ (in fact $6$).
- **Formalized repair and downstream impact**:
  The exact multiset and characteristic-polynomial statements are formalized unconditionally in
  `Papers.arxiv_2410_11313.charpoly_adjMatrix_rightCayley_irreducible_complex`,
  `Papers.arxiv_2410_11313.charpoly_adjMatrix_rightCayley_irreducible`,
  `Papers.arxiv_2410_11313.spectrumMultiset_rightCayley_irreducible`, and
  `Papers.arxiv_2410_11313.eigenvalueMultiplicity_rightCayley_irreducible`, together with the
  sharp unrepeated-eigenvalue equality
  `Papers.arxiv_2410_11313.eigenvalueMultiplicity_rightCayley_eq_characterDegree_sq_of_unique`.
  Because graph energy sums $|\lambda|$ with multiplicity over the full spectrum multiset,
  Theorem 2.2, Theorem 1.1, and Example 3.1 remain
  unconditionally valid without any distinctness assumption on the values $\eta_\chi$.

## Source & Attribution

- **Title**: *Non-vanishing elements and complex group algebras*
- **Author(s)**: Mahdi Ebrahimi
- **Copyright**: Copyright © 2024 Mahdi Ebrahimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11313 (`arXiv:2410.11313v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves every definition, theorem, proposition, remark, and example of Mahdi
Ebrahimi, *Non-vanishing elements and complex group algebras* (`arXiv:2410.11313v1`,
`main.tex`), strictly under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

For a finite group $G$ with complex irreducible characters $\mathrm{Irr}(G)$, the paper defines:
- **vanishing** and **non-vanishing** elements of $G$,
- **rational** elements of $G$ ($x \sim x^i$ for every integer $i$ coprime to $\mathrm{ord}(x)$),
- the **group weight** $\omega(G) := \bigl(\sum_{\chi \in \mathrm{Irr}(G)} \chi(1)\bigr)^2 / |G|$,
  determined by the complex group algebra $\mathbb{C}[G]$,

and establishes:
1. **Theorem 2.1**: spectral decomposition of normal Cayley graphs
   $\mathrm{Cay}(G, S)$ in terms of irreducible characters $\eta_\chi = \chi(1)^{-1} \sum_{a \in S} \chi(a)$
   with isotypic-block multiplicity $\chi(1)^2$ (see `## Formalization Notes` for the multiplicity-collision
   refinement and $S_4$ counterexample).
2. **Theorem 2.2**: for any conjugacy class $C$ containing a non-trivial
   rational non-vanishing element $x \in G$,
   $$\mathcal{E}(\mathrm{Cay}(G, C)) \ge |C| \sum_{\chi \in \mathrm{Irr}(G)} \chi(1).$$
3. **Theorem 1.1**: for every rational non-vanishing element $x \in G$,
   $$|C_G(x)| \ge \omega(G).$$
4. **Section 1 remarks & cited classical background**: Burnside's row-vanishing theorem, Grüninger's
   class-sum unit criterion, $\mathbb{C}[G]$-invariance of $\omega(G)$, and the explicit proof that
   every $3$-cycle in $\mathrm{Sym}(7)$ is a non-central rational non-vanishing element.
5. **Example 3.1**: on the sporadic simple Mathieu group $M_{11}$ (`TauCeti.Sporadic.M11`), complete
   classification of the $10$ conjugacy classes, construction of all $10$ irreducible characters,
   explicit complex group algebra decomposition
   $$\mathbb{C}[M_{11}] \simeq_{\mathbb{C}} M_1(\mathbb{C}) \times M_{10}(\mathbb{C})^3 \times M_{11}(\mathbb{C}) \times M_{16}(\mathbb{C})^2 \times M_{44}(\mathbb{C}) \times M_{45}(\mathbb{C}) \times M_{55}(\mathbb{C}),$$
   exact weight $\omega(M_{11}) = 11881 / 1980 = 6 + 1 / 1980 = 6.00\overline{05}$, and proof via
   Theorem 1.1 that every $5$-element of $M_{11}$ is vanishing.

## Module Structure

| File | Mathematical content |
|---|---|
| `PaperLib/RepresentationTheory/CharacterTable/VanishingElement.lean` | Reusable character-table background: `CharacterTheory.IsVanishingElement`, `CharacterTheory.IsNonVanishingElement`, `CharacterTheory.IsRationalElement`, Burnside's row-vanishing theorem, Grüninger's class-sum unit theorem, cyclotomic character integrality, and $S_4$ witnesses |
| `Papers/arxiv_2410_11313/CayleyEnergy.lean` | Normal Cayley graph adjacency, edge count, McClelland upper bound, Theorem 2.1 spectral decomposition (and $S_4$ multiplicity-collision witness), Konstantinova–Lytkina eigenvalue integrality, non-singularity of $A(\mathrm{Cay}(G, C))$, and Theorem 2.2 energy lower bound |
| `Papers/arxiv_2410_11313/MainTheorem.lean` | Group weight $\omega(G)$, $\mathbb{C}[G]$-invariance, Theorem 1.1 centralizer lower bound $|C_G(x)| \ge \omega(G)$, contrapositive vanishing criterion, $S_4$ witnesses, and $\mathrm{Sym}(7)$ $3$-cycle proof |
| `Papers/arxiv_2410_11313/MathieuClasses.lean` | Complete $10$-class conjugacy classification of `TauCeti.Sporadic.M11` and proof that every $5$-element of $M_{11}$ is rational with centralizer order $5$ |
| `Papers/arxiv_2410_11313/MathieuExample.lean` | Example 3.1 on `TauCeti.Sporadic.M11`: all $10$ irreducible characters, Wedderburn decomposition of $\mathbb{C}[M_{11}]$, $\omega(M_{11}) = 11881 / 1980$, and vanishing of $5$-elements via Theorem 1.1 |
| `Papers/arxiv_2410_11313.lean` | Top-level umbrella re-exporting all paper modules |

## Main Results Correspondence

| Paper Reference (`main.tex`) | Lean Declaration |
|---|---|
| Section 1, Burnside's theorem (line 48) | `Representation.exists_character_eq_zero_of_one_lt_finrank`, `CharacterTheory.forall_irreducibleCharacter_ne_zero_iff_characterDegree_eq_one` |
| Section 1, $\mathrm{Sym}(7)$ $3$-cycles (line 48) | `Papers.arxiv_2410_11313.notMem_center_of_isThreeCycle_perm_fin_seven`, `Papers.arxiv_2410_11313.isNonVanishingElement_of_isThreeCycle_perm_fin_seven` |
| Section 1, Grüninger's criterion (line 54) | `CharacterTheory.isNonVanishingElement_complex_iff_isUnit_classSum` |
| Section 1, weight $\omega(G)$ & $\mathbb{C}[G]$-invariance (lines 52–55) | `Papers.arxiv_2410_11313.groupWeight`, `Papers.arxiv_2410_11313.groupWeight_eq_of_monoidAlgebra_algEquiv` |
| **Theorem 1.1** (lines 56–58) | `Papers.arxiv_2410_11313.groupWeight_le_card_centralizer`, `Papers.arxiv_2410_11313.isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight` |
| **Theorem 2.1** (lines 74–79) | `Papers.arxiv_2410_11313.charpoly_adjMatrix_rightCayley_irreducible_complex`, `Papers.arxiv_2410_11313.spectrumMultiset_rightCayley_irreducible`, `Papers.arxiv_2410_11313.eigenvalueMultiplicity_rightCayley_irreducible` |
| Section 2, eigenvalue integrality (line 88) | `Papers.arxiv_2410_11313.exists_int_normalCayleyIrrEigenvalue_conjClass_of_isRationalElement`, `Papers.arxiv_2410_11313.exists_int_eq_of_mem_spectrumMultiset_rightCayley_conjClass` |
| **Theorem 2.2** (lines 84–93) | `Papers.arxiv_2410_11313.energy_rightCayley_conjClass_ge`, `Papers.arxiv_2410_11313.energy_rightCayley_mk_ge` |
| Section 3, non-singularity & McClelland bound (lines 101–102) | `Papers.arxiv_2410_11313.isUnit_adjMatrix_rightCayley_conjClass_of_isNonVanishingElement`, `Papers.arxiv_2410_11313.energy_rightCayley_le_card_mul_sqrt_card` |
| **Example 3.1** ($M_{11}$, lines 108–112) | `Papers.arxiv_2410_11313.nonempty_algEquiv_monoidAlgebra_m11`, `Papers.arxiv_2410_11313.groupWeight_m11`, `Papers.arxiv_2410_11313.isVanishingElement_of_orderOf_eq_five_m11`, `Papers.arxiv_2410_11313.example_m11_five_element` |
