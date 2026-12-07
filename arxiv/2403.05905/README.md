# Formalization of *A computational approach to almost-inner derivations* (`arXiv:2403.05905v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two minor statement discrepancies in Heiko Dietrich and Willem A. de Graaf, *A computational approach to almost-inner derivations* (`arXiv:2403.05905v1`, `main.tex`), were identified and resolved during formalization.

---

### 1. Index Range in Corollary 2.4 (`\label{cor}`, `main.tex:302–307`)

- **Compiled source statement (`arXiv:2403.05905v1`, `main.tex:302–307`)**:
  > Let $\delta \in V$ be a derivation.
  > a) Over an algebraically closed field, $\delta \in \mathrm{AID}(\mathfrak{g})$ if and only if $\mathcal{I}_{\delta, r}(z) \subseteq \sqrt{\mathcal{I}_r(z)}$ for every $r > 1$.
  > b) If $\mathcal{I}_{\delta, r}(z) \subseteq \sqrt{\mathcal{I}_r(z)}$ for each $r > 1$, then $\delta \in \mathrm{AID}(\mathfrak{g})$ (even for non-algebraically closed fields).
- **Note**: The condition $r > 1$ (i.e., $r \ge 2$) omits $1 \times 1$ minors ($r = 1$). When $\mathfrak{g}$ has a non-trivial center or is abelian, $M(z)$ can vanish identically (so $\mathcal{I}_r(z) = (0)$ and $\sqrt{\mathcal{I}_r(z)} = (0)$ for all $r \ge 1$) while a non-zero derivation $\delta \notin \mathrm{AID}(\mathfrak{g})$ has non-zero $1 \times 1$ minors in $M_\delta(z)$ and zero $r \times r$ minors for all $r \ge 2$.
- **Counterexample (`Papers/arxiv_2403_05905/MatrixAndMinors.lean`)**:
  In `counterexample_cor_gt_one`, let $\mathfrak{g} = F^2$ be the $2$-dimensional abelian Lie algebra over any field $F$ (in particular $F = \mathbb{C}$), with complement $V = \mathrm{Der}(\mathfrak{g}) = \mathrm{End}_F(\mathfrak{g})$ and $\delta = \mathrm{id}_{\mathfrak{g}} \in V$. Then $M(z) = 0$ and $M_\delta(z) = \begin{pmatrix} 0 & 0 & z_1 \\ 0 & 0 & z_2 \end{pmatrix}$. Every $r \times r$ minor of $M_\delta(z)$ with $r > 1$ includes at least one zero column and hence vanishes, so $\mathcal{I}_{\delta, r}(z) = (0) \subseteq \sqrt{\mathcal{I}_r(z)}$ for every $r > 1$; yet $\delta \notin \mathrm{AID}(\mathfrak{g}) = \{0\}$.
- **Amended formalization (`Papers/arxiv_2403_05905/MatrixAndMinors.lean`)**:
  Replacing $r > 1$ with $r \ge 1$ (`∀ r ≥ 1, augBracketMinorIdeal b δ r ≤ (bracketMinorIdeal b r).radical`) restores both directions in `mem_almostInner_iff_augBracketMinorIdeal_le_radical` (over algebraically closed fields) and `mem_almostInner_of_augBracketMinorIdeal_le_radical` (over arbitrary fields).

---

### 2. Frobenius Twist Exponent in Sah's Ring (`\label{secsha}`, `main.tex:391`)

- **Compiled source statement (`arXiv:2403.05905v1`, `main.tex:391`)**:
  > Let $p$ be a prime, let $F = \mathbb{F}_q$ be the field with $q = p^3$ elements, and let $R = F^3$ be the $3$-dimensional $F$-vector space. Denote by $\{1, \pi, \pi^2\}$ an $F$-basis of $R$ and define a left multiplication on $R$ by $\pi f = f^q \pi$ for $f \in F$, and $\pi^i \pi^j = \pi^{i+j}$ if $i + j \le 2$ and $\pi^i \pi^j = 0$ otherwise.
- **Note**: Because $F = \mathbb{F}_q$ has $q = p^3$ elements, every $f \in F$ satisfies $f^q = f$. With the literal exponent $q = p^3$, $\pi f = f \pi$ commutes with $F$, making $R$ commutative and $U_1(R) = 1 + R\pi$ abelian, contradicting the subsequent description of its center $Z(U_1(R)) \cong U_1(R)/Z(U_1(R)) \cong (\mathbb{Z}/p\mathbb{Z})^3$ (cf. C.-H. Sah, *Automorphisms of finite groups*, J. Algebra 10 (1968), p. 67).
- **Counterexample (`Papers/arxiv_2403_05905/SahGroup.lean`)**:
  `sahLiteralTwist_comm` proves that on `SahField p := GaloisField p 3`, $f^{p^3} = f$ (`sahField_pow_cube`), so the multiplication law using exponent $q = p^3$ is commutative.
- **Amended formalization (`Papers/arxiv_2403_05905/SahGroup.lean`)**:
  Using the Frobenius automorphism $\pi f = f^p \pi$ (`sahPi_mul_sahScalar`), `SahRing p` is a non-commutative associative $\mathbb{F}_p$-algebra of order $p^9$, `SahUnitGroup p` has order $p^6$ with center of order $p^3$ (`center_sahUnitGroup_card`), and `SahGroup p` has order $p^{15}$ (`sahGroup_card`).

## Source & Attribution

- **Title**: *A computational approach to almost-inner derivations*
- **Author(s)**: Heiko Dietrich, Willem A. de Graaf
- **Copyright**: Copyright © 2024 Heiko Dietrich, Willem A. de Graaf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05905 (`arXiv:2403.05905v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This repository provides a complete, `sorry`-free Lean 4 formalization proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of Heiko Dietrich and Willem A. de Graaf, *A computational approach to almost-inner derivations* (`arXiv:2403.05905v1`).

Specifically, the formalization covers:

1. **Almost-inner derivations and the Tate–Shafarevich Lie algebra (`Papers/arxiv_2403_05905/Defs.lean`)**:
   - Almost-inner derivations $\mathrm{AID}(\mathfrak{g})$ (`IsAlmostInner`, `almostInnerDerivations`) and central almost-inner derivations $\mathrm{CAID}(\mathfrak{g})$ (`IsCentralAlmostInner`, `centralAlmostInnerDerivations`) as Lie subalgebras of `LieDerivation R L L`.
   - The inclusion chain $\mathrm{Inn}(\mathfrak{g}) \le \mathrm{CAID}(\mathfrak{g}) \le \mathrm{AID}(\mathfrak{g}) \le \mathrm{Der}(\mathfrak{g})$ (`innerIdeal_le_centralAlmostInnerDerivations`, `centralAlmostInnerDerivations_le_almostInnerDerivations`) and ideal inclusions in $\mathrm{AID}(\mathfrak{g})$.
   - The Tate–Shafarevich Lie algebra $\Sha(\mathfrak{g}) = \mathrm{AID}(\mathfrak{g}) / \mathrm{Inn}(\mathfrak{g})$ (`TateShafarevichAlgebra`), its canonical embedding into $\mathrm{Out}(\mathfrak{g})$ (`tateShafarevichToOuter_injective`), and the non-abelianness criterion (`not_isLieAbelian_tateShafarevichAlgebra_of_exists`).
   - Structure-constant equations for derivations (`isDerivation_iff_structureConstants`, `isDerivation_iff_structureConstants_lt`) and the pointwise-inner subspaces $D_{z_0}$ inside a complement $U$ of $\mathrm{Inn}(\mathfrak{g})$ (`pointwiseInnerSubspace_eq_map_ker_psi`, `inf_almostInner_eq_iInf_pointwiseInner`).

2. **Rank criterion and Hilbert Nullstellensatz minor criteria (`Papers/arxiv_2403_05905/MatrixAndMinors.lean`)**:
   - Bracket matrix $M(z)$, derivation vector $v_\delta(z)$, augmented matrix $M_\delta(z)$, linear system equivalence (`deriv_basisVec_eq_bracket_iff_mulVec_eq`), and the rank characterization (`mem_almostInnerDerivations_iff_rank_eq`).
   - Polynomial matrices over $F[z_1, \dots, z_n]$, minor ideals $\mathcal{I}_r(z)$ and $\mathcal{I}_{\delta, r}(z)$, the radical characterization (`exists_mem_augBracketMinorIdeal_not_mem_radical_of_not_mem_almostInner`, `not_mem_almostInner_of_exists_not_mem_radical`), the repaired minor-ideal radical inclusion criterion for all $r \ge 1$ (`mem_almostInner_iff_augBracketMinorIdeal_le_radical`, `mem_almostInner_of_augBracketMinorIdeal_le_radical`), a counterexample for the literal $r > 1$ bound (`counterexample_cor_gt_one`), and the Rabinowitsch subspace-refinement step (`rabinowitsch_refinement_strict_lt`).

3. **Computational examples (`Papers/arxiv_2403_05905/Examples.lean`)**:
   - The $6$-dimensional complex Lie algebra $\mathfrak{g}_{6,23}$ (`LieG623`), verifying via the minor-ideal radical criterion that two linearly independent outer derivations $\delta_1, \delta_2$ lie in $\mathrm{AID}(\mathfrak{g}_{6,23})$, so $\Sha(\mathfrak{g}_{6,23})$ has dimension at least $2$ (`g623Delta1_mem_almostInner`, `g623Delta2_mem_almostInner`, `g623Delta_tateShafarevich_linearIndependent`).
   - The $5$-dimensional Lie algebra (`LieG5`), constructing the complex Nullstellensatz/Rabinowitsch witness $\tilde{z} = (1, 1, 0, -i, 1)$ over $\mathbb{C}$ (`g5WitnessC_mem_zeroLocus`, `exists_g5_minor_witness`, `g5Delta1_complex_not_mem_almostInner`) and proving that no real solution exists over $\mathbb{R}$ (`g5_no_real_rabinowitsch_witness`).

4. **Sah's finite $p$-group and a Lie algebra with non-abelian $\Sha(\mathfrak{g})$ (`Papers/arxiv_2403_05905/SahGroup.lean`, `Papers/arxiv_2403_05905/NonAbelianSha.lean`)**:
   - Construction of Sah's finite $p$-group $G_p = (R, +) \rtimes U_1(R)$ of order $p^{15}$ over $\mathbb{F}_{p^3}$ (`SahRing`, `SahUnitGroup`, `SahGroup`, `sahGroup_card`, `center_sahUnitGroup_card`) and its restricted lower $p$-central series filtration (`restrictedLowerPCentralSeries_sahGroup_four`).
   - Explicit construction of the $15$-dimensional Lie algebra $\mathfrak{g}_3$ over $\mathbb{F}_3$ (`G3`, from Figure 1) and the two derivations $d_1, d_2$ (`d1Der`, `d2Der`, from Figure 2), proving $d_1, d_2 \in \mathrm{AID}(\mathfrak{g}_3)$ (`d1Der_mem_almostInnerDerivations`, `d2Der_mem_almostInnerDerivations`) and $[d_1, d_2] \notin \mathrm{Inn}(\mathfrak{g}_3)$ (`bracket_d1Der_d2Der_not_mem_innerIdeal`), establishing `¬ IsLieAbelian (TateShafarevichAlgebra (ZMod 3) G3)` (`tateShafarevich_g3_not_isLieAbelian`).

## Module Structure

- `Papers/arxiv_2403_05905.lean` — Top-level entry point re-exporting all formalization modules.
- `Papers/arxiv_2403_05905/Defs.lean` — Core definitions of $\mathrm{AID}(\mathfrak{g})$, $\mathrm{CAID}(\mathfrak{g})$, $\Sha(\mathfrak{g})$, structure constants, and $D_{z_0}$.
- `Papers/arxiv_2403_05905/MatrixAndMinors.lean` — Rank criterion, polynomial minor ideals, Nullstellensatz criterion, and Rabinowitsch refinement.
- `Papers/arxiv_2403_05905/Examples.lean` — Computational examples on $\mathfrak{g}_{6,23}$ and the $5$-dimensional Lie algebra over $\mathbb{C}$ and $\mathbb{R}$.
- `Papers/arxiv_2403_05905/SahGroup.lean` — Sah's finite $p$-group $G_p$ of order $p^{15}$ and its $p$-central series filtration.
- `Papers/arxiv_2403_05905/NonAbelianSha.lean` — The $15$-dimensional Lie algebra $\mathfrak{g}_3$ over $\mathbb{F}_3$ and proof that $\Sha(\mathfrak{g}_3)$ is non-abelian.
- `## Formalization Notes` — Formalization notes and statement discrepancies in `arXiv:2403.05905v1`.
