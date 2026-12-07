# Superalgebras with Homogeneous Structures of Lie Type

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the source preprint Sami Mabrouk and Othmen Ncib, *Superalgebras with Homogeneous structures of Lie type* (`arXiv:2407.00618v1`), together with their Lean 4 counterexamples and adjusted formulations.

---

### 1. Section 2 — Example 2.1 and Example 2.4

- **Source location**: Section 2.1, Example 2.1, and Section 2.2, Example 2.4 (`arXiv:2407.00618v1`).
- **Source statement**: On the $2$-dimensional $\mathbb{Z}_2$-graded vector space $\mathfrak{g} = \mathfrak{g}_{\overline{0}} \oplus \mathfrak{g}_{\overline{1}}$ with $\mathfrak{g}_{\overline{0}} = \langle e_1 \rangle$ and $\mathfrak{g}_{\overline{1}} = \langle e_2 \rangle$, the odd bilinear product $\mu$ defined on basis elements by
  $$\mu(e_1, e_2) = -\mu(e_2, e_1) = e_1, \qquad \mu(e_2, e_2) = e_2$$
  (and zero on all other basis pairs) is stated in Example 2.1 to be a super-noncommutative odd associative superalgebra, and in Example 2.4 its odd commutator bracket is deduced via Corollary 2.1.
- **Mathematical analysis**: The product $\mu$ does not satisfy the $\mathbb{Z}_2$-graded associativity condition $\mathfrak{ass}_\mu(x, y, z) = \mu(\mu(x, y), z) - \mu(x, \mu(y, z)) = 0$ whenever $\mathrm{char}(\mathbb{K}) \ne 2$:
  $$\mathfrak{ass}_\mu(e_2, e_2, e_1) = \mu(\mu(e_2, e_2), e_1) - \mu(e_2, \mu(e_2, e_1)) = \mu(e_2, e_1) - \mu(e_2, -e_1) = -e_1 - e_1 = -2e_1 \ne 0.$$
  However, $(\mathfrak{g}, \mu)$ is a Super-left-symmetric superalgebra (though neither Super-right-symmetric nor Super-flexible whenever $\mathrm{char}(\mathbb{K}) \ne 2$, since $\mathfrak{ass}_\mu(e_2, e_2, e_1) = -2e_1 \ne 0$ whereas $\mathfrak{ass}_\mu(e_2, e_1, e_2) = \mathfrak{ass}_\mu(e_1, e_2, e_2) = 0$), so by Theorem 2.1 (left-symmetric case) $(\mathfrak{g}, \mu)$ is still Super-Lie admissible and the odd commutator $[x, y]_\mu = \mu(x, y) - (-1)^{(\overline{x}+1)(\overline{y}+1)}\mu(y, x)$ in Example 2.4 ($[e_1, e_2]_\mu = 2e_1$) still defines an odd Lie superalgebra.
- **Formalization**: Formalized in `Papers/arxiv_2407_00618/Admissibility.lean` (`ex21Mul_not_isSuperAssociativeSuper`, `ex21Mul_isSuperLeftSymmetricSuper`, `ex21Mul_not_isSuperRightSymmetricSuper`, `ex21Mul_not_isSuperFlexibleSuper`, `ex21Mul_isSuperLieAdmissibleSuper`, `ex21Bracket_isSuperLieSuperalgebra`, and `ex21RepairedMul_isSuperAssociativeSuper`).

---

### 2. Section 3 — Example 3.1

- **Source location**: Section 3, Example 3.1 (display equations for $E_+ \vartriangleright Y$ and $E_+ \vartriangleright F$, `arXiv:2407.00618v1`).
- **Source statement**: For the orthosymplectic Lie superalgebra $\mathfrak{osp}(1|2)$ with basis $\{Y, F, G\}$ in degree $\overline{0}$ and $\{E_+, E_-\}$ in degree $\overline{1}$, Lie superbracket $[Y, G] = -G$ and $[F, G] = 2Y$, and odd left Rota-Baxter operator $\mathfrak{R}_L(E_+) = -\frac{1}{2}G$, the induced odd Super-left-symmetric product $x \vartriangleright y = [\mathfrak{R}_L(x), y]$ is printed as
  $$E_+ \vartriangleright Y = [\mathfrak{R}_L(E_+), Y] = \frac{1}{2}G, \qquad E_+ \vartriangleright F = [\mathfrak{R}_L(E_+), F] = -Y.$$
- **Mathematical analysis**: Substituting $\mathfrak{R}_L(E_+) = -\frac{1}{2}G$ into the defining brackets of $\mathfrak{osp}(1|2)$ yields the opposite signs:
  $$E_+ \vartriangleright Y = \left[-\frac{1}{2}G, Y\right] = -\frac{1}{2}[G, Y] = -\frac{1}{2}G, \qquad E_+ \vartriangleright F = \left[-\frac{1}{2}G, F\right] = -\frac{1}{2}[G, F] = Y.$$
  With these corrected structure constants, $\vartriangleright$ defines an odd Super-left-symmetric superalgebra on $\mathfrak{osp}(1|2)$.
- **Formalization**: Formalized in `Papers/arxiv_2407_00618/RotaBaxter.lean`.

---

### 3. Section 5 — Example 5.1, Proposition 5.1, Theorem 5.1, and Example 5.2

- **Source location**: Section 5, Example 5.1, Proposition 5.1, Theorem 5.1, and Example 5.2 (`arXiv:2407.00618v1`).
- **Source statements & mathematical analysis**:
  1. **Example 5.1**: On the $2$-dimensional $\mathbb{Z}_2$-graded space $\mathfrak{g} = \langle e_0 \rangle \oplus \langle e_1 \rangle$ with $\overline{e_0} = \overline{0}$, $\overline{e_1} = \overline{1}$, and odd ternary bracket ($\mathfrak{q} = \overline{1}$) given by $[e_1, e_1, e_1] = e_0$, the $\mathbb{Z}_2$-graded super-skewsymmetry condition (Eq. (5.7)) requires
     $$[e_1, e_1, e_1] = -(-1)^{(1+1)(1+1)}[e_1, e_1, e_1] = -[e_1, e_1, e_1],$$
     forcing $e_0 = -e_0$, which fails whenever $\mathrm{char}(\mathbb{K}) \ne 2$. A genuine odd $3$-Super-Lie superalgebra is obtained in dimension $4$ on $\mathfrak{g} = \langle e_0 \rangle \oplus \langle e_1, e_2, e_3 \rangle$ with $[e_1, e_2, e_3] = e_0$ extended alternatingly on $\{e_1, e_2, e_3\}$.
  2. **Proposition 5.1**: The deformed ternary bracket $[x, y, z]_{\mathfrak{R}}$ preserves parity $\mathfrak{q}$ and satisfies the morphism identity $\mathfrak{R}([x, y, z]_{\mathfrak{R}}) = [\mathfrak{R}x, \mathfrak{R}y, \mathfrak{R}z]$ for any homogeneous $\mathfrak{R}$, and when $\mathfrak{R}$ is even ($\mathfrak{r} = \overline{0}$) it defines a $3$-Super-Lie superalgebra structure. For odd $\mathfrak{R}$ ($\mathfrak{r} = \overline{1}$), $(\mathfrak{g}, [\cdot, \cdot, \cdot]_{\mathfrak{R}})$ can fail $\mathbb{Z}_2$-graded super-skewsymmetry whenever $\mathrm{char}(\mathbb{K}) \ne 2$: on the $4$-dimensional even $3$-Lie superalgebra $\mathfrak{g} = \langle e_0, e_1 \rangle \oplus \langle e_2, e_3 \rangle$ with $[e_0, e_1, e_2] = e_3$ extended alternatingly on $\{e_0, e_1, e_2\}$ and odd Rota-Baxter operator $\mathfrak{R}(e_0) = \mathfrak{R}(e_1) = e_2$, $\mathfrak{R}(e_2) = e_1$, $\mathfrak{R}(e_3) = 0$, we have $[e_0, e_1, e_2]_{\mathfrak{R}} = -e_3 = [e_0, e_2, e_1]_{\mathfrak{R}}$.
  3. **Theorem 5.1 and Example 5.2**: Given a $3$-Super-Lie superalgebra $(\mathfrak{g}, [\cdot, \cdot, \cdot])$ of parity $\mathfrak{q}$ and $a \in \mathfrak{g}_{\mathfrak{q}}$, the induced even binary bracket $[x, y]_a = [a, x, y]$ satisfies $a \in \mathcal{Z}(\mathfrak{g}_a)$ and the shifted identities
     $$[x, y]_a = -(-1)^{(\overline{x}+\mathfrak{q})(\overline{y}+\mathfrak{q})}[y, x]_a, \qquad [x, [y, z]_a]_a = [[x, y]_a, z]_a + (-1)^{\overline{x}(\overline{y}+\mathfrak{q})}[y, [x, z]_a]_a.$$
     Thus $(\mathfrak{g}, [\cdot, \cdot]_a)$ is a Lie superalgebra when $\mathfrak{q} = \overline{0}$. When $\mathfrak{q} = \overline{1}$ (as in Example 5.2), $[x, y]_a$ is skew-symmetric rather than symmetric on odd homogeneous elements (e.g., $[e_2, e_3]_{e_1} = e_0 = -[e_3, e_2]_{e_1}$ in the $4$-dimensional repaired algebra), so it is not a Lie superalgebra whenever $\mathrm{char}(\mathbb{K}) \ne 2$.
- **Formalization**: Formalized in `Papers/arxiv_2407_00618/Ternary.lean` (`ex5_1_not_isThreeSuperLieSuperalgebra`, `ex5_1_repaired_isThreeSuperLieSuperalgebra`, `ternaryRotaBaxterBracket_isHomogeneousTrilinearMap`, `IsTernaryRotaBaxterSuper.isHomomorphism`, `IsTernaryRotaBaxterSuper.even_isThreeSuperLieSuperalgebra`, `prop5_1_odd_counterexample`, `IsThreeSuperLieSuperalgebra.induced_skew_shifted`, `IsThreeSuperLieSuperalgebra.induced_general_leibniz`, `IsThreeSuperLieSuperalgebra.even_isSuperLieSuperalgebra`, and `thm5_1_odd_counterexample`).

## Source & Attribution

- **Title**: *Superalgebras with Homogeneous structures of Lie type*
- **Author(s)**: Sami Mabrouk, Othmen Ncib
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2407.00618 (`arXiv:2407.00618v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of Sami Mabrouk and Othmen Ncib, *Superalgebras with homogeneous structures of Lie type* (`arXiv:2407.00618v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes every definition, lemma, proposition, theorem, corollary, and concrete example across Sections 2–5 of the preprint (Section 6 consists solely of open research questions), using internally $\mathbb{Z}_2$-graded modules `ℳ : ZMod 2 → Submodule R M` with `[DirectSum.Decomposition ℳ]`, `Superalgebra.koszulSign`, `Superalgebra.IsHomogeneousBilinearMap`, `LieSuperalgebra`, `TauCeti.LinearMap.IsHomogeneous`, and `LinearMap.mulAssociator`:

1. **Super-Lie Superalgebras and Admissibility (Section 2)**:
   - Shifted Koszul sign $(-1)^{(\overline{x}+\gamma)(\overline{y}+\gamma)}$ (`shiftedKoszulSign`) and definitions of Super-associative, supercommutative, left/right Super-Leibniz, Super-Lie, Super-Lie admissible, Super-left-symmetric, Super-right-symmetric, and Super-flexible superalgebras of arbitrary parity $\gamma \in \mathbb{Z}_2$ (`IsSuperAssociativeSuper`, `IsSuperCommutativeSuper`, `IsLeftSuperLeibnizSuper`, `IsRightSuperLeibnizSuper`, `IsSuperLieSuperalgebra`, `superLieAdmissibleBracket`, `IsSuperLieAdmissibleSuper`, `IsSuperLeftSymmetricSuper`, `IsSuperRightSymmetricSuper`, `IsSuperFlexibleSuper`; Definitions 2.1–2.7).
   - Equivalence of even ($\gamma = 0$) Super-Lie superalgebras with `LieSuperalgebra` (`IsSuperLieSuperalgebra.toLieSuperalgebra`, `isSuperLieSuperalgebra_zero_iff`; Remark 2.2), left/right Super-Leibniz identities for Super-Lie superalgebras, and the full web of admissibility implications (Remark 2.3, Theorem 2.1, Corollary 2.1, Propositions 2.1–2.2, Remark 2.4).
   - Verification of Examples 2.1–2.4, including a counterexample showing that the product in Example 2.1 is not Super-associative, Super-right-symmetric, or Super-flexible when $2 \neq 0$ (`ex21Mul_not_isSuperAssociativeSuper`, `ex21Mul_not_isSuperRightSymmetricSuper`, `ex21Mul_not_isSuperFlexibleSuper`), verification that it is Super-left-symmetric and Super-Lie admissible (`ex21Mul_isSuperLeftSymmetricSuper`, `ex21Mul_isSuperLieAdmissibleSuper`), a repaired Super-associative product (`ex21RepairedMul`), and verification that the original product in Example 2.1 still induces an odd Super-Lie superalgebra in Example 2.4 (`ex21Bracket_isSuperLieSuperalgebra`).

2. **Rota–Baxter Operators on Super-Lie Superalgebras (Section 3)**:
   - Left and right Rota–Baxter operators of arbitrary parity $\delta \in \mathbb{Z}_2$ (`IsLeftRotaBaxterSuper`, `IsRightRotaBaxterSuper`; Definitions 3.1–3.2) and proofs that they induce Super-left-symmetric and Super-right-symmetric superalgebras of parity $\delta + \gamma$ (`isSuperLeftSymmetricSuper_leftRotaBaxterMul`, `isSuperRightSymmetricSuper_rightRotaBaxterMul`; Theorems 3.1–3.2).
   - Explicit construction of the 5-dimensional orthosymplectic Lie superalgebra $\mathfrak{osp}(1|2)$ over any field $K$ with $\mathrm{char}(K) \neq 2$ (`isSuperLieSuperalgebra_osp12`) and verification of the odd left and right Rota–Baxter operators $\mathfrak{R}_L$ and $\mathfrak{R}_R$ together with their induced products (Examples 3.1–3.2, including sign corrections documented in `## Formalization Notes`).

3. **Representations and Derivations of Super-Lie Superalgebras (Section 4)**:
   - Representations of parity $\gamma$ (`IsSuperLieRepresentation`; Definition 4.1), the adjoint representation (`isSuperLieRepresentation_br`; Example 4.1), characterization via the semidirect product $\mathfrak{g} \ltimes_\rho V$ (`isSuperLieRepresentation_iff_isSuperLieSuperalgebra_semidirect`; Proposition 4.1), and construction of the dual representation $\rho^*$ on $V \to_R R$ (`dualSuperLieRepresentation`, `IsSuperLieRepresentation.dual`; Proposition 4.2).
   - Left and right derivations of parity $d \in \mathbb{Z}_2$ (`IsLeftSuperLieDerivation`, `IsRightSuperLieDerivation`; Definitions 4.2–4.3), proof that left and right derivations form Lie superalgebras under the graded endomorphism commutator (`leftSuperLieDerivationLieSuperalgebra`, `rightSuperLieDerivationLieSuperalgebra`; Lemmas 4.1–4.2), inner left/right derivations (`isLeftSuperLieDerivation_adLeft`, `isRightSuperLieDerivation_adRight`; Examples 4.2–4.3), and equivalence between invertibility of a homogeneous left (resp. right) derivation and the right (resp. left) Rota–Baxter property of its inverse (`isLeftSuperLieDerivation_iff_rightRotaBaxter`, `isRightSuperLieDerivation_iff_leftRotaBaxter`; Theorem 4.1).

4. **$3$-Super-Lie Superalgebras (Section 5)**:
   - Left and right ternary Super-Leibniz superalgebras (`IsLeftTernarySuperLeibnizSuper`, `IsRightTernarySuperLeibnizSuper`; Definitions 5.1–5.2), $3$-Super-Lie superalgebras of parity $\mathfrak{q} \in \mathbb{Z}_2$ (`IsThreeSuperLieSuperalgebra`; Definition 5.3), and ternary Rota–Baxter operators (`IsTernaryRotaBaxterSuper`; Definition 5.4).
   - Parity preservation and morphism identity of the deformed ternary bracket `[·, ·, ·]_R` for arbitrary parity, the $3$-Super-Lie superalgebra property in the even case $\mathfrak{r} = 0$, and an explicit counterexample at $\mathfrak{r} = 1$ (`ternaryRotaBaxterBracket_isHomogeneousTrilinearMap`, `IsTernaryRotaBaxterSuper.isHomomorphism`, `IsTernaryRotaBaxterSuper.even_isThreeSuperLieSuperalgebra`, `prop5_1_odd_counterexample`; Proposition 5.1).
   - Induced binary bracket $[x, y]_a = [a, x, y]$ (`inducedBinaryBracket`): center membership of $a$ (`IsThreeSuperLieSuperalgebra.mem_center_induced`), shifted skew-symmetry and graded Leibniz identities for arbitrary parity (`IsThreeSuperLieSuperalgebra.induced_skew_shifted`, `IsThreeSuperLieSuperalgebra.induced_general_leibniz`), the even Lie superalgebra theorem (`IsThreeSuperLieSuperalgebra.even_isSuperLieSuperalgebra`, `IsThreeSuperLieSuperalgebra.evenToLieSuperalgebra`; Theorem 5.1), and counterexamples and repairs for the odd-parity statements in Example 5.1, Theorem 5.1, and Example 5.2 (`ex5_1_not_isThreeSuperLieSuperalgebra`, `ex5_1_repaired_isThreeSuperLieSuperalgebra`, `thm5_1_odd_counterexample`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Definitions and Examples) | `Papers/arxiv_2407_00618/Defs.lean`, `Papers/arxiv_2407_00618/Admissibility.lean` | `shiftedKoszulSign`, `IsSuperAssociativeSuper`, `IsSuperCommutativeSuper`, `IsLeftSuperLeibnizSuper`, `IsRightSuperLeibnizSuper`, `IsSuperLieSuperalgebra`, `IsSuperLieSuperalgebra.toLieSuperalgebra`, `isSuperLieSuperalgebra_zero_iff`, `ex21Mul`, `ex21RepairedMul`, `ex22Mul`, `ex23Bracket` |
| Section 2.2 (Super-Lie Admissible Superalgebras) | `Papers/arxiv_2407_00618/Defs.lean`, `Papers/arxiv_2407_00618/Admissibility.lean` | `superLieAdmissibleBracket`, `IsSuperLieAdmissibleSuper`, `IsSuperLeftSymmetricSuper`, `IsSuperRightSymmetricSuper`, `IsSuperFlexibleSuper`, `IsSuperLeftSymmetricSuper.isSuperLieAdmissibleSuper`, `IsSuperRightSymmetricSuper.isSuperLieAdmissibleSuper`, `IsSuperAssociativeSuper.isSuperLieAdmissibleSuper`, `IsSuperLeftSymmetricSuper.isSuperRightSymmetricSuper_oppSuperMul`, `IsSuperFlexibleSuper.isSuperLieAdmissibleSuper` |
| Section 3 (Rota–Baxter of Super-Lie Superalgebras) | `Papers/arxiv_2407_00618/RotaBaxter.lean` | `IsLeftRotaBaxterSuper`, `leftRotaBaxterMul`, `isSuperLeftSymmetricSuper_leftRotaBaxterMul`, `IsRightRotaBaxterSuper`, `rightRotaBaxterMul`, `isSuperRightSymmetricSuper_rightRotaBaxterMul`, `isSuperLieSuperalgebra_osp12`, `isLeftRotaBaxterSuper_osp12RL`, `isRightRotaBaxterSuper_osp12RR` |
| Section 4.1 (Representations of Super-Lie Superalgebras) | `Papers/arxiv_2407_00618/RepresentationsDerivations.lean` | `IsSuperLieRepresentation`, `isSuperLieRepresentation_br`, `semidirectSuperLieBracket`, `isSuperLieRepresentation_iff_isSuperLieSuperalgebra_semidirect`, `dualSuperLieRepresentation`, `IsSuperLieRepresentation.dual` |
| Section 4.2 (Derivations of Super-Lie Superalgebras) | `Papers/arxiv_2407_00618/RepresentationsDerivations.lean` | `IsLeftSuperLieDerivation`, `IsRightSuperLieDerivation`, `leftSuperLieDerivationLieSuperalgebra`, `rightSuperLieDerivationLieSuperalgebra`, `isLeftSuperLieDerivation_adLeft`, `isRightSuperLieDerivation_adRight`, `isLeftSuperLieDerivation_iff_rightRotaBaxter`, `isRightSuperLieDerivation_iff_leftRotaBaxter` |
| Section 5 ($3$-Super-Lie Superalgebras) | `Papers/arxiv_2407_00618/Ternary.lean` | `IsLeftTernarySuperLeibnizSuper`, `IsRightTernarySuperLeibnizSuper`, `IsThreeSuperLieSuperalgebra`, `IsTernaryRotaBaxterSuper`, `ternaryRotaBaxterBracket`, `IsTernaryRotaBaxterSuper.isHomomorphism`, `IsTernaryRotaBaxterSuper.even_isThreeSuperLieSuperalgebra`, `prop5_1_odd_counterexample`, `inducedBinaryBracket`, `IsThreeSuperLieSuperalgebra.even_isSuperLieSuperalgebra`, `ex5_1_not_isThreeSuperLieSuperalgebra`, `ex5_1_repaired_isThreeSuperLieSuperalgebra`, `thm5_1_odd_counterexample` |
