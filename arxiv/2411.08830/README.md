# Homogeneous Quadratic Lie Superalgebras (`arXiv:2411.08830v1`)

Lean 4 formalization of R. García-Delgado, *Homogeneous quadratic Lie super algebras* (`arXiv:2411.08830v1`).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled source of R. García-Delgado, *Homogeneous quadratic Lie super algebras* (`arXiv:2411.08830v1`, `main.tex`), together with the amended formulations and formal counterexamples proved in `Papers/arxiv_2411_08830/`.

### 1. Double-Extension Invariant Metric Sign for Odd Forms ($\delta = 1$)

- **Location**: `main.tex`, Section 2 (Theorem 2.2), equation `metrica invariante en doble extension` (line 613). (By contrast, Section 3, equation `descripcion de MI` on line 671, is already valid as written.)
- **Source statement**: For homogeneous elements $x + u + P_\delta(\alpha)$ and $y + v + P_\delta(\beta)$ in $\mathfrak{g} = \mathfrak{a} \oplus \mathfrak{h} \oplus \mathbf{P}_\delta(\mathfrak{a})^\ast$ (with $\alpha, \beta \in \mathfrak{a}^\ast$), line 613 defines
  $$B\bigl(x + u + P_\delta(\alpha),\, y + v + P_\delta(\beta)\bigr) = (-1)^{|x||\beta|}\beta(x) + B_{\mathfrak{h}}(u, v) + \alpha(y).$$
  In Section 3, line 671 defines $B(x + u + \alpha,\, y + v + \beta) = (-1)^{|x||\beta|}\xi_\delta(\beta)(P_\delta(x)) + \xi_\delta(\alpha)(y) + B_{\mathfrak{h}}(u, v)$ for homogeneous elements $x + u + \alpha, y + v + \beta$ with $\alpha, \beta \in \mathcal{I}$.
- **Issue**: Under the parity shift $\mathbf{P}_\delta$, for $\beta \in \mathfrak{a}^\ast$ the element $P_\delta(\beta) \in \mathbf{P}_\delta(\mathfrak{a})^\ast$ has homogeneous degree $|P_\delta(\beta)| = |\beta| + \delta$, not $|\beta|$. In line 613, taking $\delta = 1$, $u = v = 0$, $\alpha = 0$, $y = 0$, and homogeneous $x \in \mathfrak{a}$ and $\beta \in \mathfrak{a}^\ast$ with $|x| = 1$ and $|\beta| = 1$ (so $|P_1(\beta)| = 0$) gives $B(P_1(\beta), x) = \beta(x)$ (from the $\alpha(y)$ term), whereas the unshifted formula gives $B(x, P_1(\beta)) = (-1)^{|x||\beta|}\beta(x) = -\beta(x)$. However, super-symmetry with respect to $|P_1(\beta)| = 0$ requires
  $$B\bigl(x, P_1(\beta)\bigr) = (-1)^{|x||P_1(\beta)|} B\bigl(P_1(\beta), x\bigr) = +\beta(x),$$
  violating super-symmetry whenever $\beta(x) \neq 0$. By contrast, line 671 (`descripcion de MI`) applies to $\beta \in \mathcal{I}$ and uses the even isomorphism $\xi_\delta : \mathcal{I} \to \mathbf{P}_\delta(\mathfrak{a})^\ast$ ($|\xi_\delta| = 0$, Claim 3.1), so $|\xi_\delta(\beta)| = |\beta|$ already holds and the factor $(-1)^{|x||\beta|}$ in line 671 already carries the valid parity sign $(-1)^{|x||\xi_\delta(\beta)|}$.
- **Repair & Formal Counterexample**:
  - `doubleExtBilinForm` (`Papers/arxiv_2411_08830/DoubleExtension.lean`) uses the parity involution of `dualGrading (parityShift δ 𝒜)`, corresponding to the repaired sign $(-1)^{|x|(|\beta| + \delta)} = (-1)^{|x||P_\delta(\beta)|}$, under which `isInvariantMetric_doubleExtBilinForm` holds for both $\delta = 0$ and $\delta = 1$. Meanwhile, `metric_threeWay_decomp` (`Papers/arxiv_2411_08830/Indecomposable.lean`) directly formalizes line 671 (`descripcion de MI`) with $(-1)^{|x||\beta|}$ for $\beta \in \mathcal{I}$, and `doubleExtIso_bilinForm` verifies that $\Psi(x+u+\alpha) = (x, (u, \xi_\delta(\alpha)))$ is an isometry onto `doubleExtBilinForm`.
  - `erratum_doubleExt_sign_counterexample` (`Papers/arxiv_2411_08830/DoubleExtension.lean`) constructs an explicit 4-dimensional $\delta = 1$ double extension over $\mathbb{Q}$ (`A = ℚ × ℚ`, `H = Unit`, `B_H = 0`) where `doubleExtBilinForm` is a valid invariant metric of degree $1$ while the unshifted form `doubleExtBilinFormUnshifted` fails `IsSuperSymmForm`.

### 2. Missing Characteristic-`2` Exclusion for Even Forms ($\delta = 0$) in Proposition 3.10

- **Location**: `main.tex`, Appendix, Proposition 3.10 (`proposicion 1s`, lines 1041–1060).
- **Source statement**: Proposition 3.10 asserts that for any finite-dimensional superspace $\mathfrak{g}$ over an algebraically closed field $\mathbb{F}$, any nondegenerate, super-symmetric, homogeneous bilinear form $B : \mathfrak{g} \times \mathfrak{g} \to \mathbb{F}$ (of arbitrary parity $\delta \in \mathbb{Z}_2$), and any isotropic graded subspace $\mathcal{I} \subseteq \mathfrak{g}$, there exists an isotropic graded subspace $\mathfrak{a} \subseteq \mathfrak{g}$ of the same dimension with $\mathfrak{a} \cap \mathcal{I} = \{0\}$ and $\mathfrak{a} \oplus \mathcal{I}$ nondegenerate.
- **Issue**: When $\delta = 0$ and $\mathrm{char}(\mathbb{F}) = 2$, the proof in `main.tex` only treats odd $B$ ($\delta = 1$) and the standard even symmetric case fails: over $\mathbb{F} = \overline{\mathbb{F}_2}$, on the purely even 2-dimensional superspace $\mathfrak{g} = \mathbb{F} \times \mathbb{F}$ equipped with the nondegenerate symmetric even form $B((a, b), (c, d)) = ac + bd$, the 1-dimensional subspace $\mathcal{I} = \mathbb{F} \cdot (1, 1)$ is isotropic ($B((1, 1), (1, 1)) = 1 + 1 = 0$), and every isotropic vector $(v_1, v_2)$ satisfies $(v_1 + v_2)^2 = v_1^2 + v_2^2 = 0$, hence $v_1 = v_2$ and $(v_1, v_2) \in \mathcal{I}$. Thus no 1-dimensional isotropic complement $\mathfrak{a}$ disjoint from $\mathcal{I}$ exists.
- **Repair & Formal Counterexample**:
  - `exists_isotropic_graded_compl` (`Papers/arxiv_2411_08830/IsotropicComplement.lean`) proves Proposition 3.10 under the sharp characteristic hypothesis $\delta = 0 \implies (2 : F) \neq 0$ (which holds automatically when $\delta = 1$ in all characteristics and when $\mathrm{char}(F) \neq 2$ for $\delta = 0$, without requiring algebraic closure).
  - `erratum_prop1s_char2_counterexample` (`Papers/arxiv_2411_08830/IsotropicComplement.lean`) formalizes the counterexample above on $F = \text{AlgebraicClosure}(\mathbb{Z}/2\mathbb{Z})$ and $G = F \times F$.

### 3. Missing Scalar Coefficients $\eta, \eta'$ in the Extended Heisenberg Bracket

- **Location**: `main.tex`, Section 3.2, unnumbered display equation on lines 1017–1018.
- **Source statement**: For $\mathfrak{g} = \mathbb{F} x \oplus \mathfrak{h} \oplus \mathbb{F} P(x)^\ast$ with $|x| = 0$ and $D = \rho(x)$, lines 1017–1018 write
  $$[\eta x + u + \zeta P(x)^\ast,\, \eta' x + v + \zeta' P(x)^\ast] = [u, v]_{\mathfrak{h}} + D(u) - D(v) + B_{\mathfrak{h}}(D(u), v) P(x)^\ast.$$
- **Issue**: By Theorem 2.2 (`corchete en doble extension`), $[x, v] = \rho(x)(v) = D(v)$ and $[u, x] = -[x, u] = -D(u)$, while $[x, x] = 0$ and $P(x)^\ast$ is central. By $\mathbb{F}$-bilinearity, expanding $[\eta x + u, \eta' x + v]$ yields $\eta [x, v] + \eta' [u, x] + [u, v] = [u, v]_{\mathfrak{h}} + \eta D(v) - \eta' D(u) + B_{\mathfrak{h}}(D(u), v) P(x)^\ast$. Omitting the scalar coefficients $\eta$ and $\eta'$ breaks both $\mathbb{F}$-bilinearity (scaling the first argument by $2$ leaves $D(u) - D(v)$ unchanged) and super-skew-symmetry (swapping $x$ and $u$ gives $D(u)$ instead of $-D(u)$ whenever $D(u) \neq 0$).
- **Repair & Formal Counterexample**:
  - `evenDoubleExt_bracket` and `heisenbergExtBracket` (`Papers/arxiv_2411_08830/Applications.lean`) use the bilinear formula $[u, v]_{\mathfrak{h}} + \eta D(v) - \eta' D(u) + B_{\mathfrak{h}}(D(u), v) P(x)^\ast$, and `heisenbergDoubleExtIso_bracket` establishes the Lie superalgebra isomorphism with $\mathfrak{h}(D) = \mathbb{F} D \oplus \mathfrak{h} \oplus \mathbb{F} \hbar$.
  - `erratum_heisenberg_bracket_counterexample` (`Papers/arxiv_2411_08830/Applications.lean`) proves on a 2-dimensional odd quadratic superalgebra over $\mathbb{Q}$ that the unscaled formula `heisenbergUnscaledBracket` violates both $\mathbb{Q}$-linearity and super-skew-symmetry.

## Source & Attribution

- **Title**: *Homogeneous quadratic Lie super algebras*
- **Author(s)**: R. García-Delgado
- **Copyright**: Copyright © 2024 R. García-Delgado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08830 (`arXiv:2411.08830v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A *quadratic Lie superalgebra of degree $\delta \in \mathbb{Z}_2$* is a $\mathbb{Z}_2$-graded Lie superalgebra $\mathfrak{g} = \mathfrak{g}_0 \oplus \mathfrak{g}_1$ equipped with a nondegenerate, super-symmetric, invariant bilinear form $B$ of parity $\delta$. This formalization establishes the generalized double-extension construction of homogeneous quadratic Lie superalgebras (even and odd) and the structure theorem classifying all finite-dimensional indecomposable non-simple quadratic Lie superalgebras of dimension $> 1$:

1. **Foundations, Parity Shift & Generalized Semi-Direct Products (§1, §1.1, §1.2)**:
   - Graded subspaces, ideals, minimal nonzero graded ideals, nondegenerate/invariant/super-symmetric/homogeneous bilinear forms, graded orthogonality, $B^\flat : \mathfrak{g} \to \mathfrak{g}^\ast$, super-skew-symmetric endomorphisms $\mathfrak{o}(B)$, and the coadjoint representation $\mathrm{ad}^\ast$.
   - The parity-shift functor $\mathbf{P}_\delta$ (`parityShift`, Proposition 1.1), internal Hom and dual shift-invariance identities (`parityShift_hom_left`, `parityShift_hom_right`, `parityShift_bilinHomGrading`, `parityShift_dualGrading`), the $\delta$-coadjoint representation $\mathrm{ad}_\delta^\ast$ (`coadjointRepDelta`, Proposition 1.3), and generalized semi-direct products (`genSemiDirectLieSuperalgebra`).
2. **Isotropic Graded Complements (Appendix, Proposition 3.10)**:
   - Existence of a graded isotropic complement $\mathfrak{a}$ to any graded isotropic subspace $\mathcal{I}$ of a finite-dimensional superspace $(\mathfrak{g}, B)$ equipped with a nondegenerate, super-symmetric, parity-$\delta$ homogeneous bilinear form (`exists_isotropic_graded_compl`), identifying $\mathcal{I} \simeq \mathbf{P}_\delta(\mathfrak{a})^\ast$ as even graded spaces. Proved over arbitrary fields when $\delta = 1$ and over fields with $(2 : F) \neq 0$ when $\delta = 0$ (without needing algebraic closure).
3. **Generalized Double Extension (§2, Lemma 2.1, Theorem 2.2)**:
   - Compatibility equations (`IsDoubleExtContext`: `deh1`, `deh2`, `deh3`, `super ciclica`), compatibility identities for $\chi_\delta$ and $\Phi_\delta$ (`doubleExtContext_lemma`), and the generalized double-extension Lie superalgebra and parity-$\delta$ invariant metric on $\mathfrak{a} \oplus \mathfrak{h} \oplus \mathbf{P}_\delta(\mathfrak{a})^\ast$ (`doubleExtLieSuperalgebra`, `isInvariantMetric_doubleExtBilinForm`).
4. **Indecomposable Quadratic Lie Superalgebras & Applications (§3, §3.1, §3.2)**:
   - Isotropy and abelianity of minimal nonzero graded ideals in indecomposable quadratic Lie superalgebras (`le_orthogonal_and_abelian_of_minimal_isLieSuperIdeal`), the three-way graded orthogonal decomposition $\mathfrak{g} = \mathfrak{a} \oplus \mathfrak{h} \oplus \mathcal{I}$ (`exists_threeWay_orthogonal_decomp`), Claims 3.1–3.8 (`claimJunio10`, `indLieSuperalgebraA`, `xiDelta_comp_indSigma`, `indOmegaDelta_superCyclic`, `xiDelta_comp_indTau`, `isInvariantMetric_restrict_H`, `isLieSuperderivation_indRho`, `supercommutator_indRho_sub`), and Corollary 3.9 (`corolario_1` and `corolario_1_charZero`) constructing an explicit even Lie superalgebra isomorphism and metric isometry onto the generalized double extension.
   - Specializations to 1-dimensional odd extensions (§3.1, recovering Albuquerque–Barreiro–Benayadi) and 1-dimensional even extensions yielding Heisenberg Lie superalgebras extended by an even derivation (§3.2, `heisenbergDoubleExtIso`, recovering Rodríguez-Vallarte–Salgado–Sánchez-Valenzuela).

## Module Map

| File | Paper Section | Key Declarations (`namespace Papers.arxiv_2411_08830`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_08830.lean` | Umbrella | Re-exports all six formalization modules |
| `Papers/arxiv_2411_08830/Basic.lean` | §1 | `IsLieSuperIdeal`, `IsSimpleLieSuperalgebra`, `exists_minimal_isLieSuperIdeal`, `IsSuperSymmForm`, `IsHomogeneousForm`, `IsInvariantForm`, `IsInvariantMetric`, `orthogonal_orthogonal_of_isGraded`, `isLieSuperIdeal_orthogonal`, `isAbelianSubalgebra_of_le_orthogonal`, `dualGrading`, `flatMapEquiv`, `IsBilinSkewSuper`, `coadjointRep` |
| `Papers/arxiv_2411_08830/ParityShift.lean` | §1.1–§1.2 (Prop. 1.1, Prop. 1.3) | `parityShift`, `parityShiftHom`, `parityShift_hom_left`, `parityShift_hom_right`, `parityShift_bilinHomGrading`, `parityShift_dualGrading`, `coadjointRepDelta`, `coadjointRepDelta_bracket`, `IsGenSemiDirectCompat`, `genSemiDirectLieSuperalgebra` |
| `Papers/arxiv_2411_08830/IsotropicComplement.lean` | Appendix (Prop. 3.10) | `exists_nondegenerate_pairing_submodule`, `exists_isotropic_compl_of_reflexive`, `exists_isotropic_graded_compl`, `erratum_prop1s_char2_counterexample` |
| `Papers/arxiv_2411_08830/DoubleExtension.lean` | §2 (Lem. 2.1, Thm. 2.2) | `chiDelta`, `phiDelta`, `IsDoubleExtContext`, `doubleExtContext_lemma`, `doubleExtLieSuperalgebra`, `doubleExtBracket_aa`, `doubleExtBracket_ah`, `doubleExtBracket_hh`, `doubleExtBracket_adual`, `doubleExtBracket_hdual`, `doubleExtBracket_dualdual`, `doubleExtBilinForm`, `isInvariantMetric_doubleExtBilinForm`, `erratum_doubleExt_sign_counterexample` |
| `Papers/arxiv_2411_08830/Indecomposable.lean` | §3 (Claims 3.1–3.8, Cor. 3.9) | `IsDecomposableQuadratic`, `IsIndecomposableQuadratic`, `exists_minimal_isotropic_abelian_ideal`, `claimJunio10`, `metric_threeWay_decomp`, `exists_threeWay_orthogonal_decomp`, `indLieSuperalgebraA`, `xiDelta_comp_indSigma`, `indOmegaDelta_superCyclic`, `xiDelta_comp_indTau`, `isInvariantMetric_restrict_H`, `isLieSuperderivation_indRho`, `supercommutator_indRho_sub`, `isDoubleExtContext_induced`, `doubleExtIso`, `corolario_1`, `corolario_1_charZero` |
| `Papers/arxiv_2411_08830/Applications.lean` | §3.1–§3.2 | `oddLineGrading`, `oddExtendedDer`, `isDoubleExtContext_oddLine`, `evenLineRho`, `isDoubleExtContext_evenLine`, `evenDoubleExt_bracket`, `heisenbergExtLieSuperalgebra`, `heisenbergExtBilinForm`, `isInvariantMetric_heisenbergExtBilinForm`, `heisenbergDoubleExtIso`, `erratum_heisenberg_bracket_counterexample`, `heisenberg_odd_quadratic_witness`, `oddLine_odd_quadratic_witness` |

## Verification & Scope

- **Standard Lean axioms**: Every definition and theorem in `Papers.arxiv_2411_08830` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom axioms.
- **Concrete non-vacuity witnesses**: Explicit finite-dimensional witnesses over $\mathbb{Q}$ (`heisenberg_odd_quadratic_witness`, `oddLine_odd_quadratic_witness`, `erratum_doubleExt_sign_counterexample`) verify that all hypotheses of Theorem 2.2, Corollary 3.9, and Subsections 3.1–3.2 are jointly satisfied by non-trivial non-abelian odd quadratic Lie superalgebras.
- **Formalization notes**: Three minor formula/hypothesis errors in `arXiv:2411.08830v1` (the Koszul sign in equation `metrica invariante en doble extension` for $\delta = 1$, the characteristic-$2$ exclusion for $\delta = 0$ in Proposition 3.10, and the scalar factors $\eta, \eta'$ in the extended Heisenberg bracket) are amended in the formal definitions and accompanied by formal counterexamples to the unamended statements; see `## Formalization Notes`.
