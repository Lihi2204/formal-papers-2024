# Automorphisms of Subalgebras of Bounded Analytic Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2412.03245v2`:

> Kanha Behera, Rahul Maurya, and P. Muthukumar, *Automorphisms of subalgebras of bounded analytic functions*, *Journal of Mathematical Analysis and Applications* (2025), `arXiv:2412.03245v2`.

## Formalization Notes

Source: Kanha Behera, Rahul Maurya, and P. Muthukumar, *Automorphisms of subalgebras of bounded analytic functions*, `arXiv:2412.03245v2` (`KRM_JMAA_Final.tex`), *Journal of Mathematical Analysis and Applications* (2025), https://doi.org/10.1016/j.jmaa.2025.129804.

All declarations referenced below reside in `namespace Papers.arxiv_2412_03245`.

### 1. Zero-set surjectivity for infinite Blaschke products in Corollary 3.4, the unlabelled Section 4 Corollary, and Corollary 5.4

- **Compiled locations**:
  - Corollary 3.4 (`\label{anyblaschke}`, `KRM_JMAA_Final.tex`, lines 503–529),
  - Unlabelled Corollary after Corollary 4.8 (`KRM_JMAA_Final.tex`, lines 645–651),
  - Corollary 5.4 (`\label{zeroinDclos}`, `KRM_JMAA_Final.tex`, lines 804–809).
- **Statement note**:
  Corollary 3.4 and the unlabelled Corollary in Section 4 state that for $\varphi \in \mathrm{Aut}(\mathbb{D})$ and an arbitrary Blaschke product $B$, the composition operator $C_\varphi$ is an automorphism of $B H^\infty$ if and only if $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for all $w \in Z(B)$, and Corollary 5.4 applies this characterization to $(B g) H^\infty$. When $Z(B)$ is finite, injectivity of $\varphi$ automatically forces $\varphi(Z(B)) = Z(B)$ (`bijOn_hInftyCompAut_finiteBlaschke_iff`, `bijOn_hInftyCompAut_finiteBlaschke_mul_boundaryRootHInfty_iff`). When $Z(B)$ is infinite, however, $\varphi$ can map $Z(B)$ injectively onto a proper subset of $Z(B)$ while preserving multiplicities at every point of $Z(B)$; in that case $B H^\infty$ is invariant under $C_\varphi$ (`mapsTo_hInftyCompAut_hyperbolicOrbitBlaschke`) but not under $C_{\varphi^{-1}}$, so $C_\varphi$ is not surjective onto $B H^\infty$.
- **Counterexamples**:
  For the hyperbolic disc automorphism $\varphi(z) = \frac{z + 1/2}{1 + z/2}$ (`hyperbolicShiftDiscAut`) and the convergent infinite Blaschke product $B$ (`hyperbolicOrbitBlaschke`) with simple zeros along the forward orbit $z_n = \varphi^{[n]}(0) = \frac{3^n - 1}{3^n + 1}$ ($n \ge 0$), every $w \in Z(B)$ satisfies $\mathrm{mult}_B(\varphi(w)) = 1 = \mathrm{mult}_B(w)$, yet $\varphi(-1/2) = 0 \in Z(B)$ while $-1/2 \notin Z(B)$, so $C_\varphi$ is not bijective on $B H^\infty$ (`exists_isBlaschkeElement_not_bijOn_of_mult_eq_on_zeroSet` in `BlaschkeSubalgebras.lean`). Since $\varphi(1) = 1$, pairing the same $B$ and $\varphi$ with the boundary-root polynomial $g(z) = z - 1$ likewise provides a counterexample to the literal converse of Corollary 5.4 (`exists_blaschke_mul_boundaryRoot_not_bijOn_of_mult_eq_on_zeroSet` in `FactoredSubalgebras.lean`).
- **Amended characterizations**:
  Equivalence holds for all Blaschke products upon requiring either $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for all $w \in \mathbb{D}$ (`bijOn_hInftyCompAut_isBlaschkeElement_iff`, `bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff`) or $\varphi(Z(B)) = Z(B)$ together with multiplicity preservation on $Z(B)$ (`bijOn_hInftyCompAut_isBlaschkeElement_iff_bijOn_zeroSet`, `bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff_bijOn_zeroSet`).

### 2. Nonconstancy of the finite Blaschke factor in the first unlabelled Corollary of Section 5

- **Compiled location**: Unlabelled Corollary after Corollary 5.4 (`KRM_JMAA_Final.tex`, lines 812–820).
- **Statement note**:
  The corollary considers $\psi = B g$, where $B$ is a finite Blaschke product and $g(z) = \prod_{j=1}^k (z - w_j)^{n_j}$ ($|w_j| = 1$, $n_j \ge 1$) has a zero whose multiplicity differs from the multiplicities of the other zeros of $g$, and concludes that the identity is the only automorphism of $\psi H^\infty$. Under Section 3's definition of Blaschke products (`KRM_JMAA_Final.tex`, lines 403–407, permitting $m \in \mathbb{N} \cup \{0\}$ and an empty zero sequence), unimodular constants such as $B = 1$ are finite Blaschke products (`isFiniteBlaschkeElement_one`), whereas line 819 of the proof appeals to Proposition 4.11, which explicitly requires a nonconstant inner function.
- **Counterexample**:
  Taking $B = 1$ and $g(z) = (z - 1)(z + 1)^2$ ($k = 2$, boundary zeros $1, -1 \in \mathbb{T}$ with distinct multiplicities $1 \ne 2$), the hyperbolic involution $\varphi = -\tau_{1/2}$ fixes both $1$ and $-1$ and induces a non-identity algebra automorphism of $(B g) H^\infty$ (`exists_finiteBlaschke_one_mul_boundaryRoot_aut_ne_refl` in `FactoredSubalgebras.lean`, consistent with Corollary 6.9 `\label{boundzero1min1dif}`).
- **Amended rigidity theorems**:
  Assuming $Z(B) \ne \emptyset$ — equivalently, that the finite Blaschke product $B$ is nonconstant — restores identity rigidity (`bijOn_hInftyCompAut_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_iff`, `eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut`, and `eq_refl_of_nonconstant_finiteBlaschke_mul_boundaryRoot_aut` in `FactoredSubalgebras.lean`).

## Source & Attribution

- **Title**: *Automorphisms of subalgebras of bounded analytic functions*
- **Author(s)**: Kanha Behera, Rahul Maurya, P. Muthukumar
- **Copyright**: Copyright © 2024–2025 Kanha Behera, Rahul Maurya, P. Muthukumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03245 (`arXiv:2412.03245v2`); DOI: https://doi.org/10.1016/j.jmaa.2025.129804; *Journal of Mathematical Analysis and Applications* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, example, remark counterexample, and concluding conjecture in `arXiv:2412.03245v2` is formalized inside `namespace Papers.arxiv_2412_03245` on the shared Banach-algebra carriers `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`, `Complex.DiskAlgebra`, and `TauCeti.unitDiscAut`. All declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external literature axioms or unproved conjecture hypotheses.

Two minor boundary/infinite-product statement discrepancies in `arXiv:2412.03245v2` (zero-set surjectivity for infinite Blaschke products in Corollary 3.4, the unlabelled Section 4 Blaschke corollary, and Corollary 5.4, and nonconstancy of the finite Blaschke factor in the first unlabelled Section 5 corollary) are documented with concrete counterexamples and repaired characterizations in `## Formalization Notes`. In addition, the open Conjecture posed in the Concluding Remarks (whether every algebra automorphism of an arbitrary subalgebra of $H^\infty(\mathbb{D})$ is induced by a disc automorphism) is resolved negatively in `FactoredSubalgebras.lean` via the norm-closed unital subalgebra $\mathcal{A}_{\mathrm{even}} = \{f(z^2) : f \in H^\infty(\mathbb{D})\}$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_03245/DiscAutomorphisms.lean` | Section 1 unital/non-unital algebra automorphism promotion, planar Möbius extension `discAutMap` of `TauCeti.unitDiscAut`, rotations `discRotation`, involutive $\tau_a$ (`specialDiscAut`), integral-domain instances, `dslope` linear-factor division, and `NonUnitalSubalgebra` restriction equivalences |
| `Papers/arxiv_2412_03245/CompositionAutomorphisms.lean` | Section 1 contractive composition operators `hInftyCompHom`, injectivity for nonconstant analytic self-maps, isometric composition automorphisms `hInftyCompAut` and `diskAlgebraCompAut`, and full automorphism classifications of $H^\infty(\mathbb{D})$ and $A(\mathbb{D})$ (Proposition 1.1) |
| `Papers/arxiv_2412_03245/PrincipalSubalgebras.lean` | Principal subalgebras $\psi H^\infty$ and $\psi A(\mathbb{D})$, analytic zero multiplicities `hInftyZeroMult`, F. Riesz Blaschke factorization, Lemma 3.1, Remark 3.2, Section 4 characterization and isometricity of automorphisms of $\psi H^\infty$ and $\psi A(\mathbb{D})$ (Lemma 4.1, Proposition 4.2, Theorem 4.3, Remark 4.4, Corollary 4.5, Corollary 4.10), Lemma 5.2, and Remark 6.3 |
| `Papers/arxiv_2412_03245/JetCarriers.lean` | Section 2 point-evaluation, derivative-vanishing, and higher-order jet subalgebras $\mathcal{A}_a$, $\mathcal{B}_a$, $\mathcal{A}_a^n$, $\mathcal{B}_a^n$, $\tilde{\mathcal{A}}_a^n$, $\tilde{\mathcal{B}}_a^n$, principal-subalgebra identifications, and Taylor direct-sum decompositions |
| `Papers/arxiv_2412_03245/JetOriginAutomorphisms.lean` | Section 2 analytic root extraction ($\tau = T(z^{n+2}) / T(z^{n+1})$), extension across Taylor complements, and origin rotation classifications (Theorems 2.2, 2.3, and 2.5) |
| `Papers/arxiv_2412_03245/JetTranslatedAutomorphisms.lean` | Section 2 Möbius-conjugated classifications at $a \in \mathbb{D}$ (Propositions 2.4 and 2.6, Corollary 2.7) and Example 2.8 (involutive non-extendable automorphism on $\{f \in H^\infty : f(0) = f(1/2) = 0\}$) |
| `Papers/arxiv_2412_03245/BlaschkeSubalgebras.lean` | Section 3 finite Blaschke elements, Riesz Blaschke division, finite and general Blaschke automorphism criteria (Theorem 3.3, Corollary 3.4, Remark 3.5, Section 4 Blaschke corollary), hyperbolic-orbit infinite-Blaschke counterexample, and Section 6 classifications for $\tau_a^n H^\infty$, $(\tau_a \tau_b)^m H^\infty$, and $\tau_a^m \tau_b^n H^\infty$ (Propositions 6.10 and 6.11, Corollary 6.12) |
| `Papers/arxiv_2412_03245/BoundaryPolynomials.lean` | Section 5 boundary-root polynomial criterion (Theorem 5.3) and Section 6 boundary-zero classifications for $(z - 1)^m H^\infty$, $(z - w)^m H^\infty$, $(z^2 - 1)^m H^\infty$, and $(z - 1)^m (z + 1)^n H^\infty$ (Propositions 6.7 and 6.8, Corollary 6.9, and rotated two-point forms) |
| `Papers/arxiv_2412_03245/InnerSubalgebras.lean` | Inner-function preservation and unimodular rigidity (Proposition 2.1, Corollaries 4.7 and 4.8), Denjoy–Wolff elliptic rigidity (Proposition 4.11), and Section 6 atomic and two-atom singular inner classifications (Theorem 6.1, Proposition 6.5, and corollaries) |
| `Papers/arxiv_2412_03245/FactoredSubalgebras.lean` | Section 5 Blaschke–nonvanishing factorization (Proposition 5.1), mixed Blaschke and boundary-polynomial criterion (Corollary 5.4), identity-rigidity corollaries with counterexamples and intended-domain witnesses, and negative resolution of the Concluding Remarks Conjecture |
| `Papers/arxiv_2412_03245.lean` | Umbrella module re-exporting all ten paper modules |
