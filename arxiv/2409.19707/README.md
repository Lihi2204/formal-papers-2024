# Formalization of `arXiv:2409.19707v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A natural requirement for objective corotational rates -- on structure preserving corotational rates*
- **Author(s)**: Patrizio Neff, Sebastian Holthause, Sergey N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin
- **Copyright**: Copyright © 2024 Patrizio Neff, Sebastian Holthause, Sergey N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19707 (`arXiv:2409.19707`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2409.19707v1` (compiled LaTeX source
`pos_cor_1_2509.tex`, lines 1–2112 up to `\end{document}`, ignoring
the 14 post-`\end{document}` lines; the source TeX author block lists *Sebastian Holthausen*, while
the arXiv metadata lists *Sebastian Holthause*). All declarations live inside
`namespace Papers.arxiv_2409_19707` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, examples,
and remarks in Sections 1–3 and Appendix A of `pos_cor_1_2509.tex` are formalized faithfully on
canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix-analysis and continuum-strain carriers. Five
local formula/quantifier discrepancies found during formalization (the perfect elastic fluid
exponent in Section 1.2, the Seth–Hill normalization, summation limits, and Almansi prefactor in
Section 1.3.1 Examples 1.12 and 1.15–1.17, the $\nu_3$ commutator index typo in Section 2.1 Eq.
(2.5), the Section 2.3 `Sym^{++}(6)` precondition and `1/2` factor in Lemmas 2.7–2.8, and the
Appendix A fourth-order positivity hypotheses) are documented in
[Formalization Notes](#formalization-notes), together with standard-Lean-axioms counterexamples
and repaired theorems preserving every stated positivity conclusion.

Notes on prose and non-theorem material in the source paper:

- **Open conjecture (`Conjecture 1.8`)**: The general equivalence between positive corotational
  rates and positive spatial strain rates is formalized as the predicate
  `StructurePreservingConjecture` (`StructurePreservingConjectureFor`) and verified for the
  Zaremba–Jaumann rate (`Proposition 1.10`, `structurePreservingConjecture_zarembaJaumannOp`).
- **Conclusion (Section 4, `pos_cor_1_2509.tex:1812-1826`)**: Summarizes Sections 1–3 and states a
  prospective future-work research program relating the corotational stability postulate (`CSP`) to
  $\mathrm{TSTS\text{-}M}^{++}$ (`[tobedone, CSP2024]`), which is not a theorem proved in this
  paper.
- **Figures (`pos_cor_1_2509.tex:946-963, 1751-1773, 1852-1870, 1988-2009`)**: The arXiv source
  bundle does not include the six referenced PNG graphics (`figures/xfig33b.png`, `xfig34a.png`,
  `fig2.png`, `fig3.png`, `yfig1.png`, `yfig2b.png`), which illustrate explicit formulas defined in
  the compiled text. Every mathematical statement displayed in those figures and captions—including
  the Seth–Hill scale functions, Figure 2 properties of $\overline{g}(\mathcal{Z})$ (positivity on
  $(0, \infty)$, normalization $\overline{g}(1) = 2$, slope $\overline{g}'(1) = 2$, and convexity on
  $[1, \infty)$ for the Zaremba–Jaumann, Green–Naghdi, and logarithmic rates), and the material
  deformation velocity and tangent curve pushforward in `yfig1`/`yfig2`—is proved directly.

## Module Structure

- [`Papers/arxiv_2409_19707.lean`](Papers/arxiv_2409_19707/): Root umbrella re-exporting all
  15 leaf modules.
- [`Defs.lean`](Papers/arxiv_2409_19707/Defs.lean): Continuum kinematics (`B`, `V`, `U`, `R`, `L`, `D`, `W`), symmetric and
  skew matrix spaces (`Sym3`, `SymPosDef3`, `Skew3`, `sym6CoordEquiv`), fourth-order symmetries
  (`IsMinorSymmetric`, `IsMajorSymmetric`, `IsPosDefSym4`, `InSym4PosDef`), objective and
  corotational rates, isotropic and primary matrix functions, spatial strain scales, Seth–Hill
  family, `IsInvertibleCorotationalOp`, `IsPositiveCorotationalOp`, and
  `StructurePreservingConjecture`.
- [`CorotationalCalculus.lean`](Papers/arxiv_2409_19707/CorotationalCalculus.lean): Section 1.1–1.2 rate-form
  compliance/stiffness equivalence, Euclidean frame transformations, spin objectivity
  characterization, commutator equivariance (`Remark 1.1`), product and universal chain rules
  (`Propositions 1.2–1.3`), constant/invariant/eigenvalue/norm conservation, and perfect elastic
  fluid stress rates (with counterexample and repair for the Section 1.2 exponent discrepancy).
- [`SpatialStrain.lean`](Papers/arxiv_2409_19707/SpatialStrain.lean): Section 1.3 1D stretch motivation (`Remark 1.5`),
  `det B` non-primarity (`Remark 1.4`), Daleckii–Krein positivity and invertibility equivalence,
  positivity of Zaremba–Jaumann / Green–Naghdi / logarithmic rate operators, `Remark 1.9`,
  `Proposition 1.10`, and `Remark 1.11`.
- [`SpinObjectivity.lean`](Papers/arxiv_2409_19707/SpinObjectivity.lean): Ordered principal eigenvalues and Section 2.1
  Xiao–Bruhns–Meyers objectivity characterization (`Theorem 2.1`, `Remark 2.2`).
- [`SethHillRates.lean`](Papers/arxiv_2409_19707/SethHillRates.lean): Section 1.3.1 normalization and explicit matrix power
  formulas for `sethHillStrain m`, Green–Naghdi and Zaremba–Jaumann rate pairings and strict
  positivity (`Examples 1.12–1.17`), and counterexamples and repairs for the Section 1.3.1
  normalization, summation-limit, and prefactor discrepancies (Examples 1.12 and 1.15–1.17).
- [`MaterialSpin.lean`](Papers/arxiv_2409_19707/MaterialSpin.lean): Section 2.1 three-term isotropic representation of
  material relative spins (`Definition 2.3`), induced stiffness operator `𝔸°(B)` (with
  counterexample for the Section 2.1 Eq. (2.5) `ν₃`-term discrepancy), minor symmetry, stress-rate
  chain rule, and major symmetry (`Proposition 2.4`).
- [`StiffnessPositivity.lean`](Papers/arxiv_2409_19707/StiffnessPositivity.lean): Section 2.2–2.3 spectral lower bounds,
  inverse characterization of `logarithmicRateOp`, `Lemma 2.5` (nonnegative weights), `Remark 2.6`,
  `6 × 6` Voigt matrix convexity (with `pos_cor_1_2509.tex:1288` precondition disproof), repaired
  `Lemmas 2.7–2.8` + smooth degree-`-2` counterexample, totally positive weights (`Definition 2.9`),
  and coaxial collapse (`Corollary 2.10`, `Example 2.11`).
- [`PrincipalEigenprojections.lean`](Papers/arxiv_2409_19707/PrincipalEigenprojections.lean): Section 3.0 `symTensorProd`,
  dyads, `SO(3)` principal stretch diagonalization, and Sylvester eigenprojections of `V` and `B`.
- [`EigenprojectionSpin.lean`](Papers/arxiv_2409_19707/EigenprojectionSpin.lean): Section 3.0–3.2 coaxial/orthogonal
  splitting (`Proposition 3.1`), stretch-rate identities, eigenprojection spin kernels and bridge to
  the three-term material spin representation, and eigenprojection expansion of `𝔸°(B)`.
- [`EigenprojectionStiffness.lean`](Papers/arxiv_2409_19707/EigenprojectionStiffness.lean): Section 3.3 quadratic form in
  principal axes and dyads, sharp `z_{ij}` and $\overline{g}(\mathcal{Z})$ iff criteria for
  positivity and invertibility.
- [`ClassicalRates.lean`](Papers/arxiv_2409_19707/ClassicalRates.lean): Section 3.1 and Section 3.4 analysis of
  Zaremba–Jaumann, Green–Naghdi (including polar spin derivation `D^{GN}/Dt[B] = 2 V D V`),
  logarithmic (continuity at `λ_i = λ_j`, `𝔸^{log} = 2 (D_B log B)⁻¹`, `D^{log}/Dt[log V] = D`),
  and Gurtin–Spear (diagonal discontinuity, non-trivial kernel witness, non-positivity and
  non-invertibility), Figure 2 properties of $\overline{g}$, and `Remark 3.5`.
- [`AifantisRates.lean`](Papers/arxiv_2409_19707/AifantisRates.lean): Section 3.1 (`Examples 3.2–3.3`) and Section 3.4
  (Items 5–6) analysis of the two Aifantis rates via the `3 × 3` Cayley–Hamilton theorem, non-ratio
  property, positivity/invertibility for `ζ ≥ 0`, and explicit separation of positive vs. totally
  positive rates (`aifantis2_positive_not_totallyPositive`).
- [`SpinContinuity.lean`](Papers/arxiv_2409_19707/SpinContinuity.lean): Korobeynikov (2011) Theorem 2.2 joint and
  parameter-dependent continuity of eigenprojection material spins wrt `V` and `B` via spectral box
  neighborhoods and Stone–Weierstrass approximation, specializations to Zaremba–Jaumann, Green–Naghdi,
  logarithmic, and Aifantis (`Aif,1`, `Aif,2`; `Remark 3.4`) relative spins, and tensorial
  discontinuity of Gurtin–Spear at `V = I`.
- [`AppendixA.lean`](Papers/arxiv_2409_19707/AppendixA.lean): Appendix A algebraic glossary (`GL3`, `GLPos3`, cofactor,
  deviatoric projection, dyads), material derivative calculus, corotational back-rotation, tangent
  curve pushforward (`yfig2`), Frobenius Riesz tensor gradients, Doyle–Ericksen and Richter stress
  formulas, and principal Cauchy/Kirchhoff stress identities.
- [`AppendixFourthOrder.lean`](Papers/arxiv_2409_19707/AppendixFourthOrder.lean): Appendix A fourth-order symmetries on
  `Mat3` and `Sym3`, minor symmetrization `minorSym4`, Appendix A cyclic Voigt convention
  (`sym6Vec`, `sym6VecMat`), `bfsym4`, `Sym_4^{++}(9)`/`Sym_4^+(9)` vs. `Sym^{++}(6)`/`Sym^+(6)`,
  and counterexamples and repairs for the Appendix A fourth-order positive-definiteness and
  positive-semidefiniteness characterizations.

## Formalization Notes

Below are the five verified statement discrepancy groups found in the source preprint
(`arXiv:2409.19707v1`), their formal counterexamples, and their repaired statements.

All file and line references below refer to the compiled LaTeX source
`pos_cor_1_2509.tex` (`arXiv:2409.19707v1`). Every discrepancy
documented here is local to intermediate formulas, summation limits, prefactors, or boundary/symmetry
quantifiers; each is paired with a formal counterexample and a repaired statement under standard
Lean axioms inside `namespace Papers.arxiv_2409_19707`, and every stated positivity conclusion
remains valid.

### 1. Perfect Elastic Fluid Exponent in Section 1.2 (`pos_cor_1_2509.tex:742-743`)

- **Statement discrepancy**: In the computation of
  $\frac{\mathrm{D}}{\mathrm{D}t}[h'(\sqrt{\det B})]$ (`pos_cor_1_2509.tex:742-743`), the
  chain-rule factor from $\frac{\mathrm{d}}{\mathrm{d}x}\sqrt{x} = \frac{1}{2}(\sqrt{x})^{-1}$
  is printed in three intermediate terms as $(\sqrt{\det B})^{-1/2}$ instead of
  $(\sqrt{\det B})^{-1}$, before line 744 correctly simplifies $(\sqrt{\det B})^{-1} \det B =
  \sqrt{\det B}$. At $F(s) = \operatorname{diag}(4 + s, 1, 1)$ ($t = 0$) and $h'(x) = x$ ($h'' = 1$),
  $\sqrt{\det B} = 4$ and the true time derivative equals $1$, whereas both literal $-1/2$
  expressions equal $2$.
- **Counterexample**: `Papers.arxiv_2409_19707.errata_eqperfcomp01_exponent_disproof`
  (`CorotationalCalculus.lean`).
- **Repaired theorems**: `hasDerivAt_perfectElasticFluid_pressure`,
  `corotationalRate_perfectElasticFluidStress`, and `truesdellRate_perfectElasticFluidStress`
  (`CorotationalCalculus.lean`).

### 2. Seth–Hill Normalization, Summation Indices, and Prefactors (`pos_cor_1_2509.tex:970-1034`)

- **Example 1.12 inline Hencky normalization (`pos_cor_1_2509.tex:970`)**:
  The inline mention on line 970 writes $\mathcal{E}(B) = \log B$ (omitting $\frac{1}{2}$),
  whereas the Seth–Hill family definition (Section 1.3.1, line 929) and the displayed equation of
  Example 1.12 (line 973) define the $m = 0$ Seth–Hill Hencky strain with the normalized scale
  $e_0(\chi) = \frac{1}{2}\log\chi$, i.e., $\mathcal{E}_0(B) = \frac{1}{2}\log B$. At
  $B = 2 I \in \mathrm{Sym}^{++}(3)$, `sethHillStrain 0 B ≠ log B`.
  - **Counterexample**: `Papers.arxiv_2409_19707.errata_example112_hencky_missing_half_disproof`
    (`SethHillRates.lean`).

- **Example 1.12 Green–Naghdi Hencky rate (`pos_cor_1_2509.tex:973`)**:
  After substituting $\frac{\mathrm{D}^{\mathrm{GN}}}{\mathrm{D}t}[B] = 2 V D V$, the final
  right-hand side of the displayed equation in Example 1.12 retains an extraneous factor
  $\frac{1}{2}$, writing $\frac{1}{2}\langle \mathrm{D}_B \log B.[V D V], D\rangle$ rather than
  $\langle \mathrm{D}_B \log B.[V D V], D\rangle$. At $B = I$, $D = I$, the left-hand side equals
  $3$ whereas the final literal right-hand side equals $3/2$.
  - **Counterexample**: `Papers.arxiv_2409_19707.errata_eqGNdalekii_extra_half_disproof`
    (`SethHillRates.lean`).
  - **Repaired theorems**: `greenNaghdi_hencky_inner_eq_daleckiiKrein` and
    `greenNaghdi_hencky_rate_pos` (`SethHillRates.lean`).

- **Example 1.15 positive integer case ($m = k$, $k \ge 1$; `pos_cor_1_2509.tex:1002-1011`)**:
  The Fréchet derivative of $B \mapsto B^k$ in direction $H$ is
  $\mathrm{D}_B(B^k).H = \sum_{i=0}^{k-1} B^i H B^{k-1-i}$ ($k$ summands). The printed formula in
  Example 1.15 (`pos_cor_1_2509.tex:1007-1008`) instead takes the upper summation limit to be
  $i = k$ and the right exponent to be $k - i$, giving $k + 1$ terms of total degree $k + 1$ in $B$.
  At $k = 1$, $B = I$, $D = I$, the left-hand side equals $3$, whereas the literal displayed
  right-hand side equals $6$.
  - **Counterexample**: `Papers.arxiv_2409_19707.errata_eqZJmk_upper_index_disproof`
    (`SethHillRates.lean`).
  - **Repaired theorems**: `zarembaJaumann_sethHill_natCast_inner` and
    `zarembaJaumann_sethHill_natCast_pos` (`SethHillRates.lean`).

- **Example 1.16 Almansi strain ($m = -1$; `pos_cor_1_2509.tex:1013-1018`)**:
  Line 1016 omits the factor $\frac{1}{2}$ on the final right-hand side, writing
  $\frac{1}{2}\langle B^{-1}(BD + DB)B^{-1}, D\rangle = \langle D B^{-1}, D\rangle +
  \langle B^{-1} D, D\rangle$. At $B = I$, $D = I$, the left-hand side equals $3$ while the literal
  right-hand side equals $6$.
  - **Counterexample**: `Papers.arxiv_2409_19707.errata_almansi_missing_half_disproof`
    (`SethHillRates.lean`).
  - **Repaired theorems**: `zarembaJaumann_sethHill_neg_one_inner` and
    `zarembaJaumann_sethHill_neg_one_pos` (`SethHillRates.lean`).

- **Example 1.17 negative integer case ($m = -k$, $k \ge 1$; `pos_cor_1_2509.tex:1020-1034`)**:
  Applying the Example 1.15 formula, lines 1031–1032 carry over the upper summation limit $i = k$
  and exponent $k - i$, producing $B^{-k}(\sum_{i=0}^k B^i (BD + DB) B^{k-i}) B^{-k}$ and the
  expanded sum over $i = 0, \dots, k$. At $k = 1$, $B = I$, $D = I$, the left-hand side equals $3$
  while the middle right-hand side equals $6$.
  - **Counterexample**: `Papers.arxiv_2409_19707.errata_neg_pow_upper_index_disproof`
    (`SethHillRates.lean`).
  - **Repaired theorems**: `zarembaJaumann_sethHill_neg_natCast_inner` and
    `zarembaJaumann_sethHill_neg_natCast_pos` (`SethHillRates.lean`).

*(Formalization note: throughout Section 1.3.1, $k \in \mathbb{N}$ denotes $k \ge 1$ since $m = 0$
is treated separately as Hencky logarithmic strain.)*

### 3. Intermediate $\nu_3$ Term in Section 2.1, Eq. (2.5) (`pos_cor_1_2509.tex:1089`)

- **Statement discrepancy**: In the derivation of $\mathbb{A}^{\circ}(B).D$
  (`pos_cor_1_2509.tex:1085-1092`), the intermediate line 1089 prints the third commutator term as
  $\nu_3(B^2 \operatorname{skew}(B D B) - \operatorname{skew}(B^2 D B) B)$, whereas the preceding
  and succeeding lines (1086–1087 and 1091) give the correct symmetric expression
  $\nu_3(B \operatorname{skew}(B^2 D B) - \operatorname{skew}(B^2 D B) B)$. Since $B D B$ is
  symmetric whenever $B, D \in \mathrm{Sym}(3)$, $\operatorname{skew}(B D B) = 0$, so the literal
  line-1089 expression is in general not symmetric and differs from $\mathbb{A}^{\circ}(B).D$ (for
  example at $B = \operatorname{diag}(2, 1, 1)$ and $D = e_{12} + e_{21}$).
- **Counterexample**: `Papers.arxiv_2409_19707.errata_eqAAb_nu3_disproof`
  (`MaterialSpin.lean`).
- **Repaired theorem**: `coe_materialStiffnessOp_eq_commutator_spin` (`MaterialSpin.lean`).

### 4. Section 2.3 Convexity Precondition and Off-Diagonal Prefactor (`pos_cor_1_2509.tex:1288-1341`)

- **Convexity precondition (`pos_cor_1_2509.tex:1288`)**:
  Line 1288 introduces $\widetilde{\mathbb{A}}^{\circ}(B)$ with the membership precondition
  $\widetilde{\mathbb{A}}^{\circ}(B) \in \mathrm{Sym}^{++}(6)$ where $\mathrm{Sym}(6)$ is intended
  before characterizing positive semidefiniteness via convexity and positive definiteness via
  strict convexity. For the smooth, orthogonally invariant, degree-$-1$ homogeneous material-spin
  weight $\nu_1(B) = -(20/3)/\operatorname{tr}(B)$, $\nu_2 = \nu_3 = 0$ (satisfying Definition
  2.3), at $B = \operatorname{diag}(4, 1, 1) \in \mathrm{Sym}^{++}(3)$ the matrix
  $\widetilde{\mathbb{A}}^{\circ}(B) = \operatorname{diag}(8, 2, 2, 0, 0, 4) \in \mathrm{Sym}^+(6)$
  defines a convex quadratic form $D \mapsto \langle \mathbb{A}^{\circ}(B).D, D \rangle$ yet
  does not lie in $\mathrm{Sym}^{++}(6)$.
  - **Counterexample**: `Papers.arxiv_2409_19707.errata_eq1288_symPosDef6_disproof`
    (`StiffnessPositivity.lean`).
  - **Repaired theorems**: `convexOn_inner_materialStiffnessOp_iff_posSemidef` and
    `strictConvexOn_inner_materialStiffnessOp_iff_posDef` (`StiffnessPositivity.lean`).

- **Off-diagonal `1/2` factor (`pos_cor_1_2509.tex:1306-1341`, Lemmas 2.7–2.8)**:
  In Section 2.3 (`pos_cor_1_2509.tex:1289-1305`), $\widetilde{\mathbb{A}}^{\circ}(B) \in
  \mathrm{Sym}(6)$ is defined via the quadratic form
  $\langle \widetilde{\mathbb{A}}^{\circ}(B) d, d \rangle_{\mathbb{R}^6} =
  \langle \mathbb{A}^{\circ}(B) D, D \rangle_{\mathrm{Sym}(3)}$ in the unnormalized coordinate
  vector $d = (d_{11}, d_{22}, d_{33}, d_{12}, d_{13}, d_{23}) \in \mathbb{R}^6$. In this basis,
  the $(1,2)$ shear matrix $d = (0,0,0,1,0,0)^T$ yields the diagonal entry
  $2(\lambda_1^2 + \lambda_2^2) + (\lambda_1^2 - \lambda_2^2)^2 (\nu_1 + \nu_2(\lambda_1^2 +
  \lambda_2^2) + \nu_3 \lambda_1^2 \lambda_2^2)$ (`materialOffDiagCoeff`), and likewise for
  $(1,3)$ and $(2,3)$. In `pos_cor_1_2509.tex:1310-1315`, however, $a_{44}, a_{55}, a_{66}$—and
  Lemmas 2.7–2.8 at `pos_cor_1_2509.tex:1320-1341`—introduce an outer factor of $\frac{1}{2}$
  multiplying $\nu_2(\lambda_i^2 + \lambda_j^2) + \nu_3 \lambda_i^2 \lambda_j^2$ while keeping unit
  coefficient on $\nu_1$, printing
  $2(\lambda_i^2 + \lambda_j^2) + \frac{1}{2}(\lambda_i^2 - \lambda_j^2)^2 \{2\nu_1 +
  \nu_2(\lambda_i^2 + \lambda_j^2) + \nu_3 \lambda_i^2 \lambda_j^2\}$ (`paperLiteralOffDiagCoeff`).
  *(Line 1306 also calls $a_{11}, \dots, a_{66}$ "singular values" rather than diagonal entries /
  eigenvalues, which matters when weights are negative.)*
  - **Counterexample**: For $\nu_1 = \nu_3 = 0$ and $\nu_2(B) = -3 / \operatorname{tr}(B^2)$
    (`errataCounterexampleNu2` — a smooth, orthogonally invariant, degree-$-2$ homogeneous material
    spin weight satisfying all hypotheses of Definition 2.3), all three literal
    expressions `paperLiteralOffDiagCoeff` remain strictly positive for every
    $\lambda_1, \lambda_2, \lambda_3 > 0$, yet $\mathbb{A}^{\circ}(B)$ is singular at
    $B = \operatorname{diag}(3 + \sqrt{10}, 1, 1)$ and has negative quadratic form value $-260/83$
    on $e_{01}$ at $B = \operatorname{diag}(9, 1, 1)$. Formally proved in
    `Papers.arxiv_2409_19707.errata_lem27_lem28_factor_two_disproof` (`StiffnessPositivity.lean`).
  - **Repaired theorems**: `materialOffDiagCoeff`, `materialStiffnessMat6_diagSym3_sq`,
    `isInvertibleCorotationalOp_materialStiffnessOp_iff`, and
    `isPositiveCorotationalOp_materialStiffnessOp_iff` (`StiffnessPositivity.lean`), dropping the
    extraneous $\frac{1}{2}$ factor.

### 5. Appendix A Fourth-Order Positivity Characterizations (`pos_cor_1_2509.tex:2090-2095`)

- **Statement discrepancies (`pos_cor_1_2509.tex:2090-2095`)**:
  - The 9D positive-definiteness characterization (`pos_cor_1_2509.tex:2090`) states
    $\langle \mathbb{C}.H, H \rangle > 0 \;\forall H \in \mathbb{R}^{3 \times 3} \iff
    \mathbb{C} \in \mathrm{Sym}^{++}_4(9)$, which simultaneously omits the nonzero restriction
    $H \neq 0$ (failing at $H = 0$ since $\langle \mathbb{C}.0, 0 \rangle = 0$) and omits major
    symmetry on the left-hand side (for the nonzero skew matrix $K_0 = e_{12} - e_{21}$,
    $\mathbb{C} = \mathrm{id} + K_0 \cdot (\cdot)$ satisfies
    $\langle \mathbb{C}.H, H \rangle = \|H\|^2 > 0$ for all $H \neq 0$ yet is not major symmetric
    and hence not in $\mathrm{Sym}^{++}_4(9)$).
  - The 9D positive-semidefiniteness characterization (`pos_cor_1_2509.tex:2095`) states
    $\langle \mathbb{C}.H, H \rangle \ge 0 \;\forall H \in \mathbb{R}^{3 \times 3} \iff
    \mathbb{C} \in \mathrm{Sym}^+_4(9)$, likewise omitting major symmetry on the left-hand side
    ($\mathbb{C} = K_0 \cdot (\cdot)$ satisfies $\langle \mathbb{C}.H, H \rangle = 0 \ge 0$ for
    all $H \in \mathbb{R}^{3 \times 3}$ yet is not major symmetric and hence not in
    $\mathrm{Sym}^+_4(9)$).
- **Counterexamples**:
  - `Papers.arxiv_2409_19707.errata_eqposdef1_zero_disproof` (`AppendixFourthOrder.lean`).
  - `Papers.arxiv_2409_19707.errata_eqposdef1_major_symmetry_disproof`
    (`AppendixFourthOrder.lean`).
  - `Papers.arxiv_2409_19707.errata_eqpossemidef1_major_symmetry_disproof`
    (`AppendixFourthOrder.lean`).
- **Repaired theorems**: `inSym4PosDef9_iff_forall` and `inSym4PosSemidef9_iff_forall`
  (`AppendixFourthOrder.lean`), restoring $H \neq 0$ and `IsMajorSymmetric9`.
