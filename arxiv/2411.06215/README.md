# Dynamical Systems On Generalised Klein Bottles (`arXiv:2411.06215v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, remarks, and worked
examples of `arXiv:2411.06215v2`.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
Peter Grindrod and Ka Man Yim, *Dynamical Systems On Generalised Klein Bottles*
(`arXiv:2411.06215v2`).

### 1. Orbit Equivalence Display in Section 3 (Eq. (6), `main.tex` lines 221–223)

- **Source text**: Lines 221–223 write the equivalence relation defining $\mathbb{K}(k_1, k_2; \varphi)$
  as $(x + a, y + b) \sim (\varphi(b) x + a, y + b)$ for $(a, b) \in \mathbb{Z}^{k_1} \times
  \mathbb{Z}^{k_2}$, adding $(a, b)$ to both sides so the second coordinate is identical on both
  sides.
- **Intended relation and Lean formalization**: Immediately below (lines 224–228), the quotient is
  defined as the orbit space of the semidirect product action
  $(a, b) \cdot (x, y) = (\varphi(b) x + a, y + b)$, whose orbit equivalence is
  $(x_1, y_1) \sim (x_2, y_2) \iff \exists (a, b),\; x_2 = \varphi(b) x_1 + a \wedge y_2 = y_1 + b$
  (`GeneralizedKleinBottle.quotientMk_eq_iff` in `Manifold.lean`).
- **Counterexamples**: Formalizing the literal display as `GeneralizedKleinBottle.printedEquivRel`
  in `Manifold.lean`, neither implication holds on the standard Klein bottle $\mathbb{K}(1, 1, (1))$:
  `(0, 0)` and `(0, 1)` lie in the same deck orbit (`diagQuotientMk_standard_zero_eq_one_snd`) but
  not in `printedEquivRel` (`not_printedEquivRel_standard_zero_one_snd`), while `(1/4, 1)` and
  `(-1/4, 1)` satisfy `printedEquivRel` (`printedEquivRel_standard_quarter`) yet map to distinct
  points of $\mathbb{K}(1, 1, (1))$ (`diagQuotientMk_standard_quarter_ne`).

### 2. Inactive-Coordinate Invariance and Origin Normalization in Section 3.2 (`main.tex` lines 320–331)

- **Source text**: Line 321 prints the origin condition for $(T_{i,1}, T_{i,2})$ as
  $T_{i,2}(0) = 1 \text{ and } T_{i,2}(0) = 0$, and lines 321–322 state that if $B_{i,k} = 1$ then
  $T_{i,1}(y)$ and $T_{i,2}(y)$ exchange values when $y_k$ is incremented by $1$, concluding that
  $T_{i,1}$ and $T_{i,2}$ are $2$-periodic in all arguments and satisfy the integer-vector parity
  law (lines 326–331).
- **Intended hypothesis and Lean formalization**: Line 354 states the intended origin normalization
  $T_{i,1}(0) = 1$ and $T_{i,2}(0) = 0$. To deduce $2$-periodicity in all coordinates and the
  general integer-shift parity law when $B$ has zero entries, invariance under unit shifts of
  inactive Klein coordinates ($B_{i,k} = 0$) is also needed; both clauses are recorded in
  `GeneralizedKleinBottle.IsSwitchingPair` and verified for the explicit cosine construction in
  `GeneralizedKleinBottle.isSwitchingPair_switchingEven_switchingOdd` (`Switching.lean`).
- **Counterexample**: On the irreducible $2 \times 2$ coupling matrix
  $B = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ (`irredTwoByTwoCoupling`,
  `isIrreducibleCoupling_irredTwoByTwoCoupling`),
  `GeneralizedKleinBottle.exists_not_periodic_without_inactive_invariance` in `Switching.lean`
  exhibits smooth non-negative functions satisfying $T_{i,1}(0) = 1$, $T_{i,2}(0) = 0$, and exchange
  on every active coordinate ($B_{i,k} = 1$) that fail $2$-periodicity along the inactive coordinate
  $(i, k) = (1, 1)$.

### 3. Coordinate Kernel Display in Appendix A Transpose-and-Flip Example (`main.tex` line 662)

- **Source text**: For $k_1 = k_2 = 2$, $\varphi(n_1, n_2) = (-1)^{n_1} \begin{pmatrix} 0 & 1 \\
  1 & 0 \end{pmatrix}^{n_2}$, $\zeta = (1, 1)$, and $\lambda \in \{-1, 0, 1\}^2$, lines 625–640
  display the $9 \times 9$ matrix representation of $\mathcal{L}^\star$, line 659 notes that its
  kernel is $2$-dimensional in $\mathbb{C}^9$, line 662 writes that kernel as
  `{ v(-1,1) = v(1,-1), -v(-1,0) + v(0,-1) - v(0,1) + v(1,0) = 0 }`, and lines 666–667 give its
  inverse Fourier basis $\{\sin(2\pi(x_1 - x_2)) e^{\pi i(y_1 + y_2)},\;
  (\sin(2\pi x_1) - \sin(2\pi x_2)) e^{\pi i(y_1 + y_2)}\}$.
- **Analysis and Lean formalization**: Both the $9 \times 9$ matrix on lines 625–640
  (`kleinDualScalarOp_transposeFlip_eq_matrix`) and the $2$-element trigonometric basis on lines
  666–667 (`span_transposeFlipTrigModes`) are exact, whereas the two linear equations printed on
  line 662 define a $7$-dimensional subspace (`finrank_printedTransposeFlipSubmodule`) rather than
  the $2$-dimensional kernel. Solving $\mathcal{L}^\star v = 0$ on the blocks of the $9 \times 9$
  matrix gives $v(0,0) = v(-1,-1) = v(1,1) = 0$, $v(-1,1) = -v(1,-1)$, and
  $(v(-1,0), v(0,-1), v(0,1), v(1,0)) \in \mathrm{span}\{(-1, 1, -1, 1)\}$
  (`mulVec_transposeFlipMatrix9_eq_zero_iff`, `transposeFlipKerBasis`,
  `finrank_ker_transposeFlipMatrix9` in `ScalarFields.lean`), whose inverse Fourier transform
  produces lines 666–667.
- **Counterexamples**: `GeneralizedKleinBottle.transposeFlipMatrix9_counterexample_diag` and
  `GeneralizedKleinBottle.transposeFlipMatrix9_counterexample_axis` in `ScalarFields.lean` show that
  vectors satisfying line 662 on the $2 \times 2$ and $4 \times 4$ blocks are not annihilated by
  `transposeFlipMatrix9`.

### 4. Sign Factor $(-1)^\zeta$ in Appendix B Standard Klein Bottle Example (Example B.1, `main.tex` line 721)

- **Source text**: Specializing Eq. (47) (line 717) to the
  standard Klein bottle $\mathbb{K}(1, 1)$ with $\varphi(\beta) = (-1)^\beta$, line 721 writes
  $(\mathcal{L}_X^\star c)(\lambda, \zeta) = \frac{1}{2}\bigl(c(\lambda, \zeta) + c(-\lambda, \zeta)\bigr)$,
  while lines 725–726 state that $X$ lies in the span of $\sin(2\pi \lambda x) e^{\pi i \zeta y}$
  for even $\zeta$ and $\cos(2\pi \lambda x) e^{\pi i \zeta y}$ for odd $\zeta$.
- **Analysis and Lean formalization**: Evaluating line 717 at $\beta \in \{0, 1\}$ with
  $\varphi(0) = 1$ and $\varphi(1) = -1$ retains the factor $(-1)^\zeta$:
  $(\mathcal{L}_X^\star c)(\lambda, \zeta) = \frac{1}{2}\bigl(c(\lambda, \zeta) +
  (-1)^\zeta c(-\lambda, \zeta)\bigr)$ (`stdKleinDualVectorOpX_apply`,
  `kleinDualVectorOpX_stdKlein_eq` in `VectorFields.lean`). Its kernel requires $c(\lambda, \zeta)$
  to be odd in $\lambda$ for even $\zeta$ and even in $\lambda$ for odd $\zeta$
  (`mem_ker_stdKleinDualVectorOpX_iff`), matching the trigonometric span on lines 725–726
  (`span_stdKleinVectorXModes_eq`).
- **Counterexamples**: At odd $\zeta = 1$, `stdKleinOddCosCoeff_mem_ker_and_printed_ne_zero` shows
  that the Fourier coefficients of the equivariant mode $\cos(2\pi x) e^{\pi i y}$ from line 726 lie
  in $\ker \mathcal{L}_X^\star$ while evaluating to $1/2 \neq 0$ under the $(-1)^\zeta$-free formula
  `printedStdKleinDualVectorOpX`; conversely, `stdKleinOddSinCoeff_mem_printed_ker_and_not_equivariant`
  shows that $\sin(2\pi x) e^{\pi i y}$ lies in the kernel of `printedStdKleinDualVectorOpX` yet
  fails $X$-equivariance on $\mathbb{K}(1, 1, (1))$.

### 5. Spanning Condition for Affine $1$-Cocycle Additivity in Appendix C (`main.tex` line 769)

- **Source text**: Lines 767–769 note that for an affine homomorphism $g \mapsto (b(g), A(g))$, the
  translation map satisfies $b(g \cdot h) = A(g) b(h) + b(g)$ and state that unless $A$ maps every
  element of $G$ to the identity matrix, $b$ is not a homomorphism.
- **Intended hypothesis and Lean formalization**: Deducing $A(g) = I$ from additivity
  $b(g \cdot h) = b(g) + b(h)$ requires that the image of $b$ span $\mathbb{R}^n$, which holds in
  the paper's Klein lattice setting (`span_range_kleinTranslation`). Both directions are proved
  under `Submodule.span ℝ (Set.range b) = ⊤` in
  `EquivariantProjection.cocycle_map_mul_eq_add_iff_forall_eq_one` (`EquivariantFourier.lean`).
- **Counterexample**: `EquivariantProjection.exists_cocycle_additive_ne_one` (`EquivariantFourier.lean`)
  verifies that $b = 0$ satisfies both the $1$-cocycle identity and additivity for a non-trivial
  homomorphism $A$ with $A(g) \neq I$.

### 6. Standing Conventions and Minor Typographical Notes

- **Zero-frequency boundary modes ($\lambda = 0$) on $\mathbb{K}(1, 1, (1))$ (`main.tex` lines 600–612, 725–732)**:
  At $\lambda = 0$, the antisymmetric generators $1_{(0, \zeta)} - 1_{(-0, \zeta)}$ and
  $\sin(2\pi \cdot 0 \cdot x) e^{\pi i \zeta y}$ equal zero (`stdKleinCoeffGen_zero_one`). Both the
  literal `Submodule.span` equalities over all $\lambda \in \mathbb{N}$
  (`span_range_stdKleinCoeffGen`, `span_range_stdKleinTrigGen`, `span_stdKleinVectorXModes_eq`,
  `span_stdKleinVectorYModes_eq`) and the linearly independent `Module.Basis` constructions
  restricting the sine/antisymmetric branch to $\lambda > 0$ (`stdKleinCoeffBasis`,
  `stdKleinTrigBasis`, `stdKleinXModeBasis`, `stdKleinYModeBasis`) are formalized.
- **Generic toroidal slice for $\sqrt{2}$-periodic hidden $2$-torus embedding (`main.tex` line 191)**:
  For $i \neq j$ with equal columns $B_{\cdot, i} = B_{\cdot, j}$, the untwisted shift identities
  along $\pm e_i + e_j$ hold globally for all $(x, y)$, and `hiddenTorusMap` is smooth on every
  slice; closed topological embedding (`isClosedEmbedding_hiddenTorusMap` in
  `SymmetryReduction.lean`) holds on any slice $x_0$ avoiding half-integers on at least one active
  row (at half-integer slices such as $x_0 = 0$, individual unit shifts $e_i$ and $e_j$ already fix
  $x_0$ modulo $\mathbb{Z}^{k_1}$, giving a $2$-fold quotient torus).
- **Minor typographical notation**: Line 315 writes $\mathbb{Z}_{k_2}$ for $\mathbb{Z}^{k_2}$ (as on
  line 316); line 408 repeats $T_{i,1}(y)$ for $T_{i,2}(y)$; line 571 writes $f^{-1}(y)$ for the
  covering fiber $q^{-1}(y)$ and line 573 writes $g \in G$ for elements of $G / H \cong
  \mathbb{Z}_2^{k_2}$ (both forms proved in `TorusCover.lean`); line 577 writes $\beta \in
  \mathbb{Z}_2$ for $\beta \in \mathbb{Z}_2^{k_2}$; line 719 writes $c : \mathbb{Z} \to \mathbb{C}$
  for $c : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$; line 779 omits $A_{22} = I_{k_2}$ in prose
  after deriving it on line 777; and line 855 writes $f(g \cdot x_i) - f(x_j)$ for
  $f(g \cdot x_i) - f(x_i)$ at the end of the display.

## Source & Attribution

- **Title**: *Dynamical Systems On Generalised Klein Bottles*
- **Author(s)**: Peter Grindrod, Ka Man Yim
- **Copyright**: Copyright © 2024 Peter Grindrod, Ka Man Yim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06215 (`arXiv:2411.06215v2`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, manifold constructions, symmetry reductions, smooth scalar and vector
field ansatzes, covering-space factorizations, Fourier intertwining operators, and worked examples
in Sections 2–3 and Appendices A–C of `arXiv:2411.06215v2` are formalized inside
`namespace Papers.arxiv_2411_06215` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or unproven hypotheses.

- **Empirical material outside formal scope**: Section 4 (*A challenge: spiking dynamical systems
  modelling neural columns*, `main.tex` lines 473–527) discusses numerical simulations of directed
  spiking networks and empirical point-cloud plots (two-nearest-neighbour dimension estimates and
  Vietoris–Rips persistence diagrams) without stating mathematical theorems, propositions, or
  lemmas, and is therefore not formalized.
- **Statement discrepancies and formalization notes**: Several minor typographical and algebraic
  discrepancies in displayed formulas of `arXiv:2411.06215v2` are documented with counterexamples
  and amended statements in `## Formalization Notes`.

## Module Overview

| Module | Paper Sections | Principal Contents |
|:--- |:--- |:--- |
| `Manifold.lean` | Sections 2, 3, 3.2; Appendix A (intro) | Semidirect deck group $G = \mathbb{Z}^{k_1} \rtimes_\varphi \mathbb{Z}^{k_2}$, commuting and binary diagonal twists, smooth closed Hausdorff manifolds `GeneralizedKleinBottle` and `DiagonalKleinBottle`, regular covering projections, universal-cover scalar pullback invariance and unique lift characterizations, unit-cube fundamental domains, $k_2 = 0$ torus homeomorphism, standard Klein bottle mapping-torus homeomorphism, and reducible block-diagonal product decomposition. |
| `Switching.lean` | Section 2 (Figure 1), Section 3.2 | Bipartite graph `bipartiteGraph B` and block adjacency matrix, irreducibility (`IsIrreducibleCoupling`), non-isolation of rows and columns, uniqueness when $k_1 = 1$ or $k_2 = 1$, smooth cosine switching functions $S_i, T_{i,1}, T_{i,2}$, and abstract switching-pair axioms (`IsSwitchingPair`). |
| `EquivariantFourier.lean` | Appendix C (Lemma C.1, Remark C.2, Lemma C.2, Remark C.3) | Affine semidirect product $\mathrm{Aff}(\mathbb{R}^n) = \mathbb{R}^n \rtimes \mathrm{GL}(n, \mathbb{R})$ and $1$-cocycle characterization, uniqueness of the block-diagonal linear representation for $\mathbb{Z}^{k_1} \rtimes_\varphi \mathbb{Z}^{k_2}$, Reynolds symmetry operator $\mathcal{L}$, action-groupoid coboundary and cellular-sheaf Laplacian identity $d^\dagger d = 2|G|\mathcal{L}$, multivariate Fourier intertwining $\mathcal{L}^\star = \mathcal{F}\mathcal{L}\mathcal{F}^{-1}$ on `UnitAddTorus`, and finite-orbit direct-sum block decomposition. |
| `AnsatzFields.lean` | Sections 3.2, 3.3 | Smooth quotient descent of deck-invariant scalar functions and deck-equivariant vector fields on `DiagonalKleinBottle B`, separable scalar and vector field ansatzes, linear-combination closure, nowhere-vanishing smooth winding vector fields, and concrete scalar and vector Fourier modes on $\mathbb{K}(1, 1, (1))$. |
| `TorusCover.lean` | Appendices A, B | Normal even-shift subgroup $H = \mathbb{Z}^{k_1} \times (2\mathbb{Z})^{k_2}$ for involutive twists, $1{:}2$-aspect-ratio flat torus diffeomorphism $\mathbb{R}^n / H \cong \mathbb{T}^n$, induced free $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ affine action and Jacobian $A(\beta) = \varphi(\beta) \oplus I_{k_2}$, two-stage smooth covering $\mathbb{R}^n \twoheadrightarrow \mathbb{T}^n \twoheadrightarrow \mathbb{K}$, and function pullback/descent equivalences. |
| `SymmetryReduction.lean` | Section 2 (hidden tori), Section 3 (Example 3.1), Section 3.1 | Non-diagonal coordinate-swap Klein bottle (`swapKleinTwist`), equal-column untwisted shifts and smooth closed embeddings of $\sqrt{2}$-periodic hidden $2$-tori along $(\pm e_i + e_j)/\sqrt{2}$, column-rank deficiency criterion, unit generator presentation, $\mathbb{Z}/2\mathbb{Z}$ twist factorization, kernel and column-basis symmetry reduction, and full-coupling basis instantiation. |
| `ScalarFields.lean` | Appendix A | Scalar symmetry operator $\mathcal{L}$ and split-frequency dual Fourier operator $\mathcal{L}^\star$, continuous Fourier invariance equivalence, standard Klein bottle mode spans and linearly independent `Module.Basis`, transpose-and-flip $9 \times 9$ restricted dual matrix and $2$-dimensional orthogonal kernel basis, and double-flip $1$-dimensional kernel basis. |
| `VectorFields.lean` | Section 3.3, Appendix B | Universal-cover vector-field pullback equivariance (Eqs. (19)–(20)), mutual inverse with `diagDescendVectorField`, and $C^\infty$ equivalence; tangent-bundle vector field pullback $q^*$ and pushforward $q_*$ across $\mathbb{T}^n \twoheadrightarrow \mathbb{K}(k_1, k_2; \varphi)$ (`q_* q^* = id`, `q^* q_* = id`, $C^\infty$ section equivalence), vector symmetry operator $\mathcal{L}$, $(X, Y)$ block splitting, dual Fourier operator $\mathcal{L}_X^\star$, and standard Klein bottle two-component Fourier vector field spans, bases, and smooth pushforwards. |
