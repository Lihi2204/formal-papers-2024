# Regular $F$-Manifolds with Eventual Identities (`arXiv:2407.06368v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Regular F -manifolds with eventual identities*
- **Author(s)**: Sara Perletti, Ian A. B. Strachan
- **Copyright**: Copyright © 2024 Sara Perletti, Ian A. B. Strachan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06368 (`arXiv:2407.06368v1`); DOI: https://doi.org/10.1088/1751-8121/ad8793; IOP Mathematics (Nonlinearity / Inverse Problems)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This Lean 4 formalization covers every formalizable definition, proposition, theorem, lemma, corollary, and mathematical example in `main.tex` (`arXiv:2407.06368v1`), entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. All paper results reside in `namespace Papers.arxiv_2407_06368` on canonical `TauCeti` / `PaperLib` `FManifold`, `FAlgebroid`, `CommAssocAlgebroid`, and `OpenPartialHomeomorph` carriers, together with explicit intended-domain non-vacuity witnesses (`singleBlock_theorem2_12_nonvacuous`, `multiBlock_regular_eventualIdentity_nonvacuous`, `multiBlock_dual_nonvacuous`).

Two verified statement discrepancies in `arXiv:2407.06368v1`—the missing nonvanishing hypothesis $\alpha^2 \ne 0$ in Lemma 2.6 (Eq. (2.18)) and the overly narrow $a_2$-jet coefficient ring in Lemma 2.11 (Eq. (2.29))—are documented with compiling Lean counterexamples and repaired theorems in [Formalization Notes](#formalization-notes). The concluding open-problem remarks in Section 4 (`main.tex:1071–1072`) concerning non-semisimple Frobenius manifolds and Darboux–Egorov analogues are future directions rather than proved results and are outside the formalization scope.

**Indexing convention**: In Lean 4, `Fin n` and `Fin (k α)` are `0`-indexed (`0, …, n - 1` and `0, …, k α - 1`), corresponding to `1, …, n` and `1, …, m_α` in `main.tex`. Thus `e = ∂_0`, the planar variables are `(u^0, u^1)`, and the dual Krylov sequence is `v_0 = E, v_1 = v_2^{paper}, v_j = E ∘ (E⁻¹ ∘ v_1)^j`.

**Compiled numbering note**: In `main.tex`, Section 3 mixes three independent LaTeX counters (`theorem` for `Theorem 3.1` [first], `Proposition 3.2`, `Example 3.3`, `Proposition 3.4`, `Corollary 3.5`; `thm` for `Theorem 3.1` [second] and `Theorem 3.2`; and unsectioned `rem` for `Remark 1`–`Remark 4`). The table below uses the exact compiled numbers from `arXiv:2407.06368v1`.

## Module Map

### Supporting Library Modules (`PaperLib`)

| Module | Mathematical Content | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib/Geometry/FAlgebroid/EventualIdentity.lean` | Coordinate-free `powSection`, Manin eventual identities, David–Strachan characterization (Thm. 1.1), dual `F`-manifolds, Nijenhuis torsion & power-bracket identity, Euler fields, pointwise & generic regularity | `TauCeti.FManifold.IsEventualIdentity`, `TauCeti.FManifold.isManinEventualIdentity_iff_isEventualIdentity`, `TauCeti.FManifold.dualFManifold`, `TauCeti.FAlgebroid.IsPseudoeventualIdentity.bracket_krylov_mul_powSection`, `TauCeti.FManifold.IsRegularAt` |
| `PaperLib/Geometry/Manifold/CommutingFrame.lean` | Simultaneous straightening of commuting linearly independent `C^m`/`C^∞` vector-field frames to local coordinates via Frobenius integration (`TauCeti.Analysis.ODE.Frobenius`) and inverse function theorem | `Manifold.exists_smooth_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero`, `Manifold.contDiffOn_coord_and_fderiv_eq_ite_of_fderiv_eq_basis` |

### Paper Modules (`Papers/arxiv_2407_06368/`)

| Paper Section (`main.tex`) | Module | Formalized Results |
| :--- | :--- | :--- |
| Infrastructure | `CoordCalculus.lean` | Coordinate functions `coordFun`, coordinate fields `coordField`, partial derivations `coordDeriv`, Schwarz symmetry, open restrictions `restrictVectorField`, constant-structure Hertling–Manin & Euler criteria |
| §2.3 Local PDE Solver | `PlanarTransport.lean` | Constructive 2D smooth linear transport solver `exists_planarTransport_solution` and planar commuting lead solver `exists_planarCommutingLead` for the commuting lead PDE via Frobenius flowbox rectification |
| §1 Defs. 1.1–1.4 (single block) | `SingleBlockModel.lean` | Canonical Jordan-block `F`-manifold `singleBlockFManifold n U`, unit `singleBlockUnit`, Euler field `singleBlockEuler`, explicit Toeplitz inverse `singleBlockInv`, Krylov annihilator & generic regularity |
| §1 Generalized canonical coords | `RegularModel.lean` | Multi-block Jordan product `multiBlockFManifold k U`, block-flat bijection `multiBlockFlatIndex`, `multiBlockUnit`, `multiBlockEuler`, block-Toeplitz inverse `multiBlockInv`, regular locus `multiBlockRegularLocus`, generic regularity `multiBlock_isGenericallyRegular` |
| §2.1 Ex. 2.1, Prop. 2.2, Thm. 2.3, Ex. 2.5 | `SingleBlockAtlas.lean` | 3D example, triangular PDE system `IsSingleBlockAtlas` (Eq. (2.7)), Prop. 2.2 / Thm. 2.3 characterizations (`singleBlock_isEventualIdentity_iff_atlas`), Schwarz compatibility (Eq. (2.16)), `singleBlockEuler_isManinEventualIdentity` |
| §2.2 & §2.3 Dual Krylov Algebra | `SingleBlockDualAlgebra.lean` | Dual structure constants (`singleBlock_dualMul_coordField`), Krylov sequence `singleBlockKrylovField` and `singleBlockDualFrame`, Lemma 2.6 counterexample (`lemma2_6_basis_counterexample`) & sharp basis equivalence (`singleBlockKrylovField_linearIndependent_iff`), weak-eventual identities (`IsSingleBlockWeakEventualIdentity`), Prop. 2.8 (vanishing Nijenhuis torsion), Prop. 2.9 & Krylov commutator formula |
| §2.1 Prop. 2.4 & §2.3 Lemma 2.11 | `SingleBlockPolynomial.lean` | Planar-coefficient polynomial algebra, open-set injectivity `evalHigherPoly_injective`, explicit `n ≤ 5` formulas, Prop. 2.4 seed parametrization (`singleBlock_eventualIdentity_poly_decomp`, `singleBlockFromPlanarSeeds`), 4D Lemma 2.11 counterexample (`lemma2_11_a2_deriv_poly_counterexample`) & repaired decomposition (`singleBlockAtlas_partial_poly_decomp`) |
| §2.3 Prop. 2.10 & Bracket PDEs | `SingleBlockDualRecurrence.lean` | Prop. 2.10 component recurrences and diagonal formula, weak-eventual closure and support (`coordDeriv_compFun_singleBlockDualFrame_eq_zero`), `[E, v₂] = 0` PDEs (including the `a₂` commuting lead equation) |
| §2.3 Compatibility & Solver | `SingleBlockCommutingSolver.lean` | Full `[E, v₂] = 0` + `Atlas` PDE compatibility (`∂_1 ∂_l a_m = ∂_l ∂_1 a_m`) and constructive local existence `exists_local_commuting_weakEventual_v2` |
| §2.3 Thm. 2.12 | `SingleBlockDualCoords.lean` | Single-block dual flat-shift coordinates (`singleBlock_dual_coordinates_theorem`), regularity and Euler property of `(FM_dual, E_dual)`, 3D non-Euler regular non-vacuity (`singleBlock_theorem2_12_nonvacuous`) |
| §3 Thm. 3.1 (first), Remark 1, Ex. 3.3, Remark 3 & §4 | `MultiBlockEventual.lean` | Cross-block decoupling, block-slice reduction (`multiBlockSliceMap`), Thm. 3.1 (first) (`multiBlock_isEventualIdentity_iff_atlas`), Remark 1 compatibility (`multiBlock_atlas_compat`), Ex. 3.3, Remark 3 dual structure constants, §4 block-Toeplitz Nijenhuis matrix (`multiBlockNijenhuisMatrix`) & torsion vanishing |
| §3 Prop. 3.2, Remark 2 | `MultiBlockPolynomial.lean` | Blockwise planar subalgebra (`blockPlanarSubalgebra`), injective higher-coordinate polynomial evaluation (`evalBlockHigherPoly_injective`), Prop. 3.2 unique polynomial decomposition (`multiBlock_eventualIdentity_poly_decomp`), Remark 2 planar-seed converse and cardinality (`multiBlockFromPlanarSeeds`, `multiBlock_remark3_4_seed_count`) |
| §3 Thm. 3.1 (second), Remark 4, Prop. 3.4 | `MultiBlockDualFrame.lean` | Multi-block weak-eventual identities, block projections `multiBlockPart`, dual frame `multiBlockDualFrame`, Thm. 3.1 (second) product law (`multiBlockDualFrame_dualMul`), Remark 4 recurrences & diagonal nonvanishing, Prop. 3.4 closure & coordinate support |
| §3 PDEs & Thm. 3.2 | `MultiBlockCommutingSolver.lean` | Multi-block `[E, v₂] = 0` PDE system, Thm. 3.2 pairwise commutativity (`multiBlockDualFrame_commute`), constructive local existence `exists_local_commuting_multiBlock_v2` |
| §3 Cor. 3.5 | `MultiBlockDual.lean` | Simultaneous multi-block dual coordinates straightening `v_{i(α)} = ∂/∂w^{i(α)}` on regular dual `F`-manifold (`multiBlock_dual_coordinates_theorem`) and 5D two-block (`![3, 2]`) regular non-Euler non-vacuity witness (`multiBlock_dual_nonvacuous`) |

Root re-export module: [`Papers/arxiv_2407_06368.lean`](Papers/arxiv_2407_06368/).

## Formalization Notes

This section documents mathematical discrepancies identified between the compiled LaTeX source (`main.tex`, `arXiv:2407.06368v1`) and Lean 4 verification, together with Lean counterexamples and repaired statements proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). (Lean uses `0`-based `Fin` coordinate indices `0, …, n - 1`, corresponding to `1, …, n` in `main.tex`.)

### 1. Section 2.2, Lemma 2.6 (Eq. (2.18), `main.tex:454–469`)

- **Compiled source statement (`arXiv:2407.06368v1`, Lemma 2.6, `main.tex:454–469`)**: Given an invertible eventual identity $\mathcal{E}$ on a single Jordan block of size $n$ and a vector field $\alpha = \sum_{i \ge 2} \alpha^i \partial_i$ (equation `(2.18)` inside Lemma 2.6), defines $v_i = \mathcal{E} \circ \alpha^{i-1}$ for $i = 1, \dots, n$ (with $\alpha^0 = e$) and asserts that $v_i = 0$ for $i > n$ and $\{v_i\}_{i=1,\dots,n}$ forms a basis for the Jordan block.
- **Discrepancy**: The condition $\alpha^1 = 0$ ensures $v_i \in \operatorname{span}\{\partial_i, \dots, \partial_n\}$ and $v_i = 0$ for $i > n$, and $v_i * v_j = v_{i+j-1}$ holds algebraically. However, $\{v_1(x), \dots, v_n(x)\}$ is linearly independent at a point $x$ if and only if $n \le 1$ or the subdiagonal component $\alpha^2(x)$ (`compFun α ⟨1, h2⟩ x` in `0`-based indexing) is nonzero. Whenever $n \ge 2$ and $\alpha^2(x) = 0$ (even if $\alpha \ne 0$ via higher components $\alpha^3, \dots, \alpha^n$), $v_2 = \mathcal{E} \circ \alpha$ has zero $\partial_2$-component and $v_n = 0$ (or vanishes even earlier), making $\{v_1(x), \dots, v_n(x)\}$ linearly dependent. Notably, Section 2.3 (`main.tex:561, 593`) explicitly restores the corresponding nonvanishing assumption $a_2 \ne 0$ ($v_2^2 \ne 0$).
- **Counterexample (`Papers/arxiv_2407_06368/SingleBlockDualAlgebra.lean`)**:
  - `Papers.arxiv_2407_06368.lemma2_6_basis_counterexample`: on the everywhere-regular `3`-dimensional open domain `singleBlockRegPosDomain3` (`{x ∈ ℝ³ | 0 < x₀ ∧ 0 < x₁}`), the canonical Euler field `E₃ = singleBlockEuler 3 singleBlockRegPosDomain3` is an eventual identity, and `α = coordField singleBlockRegPosDomain3 2` ($\partial_3$ in `1`-based notation) satisfies `α ≠ 0` and `compFun α 0 = 0`, yet `singleBlockKrylovField E₃ α 2 = 0` and `{v₀(x), v₁(x), v₂(x)}` is linearly dependent at every point `x`.
- **Repaired statement (`Papers/arxiv_2407_06368/SingleBlockDualAlgebra.lean`)**:
  - `Papers.arxiv_2407_06368.singleBlockKrylovField_linearIndependent_iff` and `Papers.arxiv_2407_06368.singleBlockKrylovField_span_eq_top_iff` establish that `{v_i(x)}_{i : Fin n}` is a basis of `TangentSpace IEucl x` (when `E_sec` is invertible and `compFun α 0 = 0`) if and only if `n ≤ 1` or `compFun α ⟨1, h2⟩ x ≠ 0`.

### 2. Section 2.3, Lemma 2.11 (Eq. (2.29), `main.tex:780–788` and `853–857`)

- **Compiled source statement (`arXiv:2407.06368v1`, Lemma 2.11, `main.tex:780–788`)**: Defines $\hat{\mathcal{P}}_k$ as the set of polynomials in $u^3, \dots, u^k$ whose coefficients are polynomials in $(u^1, u^2)$-derivatives of $a_2$ (up to some positive integer order), claims in equation `(2.29)` inside Lemma 2.11 that for all $m = 3, \dots, n$ and $k = 3, \dots, m$,
  $$a_m(u^1, \dots, u^m) = P^{(k)}_m(u^1, \dots, u^m) + C^{(m-k+2)}_m(u^1, \dots, u^{m-k+2})$$
  for some $P^{(k)}_m \in \hat{\mathcal{P}}_m$ and some function $C^{(m-k+2)}_m$ of $u^1, \dots, u^{m-k+2}$, and concludes at `main.tex:857` that $a_m \in \hat{\mathcal{P}}_m$.
- **Discrepancy**: In the base step $k = 3$ (`main.tex:805–814`), $a_m = (m - 1)(\partial_2 a_2) u^m + C^{(m-1)}_m(u^1, \dots, u^{m-1})$, where for $m \ge 4$ the remainder $C^{(m-1)}_m$ contains arbitrary planar integration functions $f_{m-1}(u^1, u^2)$ of $(u^1, u^2)$ unrelated to $a_2$ (for example, $2(\partial_2 f_3(u^1, u^2)) u^3$ inside $a_4$, and in general arbitrary planar remainders $C^{(2)}_m(u^1, u^2)$ when $k = m$). Consequently, the inductive claim at `main.tex:828–831` that $a_{k-1}, a_{k-2} \in \hat{\mathcal{P}}_m$ does not hold in general when $m \ge 4$, and even when $a_2 \equiv 1$ is constant (so every element of $\hat{\mathcal{P}}_4$ is constant in $(u^1, u^2)$), $a_4$ need not decompose as $P + C$ with $P$ over $(u^1,u^2)$-derivatives of $a_2$ and $C$ depending only on $(u^1, u^2)$. Note that Proposition 2.4 (`main.tex:380–395`) already uses polynomial coefficients in the full planar ring of smooth functions of $(u^1, u^2)$, which suffices both for the decomposition and for proving $\partial_1\partial_2 a_m = \partial_2\partial_1 a_m$ (established independently in `SingleBlockCommutingSolver.lean`).
- **Counterexample (`Papers/arxiv_2407_06368/SingleBlockPolynomial.lean`)**:
  - `Papers.arxiv_2407_06368.lemma2_11_a2_deriv_poly_counterexample` (with `not_decomp_of_commuting_weak_dim4`): on the `4`-dimensional regular open domain `singleBlockSubdiagPosDomain4` (`{x ∈ ℝ⁴ | 0 < x₁}`), the commuting pair
    - $\mathcal{E}_4 = \partial_0 + e^{u_1} \partial_2 + 2 e^{u_1} u_2 \partial_3$ (`erratum2EventualIdentity4`), and
    - $v_2 = \partial_1 + u_0 e^{u_1} \partial_2 + 2 u_0 e^{u_1} u_2 \partial_3$ (`erratum2CommutingWeak4`)
    satisfies that $\mathcal{E}_4$ is a Manin eventual identity, $v_2$ is a weak-eventual identity commuting with $\mathcal{E}_4$, $v_2^0 = 0$, and $a_2 = v_2^1 \equiv 1$ (`compFun v₂ 1 = 1`), yet $\partial_0 \partial_2 v_2^3 = 2 e^{u_1} \ne 0$. Hence `compFun v₂ 3` cannot be written as `P + C` with `P` in `IsA2DerivHigherPoly (compFun v₂ 1) 3` (whose coefficients depend only on jets of $a_2$, here constant, forcing $\partial_0 P = 0$) and $\partial_2 C = 0$.
- **Repaired statement (`Papers/arxiv_2407_06368/SingleBlockPolynomial.lean`)**:
  - `Papers.arxiv_2407_06368.singleBlockAtlas_partial_poly_decomp` establishes the exact `(m, k)` partial-polynomial decomposition $X^m = P + C$ with $P$ a zero-constant-term polynomial in $u^2, \dots, u^m$ (`0`-indexed) over the full planar subalgebra `planarSubalgebra n U` (`IsPlanarSmoothFun`), and $C$ independent of coordinates `> m + 1 - k`.
