# Formalization of `arXiv:2403.02095v2`: *Homotopy Methods for Convex Optimization*

Lean 4 formalization of the definitions, theorems, propositions, lemmas, corollaries, examples, and
counterexamples in *Homotopy Methods for Convex Optimization* (`arXiv:2403.02095v2`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external axioms.

## Formalization Notes

The following discrepancies and formalization conventions were identified when formalizing
`arXiv:2403.02095v2` (Klingler–Netzer, *Homotopy Methods for Convex Optimization*). Note that
`arXiv:2403.02095v2` (`main.tex`) includes revised numbering and Appendices A–C (boundedness of
symmetric slices moves to Appendix C, while Appendices A and B add the unbounded matrix homotopy and
nonlinear-objective homotopy, respectively), whereas `arXiv:2403.02095v1` (`manuscript.tex`) omits
v2's Appendices A–B and has shifted example numbering (e.g., v2 Example 8 corresponds to v1 Example
10, and v2 Example 16 corresponds to v1 Example 19). Each note below documents the compiled source
location, a compiling Lean counterexample (where applicable) on genuine objects satisfying the
standing hypotheses, and the amended theorem or convention in Lean 4 under standard Lean axioms.

1. **Endpoint Convergence at $t = 1$ Without Unique Target Maximization**
   (`arXiv:2403.02095v2`, Section 2.3, Theorem 6; `main.tex` L335–L352, `manuscript.tex` L341)
   - **Note**: Theorem 6 assumes strict quasi-concavity of $p_t$ only on $t \in [0, 1)$, constructs
     the $C^1$ optimal path $\mathbf{a}_t$ on $[0, 1)$, and deduces a unique limit
     $\mathbf{a}_1 = \lim_{t \uparrow 1} \mathbf{a}_t$ from uniform boundedness and continuity alone.
     When the target set $C_1$ has non-unique maximizers for the linear objective, boundedness and
     continuity on $[0, 1)$ imply only that every cluster point as $t \uparrow 1$ is optimal,
     whereas $\mathbf{a}_t$ can oscillate along the optimal face of $C_1$ and fail to converge.
   - **Counterexample**:
     [`oscillating_homotopy_no_limit_at_one`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean) constructs an explicit smooth
     planar homotopy $p_t(x_1, x_2)$ on $[0, 1]$ satisfying every hypothesis of Theorem 6 whose
     unique optimal trajectory $\mathbf{a}_t$ on $[0, 1)$ satisfies $\lim_{t \uparrow 1} a_{t,1} = 1$
     while $a_{t,2}$ oscillates infinitely between $+1/4$ and $-1/4$ as $t \uparrow 1$.
   - **Amended Statements**:
     [`clusterPt_optimal_homotopy_path_one`](Papers/arxiv_2403_02095/HomotopyODE.lean) proves cluster-point optimality of
     $\mathbf{a}_t$ as $t \to 1^-$ under the paper's exact $[0, 1)$ hypotheses;
     [`tendsto_optimal_homotopy_path_one`](Papers/arxiv_2403_02095/HomotopyODE.lean) and
     [`existsUnique_optimal_homotopy_path_Icc`](Papers/arxiv_2403_02095/HomotopyODE.lean) prove convergence to $\mathbf{a}_1$
     and a unique $C^1$ trajectory on $[0, 1]$ when $C_1$ has a unique maximizer (in particular
     under strict quasi-concavity at $t = 1$).

2. **Excluded Eigenvalue Condition in Determinantal Spectrahedron Roots**
   (`arXiv:2403.02095v2`, Section 3.1, Example 8 in v2 / Example 10 in v1; `main.tex` L417, `manuscript.tex` L483)
   - **Note**: Example 8 (v2) / Example 10 (v1) states that $\lambda \neq 0$ is an eigenvalue of
     $A(\mathbf{x}) = I_s + \sum_{i=1}^n x_i A_i$ of multiplicity $k$ if and only if
     $1 / (1 - \lambda)$ is a root of $p_{\mathbf{x}}(t) = \det(I_s + t \sum_{i=1}^n x_i A_i)$ of
     multiplicity $k$. The algebraic transformation $t = (1 - \lambda)^{-1}$ maps $\lambda = 0$ to
     $t = 1$ (valid) and is singular at $\lambda = 1$ (corresponding to $t = \infty$, i.e., a
     degree drop in $p_{\mathbf{x}}$), so the excluded eigenvalue is $\lambda \neq 1$ rather than
     $\lambda \neq 0$.
   - **Counterexample**:
     [`example8_eigenvalue_one_counterexample`](Papers/arxiv_2403_02095/SymmetricSlice.lean) takes $s = 2$, $n = 1$,
     $A_1 = \mathrm{diag}(-1, 0)$, and $x_1 = 1$, so $A(1) = \mathrm{diag}(0, 1)$ has nonzero
     eigenvalue $\lambda = 1$ of multiplicity $1$ alongside $\lambda = 0$ of multiplicity $1$,
     while $p_1(t) = 1 - t$ has degree $1$ with single root $t = 1 = (1 - 0)^{-1}$ and root
     multiplicity $0$ at $(1 - 1)^{-1}$.
   - **Amended Statements**:
     [`detLmiPoly_rootMultiplicity_eq_charpoly`](Papers/arxiv_2403_02095/SymmetricSlice.lean) and
     [`detLmiPoly_rootMultiplicity_eq_card_eigenvalues`](Papers/arxiv_2403_02095/SymmetricSlice.lean) prove the multiplicity
     equivalence for every $\lambda \neq 1$ (including $\lambda = 0$).

3. **Typographical Value in Table 1 for $s(4, 8)$**
   (`arXiv:2403.02095v2`, Section 4.1, Table 1; `main.tex` L657, `manuscript.tex` L728)
   - **Note**: In Table 1, the matrix size $s(k, n) = \sum_{i=0}^{k-1} \binom{n+1}{i} i!$ for
     $n = 8$ and $k = \lfloor (n + 1)/2 \rfloor = 4$ equals $1 + 9 + 72 + 504 = 586$, whereas the
     printed table entry is `5861`.
   - **Counterexample & Amended Statements**:
     [`brandenMatrixSize_four_eight_ne_5861`](Papers/arxiv_2403_02095/EllipsoidBenchmark.lean) proves
     $s(4, 8) = 586 \neq 5861$, and
     [`brandenMatrixSize_table_half`](Papers/arxiv_2403_02095/EllipsoidBenchmark.lean) records the exact values for
     $n \in \{2, \dots, 8\}$.

4. **Concavity Sign and Missing Rotated-SOCP Factor of $2$ in Section 4.3**
   (`arXiv:2403.02095v2`, Section 4.3; `main.tex` L797 and L813–L819)
   - **Note**:
     1. Prose in Section 4.3 (`main.tex` L797) refers to
        $s_p(\mathbf{x}) = r^p - \sum_{i=1}^n |x_i|^p$ as convex, whereas for $p \ge 1$ it is
        concave (so $\{x \mid s_p(x) \ge 0\}$ is convex) and fails to be convex on $\mathbb{R}$ for
        $p = 8, r = 1$.
     2. The second-order cone lift (`main.tex` L813–L819) writes inequalities
        $\|(a, b - 1)\|_2 \le b + 1$ without a factor of $2$ in the first coordinate. Since
        $a^2 + (b - 1)^2 \le (b + 1)^2 \iff a^2 \le 4b$, eliminating the three levels of auxiliary
        variables produces $\sum_{i=1}^n |x_i|^8 \le 4^7 r^8$ rather than
        $\sum_{i=1}^n |x_i|^8 \le r^8$.
   - **Counterexamples & Amended Statements**:
     [`concaveOn_pNormBallFun`](Papers/arxiv_2403_02095/ConicBenchmarks.lean) proves concavity of $s_p$ for $p \ge 1$ and
     [`not_convexOn_pNormBallFun_eight`](Papers/arxiv_2403_02095/ConicBenchmarks.lean) disproves global convexity for
     $p = 8, r = 1, n = 1$.
     [`mem_unscaled_socp_lift_eight_iff`](Papers/arxiv_2403_02095/ConicBenchmarks.lean) proves the unscaled lift equals
     $\{x \mid \sum_i |x_i|^8 \le 4^7 r^8\}$ and
     [`unscaled_socp_lift_eight_counterexample`](Papers/arxiv_2403_02095/ConicBenchmarks.lean) exhibits $x = 2$ for
     $n = 1, r = 1$ lying in the unscaled SOCP projection while $x \notin B_{8,1}$;
     [`mem_pNormBall_eight_iff_socp_lift`](Papers/arxiv_2403_02095/ConicBenchmarks.lean) proves exact equivalence with the
     factor-$2$ rotated-SOCP constraint $\|(2a, b - 1)\|_2 \le b + 1$.

5. **Appendix B Stationarity Invertibility and Auxiliary Point Membership (`arXiv:2403.02095v2`)**
   (`arXiv:2403.02095v2`, Appendix B, invertibility lemma and Example 20; `main.tex` L1006–L1018 and L1060; cf. Remark 7 in `manuscript.tex` v1)
   - **Note**:
     1. The invertibility lemma in Appendix B (`main.tex` L1006–L1018) is stated for any stationary
        point $\mathbf{a}_t$ of the nonlinear-objective problem, while its proof assumes
        $\mathbf{a}_t$ maximizes $f_t$ over $C_t$ in order to deduce $\lambda_t < 0$ (strictly
        negative Lagrange multiplier $\nabla f_t + \lambda_t \nabla p_t = 0$). At a non-maximizing
        stationary point where $\lambda_t > 0$ (for instance the minimum of a concave objective or a
        boundary saddle), the coefficient matrix $K(\mathbf{a}_t, t)$ can fail to be invertible.
        (In `manuscript.tex` v1, Appendix B is absent and the corresponding multiplier argument
        appears in Remark 7.)
     2. In Example 20 (`main.tex` L1060), the point $\mathbf{y} = (-6, 5/2)$ is written with
        $\mathbf{y} \in C_1$ in the quadratic distance objective display, whereas
        $p_1(-6, 5/2) < 0$ so $\mathbf{y} \notin C_1$ (consistent with `main.tex` L1047, which
        notes $\mathbf{y} \notin C_1$ so the closest-point problem to $\mathbf{y}$ is nontrivial).
   - **Counterexamples & Amended Statements**:
     [`not_isUnit_homotopyMatrix_saddle_counterexample`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean) constructs a
     strictly concave objective $f_t$, strictly concave smooth constraint $p_t$, and non-maximizing
     boundary stationary point $\mathbf{a}_t$ ($\lambda_t > 0$) where `homotopyMatrix` is singular;
     [`isUnit_homotopyMatrix_concave_obj`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean) and
     [`isUnit_homotopyMatrix_quasiconcave_concave`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean) prove invertibility
     at maximizers `IsMaxOn f_t C_t a_t`.
     [`example20Y_notMem_example20C1`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean) proves `example20Y ∉ example20C1`
     while [`isCompact_example20C1`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean) and
     [`example20P1_zero_pos`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean) verify all properties of the domain.

6. **Smoothness at $t = 1$ in `IsSmoothDescriptionHomotopy`**
   (`arXiv:2403.02095v2`, Section 2.1, Definition 2(i))
   - **Convention**: Definition 2(i) requires $p_t$ to be a smooth description of $C_t$ on $[0, 1)$,
     whereas [`IsSmoothDescriptionHomotopy`](Papers/arxiv_2403_02095/Defs.lean) requires `IsSmoothDescription (C t) (p t)`
     on the closed interval $[0, 1]$ (`Icc 0 1`). For non-smooth target sets $C_1$ (such as
     non-smooth real-zero polynomials in Theorem 17), [`IteratedRealZeroHomotopy.lean`](Papers/arxiv_2403_02095/IteratedRealZeroHomotopy.lean)
     avoids requiring smoothness at $t = 1$ by passing to $[0, T]$ reparametrizations for
     $T \in (0, 1)$ (`isRegularHomotopy_rzIteratedHomotopy_reparam`,
     `existsUnique_rzIteratedHomotopy_ode_solution`).

## Source & Attribution

- **Title**: *Homotopy Methods for Convex Optimization*
- **Author(s)**: Andreas Klingler, Tim Netzer
- **Copyright**: Copyright © 2025 Andreas Klingler, Tim Netzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02095 (`arXiv:2403.02095v2`); DOI: https://doi.org/10.1137/24m1693416; SIAM Journal on Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem in `Papers/arxiv-2403.02095/` and its supporting `PaperLib` modules
  builds under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all mathematical definitions, theorems, propositions, lemmas, corollaries,
  examples, and analytical remarks from `arXiv:2403.02095v2` (`main.tex`), excluding empirical
  runtime plots and floating-point solver timings (Section 4 runtime comparisons and figures). Five
  statement discrepancies discovered in the compiled source (with explicit Lean counterexamples and
  amended formulations) and the $t = 1$ smoothness convention in `IsSmoothDescriptionHomotopy` are
  documented in `## Formalization Notes`.
- **Supporting Library Theory**: Paper-independent results used by this formalization are proved in:
  - [`PaperLib/Optimization/Conic/HyperbolicPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/HyperbolicPolynomial.lean)
    (Rolle interlacing, univariate radial Nuij–Renegar smoothing, Gårding's hyperbolicity and
    convexity theorems, elementary symmetric hyperbolicity chain).
  - [`PaperLib/Optimization/Conic/RealZeroPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/RealZeroPolynomial.lean)
    (real-zero polynomials, rigidly convex sets, homogenization bridge to Gårding cones, and
    determinantal LMI spectrahedra).
  - [`PaperLib/Optimization/Conic/RenegarSmoothing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/RenegarSmoothing.lean)
    (Euler–Renegar derivative, affine Nuij–Renegar smoothing, ray root multiplicity reduction, and
    Netzer–Sanyal strict quasi-concavity on bounded smooth rigidly convex sets).
- **Canonical Shared Types**: All definitions and theorems operate on `EuclideanSpace ℝ (Fin n)`,
  `ContDiff`, `gradient`, `MvPolynomial`, `gauge`, `IsPicardLindelof`, `ODE.picard`,
  `Optimization.hessianMatrix`, and `Matrix.lmiEval` / `Matrix.spectrahedron`.

## Section-to-Module Map

| Source Section (`arXiv:2403.02095v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1 (Definitions 1–2, Remark 3) | [`Defs.lean`](Papers/arxiv_2403_02095/Defs.lean), [`RegularityCriteria.lean`](Papers/arxiv_2403_02095/RegularityCriteria.lean) | `IsSmoothDescription`, `IsSmoothDescriptionHomotopy`, `IsRegularHomotopy`, `not_isRegularHomotopy_disjointBalls`, `ift_zero_locus_local_graph`, `isRegularHomotopy_of_boundary_relOpen`, `isRegularHomotopy_of_isManifold_boundary` |
| Sec. 2.2 (Lemma 4) | [`Defs.lean`](Papers/arxiv_2403_02095/Defs.lean) | `IsStationaryPoint`, `minor_det_iff`, `parallelQ`, `homotopyMatrix`, `linearHomotopyMatrix`, `isStationaryPoint_of_homotopy_ode` |
| Sec. 2.3 (Lemma 5, Theorem 6) | [`Defs.lean`](Papers/arxiv_2403_02095/Defs.lean), [`HomotopyODE.lean`](Papers/arxiv_2403_02095/HomotopyODE.lean) | `existsUnique_isMaxOn_linear`, `isUnit_linearHomotopyMatrix`, `regular_homotopy_radial_dilation`, `existsUnique_optimal_homotopy_path_Ico`, `clusterPt_optimal_homotopy_path_one`, `tendsto_optimal_homotopy_path_one`, `existsUnique_optimal_homotopy_path_Icc` |
| Sec. 3.1 (Definition 8, Lemma 9(i), Example 8 in v2 / Example 10 in v1) | [`SymmetricSlice.lean`](Papers/arxiv_2403_02095/SymmetricSlice.lean) | `rzPolyFun`, `rzSet`, `isClosed_rzSet`, `convex_rzSet`, `zero_mem_interior_rzSet`, `isSmoothDescription_rzSet`, `detLmiPoly_rootMultiplicity_eq_charpoly`, `rzSet_detLmiPoly`, `example8_eigenvalue_one_counterexample` |
| Sec. 3.1 (Lemma 9(ii), Lemma 13, Definition 15, Theorem 16, Theorem 17) | [`RealZeroHomotopy.lean`](Papers/arxiv_2403_02095/RealZeroHomotopy.lean), [`IteratedRealZeroHomotopy.lean`](Papers/arxiv_2403_02095/IteratedRealZeroHomotopy.lean) | `isStrictlyQuasiConcaveAt_rzPolyFun`, `isRealZero_renegarSmooth_paper`, `rzHatHomotopy`, `rzHomotopy`, `isSmoothRealZero_rzHomotopy`, `isRegularHomotopy_rzHomotopy`, `existsUnique_rzHomotopy_ode_solution`, `unitBall_to_smoothedSquare_ode_witness`, `rzIteratedHomotopy`, `isRegularHomotopy_rzIteratedHomotopy_reparam`, `existsUnique_rzIteratedHomotopy_ode_solution`, `unitBall_to_unitSquare_iterated_ode_witness` |
| Sec. 3.2 (Proposition 18, Example 16 in v2 / Example 19 in v1) | [`SingleConstraintHomotopy.lean`](Papers/arxiv_2403_02095/SingleConstraintHomotopy.lean) | `concaveHomotopy`, `concaveSublevel`, `mem_frontier_concaveSublevel_iff`, `isRegularHomotopy_concaveHomotopy`, `existsUnique_optimal_homotopy_path_concaveHomotopy`, `example16P1`, `existsUnique_optimal_homotopy_path_example16` |
| Sec. 4.1 (Table 1) & App. C in v2 / App. A in v1 (Proposition 20) | [`SymmetricSlice.lean`](Papers/arxiv_2403_02095/SymmetricSlice.lean), [`EllipsoidBenchmark.lean`](Papers/arxiv_2403_02095/EllipsoidBenchmark.lean) | `esymmSlicePoly`, `mem_rzSet_esymmSlicePoly_iff`, `isBounded_rzSet_esymmSlicePoly`, `brandenMatrixSize`, `le_brandenMatrixSize`, `brandenMatrixSize_four_eight_ne_5861` |
| Sec. 4.2 (Table 2) | [`EllipsoidBenchmark.lean`](Papers/arxiv_2403_02095/EllipsoidBenchmark.lean) | `kEllipsoid`, `convex_kEllipsoid`, `isCompact_kEllipsoid`, `kEllipsoid_iff_socp_lift`, `kEllipsoidLmiMatrix`, `kEllipsoid_eq_preimage_spectrahedron`, `isMaxOn_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix` |
| Sec. 4.3–4.4 | [`ConicBenchmarks.lean`](Papers/arxiv_2403_02095/ConicBenchmarks.lean) | `pNormBallFun`, `concaveOn_pNormBallFun`, `not_convexOn_pNormBallFun_eight`, `mem_pNormBall_eight_iff_sdp_lift`, `mem_pNormBall_eight_iff_socp_lift`, `unscaled_socp_lift_eight_counterexample`, `posynomial`, `expPosynomial`, `expConstraintFun`, `posynomial_program_equiv_exp`, `single_monomial_gp_equiv_concave_max` |
| App. A (v2: Example 17) | [`ConicBenchmarks.lean`](Papers/arxiv_2403_02095/ConicBenchmarks.lean) | `matrixLinearHomotopy`, `example17A`, `example17B`, `spectrahedron_example17A_eq_disk`, `spectrahedron_example17B_eq_disk`, `spectrahedron_example17_half_eq_strip`, `not_isBounded_spectrahedron_example17_half` |
| App. B (v2: Example 20; cf. Remark 7 in v1) | [`ObjectiveHomotopy.lean`](Papers/arxiv_2403_02095/ObjectiveHomotopy.lean), [`ClosestPointExample.lean`](Papers/arxiv_2403_02095/ClosestPointExample.lean) | `isMaxOn_concave_neg_multiplier`, `isUnit_homotopyMatrix_concave_obj`, `not_isUnit_homotopyMatrix_saddle_counterexample`, `existsUnique_optimal_homotopy_path_concave_obj`, `oscillating_homotopy_no_limit_at_one`, `distHomotopyObj`, `example20P1`, `isMaxOn_distHomotopyObj_example20_one_iff_isMinOn`, `existsUnique_optimal_homotopy_path_example20` |
