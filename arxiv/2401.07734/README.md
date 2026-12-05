# Solving Moment and Polynomial Optimization Problems on Sobolev Spaces

Lean 4 formalization of Didier Henrion and Alessandro Rudi, *Solving Moment and Polynomial
Optimization Problems on Sobolev Spaces* (`arXiv:2401.07734v3`, SIAM Journal on Optimization,
2025).

## Formalization Notes

Source: Didier Henrion and Alessandro Rudi, *Solving Moment and Polynomial Optimization Problems on
Sobolev Spaces*, `arXiv:2401.07734v3` (`sobolevmoments-arxiv3.tex`,
DOI `10.1137/24m163133x`).

The items below record mathematical statements in the compiled LaTeX of `arXiv:2401.07734v3` that do
not hold as written under the paper's standing assumptions, together with compiling counterexamples
and repaired formalizations under standard Lean axioms.

---

### 1. Proposition 1 (Section 3, line 147): exact equality vs. norm equivalence

- **Compiled statement**: After stating that $H^m(T^n)$ admits an *equivalent* norm in terms of the
  Fourier basis, Proposition 1 writes the exact equality
  $\|f\|_{H^m(T^n)}^2 = \sum_{a \in \mathbb{Z}^n} w_a |c_a|^2$ with $w_a = (1 + \langle a, a\rangle)^m$,
  comparing against the derivative norm $\|f\|_{H^m(T^n)}^2 = \sum_{|a|\le m} \int_{T^n} \|D^a f(x)\|^2\,dx$
  from Section 2 (line 88).
- **Counterexample**: For $n = 1$, $m = 1$, and $f(x) = e^{2\pi i x}$, the weighted Fourier norm
  squared is $w_1 = 2$, whereas the classical derivative norm squared is $1 + (2\pi)^2 \ne 2$.
  Verified in `Papers.arxiv_2401_07734.propOne_exact_equality_counterexample`
  (`Papers/arxiv_2401_07734/SolutionRecovery.lean`).
- **Formalization**: The two norms are bi-Lipschitz equivalent (up to explicit constants depending on
  $n, m$ and $(2\pi)^{2|\alpha|}$ factors), formalized in
  `Papers.arxiv_2401_07734.norm_sq_ofContDiffPeriodic_le` and
  `Papers.arxiv_2401_07734.le_norm_sq_ofContDiffPeriodic`
  (`Papers/arxiv_2401_07734/TorusSobolev.lean`).

---

### 2. Proposition 2 (Section 3, line 157): omitted square on $\|c\|_{\ell_2(\mathbb{Z}^n)}$ (and Section 3 ellipsoid display typos)

- **Compiled statement**: Proposition 2 writes
  $\|F^* W c\|_{H^m(T^n)}^2 = \sum_{a \in \mathbb{Z}^n} w_a (|c_a|/\sqrt{w_a})^2 = \|c\|_{\ell_2(\mathbb{Z}^n)}$,
  omitting the exponent $2$ on the right-hand side. In addition, the ellipsoid display in Section 3
  (line 182) writes $\sum_{a \in \mathbb{Z}^n} w_a c_a^2 < \infty$ instead of
  $\sum_{a \in \mathbb{Z}^n} w_a |c_a|^2 \le 1$, and the proof of Proposition 3 (line 176) writes
  $\ell_2(T^n)$ for $\ell_2(\mathbb{Z}^n)$.
- **Counterexample**: For $n = 1$, $m = 1$, and $c = 2 e_0 \in \ell^2(\mathbb{Z})$, we have
  $\|F^* W c\|_{H^1}^2 = 4 \ne 2 = \|c\|_{\ell^2}$. Verified in
  `Papers.arxiv_2401_07734.propTwo_omitted_square_counterexample`
  (`Papers/arxiv_2401_07734/SolutionRecovery.lean`).
- **Formalization**: The exact isometric identity is $\|F^* W c\|_{H^m}^2 = \|c\|_{\ell^2}^2$ and
  $\|F^* W c\|_{H^m} = \|c\|_{\ell^2}$, formalized in
  `Papers.arxiv_2401_07734.norm_sq_invFourierDiagEquiv` and
  `Papers.arxiv_2401_07734.norm_invFourierDiagEquiv`, and the Fourier ellipsoid is characterized by
  $\sum_{a \in \mathbb{Z}^n} w_a |c_a|^2 \le 1$ (`mem_fourierEllipsoid_iff_summable`), all in
  `Papers/arxiv_2401_07734/FourierEmbedding.lean`.

---

### 3. Propositions 6 and 9 (Section 4.1, line 263; Section 4.2, line 327): closedness of $C(A)$ when $\emptyset \notin A$ and support of $\gamma$

- **Compiled statements**: Proposition 6 states $\overline{C^{\mathrm{out}}_{\infty,\infty}}(A) = C(A)$
  and Proposition 9 states $\overline{C^{\mathrm{inn}}_{\infty,\infty}}(A) = C(A)$ for an arbitrary
  index tuple $A \in c_0(\mathbb{Z}^n)^N$, without requiring $\emptyset \in A$ or specifying that
  the reference measure $\gamma$ has full support on $E$.
- **Counterexamples**:
  1. When $\emptyset \notin A$, the moment cone $C(A)$ need not be closed, so a closure cannot equal
     $C(A)$. For $n = 1$, $m = 1$, and $A = (\{0, 0\}, \{0, 0, 0, 0\})$ (second and fourth moments of
     $c_0$), the sequence of measures $\nu_k = k\,\delta_{(1/\sqrt{k}) e_0}$ on $E_{\mathbb{R}}$
     yields $(1, 1/k) \to (1, 0) \in \overline{C(A)}$, whereas $(1, 0) \notin C(A)$ because
     $\int c_0^4\,d\nu = 0$ forces $c_0 = 0$ $\nu$-a.e. Verified in
     `Papers.arxiv_2401_07734.not_isClosed_sobolevMomentConeReal_of_zero_notMem`
     (`Papers/arxiv_2401_07734/ConeApproximation.lean`).
  2. When $\gamma$ is a Borel probability measure supported on $E_{\mathbb{R}}$ that lacks full
     topological support (for example, $\gamma = \delta_0$), we have
     $\overline{C^{\mathrm{inn}}_{\infty,\infty}}(A) \ne C(A)$ even when $\emptyset \in A$ (taking
     $n = 1$, $m = 1$, and $A = (\emptyset, \{0\})$, every inner moment vector has second entry $0$
     while $\delta_{e_0}$ has moment vector $(1, 1) \in C(A)$). Verified in
     `Papers.arxiv_2401_07734.innerMomentConeInf_dirac_zero_ne_sobolevMomentConeReal`
     (`Papers/arxiv_2401_07734/ConeApproximation.lean`).
- **Formalization**:
  - For arbitrary $A$, the exact identities are
    $\overline{C^{\mathrm{out}}_{\infty,\infty}}(A) = \overline{C(A)}$ and
    $\overline{C^{\mathrm{inn}}_{\infty,\infty}}(A) = \overline{C(A)}$ (under full support of
    $\gamma$ on $E_{\mathbb{R}}$, `HasFullSupportOnEllipsoid n m γ`).
  - Whenever $\emptyset \in A$, $C(A)$ is closed (`isClosed_sobolevMomentConeReal_of_zero_mem`), so
    $\overline{C^{\mathrm{out}}_{\infty,\infty}}(A) = C(A)$
    (`closure_outerMomentConeInf_eq_sobolevMomentConeReal`) and
    $\overline{C^{\mathrm{inn}}_{\infty,\infty}}(A) = C(A)$
    (`closure_innerMomentConeInf_eq_sobolevMomentConeReal`) hold verbatim
    (`Papers/arxiv_2401_07734/ConeApproximation.lean`).

---

### 4. Proposition 7 (Section 4.1, lines 275–302): Hausdorff distance on unnormalized cones

- **Compiled statement**: Proposition 7 states that for any $r \ge r_A$, the Hausdorff distance
  between the unnormalized cones $C(A)$ and $C^{\mathrm{out}}_{r,\rho_A}(A)$ satisfies
  $d_H(C(A), C^{\mathrm{out}}_{r,\rho_A}(A)) \le 9 (2\rho_A + 1)^n r_A^2 / r^2$.
- **Counterexamples**:
  1. Both $C(A)$ and $C^{\mathrm{out}}_{r,\rho_A}(A)$ are positive cones. Whenever
     $C^{\mathrm{out}}_{r,\rho_A}(A) \not\subseteq \overline{C(A)}$, scaling a separating witness
     by $t \to \infty$ sends the Hausdorff distance to $+\infty$. Using the ternary Motzkin sextic
     $M(x, y, z) = z^6 + x^4 y^2 + x^2 y^4 - 3 x^2 y^2 z^2$ in $(c_0, \mathrm{Re}\,c_1, \mathrm{Im}\,c_1)$
     on $n = 1$, $m = 1$, $\rho_A = 1$, and $A = I_{6,1}$ (which includes $\emptyset$ and has
     $d_A = 6$, $\rho_A = 1$), we prove $M \notin Q_{r,1}$ for every $r \in \mathbb{N}$
     (`motzkinPoly_notMem_quadModule`), producing a strict gap on the normalized slice
     (`propSeven_normalized_strict_gap`) and showing
     `Metric.hausdorffEdist (sobolevMomentConeReal 1 1 N A) (outerMomentCone 1 1 N r 1 A) = ⊤`
     for every $r \ge 3$ (in particular every $r \ge d_A = 6$). Verified in
     `Papers.arxiv_2401_07734.propSeven_unnormalized_hausdorffEdist_eq_top` and
     `Papers.arxiv_2401_07734.propSeven_unnormalized_bound_false`
     (`Papers/arxiv_2401_07734/HausdorffApprox.lean`).
  2. In the proof (line 298), the operator norm bound $\|\Pi_A\|_{\mathrm{op}} \le 1$ requires the
     entries of $A$ to be distinct; repeated indices in $A$ violate the inequality. Verified in
     `Papers.arxiv_2401_07734.exists_not_norm_proj_le_of_not_injective`
     (`Papers/arxiv_2401_07734/HausdorffApprox.lean`).
- **Formalization**: Restricting to the compact normalized probability slices ($y_\emptyset = 1$ with
  $A(i_0) = \emptyset$), we prove asymptotic Hausdorff convergence
  `d_H(sobolevMomentSlice n m N A i₀, outerMomentSlice n m N r ρ A i₀) → 0` as $r \to \infty$ for
  all $n, m, N$ and $\rho \ge \rho_A$ (`tendsto_hausdorffDist_outerMomentSlice`), exactness
  $d_H = 0$ for $\rho_A = 0$ via the Markov–Lukács theorem
  (`outerMomentCone_eq_sobolevMomentConeReal_of_harmonicDegree_zero`), and the projection inequality
  for injective $A$ (`norm_proj_le_of_injective_index`) in
  `Papers/arxiv_2401_07734/HausdorffApprox.lean`.

---

### 5. Example 5.2.1 (Section 5.2, line 500): pointwise evaluation on $H^0(T)$

- **Compiled statement**: Example 5.2.1 considers $p^* = \inf_{f \in B} \int_T (f(x)^2 - 1/2)^2\,d\sigma(x)$
  with $\sigma = \delta_0$ on $B \subset H^0(T)$ ($m = 0$, $n = 1$) and writes
  $f(0) = \sum_{a \in \mathbb{Z}} c_a$.
- **Counterexample**: For $m = 0$ ($H^0(T) = L^2(T)$), pointwise evaluation is neither well-defined
  nor bounded on the unit ball $B_{\mathbb{R}} \subset H^0(T; \mathbb{R})$: there exists
  $f \in B_{\mathbb{R}}$ whose Fourier series $\sum_{a \in \mathbb{Z}} c_a$ diverges
  (`exists_sobolevBallReal_zero_not_summable_fourier`), and $\sum_a c_a$ is unbounded over finitely
  supported trigonometric polynomials in $B_{\mathbb{R}}$
  (`unbounded_evalZero_on_sobolevBallReal_zero`), both in
  `Papers/arxiv_2401_07734/SobolevFunctional.lean`.
- **Formalization**: The example holds verbatim for every supercritical order $m \ge 1$ ($2m > n = 1$),
  yielding $z_a = 1$, $p^* = p^{\mathrm{out}}_{2,0} = 0$, and global minimizers
  $f^*(x) = \pm \sqrt{2}/2 \in B_{\mathbb{R}}$, formalized in
  `Papers.arxiv_2401_07734.functionalMoment_exampleAlgL` and
  `Papers.arxiv_2401_07734.exampleAlg_exact_relaxation`
  (`Papers/arxiv_2401_07734/AlgebraicPOP.lean`).

---

### 6. Proposition 11 (Section 6, lines 556–558) and Hermitian identity (Section 4.1, line 236): complex vs. real-valued Sobolev ball

- **Compiled statements**: Section 2 defines $H^m(T^n)$ as $\mathbb{C}$-valued functions and
  monomials $m_{\mathbf{a}}(f) = \prod_{a \in \mathbf{a}} \langle f, e_a\rangle_{L^2}$ without
  conjugates; Section 4.1 (line 236) writes $|c_a|^2 = c_a c_{-a}$ (which holds precisely for
  real-valued functions, where $c_{-a} = \overline{c_a}$); Proposition 11 states that a measure $\mu$
  supported on $B \subset H^m(T^n)$ is uniquely determined by its moments
  $(y_{\mathbf{a}})_{\mathbf{a} \in c_0(\mathbb{Z}^n)}$.
- **Counterexample**: On the complex Sobolev ball $B \subset H^1(T; \mathbb{C})$, holomorphic
  moments do not determine $\mu$: the uniform probability measure on $\{e^{i\theta} e_0 : \theta \in [0, 2\pi)\}$
  and the Dirac measure $\delta_0$ are distinct Borel probability measures supported on
  `sobolevBall 1 1` with identical moments for every $\mathbf{a} \in c_0(\mathbb{Z})$. Verified in
  `Papers.arxiv_2401_07734.exists_distinct_complex_measures_same_moments`
  (`Papers/arxiv_2401_07734/SolutionRecovery.lean`).
- **Formalization**: On the real-valued Sobolev unit ball $B_{\mathbb{R}} \subset H^m(T^n; \mathbb{R})$
  (where $c_{-a} = \overline{c_a}$ so $|c_a|^2 = c_a c_{-a}$ and Hermitian polynomials form a
  point-separating real subalgebra of $C(E_{\mathbb{R}}, \mathbb{R})$), Proposition 11 holds for
  every $m \ge 1$ via Stone–Weierstrass and Riesz–Markov uniqueness, formalized in
  `Papers.arxiv_2401_07734.fourierMeasure_eq_of_moments_eq` and
  `Papers.arxiv_2401_07734.sobolevMeasure_eq_of_moments_eq`
  (`Papers/arxiv_2401_07734/SolutionRecovery.lean`).

## Source & Attribution

- **Title**: *Solving Moment and Polynomial Optimization Problems on Sobolev Spaces*
- **Author(s)**: Didier Henrion, Alessandro Rudi
- **Copyright**: Copyright © 2025 Didier Henrion, Alessandro Rudi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07734 (`arXiv:2401.07734v3`); DOI: https://doi.org/10.1137/24m163133x; SIAM Journal on Optimization (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, remark, and worked example in the compiled source
`sobolevmoments-arxiv3.tex` (`arXiv:2401.07734v3`) is formalized
inside `namespace Papers.arxiv_2401_07734` and exported via `Papers/arxiv_2401_07734.lean`.

All proofs rely strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
No external axioms, megatheorems, or open-conjecture hypotheses are used. Six mathematical
discrepancies in the compiled source are documented in `## Formalization Notes`, each
paired with a compiling counterexample and its sharp amended theorem.

In Section 5.2, Theorem 2 (`theorem_two_algebraic_momsos`) is formalized for continuous polynomial
coefficients `P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ)` and continuous linear
functionals `L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ)`. This formulation covers both bounded
linear functionals in $(L^\infty(T^n))^*$ (via `ContinuousMap.toLp`, as in Proposition 10's
`algSobolevObjLinfty_bddOn_sobolevBallReal`) and Dirac point-evaluation measures (as in Example
5.2.1).

## Module Map & Paper Correspondence

| Module | Paper Section / Results | Main Formalized Content |
|---|---|---|
| `TorusSobolev.lean` | Sections 2–3, Proposition 1 | Weighted Fourier Sobolev space `TorusSobolev n m`, bi-Lipschitz equivalence with `PeriodicBox.PeriodicBoxSobolev` and classical $C^m$ derivative norms, compact diagonal operator `diagWeightOp`, real subspaces `TorusSobolevReal` and `LpReal`. |
| `FourierEmbedding.lean` | Sections 2–3, Example 1, Propositions 2–4 | Isometry `invFourierDiagEquiv` ($F^* W$), compact ellipsoid `fourierEllipsoid` / `fourierEllipsoidReal`, Hilbert box inclusion, Sobolev/Fourier monomials, polynomials, moments, moment cones, pushforward equivalence, and Example 1. |
| `MomentCones.lean` | Section 4, Propositions 5 and 8 | Hermitian polynomials `IsHermitianPoly`, SOS cones `hermitianSOS` ($\Sigma_{r,\rho}$), quadratic modules `quadModule` ($Q_{r,\rho}$) and `quadModuleInf` ($Q_{\infty,\infty}$), Riesz functional `rieszEval`, semidefinite representability of `outerMomentCone` (Prop. 5) and `innerMomentCone` (Prop. 8), and canonical full-support reference measure `canonicalRefMeasure`. |
| `PutinarEllipsoid.lean` | Section 4.1–4.2 (Putinar–Jacobi & Haviland) | Finite-$\rho$ real-coordinate bridge, Archimedean Putinar–Jacobi Positivstellensatz on `fourierEllipsoidReal` (`putinar_fourierEllipsoidReal`, `putinar_fourierEllipsoidReal_inf`), Cauchy–Schwarz moment bounds, and finite-$\rho$ / infinite-dimensional Riesz–Haviland representation (`exists_measure_of_nonneg_quadModule_fixed_rho`, `exists_measure_of_nonneg_quadModuleInf`). |
| `ConeApproximation.lean` | Section 4.1–4.2, Propositions 6 and 9 | Closedness of $C(A)$ when $\emptyset \in A$, outer density `closure_outerMomentConeInf_eq_sobolevMomentConeReal` (Prop. 6), compact normalized probability slices `sobolevMomentSlice` / `outerMomentSlice` / `innerMomentSlice` with fixed-$\rho$ intersection equality, inner density `closure_innerMomentConeInf_eq_sobolevMomentConeReal` (Prop. 9), and formalization notes witnesses for $\emptyset \notin A$ and non-full-support $\gamma$. |
| `HausdorffApprox.lean` | Section 4.1, Proposition 7 | Ternary Motzkin sextic counterexample proving `hausdorffEdist = ⊤` on unnormalized cones for all $r \ge 3$ (`propSeven_unnormalized_hausdorffEdist_eq_top`), normalized-slice Hausdorff convergence `tendsto_hausdorffDist_outerMomentSlice`, exactness for $\rho_A = 0$ via Markov–Lukács (`outerMomentCone_eq_sobolevMomentConeReal_of_harmonicDegree_zero`), and injective projection bound. |
| `HarmonicPOP.lean` | Section 5.1, Theorem 1, Example 5.1.1 | Five equivalent harmonic Sobolev POP formulations and attainment, outer/inner moment-SOS hierarchies `harmonicPOPOut` / `harmonicPOPInn`, monotonicity and asymptotic convergence at fixed $\rho = \delta(p)$ (`theorem_one_harmonic_momsos`), and Example 5.1.1 (both real-coefficient and Hermitian Sobolev versions, exact at $r = 2, \rho = 1$). |
| `SobolevFunctional.lean` | Section 5.2, Proposition 10, Eq. (13), Example 5.2.1 formalization note | Supercritical partial derivatives `evalDerivTorusReal` and Lipschitz regularity, boundedness and continuity of algebraic Sobolev POP objectives on `sobolevBallReal` and $(L^\infty(T^n))^*$ (Prop. 10), exact Fourier expansion in terms of the functional moments $z_a = L(e_a)$ (Eq. (13)) and uniform harmonic truncation `uniform_tendsto_algTruncPoly`, plus $m = 0$ evaluation divergence/unboundedness counterexamples. |
| `AlgebraicPOP.lean` | Section 5.2, Theorem 2, Remark 1, Example 5.2.1 | Equivalent algebraic POP formulations and full moment cones $C(\mathbb{Z}^n)$, $C^{\mathrm{out}}_{r,\rho}(\mathbb{Z}^n)$, $C^{\mathrm{inn}}_{r,\rho}(\mathbb{Z}^n)$, truncated hierarchies converging to $p^*$ for continuous coefficients `P` and `L ∈ (C(T^n, ℝ))^*` (`theorem_two_algebraic_momsos`), both concrete witnesses for Remark 1, and Example 5.2.1 for supercritical $m \ge 1$ (`exampleAlg_exact_relaxation`). |
| `KernelPOP.lean` | Section 5.3, Theorem 3, Example 5.3.1 | Periodic Sobolev RKHS `SobolevRKHS` ($2m > n$) with cosine-series reproducing kernel `sobolevKernel`, point-evaluation and generalized kernel Sobolev POP representer theorems (`kernelPOP_*`, `genKernelPOP_*`, `dualKernelPOP_*`), continuous bounded-below general RKHS extension, and Example 5.3.1. |
| `SolutionRecovery.lean` | Section 6, Proposition 11, formalization notes witnesses | Stone–Weierstrass density of Hermitian Fourier polynomials on `fourierEllipsoidReal`, moment determinacy on $B_{\mathbb{R}}$ (`sobolevMeasure_eq_of_moments_eq`, Prop. 11), and counterexamples for complex-ball non-determinacy, Proposition 1 exact equality, and Proposition 2 omitted exponent. |

In addition, reusable paper-independent non-convex RKHS representer theorems are contributed in
`PaperLib/Analysis/ReproducingKernel/Representer.lean`.
