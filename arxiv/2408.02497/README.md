# Hybrid Surrogate Models (`arXiv:2408.02497v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, and analytical test
models of:

> Juan-Esteban Suarez Cardona, Shashank Reddy, and Michael Hecht, *Hybrid Surrogate Models:
> Circumventing Gibbs Phenomenon for Partial Differential Equations with Finite Shock-Type
> Discontinuities*, `arXiv:2408.02497v1` (2024).

## Formalization Notes

The notes below record compiled statement discrepancies and minor notation conventions observed
while formalizing Juan-Esteban Suarez Cardona, Shashank Reddy, and Michael Hecht, *Hybrid
Surrogate Models: Circumventing Gibbs Phenomenon for Partial Differential Equations with Finite
Shock-Type Discontinuities*, `arXiv:2408.02497v1`. All section, equation, definition, lemma, and
experiment numbers refer to the compiled `Main.tex` in the `arXiv:2408.02497v1` source tarball,
rather than the earlier draft files `Backup_22.01.tex` and `Backup_31.01.tex` also included in the
tarball (where `Main.tex` Definition 1, Lemma 1(i), Lemma 2, Lemma 1(ii), and Definition 2 appeared
as Lemmas 1–4 and Theorem 1). Each substantive item cites the exact compiled location in `Main.tex`,
pairs the sharp amended statement with a genuine-carrier counterexample in
`Papers/arxiv_2408_02497/ErrataCounterexamples.lean`, and is verified under standard Lean axioms.

1. **Section 1.1, item ii (`Main.tex`, lines 215–216) — Trigonometric expression for Chebyshev
   polynomials of the first kind.**
   * *Compiled statement*: Line 216 writes $T_k(x) = \arccos(k \cos(\pi x))$ for $x \in [-1, 1]$
     and $k \in \mathbb{N}$.
   * *Mathematical note*: On $[-1, 1]$, the Chebyshev polynomial of the first kind satisfies
     $T_k(x) = \cos(k \arccos(x))$. For $k = 1$ and $x = 1/2 \in [-1, 1]$ (where the inner
     argument $k \cos(\pi x) = 0$ lies strictly inside $(-1, 1)$), $T_1(1/2) = 1/2$ whereas
     $\arccos(\cos(\pi / 2)) = \pi / 2 \neq 1/2$.
   * *Counterexample & repair*:
     `Papers.arxiv_2408_02497.chebyshev_printed_formula_counterexample` (`ErrataCounterexamples.lean`)
     and `Papers.arxiv_2408_02497.evalPoly_chebyshevBasisPoly_eq_prod_cos_arccos`
     (`PolynomialHSM.lean`).

2. **Section 2.1, Lemma 1(i) (`Main.tex`, lines 276–283) — Sign of the temporal distributional
   derivative $\partial_t H_s$.**
   * *Compiled statement*: For $H_s(x, t) = 1$ if $t \le s(x)$ and $0$ if $t > s(x)$
     (Eq. (1), lines 201–206), lines 281–283 write
     $F'[\phi(x, \cdot)] = \phi(x, s(x)) = \int_0^T \phi(x, t)\,\delta_s(t)\,dt$ and
     $\partial_t H_s(x, t) = \delta_s(t)$.
   * *Mathematical note*: Because $H_s(x, t) = \mathbf{1}_{\{t \le s(x)\}}$ steps downward from
     $1$ to $0$ across $t = s(x)$, integration by parts gives
     $F'[\phi(x, \cdot)] = -F[\partial_t \phi(x, \cdot)] = -\int_0^{s(x)} \partial_t \phi(x, t)\,dt
     = -\phi(x, s(x))$, i.e., $\partial_t H_s(x, \cdot) = -\delta_{s(x)}$ (the minus sign is
     subsequently used by the authors on line 299 of the proof).
   * *Counterexample & repair*:
     `Papers.arxiv_2408_02497.lemma1_part1_unrepaired_sign_counterexample`
     (`ErrataCounterexamples.lean`) on the smooth strictly increasing shock
     $s(x) = \tfrac{1}{2} + \tfrac{1}{4} x : [-1, 1] \to [0, 1]$, paired with
     `Papers.arxiv_2408_02497.lineDeriv_heavisideTimeDist_apply` and
     `Papers.arxiv_2408_02497.lineDeriv_heavisideTimeDist_eq_neg_delta`
     (`DistributionalDerivative.lean`).

3. **Section 2.1, Lemma 1(ii) (`Main.tex`, lines 284–288) — Sign in the relation between
   $\partial_x H_s$ and $\partial_t H_s$.**
   * *Compiled statement*: Line 286 writes
     $\partial_x H_s(x, t) = \partial_t H_s(x, t)\,\partial_x s(x)$.
   * *Mathematical note*: Differentiating $\int_0^{s(x)} \Phi(x, t)\,dt$ with respect to $x$ gives
     $(\partial_x H_s)[\Phi] = \int_{-1}^1 s'(x)\,\Phi(x, s(x))\,dx$, while
     $(\partial_t H_s)[\Phi] = -\int_{-1}^1 \Phi(x, s(x))\,dx$, so
     $\partial_x H_s = -(\partial_x s)\,\partial_t H_s$ (which holds for every
     $s \in C^1([-1, 1]; [0, T])$ without requiring $s$ to be invertible).
   * *Counterexample & repair*:
     `Papers.arxiv_2408_02497.lemma1_part2_unrepaired_sign_counterexample`
     (`ErrataCounterexamples.lean`) on the globally invertible shock
     $s(x) = \tfrac{1}{2} + \tfrac{1}{4} x$, paired with
     `Papers.arxiv_2408_02497.lineDeriv_space_heavisideDist_apply` and
     `Papers.arxiv_2408_02497.lineDeriv_space_heavisideDist_eq_neg_smulLeft`
     (`DistributionalDerivative.lean`).

4. **Section 4, Lemma 2 (Eqs. (16)–(17), `Main.tex`, lines 361–366) — Rankine–Hugoniot sign and
   interior-shock locus in the polynomial-tested PDE loss.**
   * *Compiled statement*: Lines 363–365 write the jump contribution to
     $\mathcal{L}^n_{\mathrm{PDE}}[\theta]$ as
     $-h \int_\Omega (1 + v\,\partial_x s(x))\,L_\alpha(x, s(x))\,dx$.
   * *Mathematical note*: Combining $(\partial_t H_s)[\Phi] = -\int_\Omega \Phi(x, s(x))\,dx$ and
     $(\partial_x H_s)[\Phi] = \int_\Omega \partial_x s(x)\,\Phi(x, s(x))\,dx$ gives the
     Rankine–Hugoniot factor $(1 - v\,\partial_x s(x))$ rather than $(1 + v\,\partial_x s(x))$
     (matching exact traveling shocks $s(x) = (x - s_0)/v$, where $1 - v\,s'(x) = 0$). In
     addition, when $s : \overline{\Omega} \to [0, T]$ attains boundary values $\{0, T\}$ on a
     positive-measure subset while testing against polynomials $L_\alpha \in \Pi_{n, 2}$ that do
     not vanish at $t \in \{0, T\}$, the measure-valued derivative pairing on the open cylinder
     $\mathcal{B} = \Omega \times (0, T)$ integrates over $\{x \in \Omega : s(x) \in (0, T)\}$
     (which coincides with $\Omega$ whenever $s(\Omega) \subseteq (0, T)$).
   * *Counterexample & repair*:
     `Papers.arxiv_2408_02497.lemma2_unrepaired_sign_counterexample` and
     `Papers.arxiv_2408_02497.lemma2_boundary_shock_counterexample`
     (`ErrataCounterexamples.lean`), paired with
     `Papers.arxiv_2408_02497.polyTestedTransportLoss_hsmEval` and
     `Papers.arxiv_2408_02497.polyTestedTransportLoss_hsmEval_of_interior`
     (`TransportPDE.lean`).

5. **Section 4, Definition 2 (`Main.tex`, lines 400–407) — Test-basis factor $L_\alpha(p_\gamma)$
   and Rankine–Hugoniot factor in the Gauss–Legendre PDE cubature.**
   * *Compiled statement*: Lines 402–403 write the smooth cubature term as
     $\sum_{\gamma \in A_{n, d+1}} (\mathbb{D}_t \mathbb{T}_{n, d+1} \xi +
     v \mathbb{D}_x \mathbb{T}_{n, d+1} \xi)_\gamma\,\omega_\gamma$ and the shock cubature term
     with $(1 + v\,\partial_x s(P_{n, d}))$.
   * *Mathematical note*: Discretizing $\int_{\mathcal{B}} (\partial_t Q_\xi + v\,\partial_x Q_\xi)
     L_\alpha\,dz$ from Eq. (16) by order-$0$ Gauss–Legendre quadrature multiplies each nodal value
     by $L_\alpha(p_\gamma) = \delta_{\alpha, \gamma}$ (without $L_\alpha(p_\gamma)$, the sum
     integrates against $1$ independently of $\alpha$ and vanishes on odd-in-$x$ modes such as
     $Q_\xi(x, t) = x t$ at $v = 0, h = 0$ even when $\mathcal{L}^n_{\mathrm{PDE}}[\theta] > 0$),
     and uses the $(1 - v\,\partial_x s)$ jump factor from Lemma 2. With both adjustments, the
     quadrature equals $\mathcal{L}^n_{\mathrm{PDE}}[\theta]$ with zero quadrature error for all
     linear interior shocks ($m \le 1$).
   * *Counterexample & repair*:
     `Papers.arxiv_2408_02497.def2_missing_lagrange_factor_counterexample`
     (`ErrataCounterexamples.lean`), paired with
     `Papers.arxiv_2408_02497.discretizedTransportLoss`,
     `Papers.arxiv_2408_02497.smoothQuadratureSum_eq_integral`, and
     `Papers.arxiv_2408_02497.discretizedTransportLoss_eq_polyTestedTransportLoss`
     (`TransportPDE.lean`).

6. **Minor notation conventions in `Main.tex`:**
   * *Squared Sobolev norm in Eq. (4) (Section 1.1.1)*: The quadratic form
     $\mathfrak{u}^T \mathbb{W}^k_{n, d+1} \mathfrak{u}$ approximates the squared Sobolev norm
     $\|u\|^2_{H^k(\mathcal{B})}$ rather than $\|u\|_{H^k(\mathcal{B})}$ as printed in Eq. (4);
     `SobolevCubatures.lean` formalizes exactness for the squared $H^k$-norm on $\Pi_{n, d+1}$.
   * *Parameter dimension and jump-sum indexing in Section 2 (Eq. (6))*: Following Eq. (6),
     `Main.tex` writes $\mathfrak{h}^T H_{\mathbb{S}} = \sum_{i=0}^l h_i H_{s_i}$ alongside
     $\mathfrak{h} = \{h_i\}_{i=1}^l$, and $p = |A_{n, d}| + l + l \cdot |A_{m, d}|$. Consistently
     with Section 1.1 and $Q_\xi \in \Pi_{n, d+1}$, `Domains.lean` and `PolynomialHSM.lean` index
     the $l$ discontinuities over $i = 1, \dots, l$ (`Fin l`) and parametrize $Q_\xi$ over
     $A_{n, d+1}$, giving total parameter dimension $p = |A_{n, d+1}| + l + l \cdot |A_{m, d}|$.
   * *Boundary and initial data labels in Section 4*: In the unnumbered display defining
     $\mathcal{L}_\partial[\psi_\theta]$ and $\mathcal{L}_0[\psi_\theta]$ immediately after
     Eq. (14), the initial condition $u_0 \in M_l(\Omega)$ and Dirichlet boundary data
     $g \in C^0(\partial\Omega \times [0, T])$ are transposed; `TransportPDE.lean` pairs
     $\mathcal{L}_\partial$ with the boundary data $g$ and $\mathcal{L}_0$ with the initial
     condition $u_0$.

## Source & Attribution

- **Title**: *Hybrid Surrogate Models: Circumventing Gibbs Phenomenon for Partial Differential Equations with Finite Shock-Type Discontinuities*
- **Author(s)**: Juan-Esteban Suarez Cardona, Shashank Reddy, Michael Hecht
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.02497 (`arXiv:2408.02497v1`); arXiv math.NA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All Lean declarations reside in `namespace Papers.arxiv_2408_02497` (re-exported by
`Papers/arxiv_2408_02497.lean`) and depend only on **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional open-conjecture
hypotheses. Item numbering follows `Main.tex` in the `arXiv:2408.02497v1` source tarball.

- **Sections 1–4**: All mathematical definitions, spaces, cubature operators, variational and
  discretized loss functionals, Definitions 1 and 2, and Lemmas 1 and 2 (Lemma 1(i)–(ii),
  Definition 1, Lemma 2, and Definition 2 in `Main.tex`) are formalized on canonical
  `EuclideanSpace`, `MvPolynomial`, `Lagrange.basis`, `Polynomial.Chebyshev.T`,
  `Quadrature.gaussLegendreUnitRule`, `TauCeti.MemBV`, `TauCeti.variationMeasure`,
  `TauCeti.polarDensity`, `TestFunction`, and `Distribution` carriers.
- **Section 5 (Numerical Experiments)**: The analytical ground-truth models of **Experiment 1**
  (discontinuous reconstruction target with smooth stitched profile
  $\sin(5x - (0.3t^2 - 0.3))$ and jump height $5$) and **Experiment 2** (1D transport equation with
  discontinuous initial profile at $s_0 = -0.3$, velocity $v = 1$, and jump height $5$) are
  formalized together with their jump-space membership, stitching smoothness, and distributional
  PDE satisfaction; empirical neural-network training comparisons, runtimes, and plots
  (`Figures 1–3`, `Tables 1b & 2b`) are numerical benchmark summaries outside theorem scope.
- **Statement discrepancies**: Sign and quadrature-indexing discrepancies in the compiled preprint
  are documented with genuine-carrier counterexamples in `## Formalization Notes` and
  `Papers/arxiv_2408_02497/ErrataCounterexamples.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2408_02497/Domains.lean` | Space-time cylinder $\mathcal{B} = (-1, 1)^d \times (0, T)$, $C^1$ shock hypergraphs $S_i$, level-set gradient non-vanishing, Heaviside functions $H_{s_i}$, subdomains $U_\pm(s)$, jump space $M_l(\mathcal{B})$, and stitching map $\Phi$. |
| `Papers/arxiv_2408_02497/PolynomialHSM.lean` | Multi-indices $A_{n, d}$, polynomial space $\Pi_{n, d}$, canonical/Chebyshev/Lagrange polynomial families, HSM coefficients $\theta \in \Theta$, smooth Chebyshev surrogate $Q_\xi$, polynomial shock surfaces $s_C$, and HSM space $\Psi_\theta(\mathcal{B})$. |
| `Papers/arxiv_2408_02497/SobolevCubatures.lean` | `Module.Basis` structures on $\Pi_{n, d}$, rescaled Gauss–Legendre grids and tensor-product quadrature exactness, Lagrange $L^2(\mathcal{B})$ orthogonality, differentiation matrices $\mathbb{D}^\beta$, positive definiteness of $\mathbb{W}^k_{n, d+1}$, and polynomial exactness of Sobolev cubatures. |
| `Papers/arxiv_2408_02497/DistributionalDerivative.lean` | Bounded-variation proofs $\Psi_\theta(\mathcal{B}) \subseteq M_l(\mathcal{B}) \subseteq BV(\mathcal{B})$, Lemma 1(i) and Lemma 1(ii), and canonical BV directional-derivative pairing `bvLineDerivPairing`. |
| `Papers/arxiv_2408_02497/ReconstructionLoss.lean` | Continuous and segmented reconstruction losses (Eqs. (10) and (12)), Definition 1 (Eq. (13)), zero-loss nodal interpolation characterization, $k = 0$ quadrature exactness, and Experiment 1. |
| `Papers/arxiv_2408_02497/TransportPDE.lean` | Distributional 1D transport loss (Eq. (14)), polynomial-tested PDE loss (Eq. (15)), Lemma 2 (Eqs. (16)–(17)), Definition 2 and linear-shock quadrature exactness, Rankine–Hugoniot traveling waves, joint non-vacuity witness, and Experiment 2. |
| `Papers/arxiv_2408_02497/ErrataCounterexamples.lean` | Genuine-carrier counterexamples accompanying every entry in `## Formalization Notes`. |
| `Papers/arxiv_2408_02497.lean` | Top-level umbrella re-exporting all modules of `Papers.arxiv_2408_02497`. |
